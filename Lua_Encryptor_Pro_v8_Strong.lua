require "import"
import "android.widget.*"
import "android.view.*"
import "android.os.Handler"
import "android.os.Looper"
import "android.content.*"
import "android.graphics.Typeface"
import "android.graphics.drawable.GradientDrawable"
import "java.io.File"
import "java.io.FileOutputStream"
import "java.lang.String"
import "java.lang.System"
import "com.androlua.*"

local ctx = service or activity or this
if not ctx then print("Jieshuo service available nahi hai."); return end

local mainDialog, confirmDialog, sourceEdit, outputEdit, statusText
local progressBar, cancelButton, autoButton, encryptButton
local mainHandler = Handler(Looper.getMainLooper())
local activeJob = nil
local CHUNK_SIZE = 1024
-- v8: wider, odd-count key schedule (prime, so it never lines up with common
-- block sizes) plus an extra reversible multiplicative layer on top of the
-- additive one. Still obfuscation, not real cryptography -- see note below.
local LAYER_COUNT = 6
local POS_COUNT = 61

-- Modular multiplicative inverse of `a` mod `m` via the extended Euclidean
-- algorithm. Used so the generated decoder can undo the multiplicative
-- masking layer with a plain multiply (no division/inverse logic needed
-- inside the protected file itself).
local function modInverse(a, m)
  local m0, x0, x1 = m, 0, 1
  if m == 1 then return 0 end
  while a > 1 do
    local q = math.floor(a / m)
    a, m = m, a % m
    x0, x1 = x1 - q * x0, x0
  end
  if x1 < 0 then x1 = x1 + m0 end
  return x1
end

local function speak(msg)
  pcall(function() if service and service.speak then service.speak(tostring(msg)) end end)
end
local function status(msg)
  if statusText then pcall(function() statusText.setText(tostring(msg)) end) end
  speak(msg)
end
local function setClipboard(value)
  return pcall(function()
    local manager = ctx.getSystemService(Context.CLIPBOARD_SERVICE)
    manager.setPrimaryClip(ClipData.newPlainText("Protected Lua", tostring(value)))
  end)
end
local function getClipboard()
  local ok, result = pcall(function()
    local manager = ctx.getSystemService(Context.CLIPBOARD_SERVICE)
    local clip = manager.getPrimaryClip()
    if clip == nil or clip.getItemCount() == 0 then return "" end
    return tostring(clip.getItemAt(0).coerceToText(ctx) or "")
  end)
  if ok then return result end
  return nil, result
end

local function makeList(tbl)
  local result = {}
  for i = 1, #tbl do result[i] = tostring(tbl[i]) end
  return table.concat(result, ",")
end

local function checksum(bytes)
  local h = 5381
  for i = 1, #bytes do h = (h * 33 + bytes[i]) % 4294967296 end
  return h
end

local function toHex(bytes)
  local parts = {}
  for i = 1, #bytes do
    parts[i] = string.format("%02X", bytes[i])
  end
  return table.concat(parts)
end

-- v8: chunked main-thread processing. Each short chunk yields back to Android's
-- event loop so accessibility speech and UI can continue responding.
-- Masking is now two reversible layers: an additive mix built from
-- LAYER_COUNT independent key tables (as before), plus a modular
-- multiplicative mix on a POS_COUNT-long (prime) schedule, which the
-- decoder undoes with the precomputed inverse table ("m").
-- IMPORTANT, read this honestly: this is still obfuscation, not encryption.
-- The decoder and every key it needs to reverse the masking travel inside
-- the same file as the protected code, so this raises the bar for a casual
-- read but cannot stop a determined person willing to run/trace the file --
-- no self-contained embedded-key scheme can. If you need code that truly
-- nobody can open, that requires keeping the decryption key outside the
-- distributed file entirely (e.g. a server-side license check), which is a
-- different kind of system than a single portable .lua file.
-- Harmless, unused local variables scattered through the output purely to
-- make a casual read of the file slower and more confusing. They are never
-- referenced, so they cannot affect behaviour -- real safety here comes from
-- the masking layers above, not from this cosmetic noise.
local function junkLine(secureRandom)
  local name = "_0x"
  for i = 1, 6 do
    name = name .. string.format("%x", tonumber(secureRandom.nextInt(16)))
  end
  local value = tonumber(secureRandom.nextInt(99999))
  return "local " .. name .. "=" .. value .. ";"
end

local function buildProtectedOutput(keys, multInv, payload, secureRandom)
  local expected = checksum(payload)
  local payloadHex = toHex(payload)
  local out = {
    "-- Lua Encryptor Pro | v8 Chunked Multi-Layer Loader\n",
    "local p='" .. payloadHex .. "';"
  }
  for layer = 1, LAYER_COUNT do
    out[#out + 1] = "local k" .. layer .. "={" .. makeList(keys[layer]) .. "};"
    if secureRandom then out[#out + 1] = junkLine(secureRandom) end
  end
  out[#out + 1] = "local m={" .. makeList(multInv) .. "};"
  if secureRandom then
    out[#out + 1] = junkLine(secureRandom)
    out[#out + 1] = junkLine(secureRandom)
  end
  out[#out + 1] = "local function h(t)local x=5381;for i=1,#t do x=(x*33+t[i])%4294967296 end;return x end;"
  out[#out + 1] = "local b={};local n=#p/2;"
  out[#out + 1] = "for i=1,n do b[i]=tonumber(p:sub(i*2-1,i*2),16) end;"
  out[#out + 1] = "if h(b)~=" .. tostring(expected) .. " then error('Protected payload integrity check failed',0) end;"
  out[#out + 1] = "local s={};"
  out[#out + 1] = "for i=1,n do local pos=(i-1)%" .. POS_COUNT .. "+1;local z=0;"
  for layer = 1, LAYER_COUNT do out[#out + 1] = "z=z+k" .. layer .. "[pos];" end
  out[#out + 1] = "local off=0;"
  for layer = 1, LAYER_COUNT do out[#out + 1] = "off=off+((i*" .. layer .. ")%17);" end
  out[#out + 1] = "local v=(b[i]*m[pos])%256;"
  out[#out + 1] = "s[i]=string.char((v-z-off)%256) end;"
  out[#out + 1] = "local f,e=(loadstring or load)(table.concat(s));if not f then error(e,0) end;return f()"
  return table.concat(out)
end

local function cancelEncryption()
  if activeJob then
    activeJob.cancelled = true
    activeJob = nil
    if progressBar then pcall(function() progressBar.setVisibility(View.GONE) end) end
    if cancelButton then pcall(function() cancelButton.setEnabled(false) end) end
    if autoButton then pcall(function() autoButton.setEnabled(true) end) end
    if encryptButton then pcall(function() encryptButton.setEnabled(true) end) end
    status("Encryption cancelled. Original source was not changed.")
  end
end

-- Cancels any running job silently (no status/speak), used when the dialog
-- is dismissed so we don't touch destroyed views or speak after closing.
local function silentCancel()
  if activeJob then
    activeJob.cancelled = true
    activeJob = nil
  end
end

local function startEncryption(source, onComplete)
  if not source or source == "" then onComplete(nil, "Source code is empty."); return end
  if activeJob then onComplete(nil, "Another encryption task is already running."); return end

  local keys = {}
  local multKeys, multInv = {}, {}
  -- SecureRandom improves key unpredictability; this remains an obfuscator because
  -- the decoder keys are embedded in the generated Lua file.
  local randomOK, secureRandom = pcall(function()
    return luajava.newInstance("java.security.SecureRandom")
  end)
  if not randomOK or not secureRandom then
    onComplete(nil, "Secure random generator is unavailable.")
    return
  end
  for layer = 1, LAYER_COUNT do
    keys[layer] = {}
    for pos = 1, POS_COUNT do
      keys[layer][pos] = tonumber(secureRandom.nextInt(255)) + 1
    end
  end
  for pos = 1, POS_COUNT do
    -- Odd multiplier => always coprime with 256, so a modular inverse exists
    -- and the multiplicative layer is guaranteed reversible.
    local mult = tonumber(secureRandom.nextInt(128)) * 2 + 1
    multKeys[pos] = mult
    multInv[pos] = modInverse(mult, 256)
  end

  local shifts = {}
  for pos = 1, POS_COUNT do
    local total = 0
    for layer = 1, LAYER_COUNT do total = total + keys[layer][pos] end
    shifts[pos] = total % 256
  end

  local payload = {}
  local job = { cancelled = false, index = 1, total = #source }
  activeJob = job
  if progressBar then
    pcall(function()
      progressBar.setMax(100)
      progressBar.setProgress(0)
      progressBar.setVisibility(View.VISIBLE)
    end)
  end
  if cancelButton then pcall(function() cancelButton.setEnabled(true) end) end
  if autoButton then pcall(function() autoButton.setEnabled(false) end) end
  if encryptButton then pcall(function() encryptButton.setEnabled(false) end) end

  local function finish(result, err)
    if activeJob == job then activeJob = nil end
    if progressBar then pcall(function() progressBar.setVisibility(View.GONE) end) end
    if cancelButton then pcall(function() cancelButton.setEnabled(false) end) end
    if autoButton then pcall(function() autoButton.setEnabled(true) end) end
    if encryptButton then pcall(function() encryptButton.setEnabled(true) end) end
    onComplete(result, err)
  end

  local function processChunk()
    if job.cancelled then return end
    local first = job.index
    local last = math.min(first + CHUNK_SIZE - 1, job.total)
    for i = first, last do
      local pos = ((i - 1) % POS_COUNT) + 1
      local offset = 0
      for layer = 1, LAYER_COUNT do offset = offset + ((i * layer) % 17) end
      local v = (string.byte(source, i) + shifts[pos] + offset) % 256
      payload[i] = (v * multKeys[pos]) % 256
    end
    job.index = last + 1
    local percent = math.floor((last / job.total) * 100)
    if progressBar then pcall(function() progressBar.setProgress(percent) end) end
    if last < job.total then
      local ok, err = pcall(function()
        local runnable = luajava.createProxy("java.lang.Runnable", { run = processChunk })
        mainHandler.postDelayed(runnable, 1)
      end)
      if not ok then finish(nil, "Could not schedule next processing chunk: " .. tostring(err)) end
      return
    end
    local ok, result = pcall(function() return buildProtectedOutput(keys, multInv, payload, secureRandom) end)
    if ok then finish(result, nil) else finish(nil, tostring(result)) end
  end

  local ok, err = pcall(function()
    local runnable = luajava.createProxy("java.lang.Runnable", { run = processChunk })
    mainHandler.post(runnable)
  end)
  if not ok then
    activeJob = nil
    if progressBar then pcall(function() progressBar.setVisibility(View.GONE) end) end
    if cancelButton then pcall(function() cancelButton.setEnabled(false) end) end
    onComplete(nil, "Async processing is unavailable in this Lua runtime: " .. tostring(err))
  end
end

local function backupSource(source)
  local ok, result = pcall(function()
    local folder = ctx.getExternalFilesDir(nil)
    if folder == nil then error("Backup folder not found.") end
    local stamp = tostring(System.currentTimeMillis())
    local file = File(folder, "original_backup_" .. stamp .. ".lua")
    local stream = FileOutputStream(file)
    stream.write(String(tostring(source)).getBytes("UTF-8"))
    stream.flush()
    stream.close()
    return tostring(file.getAbsolutePath())
  end)
  if ok then return true, result end
  return false, tostring(result)
end

local function readEditorText(targetNode)
  local ok, result = pcall(function() return service.getText(targetNode) end)
  if ok and result ~= nil then return tostring(result) end
  local nodeOk, nodeText = pcall(function() return targetNode.getText() end)
  if nodeOk and nodeText ~= nil then return tostring(nodeText) end
  return nil, tostring(result or nodeText)
end

-- Original editor replacement mechanism intentionally retained unchanged.
local function replaceEditorText(targetNode, protectedCode)
  local ok, result = pcall(function() return service.setText(targetNode, protectedCode) end)
  if not ok then return false, tostring(result) end
  local verifyOk, currentText = pcall(function() return service.getText(targetNode) end)
  if verifyOk and currentText ~= nil and tostring(currentText) ~= tostring(protectedCode) then
    return false, "Editor did not confirm replacement."
  end
  return true
end

local function manualEncrypt()
  if activeJob then status("An encryption task is already running."); return end
  local source = tostring(sourceEdit.getText())
  if source == "" then status("Enter source code first."); return end
  outputEdit.setText("")
  if #source > 200000 then
    status("Large source (" .. #source .. " chars) detected. This may take a little longer...")
  else
    status("Encrypting in small chunks. Jieshuo should remain responsive...")
  end
  startEncryption(source, function(result, err)
    if not result then status("Protection error: " .. tostring(err)); return end
    outputEdit.setText(result)
    status("Protected code ready. Chunked processing completed.")
  end)
end
local function copyOutput()
  local output = tostring(outputEdit.getText())
  if output == "" then status("Encrypt source code first."); return end
  local ok, err = setClipboard(output)
  if ok then status("Protected code copied.") else status("Copy error: " .. tostring(err)) end
end
local function loadClipboard()
  local value, err = getClipboard()
  if value == nil then status("Clipboard error: " .. tostring(err)); return end
  if value == "" then status("Clipboard is empty."); return end
  sourceEdit.setText(value)
  status("Clipboard code loaded.")
end
local function clearAll()
  if activeJob then status("Cancel encryption before clearing."); return end
  sourceEdit.setText("")
  outputEdit.setText("")
  status("Both boxes cleared.")
end

local function askReplace(result, targetNode)
  local confirmLayout = {
    LinearLayout, orientation = "vertical", padding = "16dp",
    layout_width = "match_parent", layout_height = "wrap_content",
    { TextView, text = "Complete Protected Code Ready!", textSize = "17sp",
      layout_width = "match_parent", layout_height = "wrap_content" },
    { TextView, text = "Do you want to replace the complete editor code with protected code?",
      textSize = "14sp", layout_marginTop = "12dp", layout_marginBottom = "18dp",
      layout_width = "match_parent", layout_height = "wrap_content" },
    { LinearLayout, orientation = "horizontal", layout_width = "match_parent",
      layout_height = "wrap_content",
      { Button, text = "Yes - Replace All", layout_width = "0dp", layout_weight = 1,
        onClick = function()
          pcall(function() if confirmDialog then confirmDialog.dismiss() end end)
          local replaced, replaceError = replaceEditorText(targetNode, result)
          if replaced then
            speak("Editor code replaced successfully.")
          else
            setClipboard(result)
            speak("Automatic replacement failed: " .. tostring(replaceError))
            speak("Protected code copied to clipboard.")
          end
        end },
      { Button, text = "No", layout_width = "0dp", layout_weight = 1,
        onClick = function()
          pcall(function() if confirmDialog then confirmDialog.dismiss() end end)
          speak("Replacement cancelled.")
        end }
    }
  }
  local ok, view = pcall(function() return loadlayout(confirmLayout) end)
  if not ok then speak("Confirmation layout error: " .. tostring(view)); return end
  local dialogOk, dialogError = pcall(function()
    confirmDialog = LuaDialog(service)
    confirmDialog.setTitle("Confirm Complete Replacement")
    confirmDialog.setView(view)
    confirmDialog.show()
  end)
  if not dialogOk then speak("Dialog error: " .. tostring(dialogError)) end
end

local function isEditableNode(n)
  if not n then return false end
  local ok, result = pcall(function() return service.isEditView(n) end)
  if ok and result then return true end
  -- Fallback for builds where isEditView isn't reliable: check the node
  -- directly via the standard AccessibilityNodeInfo API.
  local ok2, editable = pcall(function() return n.isEditable() end)
  if ok2 and editable then return true end
  local ok3, className = pcall(function() return tostring(n.getClassName() or "") end)
  if ok3 and className:find("EditText", 1, true) then return true end
  return false
end

-- Scans the window currently on screen for the first editable text box, so
-- the user doesn't have to manually tap into it before pressing the button.
-- This only runs when the button is pressed, and only looks at whatever
-- window is already open on screen right now -- it does not watch the
-- screen in the background or act without the button being pressed.
local MAX_NODES_SCANNED = 400
local function findEditableNodeOnScreen()
  local ok, root = pcall(function() return service.getRootInActiveWindow() end)
  if not ok or root == nil then return nil end
  local scanned = 0
  local function visit(n)
    if n == nil or scanned > MAX_NODES_SCANNED then return nil end
    scanned = scanned + 1
    if isEditableNode(n) then return n end
    local count = 0
    pcall(function() count = n.getChildCount() end)
    for i = 0, count - 1 do
      local ok2, child = pcall(function() return n.getChild(i) end)
      if ok2 and child then
        local found = visit(child)
        if found then return found end
      end
    end
    return nil
  end
  return visit(root)
end

local function automaticMode()
  if not service then status("Jieshuo service is unavailable."); return end
  local targetNode = node
  if not isEditableNode(targetNode) then
    -- Focus wasn't on an edit box (or nothing was focused at all) -- look
    -- for one on screen instead of just giving up.
    targetNode = findEditableNodeOnScreen()
  end
  if not targetNode then status("No editable text box was found on screen. Open the Lua editor and try again."); return end
  if not isEditableNode(targetNode) then status("Focus the Lua editor text box first."); return end

  local source, readError = readEditorText(targetNode)
  if source == nil then status("Could not read editor code: " .. tostring(readError)); return end
  if source == "" then status("No code found in the editor."); return end

  if activeJob then status("An encryption task is already running."); return end
  if #source > 200000 then
    status("Large source (" .. #source .. " chars) detected. This may take a little longer...")
  else
    status("Reading complete. Encrypting in small chunks...")
  end
  startEncryption(source, function(result, encryptError)
    if not result then status("Protection error: " .. tostring(encryptError)); return end
    local saved, backupResult = backupSource(source)
    if not saved then status("Backup error: " .. tostring(backupResult)); return end
    pcall(function() if mainDialog then mainDialog.dismiss() end end)
    speak("Protected code is ready. Original backup saved.")
    askReplace(result, targetNode)
  end)
end

local function makeBackground(color, radius)
  local drawable = GradientDrawable()
  drawable.setColor(color)
  drawable.setCornerRadius(radius or 18)
  return drawable
end

local layout = {
  LinearLayout, orientation = "vertical", padding = "16dp",
  layout_width = "match_parent", layout_height = "wrap_content",
  { TextView, id = "titleText", text = "Lua Encryptor Pro", textSize = "22sp",
    gravity = "center", layout_width = "match_parent", layout_height = "wrap_content" },
  { TextView, text = "v8 Chunked Multi-Layer Lua Code Protection", textSize = "13sp",
    gravity = "center", layout_marginBottom = "14dp",
    layout_width = "match_parent", layout_height = "wrap_content" },
  { Button, id = "autoButton", text = "AUTO ENCRYPT FULL EDITOR CODE", layout_width = "match_parent",
    layout_height = "wrap_content", background = makeBackground(0xFF1565C0, 18),
    textColor = 0xFFFFFFFF, onClick = function() automaticMode() end },
  { ProgressBar, id = "progressBar", style = "?android:attr/progressBarStyleHorizontal",
    max = 100, progress = 0, visibility = View.GONE,
    layout_width = "match_parent", layout_height = "8dp",
    layout_marginTop = "8dp" },
  { Button, id = "cancelButton", text = "CANCEL ENCRYPTION", enabled = false,
    layout_width = "match_parent", layout_height = "wrap_content",
    onClick = function() cancelEncryption() end },
  { TextView, id = "sourceLabel", text = "Manual Source Code", textSize = "16sp",
    layout_marginTop = "14dp", layout_width = "match_parent", layout_height = "wrap_content" },
  { EditText, id = "sourceEdit", hint = "Paste Lua source code here...", gravity = "top",
    minLines = 5, maxLines = 10, textSize = "13sp", layout_width = "match_parent",
    layout_height = "150dp" },
  { Button, text = "LOAD FROM CLIPBOARD", layout_width = "match_parent",
    layout_height = "wrap_content", onClick = function() loadClipboard() end },
  { Button, id = "encryptButton", text = "ENCRYPT SOURCE CODE", layout_width = "match_parent",
    layout_height = "wrap_content", onClick = function() manualEncrypt() end },
  { TextView, id = "outputLabel", text = "Protected Code", textSize = "16sp",
    layout_marginTop = "12dp", layout_width = "match_parent", layout_height = "wrap_content" },
  { EditText, id = "outputEdit", hint = "Protected code will appear here...", gravity = "top",
    minLines = 5, maxLines = 10, textSize = "12sp", layout_width = "match_parent",
    layout_height = "150dp" },
  { Button, text = "COPY PROTECTED CODE", layout_width = "match_parent",
    layout_height = "wrap_content", onClick = function() copyOutput() end },
  { Button, text = "CLEAR ALL", layout_width = "match_parent",
    layout_height = "wrap_content", onClick = function() clearAll() end },
  { TextView, id = "statusText", text = "Ready", textSize = "13sp",
    layout_marginTop = "12dp", gravity = "center",
    layout_width = "match_parent", layout_height = "wrap_content" }
}

local ids = {}
local layoutOk, mainView = pcall(function() return loadlayout(layout, ids) end)
if not layoutOk then
  speak("Layout error: " .. tostring(mainView))
  print("Layout error: " .. tostring(mainView))
  return
end

sourceEdit = ids.sourceEdit
outputEdit = ids.outputEdit
statusText = ids.statusText
progressBar = ids.progressBar
cancelButton = ids.cancelButton
autoButton = ids.autoButton
encryptButton = ids.encryptButton
pcall(function()
  ids.titleText.setTypeface(Typeface.DEFAULT, Typeface.BOLD)
  ids.sourceLabel.setTypeface(Typeface.DEFAULT, Typeface.BOLD)
  ids.outputLabel.setTypeface(Typeface.DEFAULT, Typeface.BOLD)
end)

local dialogOk, dialogError = pcall(function()
  mainDialog = LuaDialog(service)
  mainDialog.setTitle("Lua Encryptor Pro")
  mainDialog.setView(mainView)
  mainDialog.setButton("Close", nil)
  pcall(function()
    local dismissListener = luajava.createProxy("android.content.DialogInterface$OnDismissListener",
      { onDismiss = function() silentCancel() end })
    mainDialog.setOnDismissListener(dismissListener)
  end)
  mainDialog.show()
end)
if not dialogOk then
  speak("Main dialog error: " .. tostring(dialogError))
  print("Main dialog error: " .. tostring(dialogError))
  return
end
speak("Lua Encryptor Pro ready.")
