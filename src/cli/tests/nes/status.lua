-- Run until the program ends, and end with the status it ended with.
local ram = emu.memType.nesInternalRam

emu.addEventCallback(function()
  if emu.read(0x305, ram) ~= 0 then
    emu.stop(emu.read(0x306, ram))
  end
end, emu.eventType.endFrame)
