-- Run until the program ends, and say how many cycles that took and the status it ended with.
local ram = emu.memType.nesInternalRam
local done = false

emu.addMemoryCallback(function(address, value)
  if not done and value ~= 0 then
    done = true
    print(string.format("cycles %d answer %d", emu.getState()["cpu.cycleCount"], emu.read(0x306, ram)))
    emu.stop(0)
  end
end, emu.callbackType.write, 0x305)
