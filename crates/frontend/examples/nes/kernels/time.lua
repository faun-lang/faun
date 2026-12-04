-- Cycles from the machine's start until the program writes its answer at the address given.
local at = tonumber(os.getenv("MARK"))
local done = false
emu.addMemoryCallback(function(address, value)
  if not done and (at ~= 0x0305 or value ~= 0) then
    done = true
    local answer = value
    if at == 0x0305 then answer = emu.read(0x0306, emu.memType.nesInternalRam) end
    print(string.format("cycles %d answer %d", emu.getState()["cpu.cycleCount"], answer))
    emu.stop(0)
  end
end, emu.callbackType.write, at)
