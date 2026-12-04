-- Play brick breaker for twenty-five seconds, keeping the paddle under the
-- ball: bricks break, the program never ends, and nearly every frame is
-- ready by the time the picture has been drawn.
local frames, ready, late = 0, 0, 0
local ram = emu.memType.nesInternalRam

-- Where the cartridge keeps the sprites as the program last set them: the
-- ball first, then the paddle's three, then the 48 bricks.
local function sprite(slot, field) return emu.read(0x200 + 4 * slot + field, ram) end

emu.addEventCallback(function()
  local ball, paddle = sprite(0, 3), sprite(1, 3)
  if paddle + 8 < ball then
    emu.setInput({right = true}, 0)
  elseif paddle + 8 > ball + 4 then
    emu.setInput({left = true}, 0)
  end
end, emu.eventType.inputPolled)

emu.addEventCallback(function()
  frames = frames + 1
  -- The first half second is the console starting and the wall being laid.
  if frames > 30 then
    if emu.read(0x300, ram) ~= 0 then ready = ready + 1 else late = late + 1 end
  end
  if frames == 1500 then
    local standing = 0
    for brick = 0, 47 do
      if sprite(4 + brick, 0) ~= 255 then standing = standing + 1 end
    end
    local halted = emu.read(0x305, ram)
    print(string.format("%d bricks standing, %d frames ready and %d late, halted %d",
      standing, ready, late, halted))
    if halted ~= 0 then emu.stop(1)
    elseif standing > 40 then emu.stop(2)
    elseif late * 10 > ready then emu.stop(3)
    else emu.stop(0) end
  end
end, emu.eventType.endFrame)
