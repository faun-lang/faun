-- The ball starts in the middle, and follows the first controller: right
-- and down held for ten frames move it ten dots each way.
local frames = 0
local sprites = emu.memType.nesSpriteRam

emu.addEventCallback(function()
  if frames >= 30 and frames < 40 then
    emu.setInput({right = true, down = true}, 0)
  end
end, emu.eventType.inputPolled)

emu.addEventCallback(function()
  frames = frames + 1
  local y, x = emu.read(0, sprites), emu.read(3, sprites)
  if frames == 29 and (x ~= 120 or y ~= 112) then
    print(string.format("before any button the ball is at %d, %d", x, y))
    emu.stop(1)
  end
  if frames == 60 then
    print(string.format("after ten frames of right and down the ball is at %d, %d", x, y))
    emu.stop((x == 130 and y == 122) and 0 or 2)
  end
end, emu.eventType.endFrame)
