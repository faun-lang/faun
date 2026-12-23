# Runs `$program` with a console for its input, into which two lines and a
# Control-Z have been typed. A test has no keyboard, so this puts the keys in
# the console's queue.
param([string]$program)

Add-Type @'
using System;
using System.Runtime.InteropServices;

public static class Keyboard {
    [StructLayout(LayoutKind.Explicit)]
    struct Record {
        [FieldOffset(0)] public ushort Type;
        [FieldOffset(4)] public int Down;
        [FieldOffset(8)] public ushort Repeat;
        [FieldOffset(10)] public ushort Key;
        [FieldOffset(14)] public ushort Unit;
        [FieldOffset(16)] public uint State;
    }

    [DllImport("kernel32", CharSet = CharSet.Unicode, SetLastError = true)]
    static extern IntPtr CreateFileW(string name, uint access, uint share, IntPtr security, uint how, uint flags, IntPtr template);

    [DllImport("kernel32", SetLastError = true)]
    static extern bool WriteConsoleInputW(IntPtr console, Record[] records, uint count, out uint written);

    public static void Type(ushort[] units) {
        var console = CreateFileW("CONIN$", 0xC0000000, 3, IntPtr.Zero, 3, 0, IntPtr.Zero);
        var records = new Record[units.Length];
        for (var at = 0; at < units.Length; at++) {
            var key = units[at] == 13 ? (ushort)13 : (ushort)0;
            records[at] = new Record { Type = 1, Down = 1, Repeat = 1, Key = key, Unit = units[at] };
        }
        uint written;
        if (!WriteConsoleInputW(console, records, (uint)records.Length, out written)) {
            throw new Exception("typing failed: " + Marshal.GetLastWin32Error());
        }
    }
}
'@

# e acute, the euro sign, a grinning face, " x"; then "two"; then Control-Z.
$units = 0xE9, 0x20AC, 0xD83D, 0xDE00, 32, 120, 13, 116, 119, 111, 13, 26, 13
[Keyboard]::Type([uint16[]]$units)
cmd /c "`"$program`" < CONIN$"
exit $LASTEXITCODE
