# A damaged file whose second member overruns a chunk's lanes: member 1 has a
# wrong CRC, member 2 is 1300 matches of 450 bytes (symbol 287, in no valid
# data), so its lanes wrapped onto member 1's, for which the CRC is right.
# Every thread count must say "bad crc" with 104 bytes out.
# Usage: overrun.py OUT; BENDRTS="--threads 4" pgunzip OUT - 2048 8
import sys, struct, zlib, random

class Bits:
    def __init__(s): s.b = []
    def lo(s, v, n): s.b += [(v >> i) & 1 for i in range(n)]
    def code(s, v, n): s.b += [(v >> (n - 1 - i)) & 1 for i in range(n)]
    def bytes(s):
        b = s.b + [0] * (-len(s.b) % 8)
        return bytes(sum(b[i + j] << j for j in range(8)) for i in range(0, len(b), 8))

def lit(s, v):
    if v < 144: s.code(0x30 + v, 8)
    else: s.code(0x190 + v - 144, 9)

H = bytes([31, 139, 8, 0, 0, 0, 0, 0, 0, 255])
CRC1, CRC2 = 1611649389, 2174059353  # of the overwritten lanes, and of member 2
a = Bits(); a.lo(1, 1); a.lo(1, 2)
for x in bytes(range(65, 91)) * 4: lit(a, x)
a.code(0, 7)
b = Bits(); b.lo(1, 1); b.lo(1, 2)
for i in range(1300): b.code(0xC0 + 287 - 280, 8); b.lo(63, 6); b.code(3, 5)
b.code(0, 7)
random.seed(7)
t = bytes(random.choice(b'abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJKLMNOPQRSTUV,.-') for _ in range(500000))
co = zlib.compressobj(6, zlib.DEFLATED, -15)
open(sys.argv[1], 'wb').write(
    H + a.bytes() + struct.pack('<II', CRC1, 104) + H + b.bytes() + struct.pack('<II', CRC2, 585000)
    + H + co.compress(t) + co.flush() + struct.pack('<II', zlib.crc32(t), len(t)))
