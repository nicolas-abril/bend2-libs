# Soundness S2 (xsd 7): the checked code step rejects the walk's miss. A
# literal/length table miss has payload rich(False, 287) = 16385: no
# literal, no end of block, not below 16384, so sym_stepc goes bad; a
# distance table miss has rich(True, 287) = 2^20, not below 2^20, so
# dist_symc goes bad (sv3's RMiss gives these payloads).
import Base
import ../deflate.bend as D

def LB(-br: D.Br, -lit: D.Huf, -dst: D.Huf, -out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +mb: U32) -> {D.sym_stepc(D.Hd{br, lit, D.rich(False{}, 287)}, dst, out, cap, pos, last, mb) == D.bad(br, out, pos, lit, dst, last) : D.Cd}:
  {==}

def DB(-br: D.Br, -lit: D.Huf, -dst: D.Huf, -out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +last: Bool, +mb: U32) -> {D.dist_symc(D.Hd{br, dst, D.rich(True{}, 287)}, lit, out, cap, pos, len, last, mb) == D.bad(br, out, pos, lit, dst, last) : D.Cd}:
  {==}

# Exported: a literal/length decode that missed makes the step bad
def LBX(-x: D.Hd, -br: D.Br, -lit: D.Huf, +he: {x == D.Hd{br, lit, D.rich(False{}, 287)} : D.Hd}, -dst: D.Huf, -out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +mb: U32) -> {D.sym_stepc(x, dst, out, cap, pos, last, mb) == D.bad(br, out, pos, lit, dst, last) : D.Cd}:
  Equal.trans(D.Cd, D.sym_stepc(x, dst, out, cap, pos, last, mb), D.sym_stepc(D.Hd{br, lit, D.rich(False{}, 287)}, dst, out, cap, pos, last, mb), D.bad(br, out, pos, lit, dst, last), Equal.cong(D.Hd, D.Cd, h => D.sym_stepc(h, dst, out, cap, pos, last, mb), x, D.Hd{br, lit, D.rich(False{}, 287)}, he), LB(br, lit, dst, out, cap, pos, last, mb))

# Exported: a distance decode that missed makes the step bad
def DBX(-x: D.Hd, -br: D.Br, -dst: D.Huf, +he: {x == D.Hd{br, dst, D.rich(True{}, 287)} : D.Hd}, -lit: D.Huf, -out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +last: Bool, +mb: U32) -> {D.dist_symc(x, lit, out, cap, pos, len, last, mb) == D.bad(br, out, pos, lit, dst, last) : D.Cd}:
  Equal.trans(D.Cd, D.dist_symc(x, lit, out, cap, pos, len, last, mb), D.dist_symc(D.Hd{br, dst, D.rich(True{}, 287)}, lit, out, cap, pos, len, last, mb), D.bad(br, out, pos, lit, dst, last), Equal.cong(D.Hd, D.Cd, h => D.dist_symc(h, lit, out, cap, pos, len, last, mb), x, D.Hd{br, dst, D.rich(True{}, 287)}, he), DB(br, lit, dst, out, cap, pos, len, last, mb))
