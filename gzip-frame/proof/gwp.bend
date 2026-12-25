# Soundness (S6, xgs 4): gp1's progress part of gq1's JS, replaced for the
# drive (drive.bend's Dr.run, not sched.bend's Reach). Dr.run's caller
# knows the file's size, drops any ss and has any fuel, so neither the base
# nor the moves matter, and the output of a damaged file need not be below
# 2^64 bytes (PT's |out| < 2^64 is gone). What is kept: a state is at the
# input's end (eof) or the input windows are inputs_ok's second mode (M1:
# 9 < d < 28, cin = 2^(d + 2)), which a feed needs (gq7's JF); in the first
# mode (the whole file in the first window) eof holds from the start, a
# window step keeps it and a feed never comes (RIn is not at eof). gw1,
# gw3, gw5, gw6, gw7 are gq1, gq3, gq5, gq6, gq7's JF with this PT
# (gen_gw.py).
import Base
import ../sched.bend as Sc
import ../../u64/u64.bend as U64
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk

# inputs_ok's second mode
def M1(+cin: U32, +d: Nat) -> Bool:
  Bool.and(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))))

# Exported: at the input's end, or windows of the second mode
def PT(+cin: U32, +d: Nat, +b: U64.U64, +c: Nat, +out: List<&2, U32>, +I: Nat, +N: Nat, +G: List<&2, U32>, +eof: Bool) -> Data:
  {Bool.or(eof, M1(cin, d)) == True{} : Bool}

# Exported: the window step (the input as it was)
def PW(+cin: U32, +d: Nat, +b: U64.U64, +c: Nat, +out: List<&2, U32>, +I: Nat, +N: Nat, +G: List<&2, U32>, +eof: Bool, +pt: PT(cin, d, b, c, out, I, N, G, eof), +dw: U32, +dp: List<&2, U32>, +hdp: {Pk.lenn(dp) == U32.to_nat(dw) : Nat}, +hDY: {Nat.is_lt(Nat.add(Pk.lenn(G), U32.to_nat(dw)), 1n+Pk.lenn(out)) == True{} : Bool})
    -> PT(cin, d, U64.add_u32(b, dw), Nat.add(c, Sc.moved(U32.is_eq(dw, 0))), out, I, N, Lk.lapp(dp, G), eof):
  pt

# Exported: a feed (from eof False: the second mode)
def PF.f(+cin: U32, +d: Nat, +b: U64.U64, +c: Nat, +out: List<&2, U32>, +I: Nat, +N: Nat, +G: List<&2, U32>, +pt: PT(cin, d, b, c, out, I, N, G, False{}), +S: Nat, +g: Nat, eof2: Bool, +hg: {Bool.or(eof2, Nat.is_lt(0n, g)) == True{} : Bool})
    -> PT(cin, d, b, 1n+c, out, Nat.add(I, S), Nat.add(Nat.sub(N, S), g), G, eof2):
  match eof2:
    case True{}:
      {==}
    case False{}:
      pt
