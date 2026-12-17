# Step 5 of PROOF-PLAN.md's "Streaming", the drive's invariant: the
# history the decoder has (os ++ G) is a suffix of the whole output F
# (wstep's SFX: the model only puts bytes in front); a full output window
# shown holds out's bytes from its base (WOK); dropping its oldest bytes
# moves them from os to G and keeps INV (OSL).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ./wmodel.bend as Wm
import ./wout.bend as Wo
import ./wput.bend as Wp
import ./whuf.bend as Wh
import ./wstep.bend as Ws
import ./wget.bend as Wg
import ./wfill.bend as Wf
import ./wmem.bend as Mw
import ./enhist.bend as Eh
import ../SPEC.bend as Sp
import ../wdrive.bend as Wd
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Suffixes
# --------

def bsem.sfx(+b: St.Blk, +h: List<&2, U32>, +H: List<&2, U32>, +s: Ws.SFX(h, H)) -> Ws.SFX(St.bsem(b, h), H):
  match b:
    case St.BS{+bs}:
      Ws.onto.sfx(bs, h, H, s)
    case St.BF{+ts}:
      Ws.tsem.sfx(ts, h, H, s)
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      Ws.tsem.sfx(ts, h, H, s)

def sem.sfx(fs: List<&2, St.Fb>, +h: List<&2, U32>, +H: List<&2, U32>, +s: Ws.SFX(h, H)) -> Ws.SFX(St.sem(fs, h), H):
  match fs:
    case Nil{}:
      s
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          sem.sfx(r, St.bsem(b, h), H, bsem.sfx(b, h, H, s))

def msem.sfx(+m: Wm.Mp, +H: List<&2, U32>) -> Ws.SFX(Wm.msem(m, H), H):
  match m:
    case Wm.MH{+o, +fs, +ps}:
      sem.sfx(fs, H, H, ([], {==}))
    case Wm.MU{+l1, +l2, +ts, +fin, +o, +fs, +ps}:
      sem.sfx(fs, St.tsem(ts, H), H, Ws.tsem.sfx(ts, H, H, ([], {==})))
    case Wm.MS{+bs, +fin, +o, +fs, +ps}:
      sem.sfx(fs, St.onto(bs, H), H, Ws.onto.sfx(bs, H, H, ([], {==})))

# Exported: the whole output F has the history as a suffix
def FSFX(+F: List<&2, U32>, +m: Wm.Mp, +H: List<&2, U32>, +e: {Wm.msem(m, H) == F : List<&2, U32>}) -> Ws.SFX(F, H):
  Ws.sfx.rw(Wm.msem(m, H), F, H, e, msem.sfx(m, H))

# The output window slid
# ----------------------

def GOKF(+os: List<&2, U32>, G: List<&2, U32>, +Q: Nat, +h: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}) -> {Wh.gok(os, G, Q) == False{} : Bool}:
  match G:
    case Nil{}:
      {==}
    case Con{+g, +q}:
      h

def OSG(+mfl: U32, +mfl2: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +m: Wm.Mp, +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +g: Wh.GI(mfl, 16n, z, I, N, eof, T, Q, F, m, r, os, G, pos), +os2: List<&2, U32>, +G2: List<&2, U32>, +pos2: U32, +eH: {Lk.lapp(os2, G2) == Lk.lapp(os, G) : List<&2, U32>},
    +hp2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +hk: {Nat.is_lt(Pk.lenn(os2), Q) == False{} : Bool}, +hm2: {Mw.mwm(m, os2, mfl2, Q) == True{} : Bool}) -> Wh.GI(mfl2, 16n, z, I, N, eof, T, Q, F, m, r, os2, G2, pos2):
  match g:
    case (+hi, +g1):
      match g1:
        case (+hP, +g2):
          match g2:
            case (+hV, +g3):
              match g3:
                case (+hp, +g4):
                  match g4:
                    case (+hg, +g5):
                      match g5:
                        case (+hw, +hs):
                          +w2 = Equal.trans(Bool, Wm.mwf(m, Lk.lapp(os2, G2), Q), Wm.mwf(m, Lk.lapp(os, G), Q), True{}, Equal.cong(List<&2, U32>, Bool, H => Wm.mwf(m, H, Q), Lk.lapp(os2, G2), Lk.lapp(os, G), eH), Arr.BP.and.l(Wm.mwf(m, Lk.lapp(os, G), Q), Mw.mwm(m, os, mfl, Q), hw))
                          (hi, (hP, (hV, (hp2, (GOKF(os2, G2, Q, hk), (Eh.and.tt(Wm.mwf(m, Lk.lapp(os2, G2), Q), Mw.mwm(m, os2, mfl2, Q), w2, hm2),
                            Equal.trans(List<&2, U32>, Wm.msem(m, Lk.lapp(os2, G2)), Wm.msem(m, Lk.lapp(os, G)), F, Equal.cong(List<&2, U32>, List<&2, U32>, H => Wm.msem(m, H), Lk.lapp(os2, G2), Lk.lapp(os, G), eH), hs)))))))

# the history after the drop: the same bytes
def OSH(+os: List<&2, U32>, +G: List<&2, U32>, +k: Nat) -> {Lk.lapp(Wo.tk(k, os), Lk.lapp(Wo.dp(k, os), G)) == Lk.lapp(os, G) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.lapp(Wo.tk(k, os), Lk.lapp(Wo.dp(k, os), G)), Lk.lapp(Lk.lapp(Wo.tk(k, os), Wo.dp(k, os)), G), Lk.lapp(os, G),
    Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Wo.tk(k, os), Wo.dp(k, os)), G), Lk.lapp(Wo.tk(k, os), Lk.lapp(Wo.dp(k, os), G)), Lk.lapp.assoc(Wo.tk(k, os), Wo.dp(k, os), G)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, G), Lk.lapp(Wo.tk(k, os), Wo.dp(k, os)), os, Wo.tk.dp(k, os)))

# Exported: the output window's oldest bytes moved to the history G keep
# INV, given its newest k bytes, at least Q, stay, and the member's part
# of the history for the new window (hm2: the floor mfl2 where the member
# starts in it)
def OSL(+mfl: U32, +mfl2: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp,
    +hI: Ws.INV(mfl, 16n, z, I, N, eof, T, Q, F, G, os, pos, s), +k: Nat, +pos2: U32, +hp2: {U32.to_nat(pos2) == Pk.lenn(Wo.tk(k, os)) : Nat}, +hk: {Nat.is_lt(Pk.lenn(Wo.tk(k, os)), Q) == False{} : Bool},
    +hm2: {Mw.mwm(Ws.smod(s), Wo.tk(k, os), mfl2, Q) == True{} : Bool})
    -> Ws.INV(mfl2, 16n, z, I, N, eof, T, Q, F, Lk.lapp(Wo.dp(k, os), G), Wo.tk(k, os), pos2, s):
  match hI:
    case (+g, +q):
      (OSG(mfl, mfl2, z, I, N, eof, T, Q, F, Ws.smod(s), Ws.srd(s), os, G, pos, g, Wo.tk(k, os), Lk.lapp(Wo.dp(k, os), G), pos2, OSH(os, G, k), hp2, hk, hm2), q)

# the model well formed after the history, from GI
def GIW(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +m: Wm.Mp, +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +g: Wh.GI(mfl, xb, z, I, N, eof, T, Q, F, m, r, os, G, pos)) -> {Wm.mwf(m, Lk.lapp(os, G), Q) == True{} : Bool}:
  match g:
    case (+hi, +g1):
      match g1:
        case (+hP, +g2):
          match g2:
            case (+hV, +g3):
              match g3:
                case (+hp, +g4):
                  match g4:
                    case (+hg, +g5):
                      match g5:
                        case (+hw, +hs):
                          Arr.BP.and.l(Wm.mwf(m, Lk.lapp(os, G), Q), Mw.mwm(m, os, mfl, Q), hw)

# Exported: OSL for a raw stream (mfl = 0: the member is the whole stream)
def OSL0(+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp,
    +hI: Ws.INV(0, 16n, z, I, N, eof, T, Q, F, G, os, pos, s), +k: Nat, +pos2: U32, +hp2: {U32.to_nat(pos2) == Pk.lenn(Wo.tk(k, os)) : Nat}, +hk: {Nat.is_lt(Pk.lenn(Wo.tk(k, os)), Q) == False{} : Bool})
    -> Ws.INV(0, 16n, z, I, N, eof, T, Q, F, Lk.lapp(Wo.dp(k, os), G), Wo.tk(k, os), pos2, s):
  match hI:
    case (+g, +q):
      +m = Ws.smod(s)
      +w = GIW(0, 16n, z, I, N, eof, T, Q, F, m, Ws.srd(s), os, G, pos, g)
      +w2 = Equal.trans(Bool, Wm.mwf(m, Lk.lapp(Wo.tk(k, os), Lk.lapp(Wo.dp(k, os), G)), Q), Wm.mwf(m, Lk.lapp(os, G), Q), True{}, Equal.cong(List<&2, U32>, Bool, H => Wm.mwf(m, H, Q), Lk.lapp(Wo.tk(k, os), Lk.lapp(Wo.dp(k, os), G)), Lk.lapp(os, G), OSH(os, G, k)), w)
      OSL(0, 0, z, I, N, eof, T, Q, F, G, os, pos, s, (g, q), k, pos2, hp2, hk, Wh.MW0(m, Wo.tk(k, os), Lk.lapp(Wo.dp(k, os), G), Q, eQ, GOKF(Wo.tk(k, os), Lk.lapp(Wo.dp(k, os), G), Q, hk), w2))

# A window shown
# --------------

def ONTO(xs: List<&2, U32>, +acc: List<&2, U32>) -> {St.onto(xs, acc) == Lk.rev_onto(xs, acc) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      ONTO(t, Con{h, acc})

# reversing twice
def RR(xs: List<&2, U32>, +acc: List<&2, U32>, +B: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(xs, acc), B) == Lk.rev_onto(acc, Lk.lapp(xs, B)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      RR(t, Con{h, acc}, B)

def ROL(xs: List<&2, U32>, +acc: List<&2, U32>, +X: List<&2, U32>) -> {Lk.rev_onto(xs, Lk.lapp(acc, X)) == Lk.lapp(Lk.rev_onto(xs, acc), X) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      ROL(t, Con{h, acc}, X)

def DR0(B: List<&2, U32>) -> {List.drop(&2, U32, B, 0n) == B : List<&2, U32>}:
  match B:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

def TK0(B: List<&2, U32>) -> {List.take(&2, U32, B, 0n) == [] : List<&2, U32>}:
  match B:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

def DRA(A: List<&2, U32>, +B: List<&2, U32>) -> {List.drop(&2, U32, Lk.lapp(A, B), Pk.lenn(A)) == B : List<&2, U32>}:
  match A:
    case Nil{}:
      DR0(B)
    case Con{+h, +t}:
      DRA(t, B)

def TKA(A: List<&2, U32>, +B: List<&2, U32>) -> {List.take(&2, U32, Lk.lapp(A, B), Pk.lenn(A)) == A : List<&2, U32>}:
  match A:
    case Nil{}:
      TK0(B)
    case Con{+h, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, List.take(&2, U32, Lk.lapp(t, B), Pk.lenn(t)), t, TKA(t, B))

def MMR(xs: List<&2, U32>, +acc: List<&2, U32>) -> {Lk.rev_onto(Wg.MM(xs), Wg.MM(acc)) == Wg.MM(Lk.rev_onto(xs, acc)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      MMR(t, Con{h, acc})

def MML(xs: List<&2, U32>) -> {Pk.lenn(Wg.MM(xs)) == Pk.lenn(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, x => 1n+x, Pk.lenn(Wg.MM(t)), Pk.lenn(t), MML(t))

def BY.l(A: List<&2, U32>, +B: List<&2, U32>, +h: {Sp.is_bytes(Lk.lapp(A, B)) == True{} : Bool}) -> {Sp.is_bytes(A) == True{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      Equal.trans(Bool, Bool.and(U32.is_lt(a, 256), Sp.is_bytes(t)), Bool.and(True{}, Sp.is_bytes(t)), True{},
        Equal.cong(Bool, Bool, v => Bool.and(v, Sp.is_bytes(t)), U32.is_lt(a, 256), True{}, Arr.BP.and.l(U32.is_lt(a, 256), Sp.is_bytes(Lk.lapp(t, B)), h)),
        BY.l(t, B, Arr.BP.and.r(U32.is_lt(a, 256), Sp.is_bytes(Lk.lapp(t, B)), h)))

def BY.r(A: List<&2, U32>, +B: List<&2, U32>, +h: {Sp.is_bytes(Lk.lapp(A, B)) == True{} : Bool}) -> {Sp.is_bytes(B) == True{} : Bool}:
  match A:
    case Nil{}:
      h
    case Con{+a, +t}:
      BY.r(t, B, Arr.BP.and.r(U32.is_lt(a, 256), Sp.is_bytes(Lk.lapp(t, B)), h))

# bytes compare equal to themselves masked
def LEQ(xs: List<&2, U32>, +h: {Sp.is_bytes(xs) == True{} : Bool}) -> {Wd.leq(Wg.MM(xs), xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +e1 = Equal.trans(Bool, U32.is_eq(U32.and(b, 255), b), U32.is_eq(b, b), True{}, Equal.cong(U32, Bool, v => U32.is_eq(v, b), U32.and(b, 255), b, Nt.M255(b, Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(t), h))), Nt.ueqr(b))
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.and(b, 255), b), Wd.leq(Wg.MM(t), t)), Bool.and(True{}, Wd.leq(Wg.MM(t), t)), True{},
        Equal.cong(Bool, Bool, v => Bool.and(v, Wd.leq(Wg.MM(t), t)), U32.is_eq(U32.and(b, 255), b), True{}, e1), LEQ(t, Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(t), h)))

# BL.len counts (below 2^32)
def LEN(xs: List<&2, U32>, +a: U32, +A: Nat, +ha: {U32.to_nat(a) == A : Nat}, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +h: {Nat.is_lt(Nat.add(Pk.lenn(xs), A), U) == True{} : Bool}) -> {U32.to_nat(BL.len_go(xs, a)) == Nat.add(Pk.lenn(xs), A) : Nat}:
  match xs:
    case Nil{}:
      ha
    case Con{+x, +t}:
      +e = Arr.C4.Nat.add_succ(Pk.lenn(t), A)
      +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(t), 1n+A), U), Nat.is_lt(1n+Nat.add(Pk.lenn(t), A), U), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, U), Nat.add(Pk.lenn(t), 1n+A), 1n+Nat.add(Pk.lenn(t), A), e), h)
      +h1 = Nt.to32(1n+A, U, eU, Nt.lelt(1n+A, Nat.add(Pk.lenn(t), 1n+A), U, Nt.le.addl(Pk.lenn(t), 1n+A), h2))
      Equal.trans(Nat, U32.to_nat(BL.len_go(t, (a + 1 : U32))), Nat.add(Pk.lenn(t), 1n+A), 1n+Nat.add(Pk.lenn(t), A), LEN(t, (a + 1 : U32), 1n+A, Nt.succ.gen(a, A, ha, h1), U, eU, h2), e)

# Exported: a window shown holds out's bytes from its base: the history
# os ++ G a suffix of F (out reversed), base = |G|
def WOK(+out: List<&2, U32>, +F: List<&2, U32>, +hF: {St.onto(out, []) == F : List<&2, U32>}, +hob: {Sp.is_bytes(out) == True{} : Bool}, +os: List<&2, U32>, +G: List<&2, U32>, +Y: List<&2, U32>,
    +eY: {F == Lk.lapp(Y, Lk.lapp(os, G)) : List<&2, U32>}, +base: U64.U64, +hb: {U64.to_nat(base) == Pk.lenn(G) : Nat}, +hos: {Nat.is_lt(Pk.lenn(os), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Wd.win_ok(out, Wd.Wv{base, Lk.rev_onto(Wg.MM(os), [])}) == True{} : Bool}:
  +rG = Lk.rev_onto(G, [])
  +rO = Lk.rev_onto(os, [])
  +rY = Lk.rev_onto(Y, [])
  +e1 = Equal.trans(List<&2, U32>, out, Lk.lapp(out, []), Lk.rev_onto(St.onto(out, []), []), Equal.sym(List<&2, U32>, Lk.lapp(out, []), out, Lk.lapp.nil(out)),
    Equal.trans(List<&2, U32>, Lk.lapp(out, []), Lk.rev_onto(Lk.rev_onto(out, []), []), Lk.rev_onto(St.onto(out, []), []), Equal.sym(List<&2, U32>, Lk.rev_onto(Lk.rev_onto(out, []), []), Lk.lapp(out, []), RR(out, [], [])),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.rev_onto(l, []), Lk.rev_onto(out, []), St.onto(out, []), Equal.sym(List<&2, U32>, St.onto(out, []), Lk.rev_onto(out, []), ONTO(out, [])))))
  +e2 = Equal.trans(List<&2, U32>, Lk.rev_onto(St.onto(out, []), []), Lk.rev_onto(F, []), Lk.rev_onto(Lk.lapp(Y, Lk.lapp(os, G)), []), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.rev_onto(l, []), St.onto(out, []), F, hF), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.rev_onto(l, []), F, Lk.lapp(Y, Lk.lapp(os, G)), eY))
  +e3 = Equal.trans(List<&2, U32>, Lk.rev_onto(Lk.lapp(Y, Lk.lapp(os, G)), []), Lk.rev_onto(Lk.lapp(os, G), rY), Lk.rev_onto(G, Lk.rev_onto(os, rY)), Wp.roapp(Y, Lk.lapp(os, G), []), Wp.roapp(os, G, rY))
  +e4 = Equal.trans(List<&2, U32>, Lk.rev_onto(G, Lk.rev_onto(os, rY)), Lk.lapp(rG, Lk.rev_onto(os, rY)), Lk.lapp(rG, Lk.lapp(rO, rY)), ROL(G, [], Lk.rev_onto(os, rY)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(rG, l), Lk.rev_onto(os, rY), Lk.lapp(rO, rY), ROL(os, [], rY)))
  +eo = Equal.trans(List<&2, U32>, out, Lk.rev_onto(St.onto(out, []), []), Lk.lapp(rG, Lk.lapp(rO, rY)), e1, Equal.trans(List<&2, U32>, Lk.rev_onto(St.onto(out, []), []), Lk.rev_onto(Lk.lapp(Y, Lk.lapp(os, G)), []), Lk.lapp(rG, Lk.lapp(rO, rY)), e2, Equal.trans(List<&2, U32>, Lk.rev_onto(Lk.lapp(Y, Lk.lapp(os, G)), []), Lk.rev_onto(G, Lk.rev_onto(os, rY)), Lk.lapp(rG, Lk.lapp(rO, rY)), e3, e4)))
  +eB = Equal.trans(Nat, U64.to_nat(base), Pk.lenn(G), Pk.lenn(rG), hb, Equal.sym(Nat, Pk.lenn(rG), Pk.lenn(G), Lk.ro.len0(G)))
  +eD = Equal.trans(List<&2, U32>, List.drop(&2, U32, out, U64.to_nat(base)), List.drop(&2, U32, Lk.lapp(rG, Lk.lapp(rO, rY)), Pk.lenn(rG)), Lk.lapp(rO, rY),
    Equal.trans(List<&2, U32>, List.drop(&2, U32, out, U64.to_nat(base)), List.drop(&2, U32, Lk.lapp(rG, Lk.lapp(rO, rY)), U64.to_nat(base)), List.drop(&2, U32, Lk.lapp(rG, Lk.lapp(rO, rY)), Pk.lenn(rG)),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => List.drop(&2, U32, l, U64.to_nat(base)), out, Lk.lapp(rG, Lk.lapp(rO, rY)), eo),
      Equal.cong(Nat, List<&2, U32>, k => List.drop(&2, U32, Lk.lapp(rG, Lk.lapp(rO, rY)), k), U64.to_nat(base), Pk.lenn(rG), eB)),
    DRA(rG, Lk.lapp(rO, rY)))
  +bs = Lk.rev_onto(Wg.MM(os), [])
  +eM = MMR(os, [])
  +eLn = Equal.trans(Nat, Pk.lenn(bs), Pk.lenn(Wg.MM(os)), Pk.lenn(rO), Lk.ro.len0(Wg.MM(os)), Equal.trans(Nat, Pk.lenn(Wg.MM(os)), Pk.lenn(os), Pk.lenn(rO), MML(os), Equal.sym(Nat, Pk.lenn(rO), Pk.lenn(os), Lk.ro.len0(os))))
  +eL = Equal.trans(Nat, U32.to_nat(BL.len(bs)), Nat.add(Pk.lenn(bs), 0n), Pk.lenn(rO), LEN(bs, 0, 0n, {==}, Arr.C4.Nat.up(32n, 1n), {==}, Wf.RWL(Nat.add(Pk.lenn(bs), 0n), Pk.lenn(os), Arr.C4.Nat.up(32n, 1n), True{}, Equal.trans(Nat, Nat.add(Pk.lenn(bs), 0n), Pk.lenn(rO), Pk.lenn(os), Equal.trans(Nat, Nat.add(Pk.lenn(bs), 0n), Pk.lenn(bs), Pk.lenn(rO), Arr.C4.Nat.add_zero(Pk.lenn(bs)), eLn), Lk.ro.len0(os)), hos)),
    Equal.trans(Nat, Nat.add(Pk.lenn(bs), 0n), Pk.lenn(bs), Pk.lenn(rO), Arr.C4.Nat.add_zero(Pk.lenn(bs)), eLn))
  +eT = Equal.trans(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(base)), U32.to_nat(BL.len(bs))), List.take(&2, U32, Lk.lapp(rO, rY), Pk.lenn(rO)), rO,
    Equal.trans(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(base)), U32.to_nat(BL.len(bs))), List.take(&2, U32, Lk.lapp(rO, rY), U32.to_nat(BL.len(bs))), List.take(&2, U32, Lk.lapp(rO, rY), Pk.lenn(rO)),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, l, U32.to_nat(BL.len(bs))), List.drop(&2, U32, out, U64.to_nat(base)), Lk.lapp(rO, rY), eD),
      Equal.cong(Nat, List<&2, U32>, k => List.take(&2, U32, Lk.lapp(rO, rY), k), U32.to_nat(BL.len(bs)), Pk.lenn(rO), eL)),
    TKA(rO, rY))
  +hby = BY.l(rO, rY, BY.r(rG, Lk.lapp(rO, rY), Equal.trans(Bool, Sp.is_bytes(Lk.lapp(rG, Lk.lapp(rO, rY))), Sp.is_bytes(out), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), Lk.lapp(rG, Lk.lapp(rO, rY)), out, Equal.sym(List<&2, U32>, out, Lk.lapp(rG, Lk.lapp(rO, rY)), eo)), hob)))
  Equal.trans(Bool, Wd.leq(bs, List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(base)), U32.to_nat(BL.len(bs)))), Wd.leq(Wg.MM(rO), rO), True{},
    Equal.trans(Bool, Wd.leq(bs, List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(base)), U32.to_nat(BL.len(bs)))), Wd.leq(bs, rO), Wd.leq(Wg.MM(rO), rO),
      Equal.cong(List<&2, U32>, Bool, l => Wd.leq(bs, l), List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(base)), U32.to_nat(BL.len(bs))), rO, eT),
      Equal.cong(List<&2, U32>, Bool, l => Wd.leq(l, rO), bs, Wg.MM(rO), eM)),
    LEQ(rO, hby))
