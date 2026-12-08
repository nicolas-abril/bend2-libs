# The gzip law, part 1 (PROOF-PLAN.md, "Gzip law"): a Sink holding a byte
# list, on the Writer layer's model (sink.bend): HOLD(S, d0, dm, L) says S
# is the model Sink of a history whose bytes, last first, are L, with
# the model's invariant. put_byte (PB.H) and put_zeros(_, 5) (PZ.H) keep
# it; READ.H reads S back as RM(L). put_zeros has no model lemma in
# sink.bend: a zero byte event leaves the tree as it is (ZP), so a skip
# over the zeroed room is five zero byte events.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../deflate/proof/sink.bend as Sk
import ../../deflate/proof/sinkread.bend as Sr
import ../../deflate/proof/reader.bend as Rd
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

def HOLD(-S: Words.Sink, +d0: Nat, +dm: Nat, +L: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, Sk.SEv>, h => Sigma<&2, &2, U32, C => Sigma<&2, &2, U32, p =>
  Sigma<&2, &2, {S == Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p} : Words.Sink}, _ =>
  Sigma<&2, &2, {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, _ =>
  {Sk.hrs(h) == L : List<&2, U32>}>>>>>

# a new Sink holds no bytes
def NEW.H(+dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}) -> HOLD(Words.sink_new(), 16n, dm, []):
  ([], (65536, (0, (Sr.sink.new(), (Sr.sink.new.inv(dm, hdm), {==})))))

# put_byte
# --------

def PB.H1(-S: Words.Sink, +d0: Nat, +dm: Nat, +L: List<&2, U32>, +v: U32, +B: Word(8n), +ev: {Sk.bv(B) == v : U32}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Pk.lenn(L)), Lk.Bd(dm)) == True{} : Bool},
    +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +eS: {S == Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p} : Words.Sink}, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +eL: {Sk.hrs(h) == L : List<&2, U32>})
    -> HOLD(Words.put_byte(S, v), d0, dm, Con{v, L}):
  +hBh = Equal.trans(Bool, Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)), Nat.is_lt(Nat.add(16n, Pk.lenn(L)), Lk.Bd(dm)), True{}, Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Nat.add(16n, Pk.lenn(l)), Lk.Bd(dm)), Sk.hrs(h), L, eL), hB)
  +H2 = Sk.rmH(d0, h, C, (p + 1 : U32))
  +e1 = Equal.trans(Words.Sink, Words.put_byte(S, v), Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, v), Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, Sk.bv(B)),
    Equal.cong(Words.Sink, Words.Sink, s => Words.put_byte(s, v), S, Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, eS),
    Equal.cong(U32, Words.Sink, x => Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, x), v, Sk.bv(B), Equal.sym(U32, Sk.bv(B), v, ev)))
  +eS2 = Equal.trans(Words.Sink, Words.put_byte(S, v), Words.put_byte(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, Sk.bv(B)), Words.Sink{Arr.AR.toArr(Sk.tree(d0, Con{Sk.EvB{B}, H2})), Sk.rmC(C, (p + 1 : U32)), (p + 1 : U32)},
    e1, Sk.put_byte.ok(d0, h, C, p, dm, B, hi, hdm30, hBh))
  +hi2 = Sk.put_byte.inv(d0, h, C, p, dm, B, hi, hdm30, hBh)
  +eL2 = Equal.trans(List<&2, U32>, Con{Sk.bv(B), Sk.hrs(H2)}, Con{Sk.bv(B), Sk.hrs(h)}, Con{v, L},
    Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{Sk.bv(B), l}, Sk.hrs(H2), Sk.hrs(h), Sk.rm.bytes(d0, h, C, (p + 1 : U32))),
    Equal.trans(List<&2, U32>, Con{Sk.bv(B), Sk.hrs(h)}, Con{v, Sk.hrs(h)}, Con{v, L},
      Equal.cong(U32, List<&2, U32>, x => Con{x, Sk.hrs(h)}, Sk.bv(B), v, ev),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{v, l}, Sk.hrs(h), L, eL)))
  (Con{Sk.EvB{B}, H2}, (Sk.rmC(C, (p + 1 : U32)), ((p + 1 : U32), (eS2, (hi2, eL2)))))

# Exported: put_byte of v = bv(B) adds v
def PB.H(-S: Words.Sink, +d0: Nat, +dm: Nat, +L: List<&2, U32>, +v: U32, +B: Word(8n), +ev: {Sk.bv(B) == v : U32}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Pk.lenn(L)), Lk.Bd(dm)) == True{} : Bool}, hold: HOLD(S, d0, dm, L)) -> HOLD(Words.put_byte(S, v), d0, dm, Con{v, L}):
  match hold:
    case (+h, g1):
      match g1:
        case (+C, g2):
          match g2:
            case (+p, g3):
              match g3:
                case (+eS, g4):
                  match g4:
                    case (+hi, +eL):
                      PB.H1(S, d0, dm, L, v, B, ev, hdm30, hB, h, C, p, eS, hi, eL)

# Reading
# -------

def READ.H1(-S: Words.Sink, +d0: Nat, +dm: Nat, +L: List<&2, U32>, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool},
    +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +eS: {S == Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p} : Words.Sink}, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +eL: {Sk.hrs(h) == L : List<&2, U32>})
    -> {BL.sink_onto(S, []) == Lk.RM(L, []) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.sink_onto(S, []), BL.sink_onto(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, []), Lk.RM(L, []),
    Equal.cong(Words.Sink, List<&2, U32>, s => BL.sink_onto(s, []), S, Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, eS),
    Equal.trans(List<&2, U32>, BL.sink_onto(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, []), Lk.RM(Sk.hrs(h), []), Lk.RM(L, []),
      Sr.sink.read(d0, h, C, p, dm, hi, hdm32),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.RM(l, []), Sk.hrs(h), L, eL)))

# Exported: a Sink holding L reads back as L's bytes in order, masked
def READ.H(-S: Words.Sink, +d0: Nat, +dm: Nat, +L: List<&2, U32>, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}, hold: HOLD(S, d0, dm, L)) -> {BL.sink_onto(S, []) == Lk.RM(L, []) : List<&2, U32>}:
  match hold:
    case (+h, g1):
      match g1:
        case (+C, g2):
          match g2:
            case (+p, g3):
              match g3:
                case (+eS, g4):
                  match g4:
                    case (+hi, +eL):
                      READ.H1(S, d0, dm, L, hdm32, h, C, p, eS, hi, eL)

# Zero bytes
# ----------

def PSN(+e: Nat, +l: Arr.D.BT, +r: Arr.D.BT, +k: Nat, c: Bool,
    +hl: {Arr.AR.A.put(e, l, k, Arr.AR.A.at(e, l, k)) == l : Arr.D.BT}, +hr: {Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), Arr.AR.A.at(e, r, Nat.sub(k, Arr.AR.P2(e)))) == r : Arr.D.BT})
    -> {Bool.pick(Arr.D.BT, c, Arr.BTN{Arr.AR.A.put(e, l, k, Bool.pick(U32, c, Arr.AR.A.at(e, l, k), Arr.AR.A.at(e, r, Nat.sub(k, Arr.AR.P2(e))))), r}, Arr.BTN{l, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), Bool.pick(U32, c, Arr.AR.A.at(e, l, k), Arr.AR.A.at(e, r, Nat.sub(k, Arr.AR.P2(e)))))}) == Arr.BTN{l, r} : Arr.D.BT}:
  match c:
    case True{}:
      Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, r}, Arr.AR.A.put(e, l, k, Arr.AR.A.at(e, l, k)), l, hl)
    case False{}:
      Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{l, z}, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), Arr.AR.A.at(e, r, Nat.sub(k, Arr.AR.P2(e)))), r, hr)

# putting back what is there changes nothing
def PS(d: Nat, t: Arr.D.BT, +k: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}) -> {Arr.AR.A.put(d, t, k, Arr.AR.A.at(d, t, k)) == t : Arr.D.BT}:
  match d t:
    case 0n Arr.BTL{+x}:
      {==}
    case 0n Arr.BTN{+l, +r}:
      Arr.C1.Bool.clash.ft({Arr.AR.A.put(0n, Arr.BTN{l, r}, k, Arr.AR.A.at(0n, Arr.BTN{l, r}, k)) == Arr.BTN{l, r} : Arr.D.BT}, h)
    case 1n+(+e) Arr.BTL{+x}:
      Arr.C1.Bool.clash.ft({Arr.AR.A.put(1n+e, Arr.BTL{x}, k, Arr.AR.A.at(1n+e, Arr.BTL{x}, k)) == Arr.BTL{x} : Arr.D.BT}, h)
    case 1n+(+e) Arr.BTN{+l, +r}:
      +hl = Arr.BP.and.l(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
      +hr = Arr.BP.and.r(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
      PSN(e, l, r, k, Nat.is_lt(k, Arr.AR.P2(e)), PS(e, l, k, hl), PS(e, r, Nat.sub(k, Arr.AR.P2(e)), hr))

def ZE(+t: List<&2, Sk.SEv>) -> List<&2, Sk.SEv>:
  Con{Sk.EvB{Word.zero(8n)}, t}

def Z5(+t: List<&2, Sk.SEv>) -> List<&2, Sk.SEv>:
  ZE(ZE(ZE(ZE(ZE(t)))))

# a zero byte event leaves the tree as it is
def ZP(+d0: Nat, +t: List<&2, Sk.SEv>) -> {Sk.tree(d0, ZE(t)) == Sk.tree(d0, t) : Arr.D.BT}:
  +D = Sk.dep(d0, t)
  +q = Pk.q4(Sk.hn(t))
  +s = U32.to_nat(U32.shln(Pk.c4(Pk.r4(Sk.hn(t))), 3n))
  +e1 = Equal.trans(U32, U32.or(Arr.AR.A.at(D, Sk.tree(d0, t), q), U32.shln(Sk.bv(Word.zero(8n)), s)), U32.or(Arr.AR.A.at(D, Sk.tree(d0, t), q), 0), Arr.AR.A.at(D, Sk.tree(d0, t), q),
    Equal.cong(U32, U32, x => U32.or(Arr.AR.A.at(D, Sk.tree(d0, t), q), x), U32.shln(Sk.bv(Word.zero(8n)), s), 0, Rd.shln0(s)),
    Rd.or0(Arr.AR.A.at(D, Sk.tree(d0, t), q)))
  Equal.trans(Arr.D.BT, Arr.AR.A.put(D, Sk.tree(d0, t), q, U32.or(Arr.AR.A.at(D, Sk.tree(d0, t), q), U32.shln(Sk.bv(Word.zero(8n)), s))), Arr.AR.A.put(D, Sk.tree(d0, t), q, Arr.AR.A.at(D, Sk.tree(d0, t), q)), Sk.tree(d0, t),
    Equal.cong(U32, Arr.D.BT, x => Arr.AR.A.put(D, Sk.tree(d0, t), q, x), U32.or(Arr.AR.A.at(D, Sk.tree(d0, t), q), U32.shln(Sk.bv(Word.zero(8n)), s)), Arr.AR.A.at(D, Sk.tree(d0, t), q), e1),
    PS(D, Sk.tree(d0, t), q, Sk.tree.perf(d0, t)))

def ZP5(+d0: Nat, +t: List<&2, Sk.SEv>) -> {Sk.tree(d0, Z5(t)) == Sk.tree(d0, t) : Arr.D.BT}:
  Equal.trans(Arr.D.BT, Sk.tree(d0, Z5(t)), Sk.tree(d0, ZE(ZE(ZE(ZE(t))))), Sk.tree(d0, t), ZP(d0, ZE(ZE(ZE(ZE(t))))),
    Equal.trans(Arr.D.BT, Sk.tree(d0, ZE(ZE(ZE(ZE(t))))), Sk.tree(d0, ZE(ZE(ZE(t)))), Sk.tree(d0, t), ZP(d0, ZE(ZE(ZE(t)))),
      Equal.trans(Arr.D.BT, Sk.tree(d0, ZE(ZE(ZE(t)))), Sk.tree(d0, ZE(ZE(t))), Sk.tree(d0, t), ZP(d0, ZE(ZE(t))),
        Equal.trans(Arr.D.BT, Sk.tree(d0, ZE(ZE(t))), Sk.tree(d0, ZE(t)), Sk.tree(d0, t), ZP(d0, ZE(t)), ZP(d0, t)))))

# put_zeros(_, 5)
# ---------------

def u5() -> {U32.to_nat(5) == 5n : Nat}:
  {==}

# p + 5 is five more
def P5(+p: U32, +n: Nat, +hp: {U32.to_nat(p) == n : Nat}, +dm: Nat, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, 5n+n), Lk.Bd(dm)) == True{} : Bool}) -> {U32.to_nat((p + 5 : U32)) == 5n+n : Nat}:
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(5)), Nat.add(U32.to_nat(p), 5n), 5n+n, Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(p), z), U32.to_nat(5), 5n, u5()),
    Equal.trans(Nat, Nat.add(U32.to_nat(p), 5n), Nat.add(5n, U32.to_nat(p)), 5n+n, Arr.C4.Nat.add_comm(U32.to_nat(p), 5n), Equal.cong(Nat, Nat, z => 5n+z, U32.to_nat(p), n, hp)))
  +h5 = Arr.BP.lt.trans(5n+n, Lk.Bd(dm), Arr.C4.Nat.up(32n, 1n), Nt.lt.k(16n, 5n+n, Lk.Bd(dm), hB), Lk.Bd.lt(dm, hdm30))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(5)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(5n+n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(p), U32.to_nat(5)), 5n+n, e1), h5)
  Equal.trans(Nat, U32.to_nat((p + 5 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(5)), 5n+n, Arr.BP.U.add(p, 5, hs), e1)

# the room put_zeros(_, 5) asks for, in words: 4 + q4 (5 + n)
def N5(+p: U32, +n: Nat, +hp: {U32.to_nat(p) == n : Nat}, +dm: Nat, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, 5n+n), Lk.Bd(dm)) == True{} : Bool}) -> {U32.to_nat(Nt.room.N((p + 5 : U32))) == 4n+Pk.q4(5n+n) : Nat}:
  +hp5 = P5(p, n, hp, dm, hdm30, hB)
  +S = U32.shrn((p + 5 : U32), 2n)
  +s1 = Equal.trans(Nat, U32.to_nat(S), Pk.q4(U32.to_nat((p + 5 : U32))), Pk.q4(5n+n), Pk.idx.q((p + 5 : U32)), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat((p + 5 : U32)), 5n+n, hp5))
  +s2 = Equal.trans(Nat, Nat.add(U32.to_nat(S), U32.to_nat(4)), Nat.add(Pk.q4(5n+n), 4n), 4n+Pk.q4(5n+n), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(4)), U32.to_nat(S), Pk.q4(5n+n), s1), Arr.C4.Nat.add_comm(Pk.q4(5n+n), 4n))
  +b1 = Arr.BP.lt.trans(4n+Pk.q4(5n+n), 10n+n, Lk.Bd(dm), Nt.q4.le(5n+n), Nt.lt.k(11n, 10n+n, Lk.Bd(dm), hB))
  +b2 = Arr.BP.lt.trans(4n+Pk.q4(5n+n), Lk.Bd(dm), Arr.C4.Nat.up(32n, 1n), b1, Lk.Bd.lt(dm, hdm30))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(S), U32.to_nat(4)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(4n+Pk.q4(5n+n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(S), U32.to_nat(4)), 4n+Pk.q4(5n+n), s2), b2)
  Equal.trans(Nat, U32.to_nat((S + 4 : U32)), Nat.add(U32.to_nat(S), U32.to_nat(4)), 4n+Pk.q4(5n+n), Arr.BP.U.add(S, 4, hb), s2)

def PZ.H1(-S: Words.Sink, +d0: Nat, +dm: Nat, +L: List<&2, U32>, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, 5n+Pk.lenn(L)), Lk.Bd(dm)) == True{} : Bool},
    +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +eS: {S == Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p} : Words.Sink}, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +eL: {Sk.hrs(h) == L : List<&2, U32>})
    -> HOLD(Words.put_zeros(S, 5), d0, dm, Con{0, Con{0, Con{0, Con{0, Con{0, L}}}}}):
  +n = Pk.lenn(L)
  +hdm32 = Nt.lt.k(2n, dm, 32n, hdm30)
  +hp = Equal.trans(Nat, U32.to_nat(p), Sk.hn(h), n, Sk.inv.p(d0, h, C, p, dm, hi), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Sk.hrs(h), L, eL))
  +nq = N5(p, n, hp, dm, hdm30, hB)
  +f = Nt.le.nlt(4n+Pk.q4(5n+n), Arr.AR.P2(dm), Arr.V.Lt.succ(4n+Pk.q4(5n+n), Arr.AR.P2(dm), Pk.q4.lt(Nat.add(16n, 5n+n), Arr.AR.P2(dm), hB)))
  +hneed = Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Nt.room.N((p + 5 : U32)))), Nat.is_lt(Arr.AR.P2(dm), 4n+Pk.q4(5n+n)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(dm), z), U32.to_nat(Nt.room.N((p + 5 : U32))), 4n+Pk.q4(5n+n), nq), f)
  +H2 = Sk.rmH(d0, h, C, (p + 5 : U32))
  +C2 = Sk.rmC(C, (p + 5 : U32))
  +d2 = Sk.dep(d0, H2)
  +eR = Sk.RM(d0, h, C, p, (p + 5 : U32), dm, hi, hdm32, hneed)
  +eS2 = Equal.trans(Words.Sink, Words.put_zeros(S, 5), Words.put_zeros(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, 5), Words.Sink{Arr.AR.toArr(Sk.tree(d0, Z5(H2))), C2, (p + 5 : U32)},
    Equal.cong(Words.Sink, Words.Sink, s => Words.put_zeros(s, 5), S, Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, eS),
    Equal.trans(Words.Sink, Words.skip(Words.ob_room(Arr.AR.toArr(Sk.tree(d0, h)), C, p, (p + 5 : U32)), 5), Words.skip(Words.Sink{Arr.AR.toArr(Sk.tree(d0, H2)), C2, p}, 5), Words.Sink{Arr.AR.toArr(Sk.tree(d0, Z5(H2))), C2, (p + 5 : U32)},
      Equal.cong(Words.Sink, Words.Sink, s => Words.skip(s, 5), Words.ob_room(Arr.AR.toArr(Sk.tree(d0, h)), C, p, (p + 5 : U32)), Words.Sink{Arr.AR.toArr(Sk.tree(d0, H2)), C2, p}, eR),
      Equal.cong(Arr.D.BT, Words.Sink, t => Words.Sink{Arr.AR.toArr(t), C2, (p + 5 : U32)}, Sk.tree(d0, H2), Sk.tree(d0, Z5(H2)), Equal.sym(Arr.D.BT, Sk.tree(d0, Z5(H2)), Sk.tree(d0, H2), ZP5(d0, H2)))))
  +hi2 = Sk.RM.inv(d0, h, C, p, (p + 5 : U32), dm, hi, hdm32, hneed)
  +eb0 = Equal.trans(List<&2, U32>, Sk.hrs(H2), Sk.hrs(h), L, Sk.rm.bytes(d0, h, C, (p + 5 : U32)), eL)
  +eb = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), L, Sk.hrs(H2), Equal.sym(List<&2, U32>, Sk.hrs(H2), L, eb0))
  +hp2 = Equal.trans(Nat, U32.to_nat((p + 5 : U32)), 5n+n, 5n+Sk.hn(H2), P5(p, n, hp, dm, hdm30, hB), Equal.cong(Nat, Nat, z => 5n+z, n, Sk.hn(H2), eb))
  +G = Sk.RM.room(d0, h, C, p, (p + 5 : U32), dm, hi, hdm32, hneed)
  +G2 = Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(d2), 4n+Pk.q4(5n+n)), Nat.is_lt(Arr.AR.P2(d2), U32.to_nat(Nt.room.N((p + 5 : U32)))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(d2), z), 4n+Pk.q4(5n+n), U32.to_nat(Nt.room.N((p + 5 : U32))), Equal.sym(Nat, U32.to_nat(Nt.room.N((p + 5 : U32))), 4n+Pk.q4(5n+n), nq)), G)
  +Q : Nat = 1n+Pk.q4(5n+n)
  +g1 = Sk.gel2(Arr.AR.P2(d2), 3n, Q, G2)
  +hdd = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Arr.AR.P2(d2))), Nat.double(Nat.double(Q))), Nat.is_lt(Nat.double(Arr.AR.P2(d2)), Nat.double(Q)), False{}, Arr.BP.dbl.lt(Nat.double(Arr.AR.P2(d2)), Nat.double(Q)),
    Equal.trans(Bool, Nat.is_lt(Nat.double(Arr.AR.P2(d2)), Nat.double(Q)), Nat.is_lt(Arr.AR.P2(d2), Q), False{}, Arr.BP.dbl.lt(Arr.AR.P2(d2), Q), g1))
  +w5 = Sk.lt.ge(5n+n, Nat.double(Nat.double(Q)), Lk.Bd(d2), Sk.q4.up(5n+n), hdd)
  +b5 = Equal.trans(Bool, Nat.is_lt(5n+Sk.hn(H2), Lk.Bd(d2)), Nat.is_lt(5n+n, Lk.Bd(d2)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(5n+z, Lk.Bd(d2)), Sk.hn(H2), n, Equal.sym(Nat, n, Sk.hn(H2), eb)), w5)
  +b4 = Pk.lt.pred(4n+Sk.hn(H2), Lk.Bd(d2), b5)
  +b3 = Pk.lt.pred(3n+Sk.hn(H2), Lk.Bd(d2), b4)
  +b2 = Pk.lt.pred(2n+Sk.hn(H2), Lk.Bd(d2), b3)
  +b1 = Pk.lt.pred(1n+Sk.hn(H2), Lk.Bd(d2), b2)
  +W1 = Arr.BP.and.mk(Nat.is_lt(1n+Sk.hn(H2), Lk.Bd(d2)), Sk.wf(d0, H2), b1, Sk.inv.w(d0, H2, C2, p, dm, hi2))
  +W2 = Arr.BP.and.mk(Nat.is_lt(2n+Sk.hn(H2), Lk.Bd(d2)), Sk.wf(d0, ZE(H2)), b2, W1)
  +W3 = Arr.BP.and.mk(Nat.is_lt(3n+Sk.hn(H2), Lk.Bd(d2)), Sk.wf(d0, ZE(ZE(H2))), b3, W2)
  +W4 = Arr.BP.and.mk(Nat.is_lt(4n+Sk.hn(H2), Lk.Bd(d2)), Sk.wf(d0, ZE(ZE(ZE(H2)))), b4, W3)
  +W5 = Arr.BP.and.mk(Nat.is_lt(5n+Sk.hn(H2), Lk.Bd(d2)), Sk.wf(d0, ZE(ZE(ZE(ZE(H2))))), b5, W4)
  +hi3 = Sk.inv.mk(d0, Z5(H2), C2, (p + 5 : U32), dm, Sk.inv.C(d0, H2, C2, p, dm, hi2), hp2, Sk.inv.d(d0, H2, C2, p, dm, hi2), W5)
  +eL2 = Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{0, Con{0, Con{0, Con{0, Con{0, l}}}}}, Sk.hrs(H2), L, eb0)
  (Z5(H2), (C2, ((p + 5 : U32), (eS2, (hi3, eL2)))))

# Exported: put_zeros(_, 5) adds five zeros
def PZ.H(-S: Words.Sink, +d0: Nat, +dm: Nat, +L: List<&2, U32>, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, 5n+Pk.lenn(L)), Lk.Bd(dm)) == True{} : Bool}, hold: HOLD(S, d0, dm, L)) -> HOLD(Words.put_zeros(S, 5), d0, dm, Con{0, Con{0, Con{0, Con{0, Con{0, L}}}}}):
  match hold:
    case (+h, g1):
      match g1:
        case (+C, g2):
          match g2:
            case (+p, g3):
              match g3:
                case (+eS, g4):
                  match g4:
                    case (+hi, +eL):
                      PZ.H1(S, d0, dm, L, hdm30, hB, h, C, p, eS, hi, eL)

def DM(a: Nat, b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Nat.double(a), 1n+Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.double(1n+x), 1n+Nat.double(0n)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Pk.lt0(x)), h))
    case 1n+x 1n+y:
      DM(x, y, h)

def D2(+x: Nat) -> Nat:
  Nat.double(Nat.double(x))

# Exported: room for 26 bytes at depth 3 + k
def B26(+k: Nat) -> {Nat.is_lt(26n, Lk.Bd(3n+k)) == True{} : Bool}:
  +P = Arr.AR.P2(k)
  +q2 = DM(Nat.double(1n), Nat.double(P), DM(1n, P, Arr.AR.p2.pos(k)))
  +q4 = DM(Nat.double(D2(1n)), Nat.double(D2(P)), DM(D2(1n), D2(P), q2))
  +q5 = DM(D2(D2(1n)), D2(D2(P)), q4)
  Nt.lt.le2(26n, Nat.double(D2(D2(1n))), Lk.Bd(3n+k), {==}, q5)
