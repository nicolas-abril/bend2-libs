# The header (Ustar.header_t) over any size field: tar1, tar3 and tar5's
# header lemmas with the size field a 12-byte spine SP(Sf) (sp(12n, Sf))
# in place of octal(11n, sz, "\0"). Every size_field(size) is its own
# spine (SPF), and octal(11n, sz, "\0") is SP of itself by evaluation.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./tar1.bend as T1
import ./tar2.bend as T2
import ./tar3.bend as T3
import ./tar4.bend as T4
import ./tar5.bend as T5
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ../../byte-words/words.bend as Words
import ../../byte-words/words.bend as UW
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ./px.bend as PX
import ./dig.bend as DGT

# the first n bytes of s, as a spine of n bytes
def sp(n: Nat, +s: String) -> String:
  match n:
    case 0n:
      SNil{}
    case 1n+p:
      SCon{Chr{Ustar.head(s)}, sp(p, Ustar.sdrop(1n, s))}

def SP(+Sf: String) -> String:
  sp(12n, Sf)

# the size the reader reads from a size field
def ZS(+Sf: String) -> U64.U64:
  U64.from_nat(Ustar.unoctn(SP(Sf), 0n, Ustar.head_digit(SP(Sf))))

# the header's bytes 100..511 before the checksum, and with it
def Ktt(+c: U32, +Sf: String) -> String:
  String.append(T1.C1(), String.append(SP(Sf), T1.C2t(c)))

def HTt(+c: U32, +F: String, +Sf: String) -> String:
  String.append(T1.C1(), String.append(SP(Sf), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))))

def HT(+F: String, +Sf: String) -> String:
  HTt(48, F, Sf)


def stk48.t(+c: U32, +Sf: String, +X: String) -> {Ustar.srev(Ustar.stake_rev(48n, Ktt(c, Sf), X), SNil{}) == Ustar.srev(X, String.append(T1.C1(), String.append(SP(Sf), Ustar.stake(12n, T1.C2t(c))))) : String}:
  {==}

def sd56.t(+c: U32, +Sf: String) -> {Ustar.sdrop(56n, Ktt(c, Sf)) == Ustar.sdrop(20n, T1.C2t(c)) : String}:
  {==}

def HG.take.t(+c: U32, +F: String, +Sf: String, +hF: {String.length(F) == 100n : Nat}) -> {Ustar.stake(148n, String.append(F, Ktt(c, Sf))) == String.append(F, String.append(T1.C1(), String.append(SP(Sf), Ustar.stake(12n, T1.C2t(c))))) : String}:
  +K = Ktt(c, Sf)
  +e0 = Equal.cong(Nat, String, z => Ustar.stake_rev(Nat.add(z, 48n), String.append(F, K), SNil{}), 100n, String.length(F), Equal.sym(Nat, String.length(F), 100n, hF))
  +e1 = Equal.trans(String, Ustar.stake_rev(148n, String.append(F, K), SNil{}), Ustar.stake_rev(Nat.add(String.length(F), 48n), String.append(F, K), SNil{}), Ustar.stake_rev(48n, K, Ustar.srev(F, SNil{})), e0, T1.srt(F, 48n, K, SNil{}))
  Equal.trans(String, Ustar.srev(Ustar.stake_rev(148n, String.append(F, K), SNil{}), SNil{}), Ustar.srev(Ustar.stake_rev(48n, K, Ustar.srev(F, SNil{})), SNil{}), String.append(F, String.append(T1.C1(), String.append(SP(Sf), Ustar.stake(12n, T1.C2t(c))))),
    Equal.cong(String, String, z => Ustar.srev(z, SNil{}), Ustar.stake_rev(148n, String.append(F, K), SNil{}), Ustar.stake_rev(48n, K, Ustar.srev(F, SNil{})), e1),
    Equal.trans(String, Ustar.srev(Ustar.stake_rev(48n, K, Ustar.srev(F, SNil{})), SNil{}), Ustar.srev(Ustar.srev(F, SNil{}), String.append(T1.C1(), String.append(SP(Sf), Ustar.stake(12n, T1.C2t(c))))), String.append(F, String.append(T1.C1(), String.append(SP(Sf), Ustar.stake(12n, T1.C2t(c))))),
      stk48.t(c, Sf, Ustar.srev(F, SNil{})), T1.srr(F, SNil{}, String.append(T1.C1(), String.append(SP(Sf), Ustar.stake(12n, T1.C2t(c)))))))

def HG.drop.t(+c: U32, +F: String, +Sf: String, +hF: {String.length(F) == 100n : Nat}) -> {Ustar.sdrop(156n, String.append(F, Ktt(c, Sf))) == Ustar.sdrop(20n, T1.C2t(c)) : String}:
  +K = Ktt(c, Sf)
  Equal.trans(String, Ustar.sdrop(156n, String.append(F, K)), Ustar.sdrop(Nat.add(String.length(F), 56n), String.append(F, K)), Ustar.sdrop(20n, T1.C2t(c)),
    Equal.cong(Nat, String, z => Ustar.sdrop(Nat.add(z, 56n), String.append(F, K)), 100n, String.length(F), Equal.sym(Nat, String.length(F), 100n, hF)),
    Equal.trans(String, Ustar.sdrop(Nat.add(String.length(F), 56n), String.append(F, K)), Ustar.sdrop(56n, K), Ustar.sdrop(20n, T1.C2t(c)), T1.sdr(F, 56n, K), sd56.t(c, Sf)))

def HG.t(+c: U32, +F: String, +Sf: String, +hF: {String.length(F) == 100n : Nat}) -> {String.append(Ustar.stake(148n, String.append(F, Ktt(c, Sf))), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 "), Ustar.sdrop(156n, String.append(F, Ktt(c, Sf))))) == String.append(F, HTt(c, F, Sf)) : String}:
  +K = Ktt(c, Sf)
  +A = String.append(T1.C1(), String.append(SP(Sf), Ustar.stake(12n, T1.C2t(c))))
  +CK = Ustar.octal(6n, Ustar.ssum(String.append(F, K), 0), "\0 ")
  Equal.trans(String, String.append(Ustar.stake(148n, String.append(F, K)), String.append(CK, Ustar.sdrop(156n, String.append(F, K)))), String.append(String.append(F, A), String.append(CK, Ustar.sdrop(156n, String.append(F, K)))), String.append(F, HTt(c, F, Sf)),
    Equal.cong(String, String, z => String.append(z, String.append(CK, Ustar.sdrop(156n, String.append(F, K)))), Ustar.stake(148n, String.append(F, K)), String.append(F, A), HG.take.t(c, F, Sf, hF)),
    Equal.trans(String, String.append(String.append(F, A), String.append(CK, Ustar.sdrop(156n, String.append(F, K)))), String.append(String.append(F, A), String.append(CK, Ustar.sdrop(20n, T1.C2t(c)))), String.append(F, HTt(c, F, Sf)),
      Equal.cong(String, String, z => String.append(String.append(F, A), String.append(CK, z)), Ustar.sdrop(156n, String.append(F, K)), Ustar.sdrop(20n, T1.C2t(c)), HG.drop.t(c, F, Sf, hF)),
      T1.sapp.assoc(F, A, String.append(CK, Ustar.sdrop(20n, T1.C2t(c))))))

def HT.len.t(+c: U32, +F: String, +Sf: String) -> {Pk.lenn(BL.str_bytes(HTt(c, F, Sf))) == 412n : Nat}:
  {==}

def K56t(+c: U32, +F: String, +Sf: String, +rest: List<&2, U32>) -> {Lk.at(BL.app(BL.str_bytes(HTt(c, F, Sf)), rest), 56n) == U32.and(c, 255) : U32}:
  {==}

def B100t(+c: U32, +F: String, +Sf: String, +rest: List<&2, U32>) -> {Lk.at(BL.app(BL.str_bytes(HTt(c, F, Sf)), rest), 0n) == 48 : U32}:
  {==}

def RSHT.t(+c: U32, +F: String, +Sf: String, +cS: {BL.chars_ok(SP(Sf)) == True{} : Bool}, +W: List<&2, U32>) -> {T3.RSi(BL.app(BL.str_bytes(HTt(c, F, Sf)), W), 12n, 24n, SNil{}) == Ustar.srev(SP(Sf), SNil{}) : String}:
  +O = SP(Sf)
  +M2 = String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))
  +R1 = String.append(O, M2)
  +Z1 = BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(R1), W))
  +Z2 = BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(M2), W))
  Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(HTt(c, F, Sf)), W), 12n, 24n, SNil{}), T3.RSi(Z1, 12n, 24n, SNil{}), Ustar.srev(O, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 12n, 24n, SNil{}), BL.app(BL.str_bytes(String.append(T1.C1(), R1)), W), Z1, T5.app.sb(T1.C1(), R1, W)),
    Equal.trans(String, T3.RSi(Z1, 12n, 24n, SNil{}), T3.RSi(Z1, 12n, Nat.add(Pk.lenn(BL.str_bytes(T1.C1())), 0n), SNil{}), Ustar.srev(O, SNil{}),
      Equal.cong(Nat, String, i => T3.RSi(Z1, 12n, i, SNil{}), 24n, Nat.add(Pk.lenn(BL.str_bytes(T1.C1())), 0n), {==}),
      Equal.trans(String, T3.RSi(Z1, 12n, Nat.add(Pk.lenn(BL.str_bytes(T1.C1())), 0n), SNil{}), T3.RSi(BL.app(BL.str_bytes(R1), W), 12n, 0n, SNil{}), Ustar.srev(O, SNil{}),
        T3.RSi.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(R1), W), 12n, 0n, SNil{}),
        Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(R1), W), 12n, 0n, SNil{}), T3.RSi(Z2, 12n, 0n, SNil{}), Ustar.srev(O, SNil{}),
          Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 12n, 0n, SNil{}), BL.app(BL.str_bytes(R1), W), Z2, T5.app.sb(O, M2, W)),
          Equal.trans(String, T3.RSi(Z2, 12n, 0n, SNil{}), T3.RSi(Z2, String.length(O), 0n, SNil{}), Ustar.srev(O, SNil{}),
            Equal.cong(Nat, String, k => T3.RSi(Z2, k, 0n, SNil{}), 12n, String.length(O), {==}),
            T3.RSs(O, BL.app(BL.str_bytes(M2), W), SNil{}, cS))))))

def P245t(+c: U32, +F: String, +Sf: String, +rest: List<&2, U32>) -> {Lk.at(BL.app(BL.str_bytes(HTt(c, F, Sf)), rest), 245n) == 0 : U32}:
  {==}

def HTt.u(+c: U32, +F: String, +Sf: String) -> {HTt(c, F, Sf) == String.append(T1.C1(), String.append(SP(Sf), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))) : String}:
  {==}

def HTt.split(+c: U32, +F: String, +Sf: String, +W: List<&2, U32>) -> {BL.app(BL.str_bytes(HTt(c, F, Sf)), W) == BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(HTt(c, F, Sf)), W), BL.app(BL.str_bytes(String.append(T1.C1(), String.append(SP(Sf), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))))), W), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))),
    Equal.cong(String, List<&2, U32>, x => BL.app(BL.str_bytes(x), W), HTt(c, F, Sf), String.append(T1.C1(), String.append(SP(Sf), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), HTt.u(c, F, Sf)),
    T5.SPL5(T1.C1(), SP(Sf), Ustar.stake(12n, T1.C2t(c)), Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)), W))

def ck.ZS(+c: U32, +F: String, +Sf: String, +W: List<&2, U32>) -> {BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(HTt(c, F, Sf)), W)) == BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))) : List<&2, U32>}:
  Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(BL.str_bytes(F), l), BL.app(BL.str_bytes(HTt(c, F, Sf)), W), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), HTt.split(c, F, Sf, W))

def ck.S148(+c: U32, +F: String, +Sf: String, +cS: {BL.chars_ok(SP(Sf)) == True{} : Bool}, +W: List<&2, U32>, +hF: {String.length(F) == 100n : Nat}, +cF: {BL.chars_ok(F) == True{} : Bool}) -> {T5.sumI(148n, BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 0n, 0) == Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))) : U32}:
  T5.S148.v(F, T1.C1(), SP(Sf), Ustar.stake(12n, T1.C2t(c)), Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)), W, Equal.trans(Nat, Nat.add(String.length(F), 48n), Nat.add(100n, 48n), 148n, Equal.cong(Nat, Nat, z => Nat.add(z, 48n), String.length(F), 100n, hF), {==}), cF, {==}, {==}, {==}, cS, {==}, {==})

def ck.S356(+c: U32, +F: String, +Sf: String, +W: List<&2, U32>, +hF: {Pk.lenn(BL.str_bytes(F)) == 100n : Nat}, +hc: {U32.is_lt(c, 256) == True{} : Bool}, +s2: U32) -> {T5.sumI(356n, BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 156n, s2) == Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2) : U32}:
  Equal.trans(U32, T5.sumI(356n, BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 156n, s2), T5.sumI(356n, BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 56n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
  T5.SIA2(356n, BL.str_bytes(F), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 56n, 156n, Equal.cong(Nat, Nat, q => Nat.add(q, 56n), Pk.lenn(BL.str_bytes(F)), 100n, hF), s2),
  Equal.trans(U32, T5.sumI(356n, BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 56n, s2), T5.sumI(356n, BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))), 32n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
    T5.SIA2(356n, BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))), 32n, 56n, {==}, s2),
    Equal.trans(U32, T5.sumI(356n, BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))), 32n, s2), T5.sumI(356n, BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))), 20n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
      T5.SIA2(356n, BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))), 20n, 32n, {==}, s2),
      Equal.trans(U32, T5.sumI(356n, BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))), 20n, s2), T5.sumI(356n, BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), 8n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
        T5.SIA2(356n, BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), 8n, 20n, {==}, s2),
        Equal.trans(U32, T5.sumI(356n, BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), 8n, s2), T5.sumI(356n, BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W), 0n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
          T5.SIA2(356n, BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W), 0n, 8n, {==}, s2),
          T5.SUMc(Ustar.sdrop(20n, T1.C2t(c)), W, 0n, s2, Equal.cong(Bool, Bool, z => Bool.and(z, True{}), U32.is_lt(c, 256), True{}, hc)))))))

def ck.SUM(+c: U32, +F: String, +Sf: String) -> {Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))) == Ustar.ssum(String.append(F, Ktt(c, Sf)), 0) : U32}:
  Equal.sym(U32, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))), Equal.trans(U32, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), Ustar.ssum(Ktt(c, Sf), Ustar.ssum(F, 0)), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))),
    T5.SSA(F, Ktt(c, Sf), 0),
    Equal.trans(U32, Ustar.ssum(Ktt(c, Sf), Ustar.ssum(F, 0)), Ustar.ssum(String.append(SP(Sf), T1.C2t(c)), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))),
      T5.SSA(T1.C1(), String.append(SP(Sf), T1.C2t(c)), Ustar.ssum(F, 0)),
      Equal.trans(U32, Ustar.ssum(String.append(SP(Sf), T1.C2t(c)), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))), Ustar.ssum(T1.C2t(c), Ustar.ssum(SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))),
        T5.SSA(SP(Sf), T1.C2t(c), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))),
        T5.SC2(c, Ustar.ssum(SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))))))))

def ck.RS(+c: U32, +F: String, +Sf: String, +W: List<&2, U32>) -> {T3.RSi(BL.app(BL.str_bytes(HTt(c, F, Sf)), W), 8n, 48n, SNil{}) == Ustar.srev(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 "), SNil{}) : String}:
  Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(HTt(c, F, Sf)), W), 8n, 48n, SNil{}), T3.RSi(BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 8n, 48n, SNil{}), Ustar.srev(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 "), SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 8n, 48n, SNil{}), BL.app(BL.str_bytes(HTt(c, F, Sf)), W), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), HTt.split(c, F, Sf, W)),
    T5.RS.v(T1.C1(), SP(Sf), Ustar.stake(12n, T1.C2t(c)), Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)), W, {==}, {==}, {==}, {==}, T2.cok.oct(6n, Ustar.ssum(String.append(F, Ktt(c, Sf)), 0), "\0 ", {==})))

def HDRM.g(-arr: Array<U32>, +off: U32, +n: U32, +name: String, +Sf: String, +c: U32, +Hm: Bool, +X148: U32, +X356: U32, +S: U32, +Z: String, +hge: {U32.is_ge((off + 512 : U32), (n + 1 : U32)) == False{} : Bool}, +hz1: {Ustar.hz_loop(128n, Ustar.Hz{arr, True{}}, (off >> 2n : U32)) == Ustar.Hz{arr, Hm} : Ustar.Hz}, +hz2: {Hm == False{} : Bool}, +e148: {Ustar.hk_loop(148n, Ustar.Hk{arr, 0}, off) == Ustar.Hk{arr, X148} : Ustar.Hk}, +e356: {Ustar.hk_loop(356n, Ustar.Hk{arr, Ustar.ssum("        ", X148)}, (off + 156 : U32)) == Ustar.Hk{arr, X356} : Ustar.Hk}, +eS: {X356 == S : U32}, +eCK: {Ustar.bytes_str(arr, (off + 148 : U32), 8) == (arr, Ustar.octal(6n, S, "\0 ")) : Array<U32> & String}, +eOK: {Ustar.sum_ok(Ustar.octal(6n, S, "\0 "), S) == True{} : Bool}, +eN: {Ustar.bytes_str(arr, off, 100) == (arr, Ustar.field(100, name)) : Array<U32> & String}, +eP0: {UW.byte_at(arr, (off + 345 : U32)) == (arr, 0) : Array<U32> & U32}, +eNF: {Ustar.cstr(Ustar.field(100, name), SNil{}, Ustar.head_is(Ustar.field(100, name), 0)) == name : String}, +eSZ: {Ustar.bytes_str(arr, (off + 124 : U32), 12) == (arr, Z) : Array<U32> & String}, +eU: {U64.from_nat(Ustar.unoctn(Z, 0n, Ustar.head_digit(Z))) == ZS(Sf) : U64.U64}, +eK: {UW.byte_at(arr, (off + 156 : U32)) == (arr, U32.and(c, 255)) : Array<U32> & U32}) -> {Ustar.header_at(arr, off, n) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}:
  %Equal.sym(Bool, U32.is_ge((off + 512 : U32), (n + 1 : U32)), False{}, hge) : {Ustar.hdr_go(arr, off, _) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hz, Ustar.hz_loop(128n, Ustar.Hz{arr, True{}}, (off >> 2n : U32)), Ustar.Hz{arr, Hm}, hz1) : {Ustar.hdr_live(Ustar.hz_of(_), off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Bool, Hm, False{}, hz2) : {Ustar.hdr_live(Ustar.hz_of(Ustar.Hz{arr, _}), off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hk, Ustar.hk_loop(148n, Ustar.Hk{arr, 0}, off), Ustar.Hk{arr, X148}, e148) : {Ustar.hdr_sum(Ustar.hk_of(Ustar.hk_loop(356n, Ustar.hk_field(_), (off + 156 : U32))), off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hk, Ustar.hk_loop(356n, Ustar.Hk{arr, Ustar.ssum("        ", X148)}, (off + 156 : U32)), Ustar.Hk{arr, X356}, e356) : {Ustar.hdr_sum(Ustar.hk_of(_), off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(U32, X356, S, eS) : {Ustar.hdr_cmp(Ustar.bytes_str(arr, (off + 148 : U32), 8), _, off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(arr, (off + 148 : U32), 8), (arr, Ustar.octal(6n, S, "\0 ")), eCK) : {Ustar.hdr_cmp(_, S, off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Bool, Ustar.sum_ok(Ustar.octal(6n, S, "\0 "), S), True{}, eOK) : {Ustar.hdr_ok(_, arr, off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(arr, off, 100), (arr, Ustar.field(100, name)), eN) : {Ustar.hdr_name(_, off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(String, Ustar.cstr(Ustar.field(100, name), SNil{}, Ustar.head_is(Ustar.field(100, name), 0)), name, eNF) : {Ustar.hdr_pfx(UW.byte_at(arr, (off + 345 : U32)), _, off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & U32, UW.byte_at(arr, (off + 345 : U32)), (arr, 0), eP0) : {Ustar.hdr_pfx(_, name, off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(arr, (off + 124 : U32), 12), (arr, Z), eSZ) : {Ustar.hdr_size(_, name, off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(U64.U64, U64.from_nat(Ustar.unoctn(Z, 0n, Ustar.head_digit(Z))), ZS(Sf), eU) : {Ustar.hdr_kind(UW.byte_at(arr, (off + 156 : U32)), name, _, off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & U32, UW.byte_at(arr, (off + 156 : U32)), (arr, U32.and(c, 255)), eK) : {Ustar.hdr_kind(_, name, ZS(Sf), off) == Ustar.Hdr{arr, name, ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}
  {==}

# A size field is its own spine
# -----------------------------

def SPF.b(w: Bool, s: Bool, m: Bool, +v: U64.U64) -> {Ustar.size_if(w, s, m, v) == SP(Ustar.size_if(w, s, m, v)) : String}:
  match w, s, m:
    case True{}, s, m:
      {==}
    case False{}, True{}, m:
      {==}
    case False{}, False{}, True{}:
      {==}
    case False{}, False{}, False{}:
      {==}

def SPF(+v: U64.U64) -> {Ustar.size_field(v) == SP(Ustar.size_field(v)) : String}:
  SPF.b(U32.is_zero(U64.high(v)), U32.is_lt(U64.high(v), 2), U32.is_lt(U64.high(v), 16), v)

# its bytes are bytes
def B256(+x: U32) -> {U32.is_lt((x % 256 : U32), 256) == True{} : Bool}:
  PX.ult((x % 256 : U32), 256, True{}, Nt.ud.lt(x, 256, DM.div.ok(x, 256, {==}, {==})))

def cok.be32(+v: U32, +tail: String, +h: {BL.chars_ok(tail) == True{} : Bool}) -> {BL.chars_ok(Ustar.be32(v, tail)) == True{} : Bool}:
  Arr.BP.and.mk(U32.is_lt((v / 16777216 % 256 : U32), 256), BL.chars_ok(SCon{Chr{(v / 65536 % 256 : U32)}, SCon{Chr{(v / 256 % 256 : U32)}, SCon{Chr{(v % 256 : U32)}, tail}}}), B256((v / 16777216 : U32)),
    Arr.BP.and.mk(U32.is_lt((v / 65536 % 256 : U32), 256), BL.chars_ok(SCon{Chr{(v / 256 % 256 : U32)}, SCon{Chr{(v % 256 : U32)}, tail}}), B256((v / 65536 : U32)),
      Arr.BP.and.mk(U32.is_lt((v / 256 % 256 : U32), 256), BL.chars_ok(SCon{Chr{(v % 256 : U32)}, tail}), B256((v / 256 : U32)),
        Arr.BP.and.mk(U32.is_lt((v % 256 : U32), 256), BL.chars_ok(tail), B256(v), h))))

def LT8(+v: U64.U64) -> {U32.is_lt((48 + Ustar.divr(v, 8) : U32), 256) == True{} : Bool}:
  +r = Ustar.divr(v, 8)
  Arr.BP.and.l(U32.is_lt((48 + r : U32), 256), T2.dig((48 + r : U32)), Arr.BP.and.l(Bool.and(U32.is_lt((48 + r : U32), 256), T2.dig((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), DGT.G8(v)))

def cok.d8(k: Nat, +v: U64.U64, +tail: String, +h: {BL.chars_ok(tail) == True{} : Bool}) -> {BL.chars_ok(Ustar.digs(k, v, 8, tail)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      cok.d8(p, Ustar.divq(v, 8), SCon{Chr{(48 + Ustar.divr(v, 8) : U32)}, tail}, Arr.BP.and.mk(U32.is_lt((48 + Ustar.divr(v, 8) : U32), 256), BL.chars_ok(tail), LT8(v), h))

def SFOK.b(w: Bool, s: Bool, m: Bool, +v: U64.U64) -> {BL.chars_ok(Ustar.size_if(w, s, m, v)) == True{} : Bool}:
  match w, s, m:
    case True{}, s, m:
      T2.cok.oct(11n, U64.low(v), "\0", {==})
    case False{}, True{}, m:
      cok.d8(11n, v, "\0", {==})
    case False{}, False{}, True{}:
      cok.d8(12n, v, SNil{}, {==})
    case False{}, False{}, False{}:
      cok.be32(U64.high(v), Ustar.be32(U64.low(v), SNil{}), cok.be32(U64.low(v), SNil{}, {==}))

def SFOK(+v: U64.U64) -> {BL.chars_ok(SP(Ustar.size_field(v))) == True{} : Bool}:
  Equal.trans(Bool, BL.chars_ok(SP(Ustar.size_field(v))), BL.chars_ok(Ustar.size_field(v)), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), SP(Ustar.size_field(v)), Ustar.size_field(v), Equal.sym(String, Ustar.size_field(v), SP(Ustar.size_field(v)), SPF(v))),
    SFOK.b(U32.is_zero(U64.high(v)), U32.is_lt(U64.high(v), 2), U32.is_lt(U64.high(v), 16), v))

# The header, any size
# --------------------

# header_t with its size field as z
def HG0(+c: U32, +F: String, +z: String) -> String:
  String.append(Ustar.stake(148n, String.append(F, String.append(T1.C1(), String.append(z, T1.C2t(c))))), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, String.append(T1.C1(), String.append(z, T1.C2t(c)))), 0), "\0 "), Ustar.sdrop(156n, String.append(F, String.append(T1.C1(), String.append(z, T1.C2t(c)))))))

def HEQ.s(+c: U32, +name: String, +size: U64.U64, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Ustar.header_t(SCon{Chr{c}, SNil{}}, name, size) == String.append(Ustar.field(100, name), HTt(c, Ustar.field(100, name), Ustar.size_field(size))) : String}:
  +F = Ustar.field(100, name)
  Equal.trans(String, HG0(c, F, Ustar.size_field(size)), HG0(c, F, SP(Ustar.size_field(size))), String.append(F, HTt(c, F, Ustar.size_field(size))),
    Equal.cong(String, String, z => HG0(c, F, z), Ustar.size_field(size), SP(Ustar.size_field(size)), SPF(size)),
    HG.t(c, F, Ustar.size_field(size), T1.F.len(name, hl)))

def HEQ(+name: String, +size: U64.U64, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Ustar.header(name, size) == String.append(Ustar.field(100, name), HT(Ustar.field(100, name), Ustar.size_field(size))) : String}:
  HEQ.s(48, name, size, hl)

# a header is 512 bytes
def LHB(+name: String, +size: U64.U64, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Pk.lenn(BL.str_bytes(Ustar.header(name, size))) == 512n : Nat}:
  +F = Ustar.field(100, name)
  +H = HT(F, Ustar.size_field(size))
  Equal.trans(Nat, Pk.lenn(BL.str_bytes(Ustar.header(name, size))), Pk.lenn(BL.str_bytes(String.append(F, H))), 512n, Equal.cong(String, Nat, s => Pk.lenn(BL.str_bytes(s)), Ustar.header(name, size), String.append(F, H), HEQ(name, size, hl)),
    Equal.trans(Nat, Pk.lenn(BL.str_bytes(String.append(F, H))), Pk.lenn(BL.app(BL.str_bytes(F), BL.str_bytes(H))), 512n, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), BL.str_bytes(String.append(F, H)), BL.app(BL.str_bytes(F), BL.str_bytes(H)), Lk.sb.app(F, H)),
      Equal.trans(Nat, Pk.lenn(BL.app(BL.str_bytes(F), BL.str_bytes(H))), Nat.add(Pk.lenn(BL.str_bytes(F)), Pk.lenn(BL.str_bytes(H))), 512n, Lk.lenn.app(BL.str_bytes(F), BL.str_bytes(H)),
        Equal.trans(Nat, Nat.add(Pk.lenn(BL.str_bytes(F)), Pk.lenn(BL.str_bytes(H))), Nat.add(100n, Pk.lenn(BL.str_bytes(H))), 512n, Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(BL.str_bytes(H))), Pk.lenn(BL.str_bytes(F)), 100n, T5.lsbF(name, hl)),
          Equal.cong(Nat, Nat, z => Nat.add(100n, z), Pk.lenn(BL.str_bytes(H)), 412n, HT.len.t(48, F, Ustar.size_field(size)))))))

# a member's header tail is bytes
def cok.HT(+F: String, +Sf: String, +cS: {BL.chars_ok(SP(Sf)) == True{} : Bool}) -> {BL.chars_ok(HT(F, Sf)) == True{} : Bool}:
  +O = SP(Sf)
  +CK = Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(48, Sf)), 0), "\0 ")
  +h5 = Lk.chars_ok.app(CK, Ustar.sdrop(20n, T1.C2t(48)), T2.cok.oct(6n, Ustar.ssum(String.append(F, Ktt(48, Sf)), 0), "\0 ", {==}), {==})
  +h4 = Lk.chars_ok.app(Ustar.stake(12n, T1.C2t(48)), String.append(CK, Ustar.sdrop(20n, T1.C2t(48))), {==}, h5)
  +h3 = Lk.chars_ok.app(O, String.append(Ustar.stake(12n, T1.C2t(48)), String.append(CK, Ustar.sdrop(20n, T1.C2t(48)))), cS, h4)
  Lk.chars_ok.app(T1.C1(), String.append(O, String.append(Ustar.stake(12n, T1.C2t(48)), String.append(CK, Ustar.sdrop(20n, T1.C2t(48))))), {==}, h3)
