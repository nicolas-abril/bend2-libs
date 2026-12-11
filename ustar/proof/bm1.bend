# The metadata members' archive, part 1 (proof/bm1): members as Data
# (Mm, MDUP, as tar5's Md), mh_okn split into h_okn and the data's
# conditions (MH.*), h_okn of the sized header (HOS), and the archive is
# bytes (ARB) given every member's head is (heads_ok: head_bytes member
# by member, discharged where head_bytes is a global lemma; ARBc then
# applies ARB to MDUP's copy).
import Base
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ./tar2.bend as T2

# Members as Data
# ---------------

type Mm is Data:
  Mm{h: Hd.Mh, data: List<&2, U32>}

def mup(c: List<&2, Mm>) -> List<&1, T.Member>:
  match c:
    case Nil{}:
      []
    case Con{Mm{h, data}, t}:
      Con{T.Member{h, data}, mup(t)}

def MDC(+h: Hd.Mh, +data: List<&2, U32>, -t: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, Mm>, c => {mup(c) == t : List<&1, T.Member>}>) -> Sigma<&2, &2, List<&2, Mm>, c => {mup(c) == Con{T.Member{h, data}, t} : List<&1, T.Member>}>:
  match r:
    case (+c, +e):
      (Con{Mm{h, data}, c}, Equal.cong(List<&1, T.Member>, List<&1, T.Member>, l => Con{T.Member{h, data}, l}, mup(c), t, e))

def MDUP(ms: List<&1, T.Member>) -> Sigma<&2, &2, List<&2, Mm>, c => {mup(c) == ms : List<&1, T.Member>}>:
  match ms:
    case Nil{}:
      ([], {==})
    case Con{T.Member{+h, +data}, t}:
      MDC(h, data, t, MDUP(t))

# mh_okn's parts (&& nests to the left)
# -------------------------------------

def MH.h(+N: Nat, +h: Hd.Mh, +data: List<&2, U32>, +ok: {T.mh_okn(N, h, data) == True{} : Bool}) -> {T.h_okn(N, h) == True{} : Bool}:
  +A1 = Bool.and(T.h_okn(N, h), T.data_ok(T.mh_kind(h), data))
  +A2 = Bool.and(A1, BL.bytes_ok(data))
  +k2 = Arr.BP.and.l(A2, T.below(64n, List.length(&2, U32, data)), ok)
  +k1 = Arr.BP.and.l(A1, BL.bytes_ok(data), k2)
  Arr.BP.and.l(T.h_okn(N, h), T.data_ok(T.mh_kind(h), data), k1)

def MH.d(+N: Nat, +h: Hd.Mh, +data: List<&2, U32>, +ok: {T.mh_okn(N, h, data) == True{} : Bool}) -> {T.data_ok(T.mh_kind(h), data) == True{} : Bool}:
  +A1 = Bool.and(T.h_okn(N, h), T.data_ok(T.mh_kind(h), data))
  +A2 = Bool.and(A1, BL.bytes_ok(data))
  +k2 = Arr.BP.and.l(A2, T.below(64n, List.length(&2, U32, data)), ok)
  +k1 = Arr.BP.and.l(A1, BL.bytes_ok(data), k2)
  Arr.BP.and.r(T.h_okn(N, h), T.data_ok(T.mh_kind(h), data), k1)

def MH.b(+N: Nat, +h: Hd.Mh, +data: List<&2, U32>, +ok: {T.mh_okn(N, h, data) == True{} : Bool}) -> {BL.bytes_ok(data) == True{} : Bool}:
  +A1 = Bool.and(T.h_okn(N, h), T.data_ok(T.mh_kind(h), data))
  +A2 = Bool.and(A1, BL.bytes_ok(data))
  +k2 = Arr.BP.and.l(A2, T.below(64n, List.length(&2, U32, data)), ok)
  Arr.BP.and.r(A1, BL.bytes_ok(data), k2)

def MH.s(+N: Nat, +h: Hd.Mh, +data: List<&2, U32>, +ok: {T.mh_okn(N, h, data) == True{} : Bool}) -> {T.below(64n, List.length(&2, U32, data)) == True{} : Bool}:
  +A1 = Bool.and(T.h_okn(N, h), T.data_ok(T.mh_kind(h), data))
  +A2 = Bool.and(A1, BL.bytes_ok(data))
  Arr.BP.and.r(A2, T.below(64n, List.length(&2, U32, data)), ok)

# a member list's head and tail
def MM.h(+N: Nat, +h: Hd.Mh, +data: List<&2, U32>, +t: List<&2, Mm>, +ok: {T.mmembers_okn(N, mup(Con{Mm{h, data}, t})) == True{} : Bool}) -> {T.mh_okn(N, h, data) == True{} : Bool}:
  Arr.BP.and.l(T.mh_okn(N, h, data), T.mmembers_okn(N, mup(t)), ok)

def MM.t(+N: Nat, +h: Hd.Mh, +data: List<&2, U32>, +t: List<&2, Mm>, +ok: {T.mmembers_okn(N, mup(Con{Mm{h, data}, t})) == True{} : Bool}) -> {T.mmembers_okn(N, mup(t)) == True{} : Bool}:
  Arr.BP.and.r(T.mh_okn(N, h, data), T.mmembers_okn(N, mup(t)), ok)

# h_okn does not look at the size
def HOS(h: Hd.Mh, +data: List<&2, U32>, +N: Nat) -> {T.h_okn(N, T.sized(h, data)) == T.h_okn(N, h) : Bool}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      {==}

def HOK(+N: Nat, +h: Hd.Mh, +data: List<&2, U32>, +ok: {T.mh_okn(N, h, data) == True{} : Bool}) -> {T.h_okn(N, T.sized(h, data)) == True{} : Bool}:
  Equal.trans(Bool, T.h_okn(N, T.sized(h, data)), T.h_okn(N, h), True{}, HOS(h, data, N), MH.h(N, h, data, ok))

# The archive is bytes
# --------------------

# a member's bytes, given its head's characters are bytes
def MBB(+h: Hd.Mh, +data: List<&2, U32>, +cH: {BL.chars_ok(Hd.head(T.sized(h, data))) == True{} : Bool}, +hbd: {BL.bytes_ok(data) == True{} : Bool}) -> {BL.bytes(T.mbytes(h, data)) == T.mbytes(h, data) : List<&2, U32>}:
  +Hb = BL.str_bytes(Hd.head(T.sized(h, data)))
  +PD = BL.zeros(U32.to_nat(Ustar.padding(T.size_of(data))))
  +DP = BL.app(data, PD)
  +eHb = Lk.bytes.sb(Hd.head(T.sized(h, data)), cH)
  +eDP = Equal.trans(List<&2, U32>, BL.bytes(DP), BL.app(BL.bytes(data), BL.bytes(PD)), DP, T2.bytes.app(data, PD),
    Equal.trans(List<&2, U32>, BL.app(BL.bytes(data), BL.bytes(PD)), BL.app(data, BL.bytes(PD)), DP, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, BL.bytes(PD)), BL.bytes(data), data, T2.bytes.ok(data, hbd)), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(data, l), BL.bytes(PD), PD, T2.bytes.zeros(U32.to_nat(Ustar.padding(T.size_of(data)))))))
  Equal.trans(List<&2, U32>, BL.bytes(BL.app(Hb, DP)), BL.app(BL.bytes(Hb), BL.bytes(DP)), BL.app(Hb, DP), T2.bytes.app(Hb, DP),
    Equal.trans(List<&2, U32>, BL.app(BL.bytes(Hb), BL.bytes(DP)), BL.app(Hb, BL.bytes(DP)), BL.app(Hb, DP), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, BL.bytes(DP)), BL.bytes(Hb), Hb, eHb), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(Hb, l), BL.bytes(DP), DP, eDP)))

# every member's head is bytes (head_bytes, member by member: a global
# lemma discharges it by induction, as PROOF.bend's wiring does)
def heads_ok(c: List<&2, Mm>) -> Bool:
  match c:
    case Nil{}:
      True{}
    case Con{Mm{h, +data}, t}:
      BL.chars_ok(Hd.head(T.sized(h, data))) && heads_ok(t)

def ARB(c: List<&2, Mm>, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +hh: {heads_ok(c) == True{} : Bool}, +ok: {T.mmembers_okn(N, mup(c)) == True{} : Bool}) -> {BL.bytes(T.tarball(mup(c))) == T.tarball(mup(c)) : List<&2, U32>}:
  match c:
    case Nil{}:
      T2.bytes.zeros(1024n)
    case Con{Mm{+h, +data}, +t}:
      +okh = MM.h(N, h, data, t, ok)
      +okt = MM.t(N, h, data, t, ok)
      +MB = T.mbytes(h, data)
      +Rt = T.tarball(mup(t))
      +cH = Arr.BP.and.l(BL.chars_ok(Hd.head(T.sized(h, data))), heads_ok(t), hh)
      +hht = Arr.BP.and.r(BL.chars_ok(Hd.head(T.sized(h, data))), heads_ok(t), hh)
      +eMB = MBB(h, data, cH, MH.b(N, h, data, okh))
      Equal.trans(List<&2, U32>, BL.bytes(BL.app(MB, Rt)), BL.app(BL.bytes(MB), BL.bytes(Rt)), BL.app(MB, Rt), T2.bytes.app(MB, Rt),
        Equal.trans(List<&2, U32>, BL.app(BL.bytes(MB), BL.bytes(Rt)), BL.app(MB, BL.bytes(Rt)), BL.app(MB, Rt), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, BL.bytes(Rt)), BL.bytes(MB), MB, eMB), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(MB, l), BL.bytes(Rt), Rt, ARB(t, N, eN, hht, okt))))
