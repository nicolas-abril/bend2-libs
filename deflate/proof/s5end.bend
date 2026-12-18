# Soundness S5, the end: from the whole input's view to SPEC.bend's
# Inflate. S5's induction ends with the whole input's bits (zero padded to
# Ez, as wrun views z) split as X, the model's stream, then the view of
# the reader the drive ended with (at byte Pe, Ce bits in its buffer); the
# drive said done, so its end byte A = Pe - Ce / 8 is at most |z|. END:
# then z's first A bytes are X and fewer than 8 bits (the reader's whole
# buffered bytes lie past A, so X ends inside byte A - 1 or at its end);
# no fact about the buffer's contents is needed, only lengths. TOP: X a
# well-formed model stream: Inflate<z, out, drop(A, z)> (sw1's INFP).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ./dsz.bend as Z
import ./cs13.bend as C13
import ./wput.bend as Wp
import ./sw1.bend as Sw1
import ./cr2.bend as Cr2
import ../SPEC.bend as Sp
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# Lists and lengths
# -----------------

def LCAN(+a: Nat, +x: Nat, +y: Nat, +e: {Nat.add(a, x) == Nat.add(a, y) : Nat}) -> {x == y : Nat}:
  match a:
    case 0n:
      e
    case 1n+(+p):
      LCAN(p, x, y, Equal.cong(Nat, Nat, t => Nt.prd(t), 1n+Nat.add(p, x), 1n+Nat.add(p, y), e))

# a ++ R == c ++ R: a == c
def RCAN(+a: List<&2, Bool>, +c: List<&2, Bool>, +R: List<&2, Bool>, +h: {S.app(a, R) == S.app(c, R) : List<&2, Bool>}) -> {a == c : List<&2, Bool>}:
  +el = Equal.trans(Nat, Nat.add(S.blen(a), S.blen(R)), S.blen(S.app(a, R)), Nat.add(S.blen(c), S.blen(R)), Equal.sym(Nat, S.blen(S.app(a, R)), Nat.add(S.blen(a), S.blen(R)), RB.app.len(a, R)),
    Equal.trans(Nat, S.blen(S.app(a, R)), S.blen(S.app(c, R)), Nat.add(S.blen(c), S.blen(R)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.app(a, R), S.app(c, R), h), RB.app.len(c, R)))
  +el2 = Equal.trans(Nat, Nat.add(S.blen(R), S.blen(a)), Nat.add(S.blen(a), S.blen(R)), Nat.add(S.blen(R), S.blen(c)), Arr.C4.Nat.add_comm(S.blen(R), S.blen(a)),
    Equal.trans(Nat, Nat.add(S.blen(a), S.blen(R)), Nat.add(S.blen(c), S.blen(R)), Nat.add(S.blen(R), S.blen(c)), el, Arr.C4.Nat.add_comm(S.blen(c), S.blen(R))))
  RB.cancel.l(a, R, c, R, LCAN(S.blen(R), S.blen(a), S.blen(c), el2), h)

# a ++ b == c ++ d with |a| <= |c|: c is a ++ m, b is m ++ d
type SPL<-a: List<&2, Bool>, -b: List<&2, Bool>, -c: List<&2, Bool>, -d: List<&2, Bool>> is Type:
  SPL{+m: List<&2, Bool>, +ec: {c == S.app(a, m) : List<&2, Bool>}, +eb: {b == S.app(m, d) : List<&2, Bool>}}

def LSPL.c(+x: Bool, +y: Bool, +eh: {x == y : Bool}, +a1: List<&2, Bool>, +b: List<&2, Bool>, +c1: List<&2, Bool>, +d: List<&2, Bool>, s: SPL<a1, b, c1, d>) -> SPL<Con{x, a1}, b, Con{y, c1}, d>:
  match s:
    case SPL{+m, +ec, +eb}:
      SPL{m, Equal.trans(List<&2, Bool>, Con{y, c1}, Con{x, c1}, Con{x, S.app(a1, m)}, Equal.cong(Bool, List<&2, Bool>, t => Con{t, c1}, y, x, Equal.sym(Bool, x, y, eh)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{x, l}, c1, S.app(a1, m), ec)), eb}

def LSPL(+a: List<&2, Bool>, +b: List<&2, Bool>, +c: List<&2, Bool>, +d: List<&2, Bool>, +h: {S.app(a, b) == S.app(c, d) : List<&2, Bool>}, +hl: {Nat.is_lt(S.blen(a), 1n+S.blen(c)) == True{} : Bool}) -> SPL<a, b, c, d>:
  match a:
    case Nil{}:
      SPL{c, {==}, h}
    case Con{+x, +a1}:
      match c:
        case Nil{}:
          Nt.clash.lt0(SPL<Con{x, a1}, b, [], d>, S.blen(a1), hl)
        case Con{+y, +c1}:
          +eh = Equal.cong(List<&2, Bool>, Bool, l => RB.hd(l), Con{x, S.app(a1, b)}, Con{y, S.app(c1, d)}, h)
          +et = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => RB.tl(l), Con{x, S.app(a1, b)}, Con{y, S.app(c1, d)}, h)
          LSPL.c(x, y, eh, a1, b, c1, d, LSPL(a1, b, c1, d, et, hl))

def SZ0(+x: Nat) -> {Nat.sub(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      {==}

# a + b == c + d, d <= b: a <= c
def ALE.go(t: Bool, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +et: {Nat.is_lt(c, a) == t : Bool}, +e: {Nat.add(a, b) == Nat.add(c, d) : Nat}, +h: {Nat.is_lt(d, 1n+b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+c) == True{} : Bool}:
  match t:
    case False{}:
      Nt.nlt.le(a, c, et)
    case True{}:
      +x = Nat.add(c, d)
      +h1 = Nt.lt.add2(c, a, d, b, et, h)
      +h2 = Nt.lt.sub2(x, x, Nat.add(a, b), Equal.sym(Nat, Nat.add(a, b), x, e), h1)
      Nt.clash.ft({Nat.is_lt(a, 1n+c) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, x), True{}, Equal.sym(Bool, Nat.is_lt(x, x), False{}, Pk.lt.irrefl(x)), h2))

def ALE(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: {Nat.add(a, b) == Nat.add(c, d) : Nat}, +h: {Nat.is_lt(d, 1n+b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+c) == True{} : Bool}:
  ALE.go(Nat.is_lt(c, a), a, b, c, d, {==}, e, h)

# the bits of q bytes of a segment are d8(q)
def SGL(+q: Nat, +rs: List<&2, U32>, +P: Nat) -> {S.blen(S.bbits(Rd.seg(q, rs, P))) == Ta.d8(q) : Nat}:
  Equal.trans(Nat, S.blen(S.bbits(Rd.seg(q, rs, P))), Ta.d8(Pk.lenn(Rd.seg(q, rs, P))), Ta.d8(q), Ta.blen.bb(Rd.seg(q, rs, P)),
    Equal.cong(Nat, Nat, t => Ta.d8(t), Pk.lenn(Rd.seg(q, rs, P)), q, Equal.trans(Nat, Pk.lenn(Rd.seg(q, rs, P)), St.lenb(Rd.seg(q, rs, P)), q, Equal.sym(Nat, St.lenb(Rd.seg(q, rs, P)), Pk.lenn(Rd.seg(q, rs, P)), Ta.lenb.lenn(Rd.seg(q, rs, P))), Dc.seg.len(q, rs, P))))

# Exported: what END gives: z's first A bytes are X, then Pd (< 8 bits)
type PD<-z: List<&2, U32>, -A: Nat, -X: List<&2, Bool>> is Type:
  PD{+Pd: List<&2, Bool>, +e: {S.bbits(List.take(&2, U32, z, A)) == S.app(X, Pd) : List<&2, Bool>}, +hp: {Nat.is_lt(S.blen(Pd), 8n) == True{} : Bool}}

# the first A bytes of the whole input's view are z's
def SGT(+z: List<&2, U32>, +A: Nat, +hA: {Nat.is_lt(Pk.lenn(z), A) == False{} : Bool}) -> {S.bbits(Rd.seg(A, Lk.rev_onto(z, []), 0n)) == S.bbits(List.take(&2, U32, z, A)) : List<&2, Bool>}:
  +zr = Lk.rev_onto(z, [])
  +L = Pk.lenn(zr)
  +SA = S.bbits(Rd.seg(A, zr, 0n))
  +T1 = S.bbits(Rd.seg(Nat.sub(L, A), zr, Nat.add(A, 0n)))
  +TA = S.bbits(List.take(&2, U32, z, A))
  +hAL = Equal.trans(Bool, Nat.is_lt(L, A), Nat.is_lt(Pk.lenn(z), A), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, A), L, Pk.lenn(z), Lk.ro.len0(z)), hA)
  +ez = Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(L, zr, 0n)), S.bbits(BL.bytes(z)), S.bbits(z), Equal.cong(List<&2, U32>, List<&2, Bool>, l => S.bbits(l), Rd.seg(L, zr, 0n), BL.bytes(z), Ta.seg.bytes(z)), Ta.bb.bytes(z))
  +h = Equal.trans(List<&2, Bool>, S.app(SA, T1), S.bbits(Rd.seg(Nat.add(A, Nat.sub(L, A)), zr, 0n)), S.app(TA, S.bbits(List.drop(&2, U32, z, A))), Equal.sym(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(A, Nat.sub(L, A)), zr, 0n)), S.app(SA, T1), Ta.sg.split(A, Nat.sub(L, A), zr, 0n)),
    Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(A, Nat.sub(L, A)), zr, 0n)), S.bbits(Rd.seg(L, zr, 0n)), S.app(TA, S.bbits(List.drop(&2, U32, z, A))), Equal.cong(Nat, List<&2, Bool>, t => S.bbits(Rd.seg(t, zr, 0n)), Nat.add(A, Nat.sub(L, A)), L, Z.add.sub(A, L, hAL)),
      Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(L, zr, 0n)), S.bbits(z), S.app(TA, S.bbits(List.drop(&2, U32, z, A))), ez, C13.bb.td(z, A))))
  +hl = Equal.trans(Nat, S.blen(SA), Ta.d8(A), S.blen(TA), SGL(A, zr, 0n), Equal.sym(Nat, S.blen(TA), Ta.d8(A), Equal.trans(Nat, S.blen(TA), Ta.d8(Pk.lenn(List.take(&2, U32, z, A))), Ta.d8(A), Ta.blen.bb(List.take(&2, U32, z, A)), Equal.cong(Nat, Nat, t => Ta.d8(t), Pk.lenn(List.take(&2, U32, z, A)), A, Wp.tlen(z, A, hA)))))
  RB.cancel.l(SA, T1, TA, S.bbits(List.drop(&2, U32, z, A)), hl, h)

def END.k(+z: List<&2, U32>, +A: Nat, +X: List<&2, Bool>, +Ce: Nat, +bufe: U32, +q: Nat, +SA: List<&2, Bool>, +SB: List<&2, Bool>, +eT: {SA == S.bbits(List.take(&2, U32, z, A)) : List<&2, Bool>}, +lSB: {S.blen(SB) == Ta.d8(q) : Nat}, +hq8: {Nat.is_lt(Ce, Nat.add(Ta.d8(q), 8n)) == True{} : Bool}, sp: SPL<X, S.bitsn(Ce, bufe), SA, SB>) -> PD<z, A, X>:
  match sp:
    case SPL{+m, +ec, +eb}:
      +Bc = S.bitsn(Ce, bufe)
      +el = Equal.trans(Nat, Nat.add(S.blen(m), S.blen(SB)), S.blen(Bc), Ce, Equal.sym(Nat, S.blen(Bc), Nat.add(S.blen(m), S.blen(SB)), Equal.trans(Nat, S.blen(Bc), S.blen(S.app(m, SB)), Nat.add(S.blen(m), S.blen(SB)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), Bc, S.app(m, SB), eb), RB.app.len(m, SB))), RB.bits.len(Ce, bufe))
      +x1 = Nt.lt.rw(Nat.add(S.blen(m), S.blen(SB)), Ce, Nat.add(Ta.d8(q), 8n), el, hq8)
      +e2 = Equal.trans(Nat, Nat.add(Ta.d8(q), S.blen(m)), Nat.add(S.blen(m), Ta.d8(q)), Nat.add(S.blen(m), S.blen(SB)), Arr.C4.Nat.add_comm(Ta.d8(q), S.blen(m)), Equal.cong(Nat, Nat, t => Nat.add(S.blen(m), t), Ta.d8(q), S.blen(SB), Equal.sym(Nat, S.blen(SB), Ta.d8(q), lSB)))
      PD{m, Equal.trans(List<&2, Bool>, S.bbits(List.take(&2, U32, z, A)), SA, S.app(X, m), Equal.sym(List<&2, Bool>, SA, S.bbits(List.take(&2, U32, z, A)), eT), ec),
        Nt.lt.addl.inv(Ta.d8(q), S.blen(m), 8n, Nt.lt.rw(Nat.add(Ta.d8(q), S.blen(m)), Nat.add(S.blen(m), S.blen(SB)), Nat.add(Ta.d8(q), 8n), e2, x1))}

# Exported: the end (see the head of the file). k: the zero bytes past z
# in the view; Pe = A + q, 8q <= Ce < 8q + 8; Pe within the view
def END(+z: List<&2, U32>, +k: Nat, +X: List<&2, Bool>, +Pe: Nat, +Ce: Nat, +bufe: U32, +A: Nat, +q: Nat, +eA: {Nat.add(A, q) == Pe : Nat}, +hq: {Nat.is_lt(Ta.d8(q), 1n+Ce) == True{} : Bool}, +hq8: {Nat.is_lt(Ce, Nat.add(Ta.d8(q), 8n)) == True{} : Bool},
    +hA: {Nat.is_lt(Pk.lenn(z), A) == False{} : Bool}, +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pe) == False{} : Bool},
    +hv: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), 0n, 0n, 0) == S.app(X, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pe, Ce, bufe)) : List<&2, Bool>}) -> PD<z, A, X>:
  +zr = Lk.rev_onto(z, [])
  +Ez = Nat.add(Pk.lenn(zr), k)
  +R = S.bbits(Rd.seg(Nat.sub(Ez, Pe), zr, Pe))
  +Bc = S.bitsn(Ce, bufe)
  +SP = S.bbits(Rd.seg(Pe, zr, 0n))
  +e0 = Equal.cong(Nat, List<&2, Bool>, t => S.bbits(Rd.seg(t, zr, 0n)), Nat.sub(Ez, 0n), Ez, SZ0(Ez))
  +e1 = Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Ez, zr, 0n)), S.bbits(Rd.seg(Nat.add(Pe, Nat.sub(Ez, Pe)), zr, 0n)), S.app(SP, R),
    Equal.cong(Nat, List<&2, Bool>, t => S.bbits(Rd.seg(t, zr, 0n)), Ez, Nat.add(Pe, Nat.sub(Ez, Pe)), Equal.sym(Nat, Nat.add(Pe, Nat.sub(Ez, Pe)), Ez, Z.add.sub(Pe, Ez, hPE))),
    Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(Pe, Nat.sub(Ez, Pe)), zr, 0n)), S.app(SP, S.bbits(Rd.seg(Nat.sub(Ez, Pe), zr, Nat.add(Pe, 0n)))), S.app(SP, R), Ta.sg.split(Pe, Nat.sub(Ez, Pe), zr, 0n),
      Equal.cong(Nat, List<&2, Bool>, t => S.app(SP, S.bbits(Rd.seg(Nat.sub(Ez, Pe), zr, t))), Nat.add(Pe, 0n), Pe, Arr.C4.Nat.add_zero(Pe))))
  +h3 = Equal.trans(List<&2, Bool>, S.app(SP, R), Rd.VW(zr, Ez, 0n, 0n, 0), S.app(S.app(X, Bc), R), Equal.sym(List<&2, Bool>, Rd.VW(zr, Ez, 0n, 0n, 0), S.app(SP, R), Equal.trans(List<&2, Bool>, Rd.VW(zr, Ez, 0n, 0n, 0), S.bbits(Rd.seg(Ez, zr, 0n)), S.app(SP, R), e0, e1)),
    Equal.trans(List<&2, Bool>, Rd.VW(zr, Ez, 0n, 0n, 0), S.app(X, S.app(Bc, R)), S.app(S.app(X, Bc), R), hv, Equal.sym(List<&2, Bool>, S.app(S.app(X, Bc), R), S.app(X, S.app(Bc, R)), RB.app.assoc(X, Bc, R))))
  +eS = RCAN(SP, S.app(X, Bc), R, h3)
  +SA = S.bbits(Rd.seg(A, zr, 0n))
  +SB = S.bbits(Rd.seg(q, zr, Nat.add(A, 0n)))
  +e2 = Equal.trans(List<&2, Bool>, S.app(X, Bc), SP, S.app(SA, SB), Equal.sym(List<&2, Bool>, SP, S.app(X, Bc), eS),
    Equal.trans(List<&2, Bool>, SP, S.bbits(Rd.seg(Nat.add(A, q), zr, 0n)), S.app(SA, SB), Equal.cong(Nat, List<&2, Bool>, t => S.bbits(Rd.seg(t, zr, 0n)), Pe, Nat.add(A, q), Equal.sym(Nat, Nat.add(A, q), Pe, eA)), Ta.sg.split(A, q, zr, 0n)))
  +lB = RB.bits.len(Ce, bufe)
  +lSB = SGL(q, zr, Nat.add(A, 0n))
  +eL = Equal.trans(Nat, Nat.add(S.blen(X), S.blen(Bc)), S.blen(S.app(X, Bc)), Nat.add(S.blen(SA), S.blen(SB)), Equal.sym(Nat, S.blen(S.app(X, Bc)), Nat.add(S.blen(X), S.blen(Bc)), RB.app.len(X, Bc)),
    Equal.trans(Nat, S.blen(S.app(X, Bc)), S.blen(S.app(SA, SB)), Nat.add(S.blen(SA), S.blen(SB)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.app(X, Bc), S.app(SA, SB), e2), RB.app.len(SA, SB)))
  +hBle = Nt.le.rwb(S.blen(SB), Ce, S.blen(Bc), Equal.sym(Nat, S.blen(Bc), Ce, lB), Nt.le.rw(S.blen(SB), Ta.d8(q), Ce, lSB, hq))
  END.k(z, A, X, Ce, bufe, q, SA, SB, SGT(z, A, hA), lSB, hq8, LSPL(X, Bc, SA, SB, e2, ALE(S.blen(X), S.blen(Bc), S.blen(SA), S.blen(SB), eL, hBle)))

# a prefix of bytes is bytes
def ISBT(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, n: Nat) -> {Sp.is_bytes(List.take(&2, U32, z, n)) == True{} : Bool}:
  match z:
    case Nil{}:
      match n:
        case 0n:
          {==}
        case 1n+(+p):
          {==}
    case Con{+b, +t}:
      match n:
        case 0n:
          {==}
        case 1n+(+p):
          Arr.BP.and.mk(U32.is_lt(b, 256), Sp.is_bytes(List.take(&2, U32, t, p)), Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(t), isb), ISBT(t, Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(t), isb), p))

def TOP.k(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +A: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hpk: {St.padsok(fs, ps, 0n) == True{} : Bool}, +hw: {Dc.wfg(fs, [], P) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, pd: PD<z, A, St.encp(fs, ps, 0n)>)
    -> Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<z, out, List.drop(&2, U32, z, A)>>:
  match pd:
    case PD{+Pd, +e, +hp}:
      +out = St.onto(St.sem(fs, []), [])
      (out, Sw1.INFP(z, A, fs, ps, Pd, out, P, eP, e, hpk, hw, hne, Equal.sym(List<&2, U32>, St.onto(St.onto(St.sem(fs, []), []), []), St.sem(fs, []), Cr2.onto.inv(St.sem(fs, []))), ISBT(z, isb, A), hp))

# Exported: S5's top: the whole input's view is a well-formed non-empty
# model stream with paddings ps, then the end reader's view (END's
# hypotheses): z inflates to some out, the tail the bytes after A
def TOP(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +k: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +Pe: Nat, +Ce: Nat, +bufe: U32, +A: Nat, +q: Nat, +eA: {Nat.add(A, q) == Pe : Nat}, +hq: {Nat.is_lt(Ta.d8(q), 1n+Ce) == True{} : Bool}, +hq8: {Nat.is_lt(Ce, Nat.add(Ta.d8(q), 8n)) == True{} : Bool},
    +hA: {Nat.is_lt(Pk.lenn(z), A) == False{} : Bool}, +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pe) == False{} : Bool},
    +hv: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), 0n, 0n, 0) == S.app(St.encp(fs, ps, 0n), Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pe, Ce, bufe)) : List<&2, Bool>},
    +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hpk: {St.padsok(fs, ps, 0n) == True{} : Bool}, +hw: {Dc.wfg(fs, [], P) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool})
    -> Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<z, out, List.drop(&2, U32, z, A)>>:
  TOP.k(z, isb, A, fs, ps, P, eP, hpk, hw, hne, END(z, k, St.encp(fs, ps, 0n), Pe, Ce, bufe, A, q, eA, hq, hq8, hA, hPE, hv))
