# inflate's stored block: after aligning and reading LEN and NLEN the bit
# buffer is empty, and the next LEN input bytes are copied to the output.
# Input: Pk.packr(d, rs) (byte j is Pk.Sp(rs, j)); output: Pk.packr(e, os).
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/lists.bend as Lk
import ./reader.bend as Rd
import ./outbuf.bend as Ob
import ./outword.bend as Ow
import ./outcopy.bend as Oc
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt

# k input bytes from I appended to the output list
def scp(k: Nat, +os: List<&2, U32>, +rs: List<&2, U32>, +I: Nat) -> List<&2, U32>:
  match k:
    case 0n:
      os
    case 1n+(+j):
      scp(j, Con{Pk.Sp(rs, I), os}, rs, 1n+I)

def scp.add(a: Nat, +b: Nat, +os: List<&2, U32>, +rs: List<&2, U32>, +I: Nat) -> {scp(Nat.add(a, b), os, rs, I) == scp(b, scp(a, os, rs, I), rs, Nat.add(a, I)) : List<&2, U32>}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, scp(Nat.add(p, b), Con{Pk.Sp(rs, I), os}, rs, 1n+I), scp(b, scp(p, Con{Pk.Sp(rs, I), os}, rs, 1n+I), rs, Nat.add(p, 1n+I)), scp(b, scp(p, Con{Pk.Sp(rs, I), os}, rs, 1n+I), rs, 1n+Nat.add(p, I)),
        scp.add(p, b, Con{Pk.Sp(rs, I), os}, rs, 1n+I),
        Equal.cong(Nat, List<&2, U32>, z => scp(b, scp(p, Con{Pk.Sp(rs, I), os}, rs, 1n+I), rs, z), Nat.add(p, 1n+I), 1n+Nat.add(p, I), Arr.C4.Nat.add_succ(p, I)))

def lenn.scp(k: Nat, +os: List<&2, U32>, +rs: List<&2, U32>, +I: Nat) -> {Pk.lenn(scp(k, os, rs, I)) == Nat.add(k, Pk.lenn(os)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.trans(Nat, Pk.lenn(scp(j, Con{Pk.Sp(rs, I), os}, rs, 1n+I)), Nat.add(j, 1n+Pk.lenn(os)), 1n+Nat.add(j, Pk.lenn(os)), lenn.scp(j, Con{Pk.Sp(rs, I), os}, rs, 1n+I), Arr.C4.Nat.add_succ(j, Pk.lenn(os)))

# positions after m words / k bytes
def posw(m: Nat, +p: U32) -> U32:
  match m:
    case 0n:
      p
    case 1n+(+j):
      posw(j, (p + 4 : U32))

def posc(k: Nat, +p: U32) -> U32:
  match k:
    case 0n:
      p
    case 1n+(+j):
      posc(j, (p + 1 : U32))

# stored_words: m words of input to output
def sw.ok(m: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, +n: U32, +ip: U32, +at: U32, +cap: U32, +last: Bool, +I: Nat, +hI: {U32.to_nat(ip) == I : Nat}, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hbi: {Nat.is_lt(Nat.add(Ob.dd(m), I), Lk.Bd(d)) == True{} : Bool}, +hbo: {Nat.is_lt(Nat.add(Ob.dd(m), Pk.lenn(os)), Lk.Bd(e)) == True{} : Bool}) -> {D.stored_words(m, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last}) == D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posw(m, ip), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(Ob.dd(m), os, rs, I))), cap, posw(m, at), last} : D.Inf}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +Z = Word.zero(8n)
      +os2 = scp(4n, os, rs, I)
      +hbi2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Ob.dd(p), 4n+I), Lk.Bd(d)), Nat.is_lt(4n+Nat.add(Ob.dd(p), I), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(Ob.dd(p), 4n+I), 4n+Nat.add(Ob.dd(p), I), Oc.add4s(Ob.dd(p), I)), hbi)
      +hbo2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Ob.dd(p), 4n+Pk.lenn(os)), Lk.Bd(e)), Nat.is_lt(4n+Nat.add(Ob.dd(p), Pk.lenn(os)), Lk.Bd(e)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(e)), Nat.add(Ob.dd(p), 4n+Pk.lenn(os)), 4n+Nat.add(Ob.dd(p), Pk.lenn(os)), Oc.add4s(Ob.dd(p), Pk.lenn(os))), hbo)
      +hI4 = Nt.lt.addr(Ob.dd(p), 4n+I, Lk.Bd(d), hbi2)
      +ho4 = Nt.lt.addr(Ob.dd(p), 4n+Pk.lenn(os), Lk.Bd(e), hbo2)
      +V = By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))
      +W4 : List<&2, U32> = Con{By.b4(By.byte0(Pk.Sp(rs, 3n+I)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(rs, 2n+I)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(rs, 1n+I)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(rs, I)), Z, Z, Z), os}}}}
      +el = Ow.le.ok(d, hd, h2, rs, ip, I, hI, hl, hI4)
      +ew = Ow.iw.ok(e, he, h2e, os, at, By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)), hat, ho4)
      +ec = Oc.con4(os, By.b4(By.byte0(Pk.Sp(rs, I)), Z, Z, Z), By.b4(By.byte0(Pk.Sp(rs, 1n+I)), Z, Z, Z), By.b4(By.byte0(Pk.Sp(rs, 2n+I)), Z, Z, Z), By.b4(By.byte0(Pk.Sp(rs, 3n+I)), Z, Z, Z), Pk.Sp(rs, I), Pk.Sp(rs, 1n+I), Pk.Sp(rs, 2n+I), Pk.Sp(rs, 3n+I),
        Equal.sym(U32, Pk.Sp(rs, I), By.b4(By.byte0(Pk.Sp(rs, I)), Z, Z, Z), Oc.sp.b4(rs, I)), Equal.sym(U32, Pk.Sp(rs, 1n+I), By.b4(By.byte0(Pk.Sp(rs, 1n+I)), Z, Z, Z), Oc.sp.b4(rs, 1n+I)), Equal.sym(U32, Pk.Sp(rs, 2n+I), By.b4(By.byte0(Pk.Sp(rs, 2n+I)), Z, Z, Z), Oc.sp.b4(rs, 2n+I)), Equal.sym(U32, Pk.Sp(rs, 3n+I), By.b4(By.byte0(Pk.Sp(rs, 3n+I)), Z, Z, Z), Oc.sp.b4(rs, 3n+I)))
      +ln = lenn.scp(4n, os, rs, I)
      +hat2 = Equal.trans(Nat, U32.to_nat((at + 4 : U32)), 4n+Pk.lenn(os), Pk.lenn(os2), Oc.add4.ok(e, h2e, at, Pk.lenn(os), hat, ho4), Equal.sym(Nat, Pk.lenn(os2), 4n+Pk.lenn(os), ln))
      +hbo3 = Equal.trans(Bool, Nat.is_lt(Nat.add(Ob.dd(p), Pk.lenn(os2)), Lk.Bd(e)), Nat.is_lt(Nat.add(Ob.dd(p), 4n+Pk.lenn(os)), Lk.Bd(e)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Ob.dd(p), z), Lk.Bd(e)), Pk.lenn(os2), 4n+Pk.lenn(os), ln), hbo2)
      +ih = sw.ok(p, d, hd, h2, rs, hl, e, he, h2e, os2, n, (ip + 4 : U32), (at + 4 : U32), cap, last, 4n+I, Oc.add4.ok(d, h2, ip, I, hI, hI4), hat2, hbi2, hbo3)
      +step = Equal.trans(D.Inf, D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last), D.stored_word((Arr.AR.toArr(Pk.packr(d, rs)), V), ip, n, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os2)), cap, (at + 4 : U32), last},
        Equal.cong(Array<U32> & U32, D.Inf, r => D.stored_word(r, ip, n, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last), Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), (Arr.AR.toArr(Pk.packr(d, rs)), V), el),
        Equal.trans(D.Inf, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, D.inf_word(Arr.AR.toArr(Pk.packr(e, os)), at, V), cap, (at + 4 : U32), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, W4)), cap, (at + 4 : U32), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os2)), cap, (at + 4 : U32), last},
          Equal.cong(Array<U32>, D.Inf, x => D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, x, cap, (at + 4 : U32), last}, D.inf_word(Arr.AR.toArr(Pk.packr(e, os)), at, V), Arr.AR.toArr(Pk.packr(e, W4)), ew),
          Equal.cong(List<&2, U32>, D.Inf, l => D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, l)), cap, (at + 4 : U32), last}, W4, os2, ec)))
      +es = Equal.cong(List<&2, U32>, D.Inf, l => D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posw(p, (ip + 4 : U32)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, l)), cap, posw(p, (at + 4 : U32)), last}, scp(Ob.dd(p), os2, rs, 4n+I), scp(Ob.dd(1n+p), os, rs, I), Equal.sym(List<&2, U32>, scp(Nat.add(4n, Ob.dd(p)), os, rs, I), scp(Ob.dd(p), os2, rs, Nat.add(4n, I)), scp.add(4n, Ob.dd(p), os, rs, I)))
      Equal.trans(D.Inf, D.stored_words(p, D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last)), D.stored_words(p, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os2)), cap, (at + 4 : U32), last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posw(p, (ip + 4 : U32)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(Ob.dd(1n+p), os, rs, I))), cap, posw(p, (at + 4 : U32)), last},
        Equal.cong(D.Inf, D.Inf, s => D.stored_words(p, s), D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os2)), cap, (at + 4 : U32), last}, step),
        Equal.trans(D.Inf, D.stored_words(p, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os2)), cap, (at + 4 : U32), last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posw(p, (ip + 4 : U32)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(Ob.dd(p), os2, rs, 4n+I))), cap, posw(p, (at + 4 : U32)), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posw(p, (ip + 4 : U32)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(Ob.dd(1n+p), os, rs, I))), cap, posw(p, (at + 4 : U32)), last}, ih, es))

# stored_copy: k bytes of input to output
def sc.ok(k: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, +n: U32, +ip: U32, +at: U32, +cap: U32, +last: Bool, +I: Nat, +hI: {U32.to_nat(ip) == I : Nat}, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hbi: {Nat.is_lt(Nat.add(k, I), Lk.Bd(d)) == True{} : Bool}, +hbo: {Nat.is_lt(Nat.add(k, Pk.lenn(os)), Lk.Bd(e)) == True{} : Bool}) -> {D.stored_copy(k, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last}) == D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posc(k, ip), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(k, os, rs, I))), cap, posc(k, at), last} : D.Inf}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +b = Pk.Sp(rs, I)
      +os2 : List<&2, U32> = Con{b, os}
      +hbi2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+I), Lk.Bd(d)), Nat.is_lt(1n+Nat.add(p, I), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(p, 1n+I), 1n+Nat.add(p, I), Arr.C4.Nat.add_succ(p, I)), hbi)
      +hbo2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+Pk.lenn(os)), Lk.Bd(e)), Nat.is_lt(1n+Nat.add(p, Pk.lenn(os)), Lk.Bd(e)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(e)), Nat.add(p, 1n+Pk.lenn(os)), 1n+Nat.add(p, Pk.lenn(os)), Arr.C4.Nat.add_succ(p, Pk.lenn(os))), hbo)
      +hI1 = Nt.lt.addr(p, 1n+I, Lk.Bd(d), hbi2)
      +ho1 = Nt.lt.addr(p, 1n+Pk.lenn(os), Lk.Bd(e), hbo2)
      +T = Pk.packr(d, rs)
      +eb = Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(T), ip), (Arr.AR.toArr(T), Pk.M.byte(d, T, I)), (Arr.AR.toArr(T), b), Lk.bt(d, hd, T, Pk.packr.perf(d, rs), ip, I, hI, Pk.lt.pred(I, Lk.Bd(d), hI1)),
        Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(T), z), Pk.M.byte(d, T, I), b, Pk.Read(d, rs, I, Pk.q4.lt(I, Arr.AR.P2(d), Pk.lt.pred(I, Lk.Bd(d), hI1)), hl)))
      +step = Equal.trans(D.Inf, D.stored_put(Words.byte_at(Arr.AR.toArr(T), ip), ip, n, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last), D.stored_put((Arr.AR.toArr(T), b), ip, n, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last), D.Inf{D.Br{Arr.AR.toArr(T), (ip + 1 : U32), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os2)), cap, (at + 1 : U32), last},
        Equal.cong(Array<U32> & U32, D.Inf, r => D.stored_put(r, ip, n, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last), Words.byte_at(Arr.AR.toArr(T), ip), (Arr.AR.toArr(T), b), eb),
        Equal.cong(Array<U32>, D.Inf, x => D.Inf{D.Br{Arr.AR.toArr(T), (ip + 1 : U32), n, 0, 0}, x, cap, (at + 1 : U32), last}, D.inf_put(Arr.AR.toArr(Pk.packr(e, os)), at, b), Arr.AR.toArr(Pk.packr(e, os2)), Ob.app.ok(e, he, os, at, b, hat, Pk.lt.pred(Pk.lenn(os), Lk.Bd(e), ho1), Rd.Sp.hi(rs, I))))
      +ih = sc.ok(p, d, hd, h2, rs, hl, e, he, h2e, os2, n, (ip + 1 : U32), (at + 1 : U32), cap, last, 1n+I, Lk.succ.ok(d, h2, ip, I, hI, hI1), Lk.succ.ok(e, h2e, at, Pk.lenn(os), hat, ho1), hbi2, hbo2)
      Equal.trans(D.Inf, D.stored_copy(p, D.stored_put(Words.byte_at(Arr.AR.toArr(T), ip), ip, n, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last)), D.stored_copy(p, D.Inf{D.Br{Arr.AR.toArr(T), (ip + 1 : U32), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os2)), cap, (at + 1 : U32), last}), D.Inf{D.Br{Arr.AR.toArr(T), posc(p, (ip + 1 : U32)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(p, os2, rs, 1n+I))), cap, posc(p, (at + 1 : U32)), last},
        Equal.cong(D.Inf, D.Inf, s => D.stored_copy(p, s), D.stored_put(Words.byte_at(Arr.AR.toArr(T), ip), ip, n, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last), D.Inf{D.Br{Arr.AR.toArr(T), (ip + 1 : U32), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os2)), cap, (at + 1 : U32), last}, step),
        ih)

def posw.nat(m: Nat, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +p: U32, +P: Nat, +hP: {U32.to_nat(p) == P : Nat}, +hb: {Nat.is_lt(Nat.add(Ob.dd(m), P), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(posw(m, p)) == Nat.add(Ob.dd(m), P) : Nat}:
  match m:
    case 0n:
      hP
    case 1n+(+j):
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Ob.dd(j), 4n+P), Lk.Bd(d)), Nat.is_lt(4n+Nat.add(Ob.dd(j), P), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(Ob.dd(j), 4n+P), 4n+Nat.add(Ob.dd(j), P), Oc.add4s(Ob.dd(j), P)), hb)
      Equal.trans(Nat, U32.to_nat(posw(j, (p + 4 : U32))), Nat.add(Ob.dd(j), 4n+P), 4n+Nat.add(Ob.dd(j), P), posw.nat(j, d, h2, (p + 4 : U32), 4n+P, Oc.add4.ok(d, h2, p, P, hP, Nt.lt.addr(Ob.dd(j), 4n+P, Lk.Bd(d), hb2)), hb2), Oc.add4s(Ob.dd(j), P))

def posc.nat(k: Nat, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +p: U32, +P: Nat, +hP: {U32.to_nat(p) == P : Nat}, +hb: {Nat.is_lt(Nat.add(k, P), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(posc(k, p)) == Nat.add(k, P) : Nat}:
  match k:
    case 0n:
      hP
    case 1n+(+j):
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(j, 1n+P), Lk.Bd(d)), Nat.is_lt(1n+Nat.add(j, P), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(j, 1n+P), 1n+Nat.add(j, P), Arr.C4.Nat.add_succ(j, P)), hb)
      Equal.trans(Nat, U32.to_nat(posc(j, (p + 1 : U32))), Nat.add(j, 1n+P), 1n+Nat.add(j, P), posc.nat(j, d, h2, (p + 1 : U32), 1n+P, Lk.succ.ok(d, h2, p, P, hP, Nt.lt.addr(j, 1n+P, Lk.Bd(d), hb2)), hb2), Arr.C4.Nat.add_succ(j, P))

# len = 4 (len >> 2) + (len & 3)
def lenE(+len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}) -> {Nat.add(Ob.dd(U32.to_nat(U32.shrn(len, 2n))), U32.to_nat(U32.and(len, 3))) == L : Nat}:
  +nw = U32.to_nat(U32.shrn(len, 2n))
  +k = U32.to_nat(U32.and(len, 3))
  +hnw = Equal.trans(Nat, nw, Pk.q4(U32.to_nat(len)), Pk.q4(L), Pk.idx.q(len), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(len), L, hL))
  +hk = Equal.trans(Nat, k, U32.to_nat(Pk.c4(Pk.r4(U32.to_nat(len)))), Pk.r4(L), Equal.cong(U32, Nat, x => U32.to_nat(x), U32.and(len, 3), Pk.c4(Pk.r4(U32.to_nat(len))), Pk.idx.r(len)),
    Equal.trans(Nat, U32.to_nat(Pk.c4(Pk.r4(U32.to_nat(len)))), Pk.r4(U32.to_nat(len)), Pk.r4(L), Oc.c4.nat(Pk.r4(U32.to_nat(len)), Pk.r4.lt(U32.to_nat(len))), Equal.cong(Nat, Nat, z => Pk.r4(z), U32.to_nat(len), L, hL)))
  Equal.trans(Nat, Nat.add(Ob.dd(nw), k), Nat.add(Ob.dd(Pk.q4(L)), Pk.r4(L)), L,
    Equal.trans(Nat, Nat.add(Ob.dd(nw), k), Nat.add(Ob.dd(Pk.q4(L)), k), Nat.add(Ob.dd(Pk.q4(L)), Pk.r4(L)), Equal.cong(Nat, Nat, z => Nat.add(Ob.dd(z), k), nw, Pk.q4(L), hnw), Equal.cong(Nat, Nat, z => Nat.add(Ob.dd(Pk.q4(L)), z), k, Pk.r4(L), hk)),
    Equal.trans(Nat, Nat.add(Ob.dd(Pk.q4(L)), Pk.r4(L)), Nat.add(Pk.r4(L), Ob.dd(Pk.q4(L))), L, Arr.C4.Nat.add_comm(Ob.dd(Pk.q4(L)), Pk.r4(L)), Equal.sym(Nat, L, Nat.add(Pk.r4(L), Ob.dd(Pk.q4(L))), Ob.dec4(L))))

def bnd.split(+a: Nat, +k: Nat, +L: Nat, +X: Nat, +B: Nat, +E: {Nat.add(a, k) == L : Nat}, +h: {Nat.is_lt(Nat.add(L, X), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(k, Nat.add(a, X)), B) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(k, Nat.add(a, X)), B), Nat.is_lt(Nat.add(L, X), B), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.add(k, Nat.add(a, X)), Nat.add(L, X), Equal.trans(Nat, Nat.add(k, Nat.add(a, X)), Nat.add(Nat.add(a, k), X), Nat.add(L, X), Equal.sym(Nat, Nat.add(Nat.add(a, k), X), Nat.add(k, Nat.add(a, X)), Oc.add.swap(a, k, X)), Equal.cong(Nat, Nat, z => Nat.add(z, X), Nat.add(a, k), L, E))), h)

# the block's bytes: the words, then the bytes left
def tail.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, +n: U32, +ip: U32, +at: U32, +cap: U32, +last: Bool, +len: U32, +L: Nat, +I: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hI: {U32.to_nat(ip) == I : Nat}, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hbi: {Nat.is_lt(Nat.add(L, I), Lk.Bd(d)) == True{} : Bool}, +hbo: {Nat.is_lt(Nat.add(L, Pk.lenn(os)), Lk.Bd(e)) == True{} : Bool}) -> {D.stored_tail(D.stored_words(U32.to_nat(U32.shrn(len, 2n)), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last}), len) == D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posc(U32.to_nat(U32.and(len, 3)), posw(U32.to_nat(U32.shrn(len, 2n)), ip)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(L, os, rs, I))), cap, posc(U32.to_nat(U32.and(len, 3)), posw(U32.to_nat(U32.shrn(len, 2n)), at)), last} : D.Inf}:
  +nw = U32.to_nat(U32.shrn(len, 2n))
  +k = U32.to_nat(U32.and(len, 3))
  +E = lenE(len, L, hL)
  +bi = bnd.split(Ob.dd(nw), k, L, I, Lk.Bd(d), E, hbi)
  +bo = bnd.split(Ob.dd(nw), k, L, Pk.lenn(os), Lk.Bd(e), E, hbo)
  +hbw = Nt.lt.addr(k, Nat.add(Ob.dd(nw), I), Lk.Bd(d), bi)
  +hbwo = Nt.lt.addr(k, Nat.add(Ob.dd(nw), Pk.lenn(os)), Lk.Bd(e), bo)
  +os1 = scp(Ob.dd(nw), os, rs, I)
  +ln1 = lenn.scp(Ob.dd(nw), os, rs, I)
  +hat1 = Equal.trans(Nat, U32.to_nat(posw(nw, at)), Nat.add(Ob.dd(nw), Pk.lenn(os)), Pk.lenn(os1), posw.nat(nw, e, h2e, at, Pk.lenn(os), hat, hbwo), Equal.sym(Nat, Pk.lenn(os1), Nat.add(Ob.dd(nw), Pk.lenn(os)), ln1))
  +bo1 = Equal.trans(Bool, Nat.is_lt(Nat.add(k, Pk.lenn(os1)), Lk.Bd(e)), Nat.is_lt(Nat.add(k, Nat.add(Ob.dd(nw), Pk.lenn(os))), Lk.Bd(e)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(k, z), Lk.Bd(e)), Pk.lenn(os1), Nat.add(Ob.dd(nw), Pk.lenn(os)), ln1), bo)
  +ew = sw.ok(nw, d, hd, h2, rs, hl, e, he, h2e, os, n, ip, at, cap, last, I, hI, hat, hbw, hbwo)
  +ec = sc.ok(k, d, hd, h2, rs, hl, e, he, h2e, os1, n, posw(nw, ip), posw(nw, at), cap, last, Nat.add(Ob.dd(nw), I), posw.nat(nw, d, h2, ip, I, hI, hbw), hat1, bi, bo1)
  +el = Equal.trans(List<&2, U32>, scp(k, os1, rs, Nat.add(Ob.dd(nw), I)), scp(Nat.add(Ob.dd(nw), k), os, rs, I), scp(L, os, rs, I), Equal.sym(List<&2, U32>, scp(Nat.add(Ob.dd(nw), k), os, rs, I), scp(k, os1, rs, Nat.add(Ob.dd(nw), I)), scp.add(Ob.dd(nw), k, os, rs, I)), Equal.cong(Nat, List<&2, U32>, z => scp(z, os, rs, I), Nat.add(Ob.dd(nw), k), L, E))
  Equal.trans(D.Inf, D.stored_copy(k, D.stored_words(nw, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last})), D.stored_copy(k, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posw(nw, ip), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os1)), cap, posw(nw, at), last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posc(k, posw(nw, ip)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(L, os, rs, I))), cap, posc(k, posw(nw, at)), last},
    Equal.cong(D.Inf, D.Inf, s => D.stored_copy(k, s), D.stored_words(nw, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posw(nw, ip), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os1)), cap, posw(nw, at), last}, ew),
    Equal.trans(D.Inf, D.stored_copy(k, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posw(nw, ip), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os1)), cap, posw(nw, at), last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posc(k, posw(nw, ip)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(k, os1, rs, Nat.add(Ob.dd(nw), I)))), cap, posc(k, posw(nw, at)), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posc(k, posw(nw, ip)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(L, os, rs, I))), cap, posc(k, posw(nw, at)), last}, ec,
      Equal.cong(List<&2, U32>, D.Inf, l => D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posc(k, posw(nw, ip)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, l)), cap, posc(k, posw(nw, at)), last}, scp(k, os1, rs, Nat.add(Ob.dd(nw), I)), scp(L, os, rs, I), el)))

# Zero
# ----

def dz(+y: Nat, +h: {Nat.double(y) == 0n : Nat}) -> {y == 0n : Nat}:
  match y:
    case 0n:
      {==}
    case 1n+(+z):
      Arr.C1.Bool.clash.ft({1n+z == 0n : Nat}, Equal.cong(Nat, Bool, w => Nat.is_eq(w, 0n), Nat.double(1n+z), 0n, h))

def vz(+l: List<&2, Bool>, +h: {S.val(l) == 0n : Nat}) -> {l == S.zeros(S.blen(l)) : List<&2, Bool>}:
  match l:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      match b:
        case False{}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, x => Con{False{}, x}, t, S.zeros(S.blen(t)), vz(t, dz(S.val(t), h)))
        case True{}:
          Arr.C1.Bool.clash.ft({Con{True{}, t} == S.zeros(S.blen(Con{True{}, t})) : List<&2, Bool>}, Equal.cong(Nat, Bool, w => Nat.is_eq(w, 0n), 1n+Nat.double(S.val(t)), 0n, h))

# a U32 counting zero is zero
def tz(+x: U32, +h: {U32.to_nat(x) == 0n : Nat}) -> {x == 0 : U32}:
  +B = S.bitsn(32n, x)
  +hv = Equal.trans(Nat, S.val(B), U32.to_nat(x), 0n, RB.val.u32(x), h)
  +eb = Equal.trans(List<&2, Bool>, B, S.zeros(S.blen(B)), S.bitsn(32n, 0), vz(B, hv),
    Equal.trans(List<&2, Bool>, S.zeros(S.blen(B)), S.zeros(32n), S.bitsn(32n, 0), Equal.cong(Nat, List<&2, Bool>, k => S.zeros(k), S.blen(B), 32n, RB.bits.len(32n, x)), Equal.sym(List<&2, Bool>, S.bitsn(32n, 0), S.zeros(32n), RB.bits0(32n))))
  RB.inj32(x, 0, eb)

# after aligning (8 q bits left) and reading 16 bits twice nothing is left
def z3(+q: Nat, +h: {Nat.is_lt(Nat.mul(q, 8n), 33n) == True{} : Bool}) -> {Nat.sub(Rd.clx(4n, 16n, Nat.sub(Rd.clx(4n, 16n, Nat.mul(q, 8n)), 16n)), 16n) == 0n : Nat}:
  match q:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n+(+x):
      Arr.C1.Bool.clash.ft({Nat.sub(Rd.clx(4n, 16n, Nat.sub(Rd.clx(4n, 16n, Nat.mul(5n+x, 8n)), 16n)), 16n) == 0n : Nat}, h)

# The stored block
# ----------------

# the bytes from P to E
def seg2(+rs: List<&2, U32>, +E: Nat, +P: Nat) -> List<&2, U32>:
  Rd.seg(Nat.sub(E, P), rs, P)

# From a reader (pos, buf, cnt) at (P, C): align (r = cnt % 8 bits go),
# LEN and NLEN (16 bits each) leave (P3, C3 = 0), then LEN bytes move.

def mC1(+cnt: U32, +C: Nat) -> Nat:
  Nat.sub(C, U32.to_nat(U32.mod(cnt, 8)))

def o1(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat) -> Rd.MB:
  Rd.mlx(4n, rs, 16n, pos, U32.shrn(buf, U32.to_nat(U32.mod(cnt, 8))), (cnt - U32.mod(cnt, 8) : U32), P, mC1(cnt, C))

def o2(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat) -> Rd.MB:
  +a = o1(rs, pos, buf, cnt, P, C)
  Rd.mlx(4n, rs, 16n, Rd.mpos(a), U32.shrn(Rd.mbuf(a), 16n), (Rd.mcnt(a) - U32.from_nat(16n) : U32), Rd.mP(a), Nat.sub(Rd.mC(a), 16n))

# LEN as read
def slen(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat) -> U32:
  U32.and(Rd.mbuf(o1(rs, pos, buf, cnt, P, C)), Rd.mask(16n))

# nothing is left in the buffer after LEN and NLEN
def st.c3(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}) -> {Nat.sub(Rd.mC(o2(rs, pos, buf, cnt, P, C)), 16n) == 0n : Nat}:
  +a = o1(rs, pos, buf, cnt, P, C)
  +C1 = mC1(cnt, C)
  +C2 = Nat.sub(Rd.mC(a), 16n)
  +q = U32.to_nat(U32.div(cnt, 8))
  +e1 = Rd.al.bytes(cnt, C, hC)
  +hq = Equal.trans(Bool, Nat.is_lt(Nat.mul(q, 8n), 33n), Nat.is_lt(C1, 33n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 33n), Nat.mul(q, 8n), C1, Equal.sym(Nat, C1, Nat.mul(q, 8n), e1)), Rd.sub.lt(C, U32.to_nat(U32.mod(cnt, 8)), 33n, hC33))
  +m1 = Rd.mC.clx(4n, rs, 16n, pos, U32.shrn(buf, U32.to_nat(U32.mod(cnt, 8))), (cnt - U32.mod(cnt, 8) : U32), P, C1, Nat.is_lt(C1, 16n), {==})
  +m2 = Rd.mC.clx(4n, rs, 16n, Rd.mpos(a), U32.shrn(Rd.mbuf(a), 16n), (Rd.mcnt(a) - U32.from_nat(16n) : U32), Rd.mP(a), C2, Nat.is_lt(C2, 16n), {==})
  +e2 = Equal.trans(Nat, C2, Nat.sub(Rd.clx(4n, 16n, C1), 16n), Nat.sub(Rd.clx(4n, 16n, Nat.mul(q, 8n)), 16n), Equal.cong(Nat, Nat, z => Nat.sub(z, 16n), Rd.mC(a), Rd.clx(4n, 16n, C1), m1), Equal.cong(Nat, Nat, z => Nat.sub(Rd.clx(4n, 16n, z), 16n), C1, Nat.mul(q, 8n), e1))
  Equal.trans(Nat, Nat.sub(Rd.mC(o2(rs, pos, buf, cnt, P, C)), 16n), Nat.sub(Rd.clx(4n, 16n, C2), 16n), 0n, Equal.cong(Nat, Nat, z => Nat.sub(z, 16n), Rd.mC(o2(rs, pos, buf, cnt, P, C)), Rd.clx(4n, 16n, C2), m2),
    Equal.trans(Nat, Nat.sub(Rd.clx(4n, 16n, C2), 16n), Nat.sub(Rd.clx(4n, 16n, Nat.sub(Rd.clx(4n, 16n, Nat.mul(q, 8n)), 16n)), 16n), 0n, Equal.cong(Nat, Nat, z => Nat.sub(Rd.clx(4n, 16n, z), 16n), C2, Nat.sub(Rd.clx(4n, 16n, Nat.mul(q, 8n)), 16n), e2), z3(q, hq)))

def st.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +at: U32, +cap: U32, +last: Bool, +E: Nat, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hz: {U32.shrn(buf, C) == 0 : U32}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hb1: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}, +hE1: {Nat.is_lt(Nat.add(4n, P), 1n+E) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(4n, Rd.mP(o1(rs, pos, buf, cnt, P, C))), Lk.Bd(d)) == True{} : Bool}, +hE2: {Nat.is_lt(Nat.add(4n, Rd.mP(o1(rs, pos, buf, cnt, P, C))), 1n+E) == True{} : Bool}, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hbi: {Nat.is_lt(Nat.add(U32.to_nat(slen(rs, pos, buf, cnt, P, C)), Rd.mP(o2(rs, pos, buf, cnt, P, C))), Lk.Bd(d)) == True{} : Bool}, +hbo: {Nat.is_lt(Nat.add(U32.to_nat(slen(rs, pos, buf, cnt, P, C)), Pk.lenn(os)), Lk.Bd(e)) == True{} : Bool}) -> {D.stored_block(D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last}) == D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posc(U32.to_nat(U32.and(slen(rs, pos, buf, cnt, P, C), 3)), posw(U32.to_nat(U32.shrn(slen(rs, pos, buf, cnt, P, C), 2n)), Rd.mpos(o2(rs, pos, buf, cnt, P, C)))), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(U32.to_nat(slen(rs, pos, buf, cnt, P, C)), os, rs, Rd.mP(o2(rs, pos, buf, cnt, P, C))))), cap, posc(U32.to_nat(U32.and(slen(rs, pos, buf, cnt, P, C), 3)), posw(U32.to_nat(U32.shrn(slen(rs, pos, buf, cnt, P, C), 2n)), at)), last} : D.Inf}:
  +r = U32.to_nat(U32.mod(cnt, 8))
  +buf1 = U32.shrn(buf, r)
  +cnt1 = (cnt - U32.mod(cnt, 8) : U32)
  +C1 = mC1(cnt, C)
  +a = o1(rs, pos, buf, cnt, P, C)
  +b = o2(rs, pos, buf, cnt, P, C)
  +buf2 = U32.shrn(Rd.mbuf(a), 16n)
  +cnt2 = (Rd.mcnt(a) - U32.from_nat(16n) : U32)
  +P2 = Rd.mP(a)
  +C2 = Nat.sub(Rd.mC(a), 16n)
  +lenv = slen(rs, pos, buf, cnt, P, C)
  +nlen = U32.and(Rd.mbuf(b), Rd.mask(16n))
  +L = U32.to_nat(lenv)
  +nw = U32.to_nat(U32.shrn(lenv, 2n))
  +k = U32.to_nat(U32.and(lenv, 3))
  +hC1 = Rd.al.cnt(cnt, C, hC)
  +hC1_33 = Rd.sub.lt(C, r, 33n, hC33)
  +hz1 = Rd.al.hz(cnt, buf, C, hC, hz)
  +hP2 = Rd.rbx.pos(d, h2, rs, pos, buf1, cnt1, 16n, P, C1, hP, hC1, hC1_33, {==}, hb1)
  +hC2 = Rd.rbx.cnt(d, h2, rs, pos, buf1, cnt1, 16n, P, C1, hP, hC1, hC1_33, {==}, hb1)
  +hC2_33 = Rd.rbx.c33(rs, pos, buf1, cnt1, 16n, P, C1, hC1_33, {==})
  +hz2 = Rd.rbx.hz(rs, E, pos, buf1, cnt1, 16n, P, C1, hz1, {==}, hE1)
  +hz3 = Rd.rbx.hz(rs, E, Rd.mpos(a), buf2, cnt2, 16n, P2, C2, hz2, {==}, hE2)
  +c3 = st.c3(rs, pos, buf, cnt, P, C, hC, hC33)
  +hP3 = Rd.rbx.pos(d, h2, rs, Rd.mpos(a), buf2, cnt2, 16n, P2, C2, hP2, hC2, hC2_33, {==}, hb2)
  +eb3 = Equal.trans(U32, U32.shrn(Rd.mbuf(b), 16n), U32.shrn(U32.shrn(Rd.mbuf(b), 16n), Nat.sub(Rd.mC(b), 16n)), 0,
    Equal.cong(Nat, U32, z => U32.shrn(U32.shrn(Rd.mbuf(b), 16n), z), 0n, Nat.sub(Rd.mC(b), 16n), Equal.sym(Nat, Nat.sub(Rd.mC(b), 16n), 0n, c3)), hz3)
  +ec3 = tz((Rd.mcnt(b) - U32.from_nat(16n) : U32), Equal.trans(Nat, U32.to_nat((Rd.mcnt(b) - U32.from_nat(16n) : U32)), Nat.sub(Rd.mC(b), 16n), 0n, Rd.rbx.cnt(d, h2, rs, Rd.mpos(a), buf2, cnt2, 16n, P2, C2, hP2, hC2, hC2_33, {==}, hb2), c3))
  +e1 = Rd.bitsx.ok(d, hd, h2, rs, hl, n, hn, pos, buf1, cnt1, 16n, P, C1, hP, hC1, {==}, hb1)
  +e2 = Rd.bitsx.ok(d, hd, h2, rs, hl, n, hn, Rd.mpos(a), buf2, cnt2, 16n, P2, C2, hP2, hC2, {==}, hb2)
  +e3 = Equal.trans(D.Br, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, U32.shrn(Rd.mbuf(b), 16n), (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, 0, (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, 0, 0},
    Equal.cong(U32, D.Br, x => D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, x, (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, U32.shrn(Rd.mbuf(b), 16n), 0, eb3),
    Equal.cong(U32, D.Br, x => D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, 0, x}, (Rd.mcnt(b) - U32.from_nat(16n) : U32), 0, ec3))
  +e4 = tail.ok(d, hd, h2, rs, hl, e, he, h2e, os, n, Rd.mpos(b), at, cap, last, lenv, L, Rd.mP(b), {==}, hP3, hat, hbi, hbo)
  Equal.trans(D.Inf, D.stored_len(D.br_bitsx(16n, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf1, cnt1}), Arr.AR.toArr(Pk.packr(e, os)), cap, at, last), D.stored_len((D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(a), n, buf2, cnt2}, lenv), Arr.AR.toArr(Pk.packr(e, os)), cap, at, last), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posc(k, posw(nw, Rd.mpos(b))), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(L, os, rs, Rd.mP(b)))), cap, posc(k, posw(nw, at)), last},
    Equal.cong(D.Br & U32, D.Inf, x => D.stored_len(x, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last), D.br_bitsx(16n, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf1, cnt1}), (D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(a), n, buf2, cnt2}, lenv), e1),
    Equal.trans(D.Inf, D.stored_nlen(D.br_bitsx(16n, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(a), n, buf2, cnt2}), Arr.AR.toArr(Pk.packr(e, os)), cap, at, lenv, last), D.stored_nlen((D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, U32.shrn(Rd.mbuf(b), 16n), (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, nlen), Arr.AR.toArr(Pk.packr(e, os)), cap, at, lenv, last), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posc(k, posw(nw, Rd.mpos(b))), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(L, os, rs, Rd.mP(b)))), cap, posc(k, posw(nw, at)), last},
      Equal.cong(D.Br & U32, D.Inf, x => D.stored_nlen(x, Arr.AR.toArr(Pk.packr(e, os)), cap, at, lenv, last), D.br_bitsx(16n, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(a), n, buf2, cnt2}), (D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, U32.shrn(Rd.mbuf(b), 16n), (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, nlen), e2),
      Equal.trans(D.Inf, D.stored_tail(D.stored_words(nw, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, U32.shrn(Rd.mbuf(b), 16n), (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last}), lenv), D.stored_tail(D.stored_words(nw, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last}), lenv), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), posc(k, posw(nw, Rd.mpos(b))), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, scp(L, os, rs, Rd.mP(b)))), cap, posc(k, posw(nw, at)), last},
        Equal.cong(D.Br, D.Inf, br => D.stored_tail(D.stored_words(nw, D.Inf{br, Arr.AR.toArr(Pk.packr(e, os)), cap, at, last}), lenv), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, U32.shrn(Rd.mbuf(b), 16n), (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, 0, 0}, e3),
        e4)))

# the bits the stored block consumes: the alignment, LEN, NLEN; then bytes
def st.view(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +E: Nat, +P: Nat, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}, +hz: {U32.shrn(buf, C) == 0 : U32}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hE1: {Nat.is_lt(Nat.add(4n, P), 1n+E) == True{} : Bool}, +hE2: {Nat.is_lt(Nat.add(4n, Rd.mP(o1(rs, pos, buf, cnt, P, C))), 1n+E) == True{} : Bool}) -> {Rd.VW(rs, E, P, C, buf) == S.app(S.bitsn(U32.to_nat(U32.mod(cnt, 8)), buf), S.app(S.bitsn(16n, Rd.mbuf(o1(rs, pos, buf, cnt, P, C))), S.app(S.bitsn(16n, Rd.mbuf(o2(rs, pos, buf, cnt, P, C))), S.bbits(seg2(rs, E, Rd.mP(o2(rs, pos, buf, cnt, P, C))))))) : List<&2, Bool>}:
  +r = U32.to_nat(U32.mod(cnt, 8))
  +buf1 = U32.shrn(buf, r)
  +cnt1 = (cnt - U32.mod(cnt, 8) : U32)
  +C1 = mC1(cnt, C)
  +a = o1(rs, pos, buf, cnt, P, C)
  +b = o2(rs, pos, buf, cnt, P, C)
  +buf2 = U32.shrn(Rd.mbuf(a), 16n)
  +cnt2 = (Rd.mcnt(a) - U32.from_nat(16n) : U32)
  +P2 = Rd.mP(a)
  +C2 = Nat.sub(Rd.mC(a), 16n)
  +hz1 = Rd.al.hz(cnt, buf, C, hC, hz)
  +hz2 = Rd.rbx.hz(rs, E, pos, buf1, cnt1, 16n, P, C1, hz1, {==}, hE1)
  +v1 = Rd.al.view(rs, E, P, cnt, buf, C, hC)
  +v2 = Rd.rbx.view(rs, E, pos, buf1, cnt1, 16n, P, C1, hz1, {==}, hE1)
  +v3 = Rd.rbx.view(rs, E, Rd.mpos(a), buf2, cnt2, 16n, P2, C2, hz2, {==}, hE2)
  +v4 = Equal.cong(Nat, List<&2, Bool>, z => Rd.VW(rs, E, Rd.mP(b), z, U32.shrn(Rd.mbuf(b), 16n)), Nat.sub(Rd.mC(b), 16n), 0n, st.c3(rs, pos, buf, cnt, P, C, hC, hC33))
  +X = S.bitsn(r, buf)
  +Y = S.bitsn(16n, Rd.mbuf(a))
  +W = S.bitsn(16n, Rd.mbuf(b))
  +R = S.bbits(seg2(rs, E, Rd.mP(b)))
  Equal.trans(List<&2, Bool>, Rd.VW(rs, E, P, C, buf), S.app(X, Rd.VW(rs, E, P, C1, buf1)), S.app(X, S.app(Y, S.app(W, R))), v1,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(X, l), Rd.VW(rs, E, P, C1, buf1), S.app(Y, S.app(W, R)),
      Equal.trans(List<&2, Bool>, Rd.VW(rs, E, P, C1, buf1), S.app(Y, Rd.VW(rs, E, P2, C2, buf2)), S.app(Y, S.app(W, R)), v2,
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(Y, l), Rd.VW(rs, E, P2, C2, buf2), S.app(W, R),
          Equal.trans(List<&2, Bool>, Rd.VW(rs, E, P2, C2, buf2), S.app(W, Rd.VW(rs, E, Rd.mP(b), Nat.sub(Rd.mC(b), 16n), U32.shrn(Rd.mbuf(b), 16n))), S.app(W, R), v3,
            Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(W, l), Rd.VW(rs, E, Rd.mP(b), Nat.sub(Rd.mC(b), 16n), U32.shrn(Rd.mbuf(b), 16n)), R, v4))))))

# LEN's value is the value of its 16 bits
def st.len(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat) -> {U32.to_nat(slen(rs, pos, buf, cnt, P, C)) == S.val(S.bitsn(16n, Rd.mbuf(o1(rs, pos, buf, cnt, P, C)))) : Nat}:
  Rd.rbx.val(rs, pos, U32.shrn(buf, U32.to_nat(U32.mod(cnt, 8))), (cnt - U32.mod(cnt, 8) : U32), 16n, P, mC1(cnt, C), {==})

# where the reader and the output end
def st.end(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +p: U32, +P: Nat, +hP: {U32.to_nat(p) == P : Nat}, +hb: {Nat.is_lt(Nat.add(L, P), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(posc(U32.to_nat(U32.and(len, 3)), posw(U32.to_nat(U32.shrn(len, 2n)), p))) == Nat.add(L, P) : Nat}:
  +nw = U32.to_nat(U32.shrn(len, 2n))
  +k = U32.to_nat(U32.and(len, 3))
  +E = lenE(len, L, hL)
  +bi = bnd.split(Ob.dd(nw), k, L, P, Lk.Bd(d), E, hb)
  +hbw = Nt.lt.addr(k, Nat.add(Ob.dd(nw), P), Lk.Bd(d), bi)
  Equal.trans(Nat, U32.to_nat(posc(k, posw(nw, p))), Nat.add(k, Nat.add(Ob.dd(nw), P)), Nat.add(L, P), posc.nat(k, d, h2, posw(nw, p), Nat.add(Ob.dd(nw), P), posw.nat(nw, d, h2, p, P, hP, hbw), bi),
    Equal.trans(Nat, Nat.add(k, Nat.add(Ob.dd(nw), P)), Nat.add(Nat.add(Ob.dd(nw), k), P), Nat.add(L, P), Equal.sym(Nat, Nat.add(Nat.add(Ob.dd(nw), k), P), Nat.add(k, Nat.add(Ob.dd(nw), P)), Oc.add.swap(Ob.dd(nw), k, P)), Equal.cong(Nat, Nat, z => Nat.add(z, P), Nat.add(Ob.dd(nw), k), L, E)))
