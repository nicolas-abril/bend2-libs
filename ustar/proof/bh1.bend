# head_len, SPEC's side: every bsdtar header block is 512 bytes (BLKL),
# so the 'x' block (XBL) and the member's block (MBL) are; bsd_head with
# records R is 512 + |R| + pad512(|R|) + 512 bytes (HDL). The numeric
# fields' lengths: odig/bek write k bytes (ODL, BKL), f_id 8 (FIDL),
# f_ids 8, f_size 12, f_mtime 12, f_mtimes 12; a field of n bytes is n
# bytes (FNL).
import Base
import ../SPEC.bend as U
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

# lists
# -----

def LAPP(X: List<&2, U32>, +Y: List<&2, U32>) -> {LEN(List.append(&2, U32, X, Y)) == Nat.add(LEN(X), LEN(Y)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case h <> +t:
      Equal.cong(Nat, Nat, z => 1n+z, LEN(List.append(&2, U32, t, Y)), Nat.add(LEN(t), LEN(Y)), LAPP(t, Y))

def AL(+a: List<&2, U32>, +b: List<&2, U32>, +ka: Nat, +kb: Nat, +ea: {LEN(a) == ka : Nat}, +eb: {LEN(b) == kb : Nat}) -> {LEN(List.append(&2, U32, a, b)) == Nat.add(ka, kb) : Nat}:
  Equal.trans(Nat, LEN(List.append(&2, U32, a, b)), Nat.add(LEN(a), LEN(b)), Nat.add(ka, kb), LAPP(a, b),
    Equal.trans(Nat, Nat.add(LEN(a), LEN(b)), Nat.add(ka, LEN(b)), Nat.add(ka, kb), Equal.cong(Nat, Nat, z => Nat.add(z, LEN(b)), LEN(a), ka, ea), Equal.cong(Nat, Nat, z => Nat.add(ka, z), LEN(b), kb, eb)))

def RPL(n: Nat, +c: U32) -> {LEN(List.replicate(U32, n, c)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, LEN(List.replicate(U32, p, c)), p, RPL(p, c))

def DRL(X: List<&2, U32>, K: Nat) -> {LEN(List.drop(&2, U32, X, K)) == Nat.sub(LEN(X), K) : Nat}:
  match X K:
    case Nil{} k:
      {==}
    case h <> t 0n:
      {==}
    case h <> t 1n+p:
      DRL(t, p)

def TKL(X: List<&2, U32>, n: Nat, h: {Nat.is_lt(n, 1n+LEN(X)) == True{} : Bool}) -> {LEN(List.take(&2, U32, X, n)) == n : Nat}:
  match X n:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+(+p):
      Nt.lt0.no({LEN(List.take(&2, U32, [], 1n+p)) == 1n+p : Nat}, p, h)
    case +b <> +t 0n:
      {==}
    case +b <> +t 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, LEN(List.take(&2, U32, t, p)), p, TKL(t, p, h))

def FNL(s: List<&2, U32>, n: Nat) -> {LEN(U.fieldn(n, s)) == n : Nat}:
  match s n:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+(+p):
      RPL(1n+p, 0)
    case c <> t 0n:
      {==}
    case c <> +t 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, LEN(U.fieldn(p, t)), p, FNL(t, p))

def CML(bs: List<&2, U32>) -> {LEN(U.cmpl(bs)) == LEN(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case b <> +t:
      Equal.cong(Nat, Nat, z => 1n+z, LEN(U.cmpl(t)), LEN(t), CML(t))

# numbers
# -------

def ODL(k: Nat, +v: Nat, +t: List<&2, U32>) -> {LEN(U.odig(k, v, t)) == Nat.add(k, LEN(t)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +d = (48 + U32.from_nat(Nat.mod(v, 8n)) : U32)
      Equal.trans(Nat, LEN(U.odig(p, Nat.div(v, 8n), d <> t)), Nat.add(p, 1n+LEN(t)), 1n+Nat.add(p, LEN(t)), ODL(p, Nat.div(v, 8n), d <> t), Arr.C4.Nat.add_succ(p, LEN(t)))

def BKL(k: Nat, +v: Nat, +t: List<&2, U32>) -> {LEN(U.bek(k, v, t)) == Nat.add(k, LEN(t)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +d = U32.from_nat(Nat.mod(v, 256n))
      Equal.trans(Nat, LEN(U.bek(p, Nat.div(v, 256n), d <> t)), Nat.add(p, 1n+LEN(t)), 1n+Nat.add(p, LEN(t)), BKL(p, Nat.div(v, 256n), d <> t), Arr.C4.Nat.add_succ(p, LEN(t)))

def FIDI(c6: Bool, c7: Bool, c8: Bool, +v: Nat) -> {LEN(U.f_id.if(c6, c7, c8, v)) == 8n : Nat}:
  match c6 c7 c8:
    case True{} _ _:
      ODL(6n, v, U.SP_NUL())
    case False{} True{} _:
      ODL(7n, v, [0])
    case False{} False{} True{}:
      ODL(8n, v, [])
    case False{} False{} False{}:
      Equal.cong(Nat, Nat, z => 1n+z, LEN(U.bek(7n, v, [])), 7n, BKL(7n, v, []))

def FIDL(+v: Nat) -> {LEN(U.f_id(v)) == 8n : Nat}:
  FIDI(U.ofits(6n, v), U.ofits(7n, v), U.ofits(8n, v), v)

def FIDSI(c: Bool, +v: Nat) -> {LEN(U.bpick(c, U.odig(6n, v, U.SP_NUL()), List.append(&2, U32, List.replicate(U32, 6n, 55), U.SP_NUL()))) == 8n : Nat}:
  match c:
    case True{}:
      ODL(6n, v, U.SP_NUL())
    case False{}:
      {==}

def FIDSL(+v: Nat) -> {LEN(U.f_ids(v)) == 8n : Nat}:
  FIDSI(U.ofits(6n, v), v)

def FSZI(c11: Bool, c12: Bool, +v: Nat) -> {LEN(U.f_size.if(c11, c12, v)) == 12n : Nat}:
  match c11 c12:
    case True{} _:
      ODL(11n, v, U.SPC())
    case False{} True{}:
      ODL(12n, v, [])
    case False{} False{}:
      Equal.cong(Nat, Nat, z => 1n+z, LEN(U.bek(11n, v, [])), 11n, BKL(11n, v, []))

def FSZL(+v: Nat) -> {LEN(U.f_size(v)) == 12n : Nat}:
  FSZI(U.ofits(11n, v), U.ofits(12n, v), v)

def FMTI(neg: Bool, c11: Bool, +sec: Nat) -> {LEN(U.f_mtime.if(neg, c11, sec)) == 12n : Nat}:
  match neg c11:
    case True{} _:
      +B = U.bek(11n, Nat.sub(sec, 1n), [])
      AL(U.cmpl(B), U.SPC(), 11n, 1n, Equal.trans(Nat, LEN(U.cmpl(B)), LEN(B), 11n, CML(B), BKL(11n, Nat.sub(sec, 1n), [])), {==})
    case False{} True{}:
      ODL(11n, sec, U.SPC())
    case False{} False{}:
      Equal.cong(Nat, Nat, z => 1n+z, LEN(U.bek(10n, sec, U.SPC())), 11n, BKL(10n, sec, U.SPC()))

def FMTL(neg: Bool, +sec: Nat) -> {LEN(U.f_mtime(neg, sec)) == 12n : Nat}:
  FMTI(neg, U.ofits(11n, sec), sec)

def FMSI(neg: Bool, c11: Bool, +sec: Nat) -> {LEN(U.f_mtimes.if(neg, c11, sec)) == 12n : Nat}:
  match neg c11:
    case True{} _:
      {==}
    case False{} True{}:
      ODL(11n, sec, U.SPC())
    case False{} False{}:
      {==}

def FMSL(neg: Bool, +sec: Nat) -> {LEN(U.f_mtimes(neg, sec)) == 12n : Nat}:
  FMSI(neg, U.ofits(11n, sec), sec)

def BPZ(c: Bool, +v: Nat) -> {LEN(U.bpick(c, U.f_id(v), U.ZDEV())) == 8n : Nat}:
  match c:
    case True{}:
      FIDL(v)
    case False{}:
      {==}

# blocks
# ------

# a block from 512 bytes: 512 bytes
def OFL(+H: List<&2, U32>, +hH: {LEN(H) == 512n : Nat}) -> {LEN(U.bsd_block.of(H)) == 512n : Nat}:
  +D = List.drop(&2, U32, H, 156n)
  +hT = Equal.trans(Bool, Nat.is_lt(148n, 1n+LEN(H)), Nat.is_lt(148n, 513n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(148n, 1n+z), LEN(H), 512n, hH), {==})
  +eD = Equal.trans(Nat, LEN(D), Nat.sub(LEN(H), 156n), 356n, DRL(H, 156n), Equal.cong(Nat, Nat, z => Nat.sub(z, 156n), LEN(H), 512n, hH))
  +O = U.odig(6n, U32.to_nat(U.sum(H)), List.append(&2, U32, [0, 32], D))
  +eO = Equal.trans(Nat, LEN(O), Nat.add(6n, 2n+LEN(D)), 364n, ODL(6n, U32.to_nat(U.sum(H)), List.append(&2, U32, [0, 32], D)), Equal.cong(Nat, Nat, z => Nat.add(6n, 2n+z), LEN(D), 356n, eD))
  AL(List.take(&2, U32, H, 148n), O, 148n, 364n, TKL(H, 148n, hT), eO)

def BLKL(sp: U.Split, +mode: List<&2, U32>, +uid: List<&2, U32>, +gid: List<&2, U32>, +size: List<&2, U32>, +mtime: List<&2, U32>, +t: U32, +link: List<&2, U32>, +uname: List<&2, U32>, +gname: List<&2, U32>, +maj: List<&2, U32>, +min: List<&2, U32>, +hm: {LEN(mode) == 8n : Nat}, +hu: {LEN(uid) == 8n : Nat}, +hg: {LEN(gid) == 8n : Nat}, +hs: {LEN(size) == 12n : Nat}, +ht: {LEN(mtime) == 12n : Nat}, +hj: {LEN(maj) == 8n : Nat}, +hn: {LEN(min) == 8n : Nat}) -> {LEN(U.bsd_block(sp, mode, uid, gid, size, mtime, t, link, uname, gname, maj, min)) == 512n : Nat}:
  match sp:
    case U.Split{fits, +prefix, +name}:
      +Z1 = List.append(&2, U32, U.fieldn(155n, prefix), List.replicate(U32, 12n, 0))
      +e1 = AL(U.fieldn(155n, prefix), List.replicate(U32, 12n, 0), 155n, 12n, FNL(prefix, 155n), {==})
      +Z2 = List.append(&2, U32, min, Z1)
      +e2 = AL(min, Z1, 8n, 167n, hn, e1)
      +Z3 = List.append(&2, U32, maj, Z2)
      +e3 = AL(maj, Z2, 8n, 175n, hj, e2)
      +Z4 = List.append(&2, U32, U.fieldn(32n, gname), Z3)
      +e4 = AL(U.fieldn(32n, gname), Z3, 32n, 183n, FNL(gname, 32n), e3)
      +Z5 = List.append(&2, U32, U.fieldn(32n, uname), Z4)
      +e5 = AL(U.fieldn(32n, uname), Z4, 32n, 215n, FNL(uname, 32n), e4)
      +Z6 = List.append(&2, U32, U.VERSION(), Z5)
      +e6 = AL(U.VERSION(), Z5, 2n, 247n, {==}, e5)
      +Z7 = List.append(&2, U32, U.MAGIC(), Z6)
      +e7 = AL(U.MAGIC(), Z6, 6n, 249n, {==}, e6)
      +Z8 = List.append(&2, U32, U.fieldn(100n, link), Z7)
      +e8 = AL(U.fieldn(100n, link), Z7, 100n, 255n, FNL(link, 100n), e7)
      +Z9 : List<&2, U32> = t <> Z8
      +e9 = Equal.cong(Nat, Nat, z => 1n+z, LEN(Z8), 355n, e8)
      +Z10 = List.append(&2, U32, List.replicate(U32, 8n, 32), Z9)
      +e10 = AL(List.replicate(U32, 8n, 32), Z9, 8n, 356n, {==}, e9)
      +Z11 = List.append(&2, U32, mtime, Z10)
      +e11 = AL(mtime, Z10, 12n, 364n, ht, e10)
      +Z12 = List.append(&2, U32, size, Z11)
      +e12 = AL(size, Z11, 12n, 376n, hs, e11)
      +Z13 = List.append(&2, U32, gid, Z12)
      +e13 = AL(gid, Z12, 8n, 388n, hg, e12)
      +Z14 = List.append(&2, U32, uid, Z13)
      +e14 = AL(uid, Z13, 8n, 396n, hu, e13)
      +Z15 = List.append(&2, U32, mode, Z14)
      +e15 = AL(mode, Z14, 8n, 404n, hm, e14)
      +H = List.append(&2, U32, U.fieldn(100n, name), Z15)
      +eH = AL(U.fieldn(100n, name), Z15, 100n, 412n, FNL(name, 100n), e15)
      OFL(H, eH)

# the 'x' block and the member's block
def XBL(b: U.BHead, +R: List<&2, U32>) -> {LEN(U.bsd_xblock(b, R)) == 512n : Nat}:
  match b:
    case U.BHead{+path, +kind, +mode, +uid, +gid, +size, +neg, +sec, +ns, +uname, +gname, +link, +maj, +min}:
      BLKL(U.x_split(U.pax_name(path)), U.f_ids(Nat.mod(mode, 512n)), U.f_ids(uid), U.f_ids(gid), U.odig(11n, List.length(&2, U32, R), U.SPC()), U.f_mtimes(neg, sec), 120, [], uname, gname, U.ZDEV(), U.ZDEV(), FIDSL(Nat.mod(mode, 512n)), FIDSL(uid), FIDSL(gid), ODL(11n, List.length(&2, U32, R), U.SPC()), FMSL(neg, sec), {==}, {==})

def MBL(b: U.BHead) -> {LEN(U.bsd_mblock(b)) == 512n : Nat}:
  match b:
    case U.BHead{+path, +kind, +mode, +uid, +gid, +size, +neg, +sec, +ns, +uname, +gname, +link, +maj, +min}:
      +dv = U.is_dev(kind)
      BLKL(U.split(U.bpick(U.path_pax(path), U.entry_name(path, List.length(&2, U32, path), False{}), path)), U.f_id(mode), U.f_id(uid), U.f_id(gid), U.f_size(size), U.f_mtime(neg, sec), kind, U.bpick(Nat.is_lt(100n, List.length(&2, U32, link)), U.LONGLINK(U32.is_eq(kind, 49)), link), uname, gname, U.bpick(dv, U.f_id(maj), U.ZDEV()), U.bpick(dv, U.f_id(min), U.ZDEV()), FIDL(mode), FIDL(uid), FIDL(gid), FSZL(size), FMTL(neg, sec), BPZ(dv, maj), BPZ(dv, min))

# the head: one block, or the 'x' block, the records, their padding and
# the member's block
def HDL0(+b: U.BHead, +R: List<&2, U32>) -> {LEN(U.bsd_head.if(True{}, b, R)) == 512n : Nat}:
  MBL(b)

def HDL(+b: U.BHead, +R: List<&2, U32>) -> {LEN(U.bsd_head.if(False{}, b, R)) == Nat.add(512n, Nat.add(LEN(R), Nat.add(U.pad512(LEN(R)), 512n))) : Nat}:
  +P = U.pad512(LEN(R))
  +PD = List.replicate(U32, P, 0)
  +e3 = AL(PD, U.bsd_mblock(b), P, 512n, RPL(P, 0), MBL(b))
  +e2 = AL(R, List.append(&2, U32, PD, U.bsd_mblock(b)), LEN(R), Nat.add(P, 512n), {==}, e3)
  AL(U.bsd_xblock(b, R), List.append(&2, U32, R, List.append(&2, U32, PD, U.bsd_mblock(b))), 512n, Nat.add(LEN(R), Nat.add(P, 512n)), XBL(b, R), e2)
