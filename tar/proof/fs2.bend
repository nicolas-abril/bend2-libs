# tar create's fill, the machine: a batch's fill, request by request
# (each fill request one turn of Tar.wc_go), ends where pf says (FS), its
# bytes packed in the batch's array.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/tar.bend as T
import ../../ustar/ustar.bend as Ustar
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ./cm.bend as CM
import ./fm.bend as M
import ./fs1.bend as F1
import ./aw.bend as AW
import ./aw2.bend as AW2

# the machine from a fill, with pf's turns, then q more
def FL(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +dict: U32, +crc: U32, +total: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat) -> List<&2, U32>:
  Tar.wc_go(Nat.add(M.pf.k(M.pf(f, more, g, acc, pos, (dict + pay : U32), W)), q), Tar.wc_turn(Tar.fill_next(Tar.fill_go(f, more, M.gup(g), Words.Sink{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), acc)), Tar.batch_cap(dep), pos}, (dict + pay : U32)), dict, crc, total, CM.cfg(vb, ot, gz, level, dep, pay)), out, W, th), W, th)

# the machine at the batch pf ends with, then q more
def FR(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, r: M.PfR, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +dict: U32, +crc: U32, +total: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat) -> List<&2, U32>:
  match r:
    case M.PfR{g, a, p, d, k}:
      Tar.wc_go(q, Tar.wc_turn(Tar.batch_mode(gz, Ustar.Bt{M.gup(g), Words.Sink{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), a)), Tar.batch_cap(dep), p}, d}, dict, crc, total, CM.cfg(vb, ot, gz, level, dep, pay)), out, W, th), W, th)

def pkFR(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, r: M.PfR, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +dict: U32, +crc: U32, +total: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat) -> {FR(vb, ot, hot, M.pk(r), gz, level, dep, pay, dict, crc, total, out, W, th, q) == FR(vb, ot, hot, r, gz, level, dep, pay, dict, crc, total, out, W, th, q) : List<&2, U32>}:
  match r:
    case M.PfR{g, a, p, d, k}:
      {==}

# the fill, request by request
# a head step's sink, written or not
def FS.h(ft: Bool, +nm: String, +sz: U32, +acc: List<&2, U32>, +pos: U32, +D: Nat, +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hr: {M.hroomf(ft, D, nm, sz, acc) == True{} : Bool})
    -> {Tar.head_put(ft, nm, sz, Words.Sink{Arr.AR.toArr(Pk.packr(D, acc)), U32.shln(1, D), pos}) == Words.Sink{Arr.AR.toArr(Pk.packr(D, M.hacc(ft, nm, sz, acc))), U32.shln(1, D), M.hpos(ft, nm, sz, pos)} : Words.Sink}:
  match ft:
    case True{}:
      +Q1 = Nat.is_lt(Nat.add(16n, Pk.lenn(Lk.rev_onto(M.hbytes(nm, sz), acc))), Lk.Bd(D))
      +Q2 = T2.cok(Ustar.entry_head(nm, sz))
      AW2.ps.ok(D, hd, h2, Ustar.entry_head(nm, sz), acc, pos, hP, T2.bytes.sb(Ustar.entry_head(nm, sz), F1.andr(Q1, Q2, hr)), F1.andl(Q1, Q2, hr))
    case False{}:
      {==}

def FS(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +dict: U32, +crc: U32, +total: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat, +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep), 32n) == True{} : Bool}, +h: {M.pok(f, more, g, acc, pos, (dict + pay : U32), W, U32.to_nat(dep)) == True{} : Bool})
    -> {FL(vb, ot, hot, f, more, g, acc, pos, gz, level, dep, pay, dict, crc, total, out, W, th, q) == FR(vb, ot, hot, M.pf(f, more, g, acc, pos, (dict + pay : U32), W), gz, level, dep, pay, dict, crc, total, out, W, th, q) : List<&2, U32>}:
  match f, more, g:
    case 0n, True{}, M.DFiles{Nil{}}:
      {==}
    case 0n, True{}, M.DFiles{Con{M.TmD{name, size}, rest}}:
      {==}
    case 0n, True{}, M.DData{name, size, at, rest}:
      {==}
    case 0n, True{}, M.DPad{rest, left}:
      {==}
    case 0n, True{}, M.DZero{left}:
      {==}
    case 0n, True{}, M.DDone{}:
      {==}
    case 0n, False{}, M.DFiles{Nil{}}:
      {==}
    case 0n, False{}, M.DFiles{Con{M.TmD{name, size}, rest}}:
      {==}
    case 0n, False{}, M.DData{name, size, at, rest}:
      {==}
    case 0n, False{}, M.DPad{rest, left}:
      {==}
    case 0n, False{}, M.DZero{left}:
      {==}
    case 0n, False{}, M.DDone{}:
      {==}
    case 1n+p, False{}, M.DFiles{Nil{}}:
      {==}
    case 1n+p, False{}, M.DFiles{Con{M.TmD{name, size}, rest}}:
      {==}
    case 1n+p, False{}, M.DData{name, size, at, rest}:
      {==}
    case 1n+p, False{}, M.DPad{rest, left}:
      {==}
    case 1n+p, False{}, M.DZero{left}:
      {==}
    case 1n+p, False{}, M.DDone{}:
      {==}
    case 1n+p, True{}, M.DDone{}:
      {==}
    case 1n+p, True{}, M.DFiles{Nil{}}:
      FS(vb, ot, hot, p, True{}, M.DZero{1024}, acc, pos, gz, level, dep, pay, dict, crc, total, out, W, th, q, hd, h2, h)
    case 1n+p, True{}, M.DFiles{Con{M.TmD{name, size}, +rest}}:
      +nm = name
      +sz = size
      +D = U32.to_nat(dep)
      +lim = (dict + pay : U32)
      +c = CM.cfg(vb, ot, gz, level, dep, pay)
      +cap = Tar.batch_cap(dep)
      +ft = M.hfits(nm, pos, lim)
      +m1 = Bool.and(ft, U32.is_lt(M.hnext(nm, pos), lim))
      +g1 = M.hsrc(ft, nm, sz, rest)
      +a1 = M.hacc(ft, nm, sz, acc)
      +p1 = M.hpos(ft, nm, sz, pos)
      +P1 = M.at0(pos, acc)
      +P2 = M.hroomf(ft, D, nm, sz, acc)
      +P3 = M.pok(p, m1, g1, a1, p1, lim, W, D)
      +hh = F1.andr(P1, Bool.and(P2, P3), h)
      +hP = Pk.eq.true(U32.to_nat(pos), Pk.lenn(acc), F1.andl(P1, Bool.and(P2, P3), h))
      +eS = FS.h(ft, nm, sz, acc, pos, D, hd, h2, hP, F1.andl(P2, P3, hh))
      +R1 = M.pf(p, m1, g1, a1, p1, lim, W)
      +K1 = Nat.add(M.pf.k(R1), q)
      +ih = FS(vb, ot, hot, p, m1, g1, a1, p1, gz, level, dep, pay, dict, crc, total, out, W, th, q, hd, h2, F1.andr(P2, P3, hh))
      +X1 = Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, Tar.head_src(ft, nm, sz, M.tup(rest)), Words.Sink{Arr.AR.toArr(Pk.packr(D, a1)), cap, p1}, lim), dict, crc, total, c), out, W, th), W, th)
      +e1 = Equal.cong(Words.Sink, List<&2, U32>, z => Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, Tar.head_src(ft, nm, sz, M.tup(rest)), z, lim), dict, crc, total, c), out, W, th), W, th), Tar.head_put(ft, nm, sz, Words.Sink{Arr.AR.toArr(Pk.packr(D, acc)), cap, pos}), Words.Sink{Arr.AR.toArr(Pk.packr(D, a1)), cap, p1}, eS)
      +e2 = Equal.cong(Ustar.Gsrc, List<&2, U32>, z => Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, z, Words.Sink{Arr.AR.toArr(Pk.packr(D, a1)), cap, p1}, lim), dict, crc, total, c), out, W, th), W, th), Tar.head_src(ft, nm, sz, M.tup(rest)), M.gup(g1), Equal.sym(Ustar.Gsrc, M.gup(g1), Tar.head_src(ft, nm, sz, M.tup(rest)), M.gup.h(ft, nm, sz, rest)))
      +F0 = FL(vb, ot, hot, 1n+p, True{}, M.DFiles{Con{M.TmD{nm, sz}, rest}}, acc, pos, gz, level, dep, pay, dict, crc, total, out, W, th, q)
      +F1x = FL(vb, ot, hot, p, m1, g1, a1, p1, gz, level, dep, pay, dict, crc, total, out, W, th, q)
      Equal.trans(List<&2, U32>, F0, F1x, FR(vb, ot, hot, R1, gz, level, dep, pay, dict, crc, total, out, W, th, q), Equal.trans(List<&2, U32>, F0, X1, F1x, e1, e2), ih)
    case 1n+p, True{}, M.DData{name, size, at, +rest}:
      +nm = name
      +sz = size
      +aa = at
      +D = U32.to_nat(dep)
      +lim = (dict + pay : U32)
      +c = CM.cfg(vb, ot, gz, level, dep, pay)
      +cap = Tar.batch_cap(dep)
      +take = M.dtake(sz, aa, pos, lim)
      +nx = (aa + take : U32)
      +np = (pos + take : U32)
      +C = M.chunk(W, nm, aa, take)
      +a1 = Lk.rev_onto(C, acc)
      +b = U32.is_eq(nx, sz)
      +g1 = M.dnext(nm, sz, nx, rest, b)
      +m1 = U32.is_lt(np, lim)
      +R1 = M.pf(p, m1, g1, a1, np, lim, W)
      +K1 = Nat.add(M.pf.k(R1), q)
      +P1 = M.at0(pos, acc)
      +P2 = M.room(D, C, acc)
      +P3 = Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm)))
      +P4 = Nat.is_eq(U32.to_nat(nx), Nat.add(U32.to_nat(aa), U32.to_nat(take)))
      +P5 = M.pok(p, m1, g1, a1, np, lim, W, D)
      +k2 = F1.andr(P1, Bool.and(P2, Bool.and(P3, Bool.and(P4, P5))), h)
      +k3 = F1.andr(P2, Bool.and(P3, Bool.and(P4, P5)), k2)
      +k4 = F1.andr(P3, Bool.and(P4, P5), k3)
      +hP = Pk.eq.true(U32.to_nat(pos), Pk.lenn(acc), F1.andl(P1, Bool.and(P2, Bool.and(P3, Bool.and(P4, P5))), h))
      +eW = AW.wb.ok(D, hd, h2, C, acc, pos, hP, F1.andl(P2, Bool.and(P3, Bool.and(P4, P5)), k2))
      +ih = FS(vb, ot, hot, p, m1, g1, a1, np, gz, level, dep, pay, dict, crc, total, out, W, th, q, hd, h2, F1.andr(P4, P5, k4))
      +e1 = Equal.cong(Nat, List<&2, U32>, k => Tar.wc_go(Nat.add(k, q), Tar.wc_turn(Tar.fill_next(Tar.fill_go(1n+p, True{}, Ustar.GData{nm, sz, aa, M.tup(rest)}, Words.Sink{Arr.AR.toArr(Pk.packr(D, acc)), cap, pos}, lim), dict, crc, total, c), out, W, th), W, th), M.pf.k(M.pk(R1)), 1n+M.pf.k(R1), M.pk.k(R1))
      +e2 = Equal.cong(Array<U32>, List<&2, U32>, z => Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, Ustar.gs_data_next(nm, sz, nx, M.tup(rest), b), Words.Sink{z, cap, np}, lim), dict, crc, total, c), out, W, th), W, th), Tar.wb_go(C, Arr.AR.toArr(Pk.packr(D, acc)), pos), Arr.AR.toArr(Pk.packr(D, a1)), eW)
      +e3 = Equal.cong(Ustar.Gsrc, List<&2, U32>, z => Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, z, Words.Sink{Arr.AR.toArr(Pk.packr(D, a1)), cap, np}, lim), dict, crc, total, c), out, W, th), W, th), Ustar.gs_data_next(nm, sz, nx, M.tup(rest), b), M.gup(g1), Equal.sym(Ustar.Gsrc, M.gup(g1), Ustar.gs_data_next(nm, sz, nx, M.tup(rest), b), M.gup.d(nm, sz, nx, rest, b)))
      +e5 = Equal.sym(List<&2, U32>, FR(vb, ot, hot, M.pk(R1), gz, level, dep, pay, dict, crc, total, out, W, th, q), FR(vb, ot, hot, R1, gz, level, dep, pay, dict, crc, total, out, W, th, q), pkFR(vb, ot, hot, R1, gz, level, dep, pay, dict, crc, total, out, W, th, q))
      +X0 = FL(vb, ot, hot, 1n+p, True{}, M.DData{nm, sz, aa, rest}, acc, pos, gz, level, dep, pay, dict, crc, total, out, W, th, q)
      +X1 = Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, Ustar.gs_data_next(nm, sz, nx, M.tup(rest), b), Words.Sink{Tar.wb_go(C, Arr.AR.toArr(Pk.packr(D, acc)), pos), cap, np}, lim), dict, crc, total, c), out, W, th), W, th)
      +X2 = Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, Ustar.gs_data_next(nm, sz, nx, M.tup(rest), b), Words.Sink{Arr.AR.toArr(Pk.packr(D, a1)), cap, np}, lim), dict, crc, total, c), out, W, th), W, th)
      +X3 = FL(vb, ot, hot, p, m1, g1, a1, np, gz, level, dep, pay, dict, crc, total, out, W, th, q)
      +X4 = FR(vb, ot, hot, R1, gz, level, dep, pay, dict, crc, total, out, W, th, q)
      +X5 = FR(vb, ot, hot, M.pk(R1), gz, level, dep, pay, dict, crc, total, out, W, th, q)
      Equal.trans(List<&2, U32>, X0, X1, X5, e1, Equal.trans(List<&2, U32>, X1, X2, X5, e2, Equal.trans(List<&2, U32>, X2, X3, X5, e3, Equal.trans(List<&2, U32>, X3, X4, X5, ih, e5))))
    case 1n+p, True{}, M.DPad{+rest, left}:
      +ll = left
      +D = U32.to_nat(dep)
      +lim = (dict + pay : U32)
      +c = CM.cfg(vb, ot, gz, level, dep, pay)
      +cap = Tar.batch_cap(dep)
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +np = (pos + take : U32)
      +Zt = T.zeros(U32.to_nat(take))
      +a1 = Lk.rev_onto(Zt, acc)
      +b = U32.is_eq(nl, 0)
      +g1 = M.pnext(rest, nl, b)
      +m1 = U32.is_le((np + 512 : U32), lim)
      +R1 = M.pf(p, m1, g1, a1, np, lim, W)
      +K1 = Nat.add(M.pf.k(R1), q)
      +P1 = Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(nl)))
      +P2 = M.pok(p, m1, g1, a1, np, lim, W, D)
      +ih = FS(vb, ot, hot, p, m1, g1, a1, np, gz, level, dep, pay, dict, crc, total, out, W, th, q, hd, h2, F1.andr(P1, P2, h))
      +eA = Equal.sym(Array<U32>, Arr.AR.toArr(Pk.packr(D, a1)), Arr.AR.toArr(Pk.packr(D, acc)), Equal.cong(Arr.D.BT, Array<U32>, t => Arr.AR.toArr(t), Pk.packr(D, a1), Pk.packr(D, acc), AW.zr(D, U32.to_nat(take), acc)))
      +e1 = Equal.cong(Array<U32>, List<&2, U32>, z => Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, Ustar.gs_pad_next(M.tup(rest), nl, b), Words.Sink{z, cap, np}, lim), dict, crc, total, c), out, W, th), W, th), Arr.AR.toArr(Pk.packr(D, acc)), Arr.AR.toArr(Pk.packr(D, a1)), eA)
      +e2 = Equal.cong(Ustar.Gsrc, List<&2, U32>, z => Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, z, Words.Sink{Arr.AR.toArr(Pk.packr(D, a1)), cap, np}, lim), dict, crc, total, c), out, W, th), W, th), Ustar.gs_pad_next(M.tup(rest), nl, b), M.gup(g1), Equal.sym(Ustar.Gsrc, M.gup(g1), Ustar.gs_pad_next(M.tup(rest), nl, b), M.gup.p(rest, nl, b)))
      +X0 = FL(vb, ot, hot, 1n+p, True{}, M.DPad{rest, ll}, acc, pos, gz, level, dep, pay, dict, crc, total, out, W, th, q)
      +X1 = Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, Ustar.gs_pad_next(M.tup(rest), nl, b), Words.Sink{Arr.AR.toArr(Pk.packr(D, a1)), cap, np}, lim), dict, crc, total, c), out, W, th), W, th)
      +X2 = FL(vb, ot, hot, p, m1, g1, a1, np, gz, level, dep, pay, dict, crc, total, out, W, th, q)
      +X3 = FR(vb, ot, hot, R1, gz, level, dep, pay, dict, crc, total, out, W, th, q)
      Equal.trans(List<&2, U32>, X0, X1, X3, e1, Equal.trans(List<&2, U32>, X1, X2, X3, e2, ih))
    case 1n+p, True{}, M.DZero{left}:
      +ll = left
      +D = U32.to_nat(dep)
      +lim = (dict + pay : U32)
      +c = CM.cfg(vb, ot, gz, level, dep, pay)
      +cap = Tar.batch_cap(dep)
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +np = (pos + take : U32)
      +Zt = T.zeros(U32.to_nat(take))
      +a1 = Lk.rev_onto(Zt, acc)
      +b = U32.is_eq(nl, 0)
      +g1 = M.znext(nl, b)
      +m1 = U32.is_lt(np, lim)
      +R1 = M.pf(p, m1, g1, a1, np, lim, W)
      +K1 = Nat.add(M.pf.k(R1), q)
      +P1 = Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(nl)))
      +P2 = M.pok(p, m1, g1, a1, np, lim, W, D)
      +ih = FS(vb, ot, hot, p, m1, g1, a1, np, gz, level, dep, pay, dict, crc, total, out, W, th, q, hd, h2, F1.andr(P1, P2, h))
      +eA = Equal.sym(Array<U32>, Arr.AR.toArr(Pk.packr(D, a1)), Arr.AR.toArr(Pk.packr(D, acc)), Equal.cong(Arr.D.BT, Array<U32>, t => Arr.AR.toArr(t), Pk.packr(D, a1), Pk.packr(D, acc), AW.zr(D, U32.to_nat(take), acc)))
      +e1 = Equal.cong(Array<U32>, List<&2, U32>, z => Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, Ustar.gs_zero_next(nl, b), Words.Sink{z, cap, np}, lim), dict, crc, total, c), out, W, th), W, th), Arr.AR.toArr(Pk.packr(D, acc)), Arr.AR.toArr(Pk.packr(D, a1)), eA)
      +e2 = Equal.cong(Ustar.Gsrc, List<&2, U32>, z => Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, z, Words.Sink{Arr.AR.toArr(Pk.packr(D, a1)), cap, np}, lim), dict, crc, total, c), out, W, th), W, th), Ustar.gs_zero_next(nl, b), M.gup(g1), Equal.sym(Ustar.Gsrc, M.gup(g1), Ustar.gs_zero_next(nl, b), M.gup.z(nl, b)))
      +X0 = FL(vb, ot, hot, 1n+p, True{}, M.DZero{ll}, acc, pos, gz, level, dep, pay, dict, crc, total, out, W, th, q)
      +X1 = Tar.wc_go(K1, Tar.wc_turn(Tar.fill_next(Tar.fill_go(p, m1, Ustar.gs_zero_next(nl, b), Words.Sink{Arr.AR.toArr(Pk.packr(D, a1)), cap, np}, lim), dict, crc, total, c), out, W, th), W, th)
      +X2 = FL(vb, ot, hot, p, m1, g1, a1, np, gz, level, dep, pay, dict, crc, total, out, W, th, q)
      +X3 = FR(vb, ot, hot, R1, gz, level, dep, pay, dict, crc, total, out, W, th, q)
      Equal.trans(List<&2, U32>, X0, X1, X3, e1, Equal.trans(List<&2, U32>, X1, X2, X3, e2, ih))
