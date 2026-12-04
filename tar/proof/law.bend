# Laws.tar_real's two halves. These unfold run_create and run_extract at
# Tar.fuel(), so this file needs the lazy delta (LAZY=1).
import Base
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../core.bend as Tar
import ../world.bend as Wo
import ./pl.bend as PL
import ./rc.bend as RC
import ./cf.bend as CF
import ./pd.bend as PD
import ./pd4.bend as PD4
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/link.bend as Lk
import ./cm.bend as CM
import ./pc.bend as PC
import ./gzl2.bend as G2
import ./gzl6.bend as G6
import ./gx.bend as GX
import ./pg.bend as PG

def nm(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Wo.no_magic(W) == True{} : Bool}:
  +a = Wo.distinct(W)
  +b = T.members_ok(Wo.members(W))
  +c = Wo.no_magic(W)
  +d = R.large(T.archive(Wo.members(W)))
  PL.andl(c, d, PL.andr(b, Bool.and(c, d), PL.andr(a, Bool.and(b, Bool.and(c, d)), ok)))

# tar cf then tar xf
def PLAINX(+W: List<&2, Tar.Wf>, +level: U32, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool})
    -> {Tar.run_extract(Tar.run_create(W, Wo.names(W), False{}, level, th), False{}) == W : List<&2, Tar.Wf>}:
  -L = List<&2, U32>
  +ec = RC.PLAIN(W, level, th, 4096n, CF.hd(th), CF.h2(th), PD.k(W, th, ok), PD.v(W, th, ok), PD.n(W, th, ok), PD4.hW(W, ok), PD.F(W, th, ok))
  Equal.trans(List<&2, Tar.Wf>, Tar.run_extract(Tar.run_create(W, Wo.names(W), False{}, level, th), False{}), Tar.run_extract(T.archive(Wo.members(W)), False{}), W,
    Equal.cong(L, List<&2, Tar.Wf>, z => Tar.run_extract(z, False{}), Tar.run_create(W, Wo.names(W), False{}, level, th), T.archive(Wo.members(W)), ec),
    RC.XPW(W, PD4.mo(W, ok), PD4.big(W, ok), nm(W, ok)))

def RXZ(+xs: List<&2, U32>) -> {Tar.run_extract(xs, True{}) == GX.RXF.gz(U32.to_nat(4294967295), xs) : List<&2, Tar.Wf>}:
  {==}

# tar czf then tar xzf, given the gzip batches' facts and fuel
def GZX(+W: List<&2, Tar.Wf>, +level: U32, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool},
    +hk: {G2.gzok(4096n, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool},
    +hF: {Nat.is_lt(1n+Nat.add(CM.nlen(Wo.names(W)), 2n+G6.gztT(4096n, W, th, level)), U32.to_nat(4294967295)) == True{} : Bool})
    -> {Tar.run_extract(Tar.run_create(W, Wo.names(W), True{}, level, th), True{}) == W : List<&2, Tar.Wf>}:
  -L = List<&2, U32>
  -Wl = List<&2, Tar.Wf>
  +hW = PD4.hW(W, ok)
  +N = R.len(T.archive(Wo.members(W)))
  +cr = G6.crcT(4096n, W, th)
  +ec = Equal.trans(L, Tar.run_create(W, Wo.names(W), True{}, level, th), Tar.wc_go(Tar.fuel(), Tar.wc_turn(Tar.create_start(Wo.names(W), True{}, False{}, "out", level), [], W, th), W, th), R.gz_stream(level, cr, G6.bsT(4096n, W, th), N),
    RC.RC(W, Wo.names(W), True{}, level, th),
    G6.GZC(W, level, th, 4096n, Tar.fuel(), hk, hW, hF))
  Equal.trans(Wl, Tar.run_extract(Tar.run_create(W, Wo.names(W), True{}, level, th), True{}), Tar.run_extract(R.gz_stream(level, cr, G6.bsT(4096n, W, th), N), True{}), W,
    Equal.cong(L, Wl, z => Tar.run_extract(z, True{}), Tar.run_create(W, Wo.names(W), True{}, level, th), R.gz_stream(level, cr, G6.bsT(4096n, W, th), N), ec),
    Equal.trans(Wl, Tar.run_extract(R.gz_stream(level, cr, G6.bsT(4096n, W, th), N), True{}), GX.RXF.gz(U32.to_nat(4294967295), R.gz_stream(level, cr, G6.bsT(4096n, W, th), N)), W,
      RXZ(R.gz_stream(level, cr, G6.bsT(4096n, W, th), N)),
      GX.GXW(W, level, cr, G6.bsT(4096n, W, th), G6.GZA(W, th, 4096n, hk, hW), G6.GZB(W, th, 4096n, hk), PD4.mo(W, ok), PD4.big(W, ok))))

# Laws.tar_real: plain or gzip'd
def TR(gz: Bool, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool})
    -> {Tar.run_extract(Tar.run_create(W, Wo.names(W), gz, level, th), gz) == W : List<&2, Tar.Wf>}:
  match gz:
    case False{}:
      PLAINX(W, level, th, ok)
    case True{}:
      GZX(W, level, th, ok, PG.k(W, th, ok), PG.F(W, th, level, ok))
