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
