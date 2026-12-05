# tar cz's batches from the world: the two batch hypotheses of the gzip
# create proof (gzl6's GZC) hold for every world with world_ok, at 4096
# batches. pg2: small facts; pg3: one batch's facts (gzl2's bf) from its
# window and stream; pg4: n batches (gzok), the world's first stream;
# pg5: the requests' bound and the fuel. The stream is below Bd(29) =
# 4096 2^19 bytes, a batch that is not the last consumes 2^19 of it, and
# a batch makes at most 16384 + 63 + 2 requests.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/link.bend as Lk
import ../core.bend as Tar
import ../world.bend as Wo
import ./pc.bend as PC
import ./cm.bend as CM
import ./gzl2.bend as G2
import ./gzl6.bend as G6
import ./pg4.bend as P4
import ./pg5.bend as P5

def k(+W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool})
    -> {G2.gzok(4096n, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool}:
  P4.GZ0(W, th, ok)

def F(+W: List<&2, Tar.Wf>, +th: U32, +level: U32, +ok: {Wo.world_ok(W) == True{} : Bool})
    -> {Nat.is_lt(1n+Nat.add(CM.nlen(Wo.names(W)), 2n+G6.gztT(4096n, W, th, level)), U32.to_nat(4294967295)) == True{} : Bool}:
  P5.F(W, th, level, ok)

# the same, verbose or not
def Fv(+vb: Bool, +W: List<&2, Tar.Wf>, +th: U32, +level: U32, +ok: {Wo.world_ok(W) == True{} : Bool})
    -> {Nat.is_lt(1n+Nat.add(CM.nlv(vb, Wo.names(W)), 2n+G6.gztT(4096n, W, th, level)), U32.to_nat(4294967295)) == True{} : Bool}:
  P5.Fv(vb, W, th, level, ok)
