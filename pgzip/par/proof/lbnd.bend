# A batch's end and the dummy batch (PAR-PLAN.md 12, xpb 56's task 2): lvn's
# pk (where the batch after a chain's views starts) is lrq's bnd, the end
# of the batch whose reads gave those views (PKB: one key per region, KYL);
# the start's dummy region decodes to one empty view (DT0) and the chain
# through it is the chain unchanged (DC0). No law.
import Base
import ../chain.bend as C
import ../run.bend as Rn
import ./lrq.bend as Lrq
import ./lvn.bend as Lvn
import ./ld0.bend as Ld0

# Exported: pk after keys ks is bnd over 1 + |ks| regions
def PKB(ks: List<&2, U32>, +cs: U32, +p: U32) -> {Lvn.pk(ks, cs, p) == Lrq.bnd(1n+List.length(&2, U32, ks), cs, p) : U32}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +t}:
      PKB(t, cs, (p + cs : U32))

# Exported: the dummy region decodes to one empty view
def DT0() -> {Lrq.dec(Lrq.t0()) == [C.SNone{C.Vw{Array.new(U32, 4n, 0), 0, 0, False{}, 0}}] : List<&1, C.Sx>}:
  {==}

# Exported: the chain through the dummy region is the chain unchanged
def DC0(-c: C.Ch, +base: U32, +fuel: Nat) -> {Rn.run(Lrq.dec(Lrq.t0()), C.Cb{c, base}, fuel) == C.Cr{c, base, [], False{}} : C.Cr}:
  (%Equal.sym(List<&1, C.Sx>, Lrq.dec(Lrq.t0()), [C.SNone{C.Vw{Array.new(U32, 4n, 0), 0, 0, False{}, 0}}], DT0()) : {Rn.run(_, C.Cb{c, base}, fuel) == C.Cr{c, base, [], False{}} : C.Cr}; {==})
