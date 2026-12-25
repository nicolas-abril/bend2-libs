# The start's batch (PAR-PLAN.md 12, xpb 54): the chain through no regions
# (run.bend's run over the start's batch, xs = []) is the chain unchanged,
# and the step puts out nothing more than the chain held (CH0, RUN0).
import Base
import ../chain.bend as C
import ../run.bend as Rn

# Exported: n rounds over no regions change nothing
def CH0(n: Nat, -c: C.Ch, +base: U32, +fuel: Nat, +lim: U32, +e: Nat) -> {C.ch_rounds(n, C.Cr{c, base, [], False{}}, fuel, lim, e) == C.Cr{c, base, [], False{}} : C.Cr}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      CH0(p, c, base, fuel, lim, e)

# Exported: run.bend's run over no regions is the chain as it was
def RUN0(-c: C.Ch, +base: U32, +fuel: Nat) -> {Rn.run([], C.Cb{c, base}, fuel) == C.Cr{c, base, [], False{}} : C.Cr}:
  CH0(U32.to_nat(256), c, base, fuel, Rn.lim(), Rn.depth())
