# The validity steps of SpecLaws.run_right (SpecRunSteps.checked_valid and
# refused_invalid), from the checker's laws (SpecValidLaws, proved in
# SpecValidProof): what the checker accepts is valid, what it refuses is not.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Spec.bend as S
import ./SpecQuery.bend as Q
import ./SpecValidLaws.bend as SVL
import ./SpecValidProof.bend as SVP
import ./SpecRunSteps.bend as SRS

def SRS.checked_valid():
  q => p => procs => b => h => SVL.check_sound(q, p, procs, b, h)

def SRS.refused_invalid():
  q => p => procs => e => h => v => SVL.reject_right(q, p, procs, e, h, 5n, {==}, v)
