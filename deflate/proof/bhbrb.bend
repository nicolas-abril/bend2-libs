# Batch Y: a batch's stream facts over the whole history (PROOF-PLAN.md,
# "Batch Y"). BRB at d = carry(H) (b0top's BATCH.z at level 0, bbatch's
# BATCH.nz otherwise) lifted by bhist: the blocks decode after all of H's
# bytes (most recent first) to the next history push_bytes(b, H)'s bytes,
# and are well formed over them.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./decoder.bend as Dc
import ./enloop.bend as El
import ./entile.bend as Et
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./bhist.bend as Bh
import ./b0top.bend as B0
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/lists.bend as BL

def BRH(+level: U32, +h: List<&2, U32>, +b: List<&2, U32>, +final: Bool, +Q: Nat) -> Data:
  Sigma<&2, &2, List<&2, St.Fb>, fs => Sigma<&2, &2, List<&2, Bool>, Pd => Sigma<&2, &2, {S.bbits(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(h), b, final), []))) == S.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, _ => Sigma<&2, &2, {Et.pl(final, Pd) == True{} : Bool}, _ => Sigma<&2, &2, {St.sem(fs, BL.bytes(h)) == BL.bytes(R.push_bytes(b, h)) : List<&2, U32>}, _ => Sigma<&2, &2, {El.wfc(fs, BL.bytes(h), Q, final) == True{} : Bool}, _ => {Dc.isnilF(fs) == False{} : Bool}>>>>>>

# Exported: BRB with the dictionary carry(H), over all of H
def LIFT.brb(+level: U32, +h: List<&2, U32>, +b: List<&2, U32>, +final: Bool, +Q: Nat, br: B0.BRB(level, R.carry(h), b, final, Q)) -> BRH(level, h, b, final, Q):
  match br:
    case (+fs, r1):
      match r1:
        case (+Pd, r2):
          match r2:
            case (+eb, r3):
              match r3:
                case (+hp, r4):
                  match r4:
                    case (+hs, r5):
                      match r5:
                        case (+hw, +hne):
                          (fs, (Pd, (eb, (hp, (Bh.LIFT.sem(fs, h, b, Q, final, hs, hw), (Bh.LIFT.wfc(fs, h, Q, final, hw), hne))))))

# Exported: level 0 over the whole history
def BATCH.zh(+h: List<&2, U32>, +b: List<&2, U32>, +final: Bool, +hb24: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.cat_bytes(R.carry(h), b), [])), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Q: Nat) -> BRH(0, h, b, final, Q):
  LIFT.brb(0, h, b, final, Q, B0.BATCH.z(R.carry(h), b, final, hb24, Q))
