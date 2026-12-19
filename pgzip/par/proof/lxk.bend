# A region's end reader is not mid-byte (hxk, PAR-PLAN.md 10): from the
# region's end records (lrs's XA), stopped at a snapshot (lgr's MT keeps
# the reader not mid-byte: hxm) or at a byte after a member (no bits held).
import Base
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/nat.bend as Nt
import ./lgr.bend as Lg1
import ./lrs.bend as Lrs
import ./lstk.bend as Lsk
import ./lmk.bend as Lmk

def MTK(-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -Q: Nat, -G: List<&2, U32>, -os: List<&2, U32>, -pos: U32, +s: Ws.Sp, -done: List<&2, U32>, -D: List<&2, U32>,
    +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>) -> {Nat.is_lt(Ta.d8(U32.to_nat(Hb.rpos(Ws.srd(s)))), U32.to_nat(Hb.rcnt(Ws.srd(s)))) == False{} : Bool}:
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      match hI:
        case (+g, +q):
          match g:
            case (+hi, +g1):
              Lmk.MIDU(Ws.srd(s), hi, hxm)

# Exported: a region's end reader x is not mid-byte
def XAK(-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -Q: Nat, +x: Lg1.Xd, -G: List<&2, U32>, -os: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>, -n: U32, -d: Nat,
    +xa: Lrs.XA<K, out, z, I, N, Q, x, G, os, done, D>) -> {Lsk.bstkw(Lg1.xw(x, z, I, N, n, d)) == False{} : Bool}:
  match xa:
    case Lrs.XAL{+t, +pos, +s, +k, +hx, +mt}:
      %Equal.sym(Lg1.Xd, x, Lg1.XL{t, pos, s, k}, hx) : {Lsk.bstkw(Lg1.xw(_, z, I, N, n, d)) == False{} : Bool}
      MTK(K, out, z, I, N, Q, G, os, pos, s, done, D, mt)
    case Lrs.XAE{+t, +pos, +p, +tl, +hx, +me}:
      %Equal.sym(Lg1.Xd, x, Lg1.XE{t, pos, p}, hx) : {Lsk.bstkw(Lg1.xw(_, z, I, N, n, d)) == False{} : Bool}
      Nt.lt0(Ta.d8(U32.to_nat(p)))
