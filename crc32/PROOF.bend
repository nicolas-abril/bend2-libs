# Proofs of LAWS.bend. proof/crcf.bend's FAST is the law on the array of a
# mirror tree (crc.bend computes fast on the trees: CV), from crcl's
# algebra (eight bit steps are one table lookup), crct/crct2's tables
# (each entry checked once, by crcw's walk on the index bits) and crca's
# slicing algebra; every array is such a tree (gralha-proof-kit's TOFS).
import Base
import ./LAWS.bend as Laws
import ./crc32.bend as Crc32
import ../proof-kit/array.bend as Arr
import ../proof-kit/gget.bend as G
import ./proof/crcf.bend as CF

# fast is pure on a, given a as the array of a tree t
def FA(-a: Array<U32>, +u: Word(30n), +n: U32, +prior: U32, sa: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>) -> {Crc32.fast(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior) == Crc32.pure(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior) : Array<U32> & U32}:
  match sa:
    case (+t, +et):
      -P = Array<U32> & U32
      Equal.trans(P, Crc32.fast(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior), Crc32.fast(Arr.AR.toArr(t), U32{WCon{False{}, WCon{False{}, u}}}, n, prior), Crc32.pure(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior),
        Equal.cong(Array<U32>, P, x => Crc32.fast(x, U32{WCon{False{}, WCon{False{}, u}}}, n, prior), a, Arr.AR.toArr(t), Equal.sym(Array<U32>, Arr.AR.toArr(t), a, et)),
        Equal.trans(P, Crc32.fast(Arr.AR.toArr(t), U32{WCon{False{}, WCon{False{}, u}}}, n, prior), Crc32.pure(Arr.AR.toArr(t), U32{WCon{False{}, WCon{False{}, u}}}, n, prior), Crc32.pure(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior),
          CF.FAST(t, u, n, prior),
          Equal.cong(Array<U32>, P, x => Crc32.pure(x, U32{WCon{False{}, WCon{False{}, u}}}, n, prior), Arr.AR.toArr(t), a, et)))

def Laws.fast(a, u, n, prior):
  FA(a, u, n, prior, G.TOFS(a))

# the 30 high bits of a U32
def high30(x: U32) -> Word(30n):
  match x:
    case U32{w}:
      match w:
        case WCon{b0, w1}:
          match w1:
            case WCon{b1, t}:
              t

def Laws.fast0(a, n, prior):
  %Equal.sym(U32, 0, U32{WCon{False{}, WCon{False{}, high30(0)}}}, {==}) : {Crc32.fast(a, _, n, prior) == Crc32.pure(a, _, n, prior) : Array<U32> & U32}
  FA(a, high30(0), n, prior, G.TOFS(a))
