# CRC-32's word algebra: four byte steps are bits(32) of the register
# with the word in (W4).
import Base
import ../../proof-kit/array.bend as Arr
import ../crc32.bend as Crc32
import ./crc.bend as Crc
import ./crcl.bend as L
import ./crct.bend as T

def wcons(-p: Nat, +h1: Bool, +h2: Bool, +t1: Word(p), +t2: Word(p), eh: {h1 == h2 : Bool}, et: {t1 == t2 : Word(p)}) -> {WCon{h1, t1} == WCon{h2, t2} : Word(1n+p)}:
  Equal.trans(Word(1n+p), WCon{h1, t1}, WCon{h2, t1}, WCon{h2, t2},
    Equal.cong(Bool, Word(1n+p), v => WCon{v, t1}, h1, h2, eh),
    Equal.cong(Word(p), Word(1n+p), v => WCon{h2, v}, t1, t2, et))

def b.X5(+c: Bool, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool) -> {Bool.xor(Bool.xor(Bool.xor(Bool.xor(c, q0), q1), q2), q3) == Bool.xor(c, Bool.xor(Bool.xor(Bool.xor(q3, q2), q1), q0)) : Bool}:
  match c q0 q1 q2 q3:
    case True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def w.X5(n: Nat, c: Word(n), q0: Word(n), q1: Word(n), q2: Word(n), q3: Word(n)) -> {Word.xor(n, Word.xor(n, Word.xor(n, Word.xor(n, c, q0), q1), q2), q3) == Word.xor(n, c, Word.xor(n, Word.xor(n, Word.xor(n, q3, q2), q1), q0)) : Word(n)}:
  match n c q0 q1 q2 q3:
    case 0n WNil{} WNil{} WNil{} WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+hc, +tc} WCon{+hq0, +tq0} WCon{+hq1, +tq1} WCon{+hq2, +tq2} WCon{+hq3, +tq3}:
      wcons(p, Bool.xor(Bool.xor(Bool.xor(Bool.xor(hc, hq0), hq1), hq2), hq3), Bool.xor(hc, Bool.xor(Bool.xor(Bool.xor(hq3, hq2), hq1), hq0)), Word.xor(p, Word.xor(p, Word.xor(p, Word.xor(p, tc, tq0), tq1), tq2), tq3), Word.xor(p, tc, Word.xor(p, Word.xor(p, Word.xor(p, tq3, tq2), tq1), tq0)), b.X5(hc, hq0, hq1, hq2, hq3), w.X5(p, tc, tq0, tq1, tq2, tq3))

def u.X5(+c: U32, +q0: U32, +q1: U32, +q2: U32, +q3: U32) -> {U32.xor(U32.xor(U32.xor(U32.xor(c, q0), q1), q2), q3) == U32.xor(c, U32.xor(U32.xor(U32.xor(q3, q2), q1), q0)) : U32}:
  match c q0 q1 q2 q3:
    case U32{+wc} U32{+wq0} U32{+wq1} U32{+wq2} U32{+wq3}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.xor(32n, Word.xor(32n, Word.xor(32n, Word.xor(32n, wc, wq0), wq1), wq2), wq3), Word.xor(32n, wc, Word.xor(32n, Word.xor(32n, Word.xor(32n, wq3, wq2), wq1), wq0)), w.X5(32n, wc, wq0, wq1, wq2, wq3))



def M24.w(w: Word(32n)) -> {U32.and(U32.shrn(U32{w}, 24n), 255) == U32.shrn(U32{w}, 24n) : U32}:
  match w:
    case WCon{b0, w_1}:
      match w_1:
        case WCon{b1, w_2}:
          match w_2:
            case WCon{b2, w_3}:
              match w_3:
                case WCon{b3, w_4}:
                  match w_4:
                    case WCon{b4, w_5}:
                      match w_5:
                        case WCon{b5, w_6}:
                          match w_6:
                            case WCon{b6, w_7}:
                              match w_7:
                                case WCon{b7, w_8}:
                                  match w_8:
                                    case WCon{b8, w_9}:
                                      match w_9:
                                        case WCon{b9, w_10}:
                                          match w_10:
                                            case WCon{b10, w_11}:
                                              match w_11:
                                                case WCon{b11, w_12}:
                                                  match w_12:
                                                    case WCon{b12, w_13}:
                                                      match w_13:
                                                        case WCon{b13, w_14}:
                                                          match w_14:
                                                            case WCon{b14, w_15}:
                                                              match w_15:
                                                                case WCon{b15, w_16}:
                                                                  match w_16:
                                                                    case WCon{b16, w_17}:
                                                                      match w_17:
                                                                        case WCon{b17, w_18}:
                                                                          match w_18:
                                                                            case WCon{b18, w_19}:
                                                                              match w_19:
                                                                                case WCon{b19, w_20}:
                                                                                  match w_20:
                                                                                    case WCon{b20, w_21}:
                                                                                      match w_21:
                                                                                        case WCon{b21, w_22}:
                                                                                          match w_22:
                                                                                            case WCon{b22, w_23}:
                                                                                              match w_23:
                                                                                                case WCon{b23, w_24}:
                                                                                                  match w_24:
                                                                                                    case WCon{b24, w_25}:
                                                                                                      match w_25:
                                                                                                        case WCon{b25, w_26}:
                                                                                                          match w_26:
                                                                                                            case WCon{b26, w_27}:
                                                                                                              match w_27:
                                                                                                                case WCon{b27, w_28}:
                                                                                                                  match w_28:
                                                                                                                    case WCon{b28, w_29}:
                                                                                                                      match w_29:
                                                                                                                        case WCon{b29, w_30}:
                                                                                                                          match w_30:
                                                                                                                            case WCon{b30, w_31}:
                                                                                                                              match w_31:
                                                                                                                                case WCon{b31, e}:
                                                                                                                                  match e:
                                                                                                                                    case WNil{}:
                                                                                                                                      L.LOW8(b24, b25, b26, b27, b28, b29, b30, b31, Word.zero(24n))

# the top byte of a register is below 256
def M24(+y: U32) -> {U32.and(U32.shrn(y, 24n), 255) == U32.shrn(y, 24n) : U32}:
  match y:
    case U32{w}:
      M24.w(w)

# eight steps: the register shifted, and its low byte's eight steps
def S(+y: U32) -> {Crc32.bits(8n, y) == U32.xor(U32.shrn(y, 8n), Crc32.bits(8n, U32.and(y, 255))) : U32}:
  Equal.trans(U32, Crc32.bits(8n, y), U32.xor(U32.shrn(y, 8n), Arr.D.bt.get(Crc.TT(), U32.and(y, 255))), U32.xor(U32.shrn(y, 8n), Crc32.bits(8n, U32.and(y, 255))),
  L.K8(y),
  Equal.cong(U32, U32, z => U32.xor(U32.shrn(y, 8n), z), Arr.D.bt.get(Crc.TT(), U32.and(y, 255)), Crc32.bits(8n, U32.and(y, 255)), T.TBL(y)))

def G(n: Nat, +y: U32) -> {Crc32.bits(n, Crc32.bits(8n, y)) == U32.xor(Crc32.bits(n, U32.shrn(y, 8n)), Crc32.bits(n, Crc32.bits(8n, U32.and(y, 255)))) : U32}:
  Equal.trans(U32, Crc32.bits(n, Crc32.bits(8n, y)), Crc32.bits(n, U32.xor(U32.shrn(y, 8n), Crc32.bits(8n, U32.and(y, 255)))), U32.xor(Crc32.bits(n, U32.shrn(y, 8n)), Crc32.bits(n, Crc32.bits(8n, U32.and(y, 255)))),
  Equal.cong(U32, U32, z => Crc32.bits(n, z), Crc32.bits(8n, y), U32.xor(U32.shrn(y, 8n), Crc32.bits(8n, U32.and(y, 255))), S(y)),
  L.BITS(n, U32.shrn(y, 8n), Crc32.bits(8n, U32.and(y, 255))))

def EXP0(+y: U32) -> {Crc32.bits(32n, y) == U32.xor(U32.xor(U32.xor(Crc32.bits(8n, U32.shrn(y, 24n)), Crc32.bits(16n, U32.and(U32.shrn(y, 16n), 255))), Crc32.bits(24n, U32.and(U32.shrn(y, 8n), 255))), Crc32.bits(32n, U32.and(y, 255))) : U32}:
  Equal.trans(U32, Crc32.bits(32n, y), U32.xor(Crc32.bits(24n, U32.shrn(y, 8n)), Crc32.bits(32n, U32.and(y, 255))), U32.xor(U32.xor(U32.xor(Crc32.bits(8n, U32.shrn(y, 24n)), Crc32.bits(16n, U32.and(U32.shrn(y, 16n), 255))), Crc32.bits(24n, U32.and(U32.shrn(y, 8n), 255))), Crc32.bits(32n, U32.and(y, 255))),
  G(24n, y),
  Equal.trans(U32, U32.xor(Crc32.bits(24n, U32.shrn(y, 8n)), Crc32.bits(32n, U32.and(y, 255))), U32.xor(U32.xor(Crc32.bits(16n, U32.shrn(y, 16n)), Crc32.bits(24n, U32.and(U32.shrn(y, 8n), 255))), Crc32.bits(32n, U32.and(y, 255))), U32.xor(U32.xor(U32.xor(Crc32.bits(8n, U32.shrn(y, 24n)), Crc32.bits(16n, U32.and(U32.shrn(y, 16n), 255))), Crc32.bits(24n, U32.and(U32.shrn(y, 8n), 255))), Crc32.bits(32n, U32.and(y, 255))),
    Equal.cong(U32, U32, z => U32.xor(z, Crc32.bits(32n, U32.and(y, 255))), Crc32.bits(24n, U32.shrn(y, 8n)), U32.xor(Crc32.bits(16n, U32.shrn(y, 16n)), Crc32.bits(24n, U32.and(U32.shrn(y, 8n), 255))), G(16n, U32.shrn(y, 8n))),
    Equal.cong(U32, U32, z => U32.xor(U32.xor(z, Crc32.bits(24n, U32.and(U32.shrn(y, 8n), 255))), Crc32.bits(32n, U32.and(y, 255))), Crc32.bits(16n, U32.shrn(y, 16n)), U32.xor(Crc32.bits(8n, U32.shrn(y, 24n)), Crc32.bits(16n, U32.and(U32.shrn(y, 16n), 255))), G(8n, U32.shrn(y, 16n)))))

# four byte steps, the word's bytes in order
def W4(+c: U32, +g: U32) -> {Crc32.byte(Crc32.byte(Crc32.byte(Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255)), U32.and(U32.shrn(g, 8n), 255)), U32.and(U32.shrn(g, 16n), 255)), U32.and(U32.shrn(g, 24n), 255)) == Crc32.bits(32n, U32.xor(c, g)) : U32}:
  Equal.trans(U32, Crc32.byte(Crc32.byte(Crc32.byte(Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255)), U32.and(U32.shrn(g, 8n), 255)), U32.and(U32.shrn(g, 16n), 255)), U32.and(U32.shrn(g, 24n), 255)), U32.xor(Crc32.bits(8n, Crc32.byte(Crc32.byte(Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255)), U32.and(U32.shrn(g, 8n), 255)), U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255))), Crc32.bits(32n, U32.xor(c, g)),
  L.BITS(8n, Crc32.byte(Crc32.byte(Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255)), U32.and(U32.shrn(g, 8n), 255)), U32.and(U32.shrn(g, 16n), 255)), U32.and(U32.shrn(g, 24n), 255)),
  Equal.trans(U32, U32.xor(Crc32.bits(8n, Crc32.byte(Crc32.byte(Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255)), U32.and(U32.shrn(g, 8n), 255)), U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255))), U32.xor(U32.xor(Crc32.bits(16n, Crc32.byte(Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255)), U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255))), Crc32.bits(32n, U32.xor(c, g)),
    Equal.cong(U32, U32, z => U32.xor(z, Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255))), Crc32.bits(8n, Crc32.byte(Crc32.byte(Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255)), U32.and(U32.shrn(g, 8n), 255)), U32.and(U32.shrn(g, 16n), 255))), U32.xor(Crc32.bits(16n, Crc32.byte(Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255)), U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), L.BITS(16n, Crc32.byte(Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255)), U32.and(U32.shrn(g, 8n), 255)), U32.and(U32.shrn(g, 16n), 255))),
    Equal.trans(U32, U32.xor(U32.xor(Crc32.bits(16n, Crc32.byte(Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255)), U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255))), U32.xor(U32.xor(U32.xor(Crc32.bits(24n, Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255))), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255))), Crc32.bits(32n, U32.xor(c, g)),
      Equal.cong(U32, U32, z => U32.xor(U32.xor(z, Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255))), Crc32.bits(16n, Crc32.byte(Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255)), U32.and(U32.shrn(g, 8n), 255))), U32.xor(Crc32.bits(24n, Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255))), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), L.BITS(24n, Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255)), U32.and(U32.shrn(g, 8n), 255))),
      Equal.trans(U32, U32.xor(U32.xor(U32.xor(Crc32.bits(24n, Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255))), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255))), U32.xor(U32.xor(U32.xor(U32.xor(Crc32.bits(32n, c), Crc32.bits(32n, U32.and(U32.shrn(g, 0n), 255))), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255))), Crc32.bits(32n, U32.xor(c, g)),
        Equal.cong(U32, U32, z => U32.xor(U32.xor(U32.xor(z, Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255))), Crc32.bits(24n, Crc32.byte(c, U32.and(U32.shrn(g, 0n), 255))), U32.xor(Crc32.bits(32n, c), Crc32.bits(32n, U32.and(U32.shrn(g, 0n), 255))), L.BITS(32n, c, U32.and(U32.shrn(g, 0n), 255))),
        Equal.trans(U32, U32.xor(U32.xor(U32.xor(U32.xor(Crc32.bits(32n, c), Crc32.bits(32n, U32.and(U32.shrn(g, 0n), 255))), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255))), U32.xor(Crc32.bits(32n, c), U32.xor(U32.xor(U32.xor(Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255)), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(32n, U32.and(U32.shrn(g, 0n), 255)))), Crc32.bits(32n, U32.xor(c, g)),
          u.X5(Crc32.bits(32n, c), Crc32.bits(32n, U32.and(U32.shrn(g, 0n), 255)), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255)), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255)), Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255))),
          Equal.trans(U32, U32.xor(Crc32.bits(32n, c), U32.xor(U32.xor(U32.xor(Crc32.bits(8n, U32.and(U32.shrn(g, 24n), 255)), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(32n, U32.and(U32.shrn(g, 0n), 255)))), U32.xor(Crc32.bits(32n, c), U32.xor(U32.xor(U32.xor(Crc32.bits(8n, U32.shrn(g, 24n)), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(32n, U32.and(U32.shrn(g, 0n), 255)))), Crc32.bits(32n, U32.xor(c, g)),
            Equal.cong(U32, U32, z => U32.xor(Crc32.bits(32n, c), U32.xor(U32.xor(U32.xor(Crc32.bits(8n, z), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(32n, U32.and(U32.shrn(g, 0n), 255)))), U32.and(U32.shrn(g, 24n), 255), U32.shrn(g, 24n), M24(g)),
            Equal.trans(U32, U32.xor(Crc32.bits(32n, c), U32.xor(U32.xor(U32.xor(Crc32.bits(8n, U32.shrn(g, 24n)), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(32n, U32.and(U32.shrn(g, 0n), 255)))), U32.xor(Crc32.bits(32n, c), Crc32.bits(32n, g)), Crc32.bits(32n, U32.xor(c, g)),
              Equal.cong(U32, U32, z => U32.xor(Crc32.bits(32n, c), z), U32.xor(U32.xor(U32.xor(Crc32.bits(8n, U32.shrn(g, 24n)), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(32n, U32.and(g, 255))), Crc32.bits(32n, g), Equal.sym(U32, Crc32.bits(32n, g), U32.xor(U32.xor(U32.xor(Crc32.bits(8n, U32.shrn(g, 24n)), Crc32.bits(16n, U32.and(U32.shrn(g, 16n), 255))), Crc32.bits(24n, U32.and(U32.shrn(g, 8n), 255))), Crc32.bits(32n, U32.and(g, 255))), EXP0(g))),
              Equal.sym(U32, Crc32.bits(32n, U32.xor(c, g)), U32.xor(Crc32.bits(32n, c), Crc32.bits(32n, g)), L.BITS(32n, c, g)))))))))
