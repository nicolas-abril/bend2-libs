# The stream law, part 1: the batches folded into one stream (PROOF-PLAN.md,
# "Top laws 2"). Each batch's fact (BATCHF: its Sinks' bits are a stream
# fs then a pad, empty unless final; fs well formed over the bytes before
# it with only its last block final iff final; fs decodes those bytes to
# them then the batch's; a bound on its output) is taken as an argument,
# one per batch (BL); SFOLD joins them as entile2's FOLD joins chunks.
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ./packed.bend as Pk
import ./link.bend as Lk
import ./decoder.bend as Dc
import ./concat.bend as Cn
import ./chunks2.bend as C2
import ./enloop.bend as El
import ./entile.bend as Et
import ./entile2.bend as E2
import ./gzc.bend as Gc
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words

# Parts as bytes
# --------------

# a Parts tree's Sinks' bytes in front of acc
def PC(p: D.Parts, acc: List<&2, U32>) -> List<&2, U32>:
  match p:
    case D.OLeaf{ob}:
      R.sink_onto(ob, acc)
    case D.ONode{l, r}:
      PC(l, PC(r, acc))

def PA(p: D.Parts, -rest: List<&1, Words.Sink>, -acc: List<&2, U32>) -> {Cn.catb(D.parts_list(p, rest), acc) == PC(p, Cn.catb(rest, acc)) : List<&2, U32>}:
  match p:
    case D.OLeaf{ob}:
      {==}
    case D.ONode{l, r}:
      Equal.trans(List<&2, U32>, Cn.catb(D.parts_list(l, D.parts_list(r, rest)), acc), PC(l, Cn.catb(D.parts_list(r, rest), acc)), PC(l, PC(r, Cn.catb(rest, acc))),
        PA(l, D.parts_list(r, rest), acc),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => PC(l, z), Cn.catb(D.parts_list(r, rest), acc), PC(r, Cn.catb(rest, acc)), PA(r, rest, acc)))

# concat's so.split2 with the lists erased
def UGL3(n: Nat, r: Array<U32> & U32, -l: List<&2, U32>, -acc: List<&2, U32>, +j: U32) -> {R.unpack_list(R.unpack_go(n, R.unpack_put(r, Cn.lapp(l, acc)), j)) == Cn.lapp(R.unpack_list(R.unpack_go(n, R.unpack_put(r, l), j)), acc) : List<&2, U32>}:
  match n, r:
    case 0n, (a, b):
      {==}
    case 1n+p, (a, b):
      UGL3(p, Words.byte_at(a, j), Con{b, l}, acc, (j - 1 : U32))

def UO3(k: Nat, a: Array<U32>, -l: List<&2, U32>, -acc: List<&2, U32>, +j: U32) -> {R.unpack_list(R.unpack_go(k, (a, Cn.lapp(l, acc)), j)) == Cn.lapp(R.unpack_list(R.unpack_go(k, (a, l), j)), acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      UGL3(p, Words.byte_at(a, j), l, acc, (j - 1 : U32))

def so.split3(ob: Words.Sink, -Y: List<&2, U32>, -acc: List<&2, U32>) -> {R.sink_onto(ob, Cn.lapp(Y, acc)) == Cn.lapp(R.sink_onto(ob, Y), acc) : List<&2, U32>}:
  match ob:
    case Words.Sink{a, cap, +pos}:
      UO3(U32.to_nat(pos), a, Y, acc, (pos - 1 : U32))

# a Parts tree's bytes go in front of whatever list it is given
def PCS(p: D.Parts, -Y: List<&2, U32>, -z: List<&2, U32>) -> {PC(p, Cn.lapp(Y, z)) == Cn.lapp(PC(p, Y), z) : List<&2, U32>}:
  match p:
    case D.OLeaf{ob}:
      so.split3(ob, Y, z)
    case D.ONode{l, r}:
      Equal.trans(List<&2, U32>, PC(l, PC(r, Cn.lapp(Y, z))), PC(l, Cn.lapp(PC(r, Y), z)), Cn.lapp(PC(l, PC(r, Y)), z),
        Equal.cong(List<&2, U32>, List<&2, U32>, w => PC(l, w), PC(r, Cn.lapp(Y, z)), Cn.lapp(PC(r, Y), z), PCS(r, Y, z)),
        PCS(l, PC(r, Y), z))

# a batch's output bytes
def SBP(+level: U32, +H: List<&2, U32>, +b: List<&2, U32>, +fin: Bool) -> {R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])) == PC(R.batch_parts(level, R.carry(H), b, fin), []) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])), Cn.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []), PC(R.batch_parts(level, R.carry(H), b, fin), []),
    Cn.sb.cat(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])),
    PA(R.batch_parts(level, R.carry(H), b, fin), [], []))

# Byte lists
# ----------

def BU(+x: List<&2, U32>, +y: List<&2, U32>) -> {R.bytes(Gc.uapp(x, y)) == Gc.uapp(R.bytes(x), R.bytes(y)) : List<&2, U32>}:
  match x:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{R.byte(a), l}, R.bytes(Gc.uapp(t, y)), Gc.uapp(R.bytes(t), R.bytes(y)), BU(t, y))

def OU(+x: List<&2, U32>, +y: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(Gc.uapp(x, y), h) == St.onto(y, St.onto(x, h)) : List<&2, U32>}:
  match x:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      OU(t, y, Con{a, h})

# cat_bytes(b, t)'s bytes onto h: b's, then t's
def OCB(+b: List<&2, U32>, +t: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(R.bytes(R.cat_bytes(b, t)), h) == St.onto(R.bytes(t), St.onto(R.bytes(b), h)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, St.onto(R.bytes(R.cat_bytes(b, t)), h), St.onto(R.bytes(Gc.uapp(b, t)), h), St.onto(R.bytes(t), St.onto(R.bytes(b), h)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(R.bytes(l), h), R.cat_bytes(b, t), Gc.uapp(b, t), Gc.cat.app(b, t)),
    Equal.trans(List<&2, U32>, St.onto(R.bytes(Gc.uapp(b, t)), h), St.onto(Gc.uapp(R.bytes(b), R.bytes(t)), h), St.onto(R.bytes(t), St.onto(R.bytes(b), h)),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(l, h), R.bytes(Gc.uapp(b, t)), Gc.uapp(R.bytes(b), R.bytes(t)), BU(b, t)),
      OU(R.bytes(b), R.bytes(t), h)))

# the history after a batch, as bytes
def BPB(+b: List<&2, U32>, +H: List<&2, U32>) -> {R.bytes(R.push_bytes(b, H)) == St.onto(R.bytes(b), R.bytes(H)) : List<&2, U32>}:
  match b:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      BPB(t, Con{a, H})

def LL(+x: List<&2, U32>, +y: List<&2, U32>) -> {Pk.lenn(Cn.lapp(x, y)) == Nat.add(Pk.lenn(x), Pk.lenn(y)) : Nat}:
  match x:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(Cn.lapp(t, y)), Nat.add(Pk.lenn(t), Pk.lenn(y)), LL(t, y))

# The per-batch interface
# -----------------------

# a batch's output bound, doubled: 2 out <= 3 len(b) + 2^15
def BG(+b: List<&2, U32>, +Cb: Nat) -> Nat:
  Nat.add(Nat.add(Pk.lenn(b), Nat.double(Pk.lenn(b))), Cb)

# the batch worker's conclusion for batch b after the bytes H (most recent
# first; the dictionary is carry(H)), final iff fin (Q: 2^15, the window)
def BATCHF(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, +fin: Bool, +Q: Nat, +Cb: Nat) -> Data:
  Sigma<&2, &2, List<&2, St.Fb>, fs => Sigma<&2, &2, List<&2, Bool>, Pd =>
  Sigma<&2, &2, {Sp.bbits(R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []))) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, _ =>
  Sigma<&2, &2, {Et.pl(fin, Pd) == True{} : Bool}, _ =>
  Sigma<&2, &2, {St.sem(fs, R.bytes(H)) == St.onto(R.bytes(b), R.bytes(H)) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {El.wfc(fs, R.bytes(H), Q, fin) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Dc.isnilF(fs) == False{} : Bool}, _ =>
  {Nat.is_lt(Nat.double(Pk.lenn(R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])))), 1n+BG(b, Cb)) == True{} : Bool}>>>>>>>

# one BATCHF per batch, each over the bytes before it, only the last final
def BL(+level: U32, bs: List<&1, List<&2, U32>>, +H: List<&2, U32>, +Q: Nat, +Cb: Nat) -> Data:
  match bs:
    case Nil{}:
      {0n == 0n : Nat}
    case Con{b, Nil{}}:
      BATCHF(level, b, H, True{}, Q, Cb)
    case Con{+b, Con{c, u}}:
      Sigma<&2, &2, BATCHF(level, b, H, False{}, Q, Cb), _ => BL(level, Con{c, u}, R.push_bytes(b, H), Q, Cb)>

# the batches' output bound, doubled
def MB(bs: List<&1, List<&2, U32>>, +Cb: Nat) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, Nil{}}:
      BG(b, Cb)
    case Con{+b, Con{c, u}}:
      Nat.add(BG(b, Cb), MB(Con{c, u}, Cb))

# The fold
# --------

# the batches' Sinks from history H as one stream
def SF(+level: U32, -bs: List<&1, List<&2, U32>>, +H: List<&2, U32>, +Q: Nat, +Cb: Nat) -> Data:
  Sigma<&2, &2, List<&2, St.Fb>, fs => Sigma<&2, &2, List<&2, Bool>, Pd =>
  Sigma<&2, &2, {Sp.bbits(Cn.catb(R.stream_parts(level, bs, H, []), [])) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, _ =>
  Sigma<&2, &2, {St.sem(fs, R.bytes(H)) == St.onto(R.bytes(R.all_bytes(bs)), R.bytes(H)) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {El.wfc(fs, R.bytes(H), Q, True{}) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Dc.isnilF(fs) == False{} : Bool}, _ =>
  {Nat.is_lt(Nat.double(Pk.lenn(Cn.catb(R.stream_parts(level, bs, H, []), []))), 1n+MB(bs, Cb)) == True{} : Bool}>>>>>>

# a batch's facts on catb instead of sinks_bytes (generic in fin: with a
# literal flag the checker unfolds compress)
def BB(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, +fin: Bool, +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>,
    +hz: {Sp.bbits(R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []))) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>})
    -> {Sp.bbits(Cn.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), [])) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, Sp.bbits(Cn.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), [])), Sp.bbits(R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []))), Sp.app(St.enc(fs, 0n), Pd),
    Equal.cong(List<&2, U32>, List<&2, Bool>, l => Sp.bbits(l), Cn.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []), R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])),
      Equal.sym(List<&2, U32>, R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])), Cn.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []), Cn.sb.cat(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])))), hz)

def BLN(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, +fin: Bool, +Cb: Nat,
    +hl: {Nat.is_lt(Nat.double(Pk.lenn(R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])))), 1n+BG(b, Cb)) == True{} : Bool})
    -> {Nat.is_lt(Nat.double(Pk.lenn(Cn.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []))), 1n+BG(b, Cb)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.double(Pk.lenn(Cn.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []))), 1n+BG(b, Cb)), Nat.is_lt(Nat.double(Pk.lenn(R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])))), 1n+BG(b, Cb)), True{},
    Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Nat.double(Pk.lenn(l)), 1n+BG(b, Cb)), Cn.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []), R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])),
      Equal.sym(List<&2, U32>, R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])), Cn.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []), Cn.sb.cat(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])))), hl)

def BO1(+b: List<&2, U32>, +H: List<&2, U32>, +fs: List<&2, St.Fb>, +hs: {St.sem(fs, R.bytes(H)) == St.onto(R.bytes(b), R.bytes(H)) : List<&2, U32>}) -> {St.sem(fs, R.bytes(H)) == St.onto(R.bytes(R.all_bytes([b])), R.bytes(H)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, St.sem(fs, R.bytes(H)), St.onto(R.bytes(b), R.bytes(H)), St.onto(R.bytes(R.cat_bytes(b, [])), R.bytes(H)), hs,
    Equal.sym(List<&2, U32>, St.onto(R.bytes(R.cat_bytes(b, [])), R.bytes(H)), St.onto(R.bytes(b), R.bytes(H)), OCB(b, [], R.bytes(H))))

def SP1(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>) -> {R.stream_parts(level, [b], H, []) == D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []) : List<&1, Words.Sink>}:
  {==}

def LAST1(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, +Q: Nat, +Cb: Nat, +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>,
    +hz: {Sp.bbits(R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []))) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>},
    +hs: {St.sem(fs, R.bytes(H)) == St.onto(R.bytes(b), R.bytes(H)) : List<&2, U32>}, +hw: {El.wfc(fs, R.bytes(H), Q, True{}) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +hl: {Nat.is_lt(Nat.double(Pk.lenn(R.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), [])))), 1n+BG(b, Cb)) == True{} : Bool})
    -> SF(level, [b], H, Q, Cb):
  +eb = Equal.trans(List<&2, Bool>, Sp.bbits(Cn.catb(R.stream_parts(level, [b], H, []), [])), Sp.bbits(Cn.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []), [])), Sp.app(St.enc(fs, 0n), Pd),
    Equal.cong(List<&1, Words.Sink>, List<&2, Bool>, l => Sp.bbits(Cn.catb(l, [])), R.stream_parts(level, [b], H, []), D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []), SP1(level, b, H)), BB(level, b, H, True{}, fs, Pd, hz))
  +el = Equal.trans(Bool, Nat.is_lt(Nat.double(Pk.lenn(Cn.catb(R.stream_parts(level, [b], H, []), []))), 1n+BG(b, Cb)), Nat.is_lt(Nat.double(Pk.lenn(Cn.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []), []))), 1n+BG(b, Cb)), True{},
    Equal.cong(List<&1, Words.Sink>, Bool, l => Nat.is_lt(Nat.double(Pk.lenn(Cn.catb(l, []))), 1n+BG(b, Cb)), R.stream_parts(level, [b], H, []), D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []), SP1(level, b, H)), BLN(level, b, H, True{}, Cb, hl))
  (fs, (Pd, (eb, (BO1(b, H, fs, hs), (hw, (hne, el))))))

def LAST(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, +Q: Nat, +Cb: Nat, bf: BATCHF(level, b, H, True{}, Q, Cb)) -> SF(level, [b], H, Q, Cb):
  match bf:
    case (+fs, g1):
      match g1:
        case (+Pd, g2):
          match g2:
            case (+hz, g3):
              match g3:
                case (+hp, g4):
                  match g4:
                    case (+hs, g5):
                      match g5:
                        case (+hw, g6):
                          match g6:
                            case (+hne, +hl):
                              LAST1(level, b, H, Q, Cb, fs, Pd, hz, hs, hw, hne, hl)
