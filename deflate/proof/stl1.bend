# The stream law, part 1: the batches folded into one stream (PROOF-PLAN.md,
# "Top laws 2"). Each batch's fact (BATCHF: its Sinks' bits are a stream
# fs then a pad, empty unless final; fs well formed over the bytes before
# it with only its last block final iff final; fs decodes those bytes to
# them then the batch's; a bound on its output) is taken as an argument,
# one per batch (BL); SFOLD joins them as entile2's FOLD joins chunks.
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./decoder.bend as Dc
import ./chunks2.bend as C2
import ./enloop.bend as El
import ./entile.bend as Et
import ./entile2.bend as E2
import ./gzc.bend as Gc
import ./bhbrb.bend as Bb
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# Parts as bytes
# --------------

# a Parts tree's Sinks' bytes in front of acc
def PC(p: D.Parts, acc: List<&2, U32>) -> List<&2, U32>:
  match p:
    case D.OLeaf{ob}:
      BL.sink_onto(ob, acc)
    case D.ONode{l, r}:
      PC(l, PC(r, acc))

def PA(p: D.Parts, -rest: List<&1, Words.Sink>, -acc: List<&2, U32>) -> {Lk.catb(D.parts_list(p, rest), acc) == PC(p, Lk.catb(rest, acc)) : List<&2, U32>}:
  match p:
    case D.OLeaf{ob}:
      {==}
    case D.ONode{l, r}:
      Equal.trans(List<&2, U32>, Lk.catb(D.parts_list(l, D.parts_list(r, rest)), acc), PC(l, Lk.catb(D.parts_list(r, rest), acc)), PC(l, PC(r, Lk.catb(rest, acc))),
        PA(l, D.parts_list(r, rest), acc),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => PC(l, z), Lk.catb(D.parts_list(r, rest), acc), PC(r, Lk.catb(rest, acc)), PA(r, rest, acc)))

# concat's so.split2 with the lists erased
def UGL3(n: Nat, r: Array<U32> & U32, -l: List<&2, U32>, -acc: List<&2, U32>, +j: U32) -> {BL.unpack_list(BL.unpack_go(n, BL.unpack_put(r, Lk.lapp(l, acc)), j)) == Lk.lapp(BL.unpack_list(BL.unpack_go(n, BL.unpack_put(r, l), j)), acc) : List<&2, U32>}:
  match n, r:
    case 0n, (a, b):
      {==}
    case 1n+p, (a, b):
      UGL3(p, Words.byte_at(a, j), Con{b, l}, acc, (j - 1 : U32))

def UO3(k: Nat, a: Array<U32>, -l: List<&2, U32>, -acc: List<&2, U32>, +j: U32) -> {BL.unpack_list(BL.unpack_go(k, (a, Lk.lapp(l, acc)), j)) == Lk.lapp(BL.unpack_list(BL.unpack_go(k, (a, l), j)), acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      UGL3(p, Words.byte_at(a, j), l, acc, (j - 1 : U32))

def so.split3(ob: Words.Sink, -Y: List<&2, U32>, -acc: List<&2, U32>) -> {BL.sink_onto(ob, Lk.lapp(Y, acc)) == Lk.lapp(BL.sink_onto(ob, Y), acc) : List<&2, U32>}:
  match ob:
    case Words.Sink{a, cap, +pos}:
      UO3(U32.to_nat(pos), a, Y, acc, (pos - 1 : U32))

# a Parts tree's bytes go in front of whatever list it is given
def PCS(p: D.Parts, -Y: List<&2, U32>, -z: List<&2, U32>) -> {PC(p, Lk.lapp(Y, z)) == Lk.lapp(PC(p, Y), z) : List<&2, U32>}:
  match p:
    case D.OLeaf{ob}:
      so.split3(ob, Y, z)
    case D.ONode{l, r}:
      Equal.trans(List<&2, U32>, PC(l, PC(r, Lk.lapp(Y, z))), PC(l, Lk.lapp(PC(r, Y), z)), Lk.lapp(PC(l, PC(r, Y)), z),
        Equal.cong(List<&2, U32>, List<&2, U32>, w => PC(l, w), PC(r, Lk.lapp(Y, z)), Lk.lapp(PC(r, Y), z), PCS(r, Y, z)),
        PCS(l, PC(r, Y), z))

# a batch's output bytes
def SBP(+level: U32, +H: List<&2, U32>, +b: List<&2, U32>, +fin: Bool) -> {BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])) == PC(R.batch_parts(level, R.carry(H), b, fin), []) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []), PC(R.batch_parts(level, R.carry(H), b, fin), []),
    Lk.sb.cat(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])),
    PA(R.batch_parts(level, R.carry(H), b, fin), [], []))

# Byte lists
# ----------

def BU(+x: List<&2, U32>, +y: List<&2, U32>) -> {BL.bytes(Gc.uapp(x, y)) == Gc.uapp(BL.bytes(x), BL.bytes(y)) : List<&2, U32>}:
  match x:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{BL.byte(a), l}, BL.bytes(Gc.uapp(t, y)), Gc.uapp(BL.bytes(t), BL.bytes(y)), BU(t, y))

def OU(+x: List<&2, U32>, +y: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(Gc.uapp(x, y), h) == St.onto(y, St.onto(x, h)) : List<&2, U32>}:
  match x:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      OU(t, y, Con{a, h})

# cat_bytes(b, t)'s bytes onto h: b's, then t's
def OCB(+b: List<&2, U32>, +t: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(BL.bytes(R.cat_bytes(b, t)), h) == St.onto(BL.bytes(t), St.onto(BL.bytes(b), h)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, St.onto(BL.bytes(R.cat_bytes(b, t)), h), St.onto(BL.bytes(Gc.uapp(b, t)), h), St.onto(BL.bytes(t), St.onto(BL.bytes(b), h)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(BL.bytes(l), h), R.cat_bytes(b, t), Gc.uapp(b, t), Gc.cat.app(b, t)),
    Equal.trans(List<&2, U32>, St.onto(BL.bytes(Gc.uapp(b, t)), h), St.onto(Gc.uapp(BL.bytes(b), BL.bytes(t)), h), St.onto(BL.bytes(t), St.onto(BL.bytes(b), h)),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(l, h), BL.bytes(Gc.uapp(b, t)), Gc.uapp(BL.bytes(b), BL.bytes(t)), BU(b, t)),
      OU(BL.bytes(b), BL.bytes(t), h)))

# the history after a batch, as bytes
def BPB(+b: List<&2, U32>, +H: List<&2, U32>) -> {BL.bytes(R.push_bytes(b, H)) == St.onto(BL.bytes(b), BL.bytes(H)) : List<&2, U32>}:
  match b:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      BPB(t, Con{a, H})

def LL(+x: List<&2, U32>, +y: List<&2, U32>) -> {Pk.lenn(Lk.lapp(x, y)) == Nat.add(Pk.lenn(x), Pk.lenn(y)) : Nat}:
  match x:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(Lk.lapp(t, y)), Nat.add(Pk.lenn(t), Pk.lenn(y)), LL(t, y))

# The per-batch interface
# -----------------------

# a batch's output bound, doubled: 2 out <= 3 len(b) + 2^15
def BG(+b: List<&2, U32>, +Cb: Nat) -> Nat:
  Nat.add(Nat.add(Pk.lenn(b), Nat.double(Pk.lenn(b))), Cb)

# the batch worker's conclusion for batch b after the bytes H (most recent
# first; the dictionary is carry(H)), final iff fin (Q: 2^15, the window)
def BATCHF(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, +fin: Bool, +Q: Nat, +Cb: Nat) -> Data:
  Sigma<&2, &2, List<&2, St.Fb>, fs => Sigma<&2, &2, List<&2, Bool>, Pd =>
  Sigma<&2, &2, {Sp.bbits(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []))) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, _ =>
  Sigma<&2, &2, {Et.pl(fin, Pd) == True{} : Bool}, _ =>
  Sigma<&2, &2, {St.sem(fs, BL.bytes(H)) == St.onto(BL.bytes(b), BL.bytes(H)) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {El.wfc(fs, BL.bytes(H), Q, fin) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Dc.isnilF(fs) == False{} : Bool}, _ =>
  {Nat.is_lt(Nat.double(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])))), 1n+BG(b, Cb)) == True{} : Bool}>>>>>>>

# a batch's output bound (the batch worker's second fact)
def BLEN(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, +fin: Bool, +Cb: Nat) -> Data:
  {Nat.is_lt(Nat.double(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])))), 1n+BG(b, Cb)) == True{} : Bool}

# per batch: bhbrb's BRH (its stream over the bytes before it) and BLEN, each
# over the bytes before it, only the last final
def BL(+level: U32, bs: List<&1, List<&2, U32>>, +H: List<&2, U32>, +Q: Nat, +Cb: Nat) -> Data:
  match bs:
    case Nil{}:
      {0n == 0n : Nat}
    case Con{b, Nil{}}:
      Sigma<&2, &2, Bb.BRH(level, H, b, True{}, Q), _ => BLEN(level, b, H, True{}, Cb)>
    case Con{+b, Con{c, u}}:
      Sigma<&2, &2, Sigma<&2, &2, Bb.BRH(level, H, b, False{}, Q), _ => BLEN(level, b, H, False{}, Cb)>, _ => BL(level, Con{c, u}, R.push_bytes(b, H), Q, Cb)>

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

# the batches' Sinks from history H as one stream; Z, T and M are the
# stream's bytes, the batches' bytes and the bound as Data (bs is not Data)
def SF(+level: U32, -bs: List<&1, List<&2, U32>>, +H: List<&2, U32>, +Q: Nat, +Cb: Nat) -> Data:
  Sigma<&2, &2, List<&2, St.Fb>, fs => Sigma<&2, &2, List<&2, Bool>, Pd => Sigma<&2, &2, List<&2, U32>, Z => Sigma<&2, &2, List<&2, U32>, T => Sigma<&2, &2, Nat, M =>
  Sigma<&2, &2, {Lk.catb(R.stream_parts(level, bs, H, []), []) == Z : List<&2, U32>}, _ =>
  Sigma<&2, &2, {R.all_bytes(bs) == T : List<&2, U32>}, _ =>
  Sigma<&2, &2, {MB(bs, Cb) == M : Nat}, _ =>
  Sigma<&2, &2, {Sp.bbits(Z) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, _ =>
  Sigma<&2, &2, {St.sem(fs, BL.bytes(H)) == St.onto(BL.bytes(T), BL.bytes(H)) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {El.wfc(fs, BL.bytes(H), Q, True{}) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Dc.isnilF(fs) == False{} : Bool}, _ =>
  Sigma<&2, &2, {Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+M) == True{} : Bool}, _ =>
  {Et.pl(True{}, Pd) == True{} : Bool}>>>>>>>>>>>>>

# a batch's facts on catb instead of sinks_bytes (generic in fin: with a
# literal flag the checker unfolds compress)
def BB(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, +fin: Bool, +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>,
    +hz: {Sp.bbits(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []))) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>})
    -> {Sp.bbits(Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), [])) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, Sp.bbits(Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), [])), Sp.bbits(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []))), Sp.app(St.enc(fs, 0n), Pd),
    Equal.cong(List<&2, U32>, List<&2, Bool>, l => Sp.bbits(l), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []), BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])),
      Equal.sym(List<&2, U32>, BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []), Lk.sb.cat(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])))), hz)

def BLN(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, +fin: Bool, +Cb: Nat,
    +hl: {Nat.is_lt(Nat.double(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])))), 1n+BG(b, Cb)) == True{} : Bool})
    -> {Nat.is_lt(Nat.double(Pk.lenn(Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []))), 1n+BG(b, Cb)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.double(Pk.lenn(Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []))), 1n+BG(b, Cb)), Nat.is_lt(Nat.double(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])))), 1n+BG(b, Cb)), True{},
    Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Nat.double(Pk.lenn(l)), 1n+BG(b, Cb)), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []), BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])),
      Equal.sym(List<&2, U32>, BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []), Lk.sb.cat(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])))), hl)

def BO1(+b: List<&2, U32>, +H: List<&2, U32>, +fs: List<&2, St.Fb>, +hs: {St.sem(fs, BL.bytes(H)) == St.onto(BL.bytes(b), BL.bytes(H)) : List<&2, U32>}) -> {St.sem(fs, BL.bytes(H)) == St.onto(BL.bytes(R.all_bytes([b])), BL.bytes(H)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, St.sem(fs, BL.bytes(H)), St.onto(BL.bytes(b), BL.bytes(H)), St.onto(BL.bytes(R.cat_bytes(b, [])), BL.bytes(H)), hs,
    Equal.sym(List<&2, U32>, St.onto(BL.bytes(R.cat_bytes(b, [])), BL.bytes(H)), St.onto(BL.bytes(b), BL.bytes(H)), OCB(b, [], BL.bytes(H))))

def SP1(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>) -> {R.stream_parts(level, [b], H, []) == D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []) : List<&1, Words.Sink>}:
  {==}

def LAST1(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, +Q: Nat, +Cb: Nat, +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>,
    +hz: {Sp.bbits(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []))) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>},
    +hs: {St.sem(fs, BL.bytes(H)) == St.onto(BL.bytes(b), BL.bytes(H)) : List<&2, U32>}, +hw: {El.wfc(fs, BL.bytes(H), Q, True{}) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +hl: {Nat.is_lt(Nat.double(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), [])))), 1n+BG(b, Cb)) == True{} : Bool}, +hp: {Et.pl(True{}, Pd) == True{} : Bool})
    -> SF(level, [b], H, Q, Cb):
  +eZ = Equal.cong(List<&1, Words.Sink>, List<&2, U32>, l => Lk.catb(l, []), R.stream_parts(level, [b], H, []), D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []), SP1(level, b, H))
  +eo = Equal.trans(List<&2, U32>, St.sem(fs, BL.bytes(H)), St.onto(BL.bytes(b), BL.bytes(H)), St.onto(BL.bytes(R.cat_bytes(b, [])), BL.bytes(H)), hs,
    Equal.sym(List<&2, U32>, St.onto(BL.bytes(R.cat_bytes(b, [])), BL.bytes(H)), St.onto(BL.bytes(b), BL.bytes(H)), OCB(b, [], BL.bytes(H))))
  (fs, (Pd, (Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []), []), (R.cat_bytes(b, []), (BG(b, Cb), (eZ, ({==}, ({==}, (BB(level, b, H, True{}, fs, Pd, hz), (eo, (hw, (hne, (BLN(level, b, H, True{}, Cb, hl), hp)))))))))))))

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
                              LAST1(level, b, H, Q, Cb, fs, Pd, hz, hs, hw, hne, hl, hp)

# Joining a batch that is not the last
# ------------------------------------

def SP2(+level: U32, +b: List<&2, U32>, +c: List<&2, U32>, -u: List<&1, List<&2, U32>>, +H: List<&2, U32>) -> {R.stream_parts(level, Con{b, Con{c, u}}, H, []) == D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), [])) : List<&1, Words.Sink>}:
  {==}

# the stream's bytes: the batch's, then the rest's
def EZ(+level: U32, +b: List<&2, U32>, +c: List<&2, U32>, -u: List<&1, List<&2, U32>>, +H: List<&2, U32>) -> {Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, H, []), []) == Lk.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), [])) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, H, []), []), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), [])), []), Lk.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), [])),
    Equal.cong(List<&1, Words.Sink>, List<&2, U32>, l => Lk.catb(l, []), R.stream_parts(level, Con{b, Con{c, u}}, H, []), D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), [])), SP2(level, b, c, u, H)),
    Equal.trans(List<&2, U32>, Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), [])), []), PC(R.batch_parts(level, R.carry(H), b, False{}), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), [])), Lk.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), [])),
      PA(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), []), PCS(R.batch_parts(level, R.carry(H), b, False{}), [], Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), []))))

def STEP1(+level: U32, +b: List<&2, U32>, +c: List<&2, U32>, -u: List<&1, List<&2, U32>>, +H: List<&2, U32>, +Q: Nat, +Cb: Nat,
    +f1: List<&2, St.Fb>, +P1: List<&2, Bool>, +hz1: {Sp.bbits(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), []))) == Sp.app(St.enc(f1, 0n), P1) : List<&2, Bool>}, +hp1: {Et.pl(False{}, P1) == True{} : Bool},
    +hs1: {St.sem(f1, BL.bytes(H)) == St.onto(BL.bytes(b), BL.bytes(H)) : List<&2, U32>}, +hw1: {El.wfc(f1, BL.bytes(H), Q, False{}) == True{} : Bool}, +hne1: {Dc.isnilF(f1) == False{} : Bool},
    +hl1: {Nat.is_lt(Nat.double(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), [])))), 1n+BG(b, Cb)) == True{} : Bool},
    +f2: List<&2, St.Fb>, +P2: List<&2, Bool>, +Z2: List<&2, U32>, +T2: List<&2, U32>, +M2: Nat,
    +eZ2: {Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), []) == Z2 : List<&2, U32>}, +eT2: {R.all_bytes(Con{c, u}) == T2 : List<&2, U32>}, +eM2: {MB(Con{c, u}, Cb) == M2 : Nat},
    +eb2: {Sp.bbits(Z2) == Sp.app(St.enc(f2, 0n), P2) : List<&2, Bool>},
    +hs2: {St.sem(f2, BL.bytes(R.push_bytes(b, H))) == St.onto(BL.bytes(T2), BL.bytes(R.push_bytes(b, H))) : List<&2, U32>}, +hw2: {El.wfc(f2, BL.bytes(R.push_bytes(b, H)), Q, True{}) == True{} : Bool}, +hne2: {Dc.isnilF(f2) == False{} : Bool},
    +hl2: {Nat.is_lt(Nat.double(Pk.lenn(Z2)), 1n+M2) == True{} : Bool}, +hp2: {Et.pl(True{}, P2) == True{} : Bool})
    -> SF(level, Con{b, Con{c, u}}, H, Q, Cb):
  +eZ = Equal.trans(List<&2, U32>, Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, H, []), []), Lk.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), [])), Lk.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Z2), EZ(level, b, c, u, H),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), l), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), []), Z2, eZ2))
  +eT = Equal.cong(List<&2, U32>, List<&2, U32>, l => R.cat_bytes(b, l), R.all_bytes(Con{c, u}), T2, eT2)
  +eM = Equal.cong(Nat, Nat, k => Nat.add(BG(b, Cb), k), MB(Con{c, u}, Cb), M2, eM2)
  +ep = PA(R.batch_parts(level, R.carry(H), b, False{}), [], [])
  +e1 = Equal.trans(List<&2, Bool>, Sp.bbits(PC(R.batch_parts(level, R.carry(H), b, False{}), [])), Sp.bbits(Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), []), [])), Sp.app(St.enc(f1, 0n), P1),
    Equal.cong(List<&2, U32>, List<&2, Bool>, l => Sp.bbits(l), PC(R.batch_parts(level, R.carry(H), b, False{}), []), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), []), []), Equal.sym(List<&2, U32>, Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), []), []), PC(R.batch_parts(level, R.carry(H), b, False{}), []), ep)),
    BB(level, b, H, False{}, f1, P1, hz1))
  +eb = Equal.trans(List<&2, Bool>, Sp.bbits(Lk.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Z2)), Sp.app(Sp.bbits(PC(R.batch_parts(level, R.carry(H), b, False{}), [])), Sp.bbits(Z2)), Sp.app(St.enc(El.fapp(f1, f2), 0n), P2),
    E2.bb.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Z2),
    Equal.trans(List<&2, Bool>, Sp.app(Sp.bbits(PC(R.batch_parts(level, R.carry(H), b, False{}), [])), Sp.bbits(Z2)), Sp.app(Sp.bbits(PC(R.batch_parts(level, R.carry(H), b, False{}), [])), Sp.app(St.enc(f2, 0n), P2)), Sp.app(St.enc(El.fapp(f1, f2), 0n), P2),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(Sp.bbits(PC(R.batch_parts(level, R.carry(H), b, False{}), [])), l), Sp.bbits(Z2), Sp.app(St.enc(f2, 0n), P2), eb2),
      Et.JN(f1, f2, P2, PC(R.batch_parts(level, R.carry(H), b, False{}), []), P1, e1, hp1)))
  +eh = Equal.trans(List<&2, U32>, St.sem(f1, BL.bytes(H)), St.onto(BL.bytes(b), BL.bytes(H)), BL.bytes(R.push_bytes(b, H)), hs1, Equal.sym(List<&2, U32>, BL.bytes(R.push_bytes(b, H)), St.onto(BL.bytes(b), BL.bytes(H)), BPB(b, H)))
  +es = Equal.trans(List<&2, U32>, St.sem(El.fapp(f1, f2), BL.bytes(H)), St.sem(f2, St.sem(f1, BL.bytes(H))), St.onto(BL.bytes(R.cat_bytes(b, T2)), BL.bytes(H)),
    El.sem.fapp(f1, f2, BL.bytes(H)),
    Equal.trans(List<&2, U32>, St.sem(f2, St.sem(f1, BL.bytes(H))), St.sem(f2, BL.bytes(R.push_bytes(b, H))), St.onto(BL.bytes(R.cat_bytes(b, T2)), BL.bytes(H)),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => St.sem(f2, z), St.sem(f1, BL.bytes(H)), BL.bytes(R.push_bytes(b, H)), eh),
      Equal.trans(List<&2, U32>, St.sem(f2, BL.bytes(R.push_bytes(b, H))), St.onto(BL.bytes(T2), BL.bytes(R.push_bytes(b, H))), St.onto(BL.bytes(R.cat_bytes(b, T2)), BL.bytes(H)), hs2,
        Equal.trans(List<&2, U32>, St.onto(BL.bytes(T2), BL.bytes(R.push_bytes(b, H))), St.onto(BL.bytes(T2), St.onto(BL.bytes(b), BL.bytes(H))), St.onto(BL.bytes(R.cat_bytes(b, T2)), BL.bytes(H)),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => St.onto(BL.bytes(T2), z), BL.bytes(R.push_bytes(b, H)), St.onto(BL.bytes(b), BL.bytes(H)), BPB(b, H)),
          Equal.sym(List<&2, U32>, St.onto(BL.bytes(R.cat_bytes(b, T2)), BL.bytes(H)), St.onto(BL.bytes(T2), St.onto(BL.bytes(b), BL.bytes(H))), OCB(b, T2, BL.bytes(H)))))))
  +hy = Equal.trans(Bool, El.wfc(f2, St.sem(f1, BL.bytes(H)), Q, True{}), El.wfc(f2, BL.bytes(R.push_bytes(b, H)), Q, True{}), True{}, Equal.cong(List<&2, U32>, Bool, z => El.wfc(f2, z, Q, True{}), St.sem(f1, BL.bytes(H)), BL.bytes(R.push_bytes(b, H)), eh), hw2)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.double(Pk.lenn(PC(R.batch_parts(level, R.carry(H), b, False{}), []))), 1n+BG(b, Cb)), Nat.is_lt(Nat.double(Pk.lenn(Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), []), []))), 1n+BG(b, Cb)), True{},
    Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Nat.double(Pk.lenn(l)), 1n+BG(b, Cb)), PC(R.batch_parts(level, R.carry(H), b, False{}), []), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), []), []), Equal.sym(List<&2, U32>, Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), []), []), PC(R.batch_parts(level, R.carry(H), b, False{}), []), ep)),
    BLN(level, b, H, False{}, Cb, hl1))
  +eL = Equal.trans(Nat, Nat.double(Pk.lenn(Lk.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Z2))), Nat.double(Nat.add(Pk.lenn(PC(R.batch_parts(level, R.carry(H), b, False{}), [])), Pk.lenn(Z2))), Nat.add(Nat.double(Pk.lenn(PC(R.batch_parts(level, R.carry(H), b, False{}), []))), Nat.double(Pk.lenn(Z2))),
    Equal.cong(Nat, Nat, k => Nat.double(k), Pk.lenn(Lk.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Z2)), Nat.add(Pk.lenn(PC(R.batch_parts(level, R.carry(H), b, False{}), [])), Pk.lenn(Z2)), LL(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Z2)),
    Arr.C4.Nat.double_add(Pk.lenn(PC(R.batch_parts(level, R.carry(H), b, False{}), [])), Pk.lenn(Z2)))
  +hl = Equal.trans(Bool, Nat.is_lt(Nat.double(Pk.lenn(Lk.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Z2))), 1n+Nat.add(BG(b, Cb), M2)), Nat.is_lt(Nat.add(Nat.double(Pk.lenn(PC(R.batch_parts(level, R.carry(H), b, False{}), []))), Nat.double(Pk.lenn(Z2))), 1n+Nat.add(BG(b, Cb), M2)), True{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+Nat.add(BG(b, Cb), M2)), Nat.double(Pk.lenn(Lk.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Z2))), Nat.add(Nat.double(Pk.lenn(PC(R.batch_parts(level, R.carry(H), b, False{}), []))), Nat.double(Pk.lenn(Z2))), eL),
    Nt.add.le(Nat.double(Pk.lenn(PC(R.batch_parts(level, R.carry(H), b, False{}), []))), Nat.double(Pk.lenn(Z2)), BG(b, Cb), M2, h1, hl2))
  (El.fapp(f1, f2), (P2, (Lk.lapp(PC(R.batch_parts(level, R.carry(H), b, False{}), []), Z2), (R.cat_bytes(b, T2), (Nat.add(BG(b, Cb), M2), (eZ, (eT, (eM, (eb, (es, (El.wfc.app(f1, f2, BL.bytes(H), Q, True{}, hw1, hy, hne2), (El.ne.fapp(f1, f2, hne1), (hl, hp2)))))))))))))

def STEP2(+level: U32, +b: List<&2, U32>, +c: List<&2, U32>, -u: List<&1, List<&2, U32>>, +H: List<&2, U32>, +Q: Nat, +Cb: Nat,
    +f1: List<&2, St.Fb>, +P1: List<&2, Bool>, +hz1: {Sp.bbits(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), []))) == Sp.app(St.enc(f1, 0n), P1) : List<&2, Bool>}, +hp1: {Et.pl(False{}, P1) == True{} : Bool},
    +hs1: {St.sem(f1, BL.bytes(H)) == St.onto(BL.bytes(b), BL.bytes(H)) : List<&2, U32>}, +hw1: {El.wfc(f1, BL.bytes(H), Q, False{}) == True{} : Bool}, +hne1: {Dc.isnilF(f1) == False{} : Bool},
    +hl1: {Nat.is_lt(Nat.double(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), [])))), 1n+BG(b, Cb)) == True{} : Bool},
    sf: SF(level, Con{c, u}, R.push_bytes(b, H), Q, Cb)) -> SF(level, Con{b, Con{c, u}}, H, Q, Cb):
  match sf:
    case (+f2, g0):
      match g0:
        case (+P2, g1):
          match g1:
            case (+Z2, g2):
              match g2:
                case (+T2, g3):
                  match g3:
                    case (+M2, g4):
                      match g4:
                        case (+eZ2, g5):
                          match g5:
                            case (+eT2, g6):
                              match g6:
                                case (+eM2, g7):
                                  match g7:
                                    case (+eb2, g8):
                                      match g8:
                                        case (+hs2, g9):
                                          match g9:
                                            case (+hw2, g10):
                                              match g10:
                                                case (+hne2, g11):
                                                  match g11:
                                                    case (+hl2, +hp2):
                                                      STEP1(level, b, c, u, H, Q, Cb, f1, P1, hz1, hp1, hs1, hw1, hne1, hl1, f2, P2, Z2, T2, M2, eZ2, eT2, eM2, eb2, hs2, hw2, hne2, hl2, hp2)

def STEP(+level: U32, +b: List<&2, U32>, +c: List<&2, U32>, -u: List<&1, List<&2, U32>>, +H: List<&2, U32>, +Q: Nat, +Cb: Nat,
    bf: BATCHF(level, b, H, False{}, Q, Cb), sf: SF(level, Con{c, u}, R.push_bytes(b, H), Q, Cb)) -> SF(level, Con{b, Con{c, u}}, H, Q, Cb):
  match bf:
    case (+f1, g1):
      match g1:
        case (+P1, g2):
          match g2:
            case (+hz1, g3):
              match g3:
                case (+hp1, g4):
                  match g4:
                    case (+hs1, g5):
                      match g5:
                        case (+hw1, g6):
                          match g6:
                            case (+hne1, +hl1):
                              STEP2(level, b, c, u, H, Q, Cb, f1, P1, hz1, hp1, hs1, hw1, hne1, hl1, sf)

# BRH and BLEN as BATCHF
def BRF(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, +fin: Bool, +Q: Nat, +Cb: Nat, br: Bb.BRH(level, H, b, fin, Q), +hl: BLEN(level, b, H, fin, Cb)) -> BATCHF(level, b, H, fin, Q, Cb):
  match br:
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
                        case (+hw, +hne):
                          (fs, (Pd, (hz, (hp, (Equal.trans(List<&2, U32>, St.sem(fs, BL.bytes(H)), BL.bytes(R.push_bytes(b, H)), St.onto(BL.bytes(b), BL.bytes(H)), hs, BPB(b, H)), (hw, (hne, hl)))))))

# Exported: the batches folded into one stream from history H
def SFOLD(t: List<&1, List<&2, U32>>, +b: List<&2, U32>, +level: U32, +H: List<&2, U32>, +Q: Nat, +Cb: Nat, bl: BL(level, Con{b, t}, H, Q, Cb)) -> SF(level, Con{b, t}, H, Q, Cb):
  match t:
    case Nil{}:
      match bl:
        case (br, +hl):
          LAST(level, b, H, Q, Cb, BRF(level, b, H, True{}, Q, Cb, br, hl))
    case Con{+c, u}:
      match bl:
        case (bp, rest):
          match bp:
            case (br, +hl):
              STEP(level, b, c, u, H, Q, Cb, BRF(level, b, H, False{}, Q, Cb, br, hl), SFOLD(u, c, level, R.push_bytes(b, H), Q, Cb, rest))
