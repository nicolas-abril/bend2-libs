# What the encoder writes (LAWS.bend's header, trailer and member): the
# header and trailer Sinks read back as their bytes (gzh's HDRB, TRLB,
# whose reversed reading RM masks each byte once more: XM, UAI), and
# gz_stream is the header's bytes, the batches' DEFLATE stream, the
# trailer's (gzl's SPR splits the batches' Sinks off the trailer's,
# gralha-deflate's concat reads Sinks as bytes; LA turns its lapp into
# List.append), on a Data copy of the batches (stl4's DUP) as gzl does.
import Base
import ../../deflate/proof/concat.bend as Cn
import ../../deflate/roundtrip.bend as R
import ../roundtrip.bend as GR
import ../gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ./gzl.bend as Gl
import ./gzh.bend as Gh
import ../../deflate/proof/stl4.bend as S4

# Masks
# -----

# XFL is a byte
def XM(c1: Bool, c2: Bool) -> {U32.and(Gz.pick(c1, 2, Gz.pick(c2, 4, 0)), 255) == Gz.pick(c1, 2, Gz.pick(c2, 4, 0)) : U32}:
  match c1:
    case True{}:
      {==}
    case False{}:
      match c2:
        case True{}:
          {==}
        case False{}:
          {==}

def BAI(a: Bool, b: Bool) -> {Bool.and(Bool.and(a, b), b) == Bool.and(a, b) : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      match b:
        case False{}:
          {==}
        case True{}:
          {==}

def WAI(n: Nat, w: Word(n), v: Word(n)) -> {Word.and(n, Word.and(n, w, v), v) == Word.and(n, w, v) : Word(n)}:
  match n:
    case 0n:
      match w v:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match w v:
        case WCon{+a, +at} WCon{+b, +bt}:
          Equal.trans(Word(1n+p), WCon{Bool.and(Bool.and(a, b), b), Word.and(p, Word.and(p, at, bt), bt)}, WCon{Bool.and(a, b), Word.and(p, Word.and(p, at, bt), bt)}, WCon{Bool.and(a, b), Word.and(p, at, bt)},
            Equal.cong(Bool, Word(1n+p), z => WCon{z, Word.and(p, Word.and(p, at, bt), bt)}, Bool.and(Bool.and(a, b), b), Bool.and(a, b), BAI(a, b)),
            Equal.cong(Word(p), Word(1n+p), z => WCon{Bool.and(a, b), z}, Word.and(p, Word.and(p, at, bt), bt), Word.and(p, at, bt), WAI(p, at, bt)))

# masking twice is masking once
def UAI(x: U32, y: U32) -> {U32.and(U32.and(x, y), y) == U32.and(x, y) : U32}:
  match x y:
    case U32{+w} U32{+v}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, Word.and(32n, w, v), v), Word.and(32n, w, v), WAI(32n, w, v))

# The header and the trailer
# --------------------------

def HD(+level: U32) -> {BL.sink_onto(Gz.header(Words.sink_new(), level), []) == [31, 139, 8, 0, 0, 0, 0, 0, Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 3] : List<&2, U32>}:
  -L = List<&2, U32>
  +X = Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0))
  Equal.trans(L, BL.sink_onto(Gz.header(Words.sink_new(), level), []), [31, 139, 8, 0, 0, 0, 0, 0, U32.and(X, 255), 3], [31, 139, 8, 0, 0, 0, 0, 0, X, 3],
    Gh.HDRB(level),
    Equal.cong(U32, L, z => [31, 139, 8, 0, 0, 0, 0, 0, z, 3], U32.and(X, 255), X, XM(U32.is_eq(level, 9), U32.is_eq(level, 1))))

# the eight bytes as RM reads them back, each masked twice but the top ones
def T8(+a0: U32, +a1: U32, +a2: U32, +a3: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32)
    -> {[U32.and(U32.and(a0, 255), 255), U32.and(U32.and(a1, 255), 255), U32.and(U32.and(a2, 255), 255), U32.and(a3, 255), U32.and(U32.and(b0, 255), 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)]
      == [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(b0, 255), U32.and(b1, 255), U32.and(b2, 255), U32.and(b3, 255)] : List<&2, U32>}:
  -L = List<&2, U32>
  Equal.trans(L, [U32.and(U32.and(a0, 255), 255), U32.and(U32.and(a1, 255), 255), U32.and(U32.and(a2, 255), 255), U32.and(a3, 255), U32.and(U32.and(b0, 255), 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], [U32.and(a0, 255), U32.and(U32.and(a1, 255), 255), U32.and(U32.and(a2, 255), 255), U32.and(a3, 255), U32.and(U32.and(b0, 255), 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(b0, 255), U32.and(b1, 255), U32.and(b2, 255), U32.and(b3, 255)],
    Equal.cong(U32, L, z => [z, U32.and(U32.and(a1, 255), 255), U32.and(U32.and(a2, 255), 255), U32.and(a3, 255), U32.and(U32.and(b0, 255), 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], U32.and(U32.and(a0, 255), 255), U32.and(a0, 255), UAI(a0, 255)),
    Equal.trans(L, [U32.and(a0, 255), U32.and(U32.and(a1, 255), 255), U32.and(U32.and(a2, 255), 255), U32.and(a3, 255), U32.and(U32.and(b0, 255), 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], [U32.and(a0, 255), U32.and(a1, 255), U32.and(U32.and(a2, 255), 255), U32.and(a3, 255), U32.and(U32.and(b0, 255), 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(b0, 255), U32.and(b1, 255), U32.and(b2, 255), U32.and(b3, 255)],
    Equal.cong(U32, L, z => [U32.and(a0, 255), z, U32.and(U32.and(a2, 255), 255), U32.and(a3, 255), U32.and(U32.and(b0, 255), 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], U32.and(U32.and(a1, 255), 255), U32.and(a1, 255), UAI(a1, 255)),
    Equal.trans(L, [U32.and(a0, 255), U32.and(a1, 255), U32.and(U32.and(a2, 255), 255), U32.and(a3, 255), U32.and(U32.and(b0, 255), 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(U32.and(b0, 255), 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(b0, 255), U32.and(b1, 255), U32.and(b2, 255), U32.and(b3, 255)],
    Equal.cong(U32, L, z => [U32.and(a0, 255), U32.and(a1, 255), z, U32.and(a3, 255), U32.and(U32.and(b0, 255), 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], U32.and(U32.and(a2, 255), 255), U32.and(a2, 255), UAI(a2, 255)),
    Equal.trans(L, [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(U32.and(b0, 255), 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(b0, 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(b0, 255), U32.and(b1, 255), U32.and(b2, 255), U32.and(b3, 255)],
    Equal.cong(U32, L, z => [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), z, U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], U32.and(U32.and(b0, 255), 255), U32.and(b0, 255), UAI(b0, 255)),
    Equal.trans(L, [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(b0, 255), U32.and(U32.and(b1, 255), 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(b0, 255), U32.and(b1, 255), U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(b0, 255), U32.and(b1, 255), U32.and(b2, 255), U32.and(b3, 255)],
    Equal.cong(U32, L, z => [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(b0, 255), z, U32.and(U32.and(b2, 255), 255), U32.and(b3, 255)], U32.and(U32.and(b1, 255), 255), U32.and(b1, 255), UAI(b1, 255)),
    Equal.cong(U32, L, z => [U32.and(a0, 255), U32.and(a1, 255), U32.and(a2, 255), U32.and(a3, 255), U32.and(b0, 255), U32.and(b1, 255), z, U32.and(b3, 255)], U32.and(U32.and(b2, 255), 255), U32.and(b2, 255), UAI(b2, 255)))))))

def TR(+crc: U32, +size: U32) -> {BL.sink_onto(Gz.trailer(Words.sink_new(), crc, size), []) == [U32.and(crc, 255), U32.and(U32.shrn(crc, 8n), 255), U32.and(U32.shrn(crc, 16n), 255), U32.and(U32.shrn(crc, 24n), 255), U32.and(size, 255), U32.and(U32.shrn(size, 8n), 255), U32.and(U32.shrn(size, 16n), 255), U32.and(U32.shrn(size, 24n), 255)] : List<&2, U32>}:
  -L = List<&2, U32>
  Equal.trans(L, BL.sink_onto(Gz.trailer(Words.sink_new(), crc, size), []), [U32.and(U32.and(crc, 255), 255), U32.and(U32.and(U32.shrn(crc, 8n), 255), 255), U32.and(U32.and(U32.shrn(crc, 16n), 255), 255), U32.and(U32.shrn(crc, 24n), 255), U32.and(U32.and(size, 255), 255), U32.and(U32.and(U32.shrn(size, 8n), 255), 255), U32.and(U32.and(U32.shrn(size, 16n), 255), 255), U32.and(U32.shrn(size, 24n), 255)], [U32.and(crc, 255), U32.and(U32.shrn(crc, 8n), 255), U32.and(U32.shrn(crc, 16n), 255), U32.and(U32.shrn(crc, 24n), 255), U32.and(size, 255), U32.and(U32.shrn(size, 8n), 255), U32.and(U32.shrn(size, 16n), 255), U32.and(U32.shrn(size, 24n), 255)],
    Gh.TRLB(crc, size),
    T8(crc, U32.shrn(crc, 8n), U32.shrn(crc, 16n), U32.shrn(crc, 24n), size, U32.shrn(size, 8n), U32.shrn(size, 16n), U32.shrn(size, 24n)))

# The member
# ----------

def LA(xs: List<&2, U32>, +ys: List<&2, U32>) -> {Cn.lapp(xs, ys) == List.append(&2, U32, xs, ys) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, Cn.lapp(t, ys), List.append(&2, U32, t, ys), LA(t, ys))

# the batches' Sinks in front of rest, for any batches (gzl's SPR for
# some), on a Data copy c of them (stl4's up(c))
def SPA(c: List<&2, List<&2, U32>>, +level: U32, +H: List<&2, U32>, -rest: List<&1, Words.Sink>, -acc: List<&2, U32>) -> {Cn.catb(R.stream_parts(level, S4.up(c), H, rest), acc) == Cn.lapp(Cn.catb(R.stream_parts(level, S4.up(c), H, []), []), Cn.catb(rest, acc)) : List<&2, U32>}:
  match c:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      Gl.SPR(S4.up(t), b, level, H, rest, acc)

# the member, for a Data copy c of the batches
def MBc(+level: U32, +crc: U32, +c: List<&2, List<&2, U32>>, +n: U32) -> {GR.gz_stream(level, crc, S4.up(c), n) == List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, S4.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))) : List<&2, U32>}:
  -L = List<&2, U32>
  Equal.trans(L, BL.sinks_bytes(Con{Gz.header(Words.sink_new(), level), R.stream_parts(level, S4.up(c), [], [Gz.trailer(Words.sink_new(), crc, n)])}), BL.sink_onto(Gz.header(Words.sink_new(), level), Cn.catb(R.stream_parts(level, S4.up(c), [], [Gz.trailer(Words.sink_new(), crc, n)]), [])), List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, S4.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), Cn.sb.cat(Con{Gz.header(Words.sink_new(), level), R.stream_parts(level, S4.up(c), [], [Gz.trailer(Words.sink_new(), crc, n)])}),
    Equal.trans(L, BL.sink_onto(Gz.header(Words.sink_new(), level), Cn.catb(R.stream_parts(level, S4.up(c), [], [Gz.trailer(Words.sink_new(), crc, n)]), [])), BL.sink_onto(Gz.header(Words.sink_new(), level), Cn.lapp(Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, S4.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), Equal.cong(L, L, z => BL.sink_onto(Gz.header(Words.sink_new(), level), z), Cn.catb(R.stream_parts(level, S4.up(c), [], [Gz.trailer(Words.sink_new(), crc, n)]), []), Cn.lapp(Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])), SPA(c, level, [], [Gz.trailer(Words.sink_new(), crc, n)], [])),
      Equal.trans(L, BL.sink_onto(Gz.header(Words.sink_new(), level), Cn.lapp(Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), Cn.lapp(BL.sink_onto(Gz.header(Words.sink_new(), level), []), Cn.lapp(Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, S4.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), Cn.so.split2(Gz.header(Words.sink_new(), level), [], Cn.lapp(Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))),
        Equal.trans(L, Cn.lapp(BL.sink_onto(Gz.header(Words.sink_new(), level), []), Cn.lapp(Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, S4.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))),
          Equal.trans(L, Cn.lapp(BL.sink_onto(Gz.header(Words.sink_new(), level), []), Cn.lapp(Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), Cn.lapp(Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))),
            LA(BL.sink_onto(Gz.header(Words.sink_new(), level), []), Cn.lapp(Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))),
            Equal.cong(L, L, z => List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), z), Cn.lapp(Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])), List.append(&2, U32, Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])), LA(Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))),
          Equal.cong(L, L, z => List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, z, BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), R.stream_bytes(level, S4.up(c)), Equal.sym(L, R.stream_bytes(level, S4.up(c)), Cn.catb(R.stream_parts(level, S4.up(c), [], []), []), Cn.sb.cat(R.stream_parts(level, S4.up(c), [], []))))))))

def MB(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, +n: U32, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {S4.up(c) == bs : List<&1, List<&2, U32>>}>) -> {GR.gz_stream(level, crc, bs, n) == List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, bs), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))) : List<&2, U32>}:
  match r:
    case (+c, +ec):
      -L = List<&2, U32>
      -LB = List<&1, List<&2, U32>>
      -U = S4.up(c)
      Equal.trans(L, GR.gz_stream(level, crc, bs, n), GR.gz_stream(level, crc, U, n), List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, bs), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))),
        Equal.cong(LB, L, x => GR.gz_stream(level, crc, x, n), bs, U, Equal.sym(LB, U, bs, ec)),
        Equal.trans(L, GR.gz_stream(level, crc, U, n), List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, U), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, bs), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))),
          MBc(level, crc, c, n),
          Equal.cong(LB, L, x => List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, x), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), U, bs, ec)))
