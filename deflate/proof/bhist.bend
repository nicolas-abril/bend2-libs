# Batch Y, part (a): the history a batch is compressed after (PROOF-PLAN.md,
# "Batch Y"). roundtrip.bend's stream compresses batch b with dictionary
# carry(H), the last <= 32768 bytes of the history H (H most recent first,
# carry oldest first). The dictionary's bytes, most recent first, are the
# front of H's bytes (the rest is cold(H)), so blocks well formed over the
# dictionary decode the same over all of H (enhist's sem.ext / wfc.mono),
# and the batch's bytes after the dictionary, then cold(H), are the bytes
# of the next history push_bytes(b, H).
import Base
import ./stream.bend as St
import ./concat.bend as Cn
import ./enloop.bend as El
import ./enhist.bend as Eh
import ../roundtrip.bend as R
import ../../byte-words/lists.bend as BL

# Lists
# -----

# what carry_go leaves of h: all but its first n
def cdrop(n: Nat, h: List<&2, U32>) -> List<&2, U32>:
  match n, h:
    case 0n, h:
      h
    case 1n+p, Nil{}:
      []
    case 1n+p, Con{b, t}:
      cdrop(p, t)

# the history older than the dictionary
def cold(+h: List<&2, U32>) -> List<&2, U32>:
  cdrop(32768n, h)

# Exported: carry_go's bytes put onto nothing, then what it left
def CG(n: Nat, h: List<&2, U32>, +acc: List<&2, U32>) -> {St.onto(BL.bytes(acc), BL.bytes(h)) == Cn.lapp(St.onto(BL.bytes(R.carry_go(n, h, acc)), []), BL.bytes(cdrop(n, h))) : List<&2, U32>}:
  match n, h:
    case 0n, h:
      Eh.onto.ext(BL.bytes(acc), [], BL.bytes(h))
    case 1n+p, Nil{}:
      Equal.sym(List<&2, U32>, Cn.lapp(St.onto(BL.bytes(acc), []), []), St.onto(BL.bytes(acc), []), Cn.lapp.nil(St.onto(BL.bytes(acc), [])))
    case 1n+p, Con{b, t}:
      CG(p, t, Con{b, acc})

# Exported: H's bytes are the dictionary's (most recent first) then cold(H)'s
def CARRY(+h: List<&2, U32>) -> {BL.bytes(h) == Cn.lapp(St.onto(BL.bytes(R.carry(h)), []), BL.bytes(cold(h))) : List<&2, U32>}:
  CG(32768n, h, [])

# push_bytes on bytes is onto
def pbo(xs: List<&2, U32>, +h: List<&2, U32>) -> {BL.bytes(R.push_bytes(xs, h)) == St.onto(BL.bytes(xs), BL.bytes(h)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      pbo(t, Con{x, h})

def pb2(xs: List<&2, U32>, +acc: List<&2, U32>, +ys: List<&2, U32>) -> {R.push_bytes(R.push_bytes(xs, acc), ys) == R.push_bytes(acc, Cn.lapp(xs, ys)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      pb2(t, Con{x, acc}, ys)

# Exported: cat_bytes is append
def cat.app(+xs: List<&2, U32>, +ys: List<&2, U32>) -> {R.cat_bytes(xs, ys) == Cn.lapp(xs, ys) : List<&2, U32>}:
  pb2(xs, [], ys)

# Exported: bytes of an append
def bytes.app(xs: List<&2, U32>, +ys: List<&2, U32>) -> {BL.bytes(Cn.lapp(xs, ys)) == Cn.lapp(BL.bytes(xs), BL.bytes(ys)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{BL.byte(x), l}, BL.bytes(Cn.lapp(t, ys)), Cn.lapp(BL.bytes(t), BL.bytes(ys)), bytes.app(t, ys))

# Exported: an append onto h
def onto.app(xs: List<&2, U32>, +ys: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(Cn.lapp(xs, ys), h) == St.onto(ys, St.onto(xs, h)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      onto.app(t, ys, Con{x, h})

# Exported: the bytes of d ++ b, most recent first
def onto.cat(+d: List<&2, U32>, +b: List<&2, U32>) -> {St.onto(BL.bytes(R.cat_bytes(d, b)), []) == St.onto(BL.bytes(b), St.onto(BL.bytes(d), [])) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, St.onto(BL.bytes(R.cat_bytes(d, b)), []), St.onto(BL.bytes(Cn.lapp(d, b)), []), St.onto(BL.bytes(b), St.onto(BL.bytes(d), [])),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(BL.bytes(l), []), R.cat_bytes(d, b), Cn.lapp(d, b), cat.app(d, b)),
    Equal.trans(List<&2, U32>, St.onto(BL.bytes(Cn.lapp(d, b)), []), St.onto(Cn.lapp(BL.bytes(d), BL.bytes(b)), []), St.onto(BL.bytes(b), St.onto(BL.bytes(d), [])),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(l, []), BL.bytes(Cn.lapp(d, b)), Cn.lapp(BL.bytes(d), BL.bytes(b)), bytes.app(d, b)),
      onto.app(BL.bytes(d), BL.bytes(b), [])))

# Exported: the batch's bytes after the dictionary, then the cold history,
# are the next history's bytes
def NEXT(+h: List<&2, U32>, +b: List<&2, U32>) -> {Cn.lapp(St.onto(BL.bytes(R.cat_bytes(R.carry(h), b)), []), BL.bytes(cold(h))) == BL.bytes(R.push_bytes(b, h)) : List<&2, U32>}:
  +h0 = St.onto(BL.bytes(R.carry(h)), [])
  +g = BL.bytes(cold(h))
  +bb = BL.bytes(b)
  Equal.trans(List<&2, U32>, Cn.lapp(St.onto(BL.bytes(R.cat_bytes(R.carry(h), b)), []), g), Cn.lapp(St.onto(bb, h0), g), BL.bytes(R.push_bytes(b, h)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => Cn.lapp(l, g), St.onto(BL.bytes(R.cat_bytes(R.carry(h), b)), []), St.onto(bb, h0), onto.cat(R.carry(h), b)),
    Equal.trans(List<&2, U32>, Cn.lapp(St.onto(bb, h0), g), St.onto(bb, Cn.lapp(h0, g)), BL.bytes(R.push_bytes(b, h)),
      Equal.sym(List<&2, U32>, St.onto(bb, Cn.lapp(h0, g)), Cn.lapp(St.onto(bb, h0), g), Eh.onto.ext(bb, h0, g)),
      Equal.trans(List<&2, U32>, St.onto(bb, Cn.lapp(h0, g)), St.onto(bb, BL.bytes(h)), BL.bytes(R.push_bytes(b, h)),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(bb, l), Cn.lapp(h0, g), BL.bytes(h), Equal.sym(List<&2, U32>, BL.bytes(h), Cn.lapp(h0, g), CARRY(h))),
        Equal.sym(List<&2, U32>, BL.bytes(R.push_bytes(b, h)), St.onto(bb, BL.bytes(h)), pbo(b, h)))))

# The lift
# --------

# Exported: blocks well formed over the dictionary decode over all of H to
# the same bytes then cold(H)
def LIFT.ext(+fs: List<&2, St.Fb>, +h: List<&2, U32>, +Q: Nat, +Fl: Bool, +hw: {El.wfc(fs, St.onto(BL.bytes(R.carry(h)), []), Q, Fl) == True{} : Bool}) -> {St.sem(fs, BL.bytes(h)) == Cn.lapp(St.sem(fs, St.onto(BL.bytes(R.carry(h)), [])), BL.bytes(cold(h))) : List<&2, U32>}:
  +h0 = St.onto(BL.bytes(R.carry(h)), [])
  +g = BL.bytes(cold(h))
  Equal.trans(List<&2, U32>, St.sem(fs, BL.bytes(h)), St.sem(fs, Cn.lapp(h0, g)), Cn.lapp(St.sem(fs, h0), g),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => St.sem(fs, l), BL.bytes(h), Cn.lapp(h0, g), CARRY(h)),
    Eh.sem.ext(fs, h0, g, Q, Fl, hw))

# Exported: and they stay well formed over all of H
def LIFT.wfc(+fs: List<&2, St.Fb>, +h: List<&2, U32>, +Q: Nat, +Fl: Bool, +hw: {El.wfc(fs, St.onto(BL.bytes(R.carry(h)), []), Q, Fl) == True{} : Bool}) -> {El.wfc(fs, BL.bytes(h), Q, Fl) == True{} : Bool}:
  +h0 = St.onto(BL.bytes(R.carry(h)), [])
  +g = BL.bytes(cold(h))
  Equal.trans(Bool, El.wfc(fs, BL.bytes(h), Q, Fl), El.wfc(fs, Cn.lapp(h0, g), Q, Fl), True{},
    Equal.cong(List<&2, U32>, Bool, l => El.wfc(fs, l, Q, Fl), BL.bytes(h), Cn.lapp(h0, g), CARRY(h)),
    Eh.wfc.mono(fs, h0, g, Q, Fl, hw))

# Exported: a batch's blocks (BRB's sem fact at d = carry(H)) decode, after
# all of H's bytes, to the next history's bytes
def LIFT.sem(+fs: List<&2, St.Fb>, +h: List<&2, U32>, +b: List<&2, U32>, +Q: Nat, +Fl: Bool, +hs: {St.sem(fs, St.onto(BL.bytes(R.carry(h)), [])) == St.onto(BL.bytes(R.cat_bytes(R.carry(h), b)), []) : List<&2, U32>}, +hw: {El.wfc(fs, St.onto(BL.bytes(R.carry(h)), []), Q, Fl) == True{} : Bool}) -> {St.sem(fs, BL.bytes(h)) == BL.bytes(R.push_bytes(b, h)) : List<&2, U32>}:
  +h0 = St.onto(BL.bytes(R.carry(h)), [])
  +g = BL.bytes(cold(h))
  Equal.trans(List<&2, U32>, St.sem(fs, BL.bytes(h)), Cn.lapp(St.sem(fs, h0), g), BL.bytes(R.push_bytes(b, h)), LIFT.ext(fs, h, Q, Fl, hw),
    Equal.trans(List<&2, U32>, Cn.lapp(St.sem(fs, h0), g), Cn.lapp(St.onto(BL.bytes(R.cat_bytes(R.carry(h), b)), []), g), BL.bytes(R.push_bytes(b, h)),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Cn.lapp(l, g), St.sem(fs, h0), St.onto(BL.bytes(R.cat_bytes(R.carry(h), b)), []), hs),
      NEXT(h, b)))
