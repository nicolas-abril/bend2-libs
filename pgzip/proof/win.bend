# Prefix extension, converse (PAR-PLAN.md, lemma 2): every distance is at
# most 32768 (dist.bend), so a derivation after h ++ o, with at least
# 32768 elements in o, never reads h: it is h followed by a derivation
# after o alone. A decoder may keep the last 32 KiB as its window.
import Base
import ../../deflate/SPEC.bend as S
import ../specx.bend as X
import ./lst.bend as Ls
import ./sz.bend as Z
import ./run.bend as Rn
import ./pext.bend as Pe
import ./dist.bend as Di

type CW<-ll: List<&2, U32>, -dl: List<&2, U32>, -h: List<&2, U32>, -o: List<&2, U32>, -bits: List<&2, Bool>, -o2: List<&2, U32>, -rest: List<&2, Bool>> is Data:
  CW{y: List<&2, U32>, k: S.Codes<ll, dl, o, bits, y, rest>, e: {o2 == List.append(&2, U32, h, y) : List<&2, U32>}}

type BW<-h: List<&2, U32>, -o: List<&2, U32>, -bits: List<&2, Bool>, -o2: List<&2, U32>, -rest: List<&2, Bool>> is Data:
  BW{y: List<&2, U32>, k: S.Block<o, bits, y, rest>, e: {o2 == List.append(&2, U32, h, y) : List<&2, U32>}}

# K <= |o| and o2 = o ++ t give K <= |o2|
def le.grow(+K: Nat, +o: List<&2, U32>, +o2: List<&2, U32>, +g: X.Grow<o, o2>, +hw: {Nat.is_le(K, List.length(&2, U32, o)) == True{} : Bool}) -> {Nat.is_le(K, List.length(&2, U32, o2)) == True{} : Bool}:
  match g:
    case X.Grow{+t, +e}:
      +e2 = Equal.sym(List<&2, U32>, o2, List.append(&2, U32, o, t), e)
      %e2 : {Nat.is_le(K, List.length(&2, U32, _)) == True{} : Bool}
      Ls.le.app(K, o, t, hw)

def cw.lit(+ll: List<&2, U32>, +dl: List<&2, U32>, +h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +x: U32, +b1: List<&2, Bool>, +s: S.Sym<ll, bits, x, b1>, +hx: {U32.is_lt(x, 256) == True{} : Bool}, r: CW<ll, dl, h, List.append(&2, U32, o, [x]), b1, o2, rest>) -> CW<ll, dl, h, o, bits, o2, rest>:
  match r:
    case CW{+y, +k, +e}:
      CW{y, S.Lit{x, b1, s, hx, k}, e}

def cw.ref(+ll: List<&2, U32>, +dl: List<&2, U32>, +h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +c: U32, +b1: List<&2, Bool>, +s: S.Sym<ll, bits, c, b1>, +e: U32, +b2: List<&2, Bool>, +eb: S.Bits<S.len_extra(c), b1, e, b2>, +hc: {S.len_code_ok(c, e) == True{} : Bool}, +dc: U32, +b3: List<&2, Bool>, +ds: S.Sym<dl, b2, dc, b3>, +hd: {U32.is_lt(dc, 30) == True{} : Bool}, +f: U32, +b4: List<&2, Bool>, +fb: S.Bits<S.dist_extra(dc), b3, f, b4>, +hr: {Nat.is_le(U32.to_nat(S.distance(dc, f)), List.length(&2, U32, o)) == True{} : Bool}, r: CW<ll, dl, h, S.copy(U32.to_nat(S.length(c, e)), o, U32.to_nat(S.distance(dc, f))), b4, o2, rest>) -> CW<ll, dl, h, o, bits, o2, rest>:
  match r:
    case CW{+y, +k, +ey}:
      CW{y, S.Ref{c, b1, s, e, b2, eb, hc, dc, b3, ds, hd, f, b4, fb, hr, k}, ey}

def codes.win(fu: Nat, +h: List<&2, U32>, +ll: List<&2, U32>, +dl: List<&2, U32>, +o: List<&2, U32>, +O: List<&2, U32>, +eO: {O == List.append(&2, U32, h, o) : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, O, bits, o2, rest>, +hw: {Nat.is_le(32768n, List.length(&2, U32, o)) == True{} : Bool}, +hf: {Nat.is_lt(Z.csz(ll, dl, O, bits, o2, rest, kd), fu) == True{} : Bool}) -> CW<ll, dl, h, o, bits, o2, rest>:
  match fu kd:
    case 0n kd:
      Rn.lt0.no(CW<ll, dl, h, o, bits, o2, rest>, Z.csz(ll, dl, O, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Stop{+s, +ho}:
      CW{o, S.Stop{s, {==}}, Equal.trans(List<&2, U32>, o2, O, List.append(&2, U32, h, o), Equal.sym(List<&2, U32>, O, o2, ho), eO)}
    case 1n+(+u) S.Lit{+x, +b1, +s, +hx, +k}:
      +ox = List.append(&2, U32, o, [x])
      +eX = Equal.trans(List<&2, U32>, List.append(&2, U32, O, [x]), List.append(&2, U32, List.append(&2, U32, h, o), [x]), List.append(&2, U32, h, ox),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, [x]), O, List.append(&2, U32, h, o), eO),
        Ls.app.assoc(h, o, [x]))
      cw.lit(ll, dl, h, o, bits, o2, rest, x, b1, s, hx, codes.win(u, h, ll, dl, ox, List.append(&2, U32, O, [x]), eX, b1, o2, rest, k, Ls.le.snoc(32768n, o, x, hw), hf))
    case 1n+(+u) S.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      +L = U32.to_nat(S.length(c, e))
      +D = U32.to_nat(S.distance(dc, f))
      +hro = Ls.le.trans(D, 32768n, List.length(&2, U32, o), Di.dist.le(dc, f, b3, b4, hd, fb), hw)
      +oc = S.copy(L, o, D)
      +eC = Equal.trans(List<&2, U32>, S.copy(L, O, D), S.copy(L, List.append(&2, U32, h, o), D), List.append(&2, U32, h, oc),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => S.copy(L, z, D), O, List.append(&2, U32, h, o), eO),
        Ls.copy.ext(L, h, o, D, hro))
      cw.ref(ll, dl, h, o, bits, o2, rest, c, b1, s, e, b2, eb, hc, dc, b3, ds, hd, f, b4, fb, hro, codes.win(u, h, ll, dl, oc, S.copy(L, O, D), eC, b4, o2, rest, k, Ls.le.copy(32768n, L, o, D, hw), hf))

def codes.win0(+h: List<&2, U32>, +ll: List<&2, U32>, +dl: List<&2, U32>, +o: List<&2, U32>, +O: List<&2, U32>, +eO: {O == List.append(&2, U32, h, o) : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, O, bits, o2, rest>, +hw: {Nat.is_le(32768n, List.length(&2, U32, o)) == True{} : Bool}) -> CW<ll, dl, h, o, bits, o2, rest>:
  codes.win(1n+Z.csz(ll, dl, O, bits, o2, rest, kd), h, ll, dl, o, O, eO, bits, o2, rest, kd, hw, Rn.lt.self(Z.csz(ll, dl, O, bits, o2, rest, kd)))

def bw.fixed(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +b1: List<&2, Bool>, +t: S.Bits<2n, bits, 1, b1>, r: CW<S.FIXED_LL(), S.FIXED_DL(), h, o, b1, o2, rest>) -> BW<h, o, bits, o2, rest>:
  match r:
    case CW{+y, +k, +e}:
      BW{y, S.Fixed{b1, t, k}, e}

def bw.dyn(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +b1: List<&2, Bool>, +t: S.Bits<2n, bits, 2, b1>, +hlit: U32, +b2: List<&2, Bool>, +h1: S.Bits<5n, b1, hlit, b2>, +hr: {U32.is_le(hlit, 29) == True{} : Bool}, +hdist: U32, +b3: List<&2, Bool>, +h2: S.Bits<5n, b2, hdist, b3>, +hclen: U32, +b4: List<&2, Bool>, +h3: S.Bits<4n, b3, hclen, b4>, +cs: List<&2, U32>, +b5: List<&2, Bool>, +h4: S.Fields<3n, U32.to_nat((hclen + 4 : U32)), b4, cs, b5>, +hk: {S.code_ok(S.cl_lengths(cs)) == True{} : Bool}, +ls: List<&2, U32>, +b6: List<&2, Bool>, +h5: S.Lens<S.cl_lengths(cs), None{}, b5, ls, b6>, +hn: {List.length(&2, U32, ls) == U32.to_nat((hlit + 258 + hdist : U32)) : Nat}, +hl: {S.code_ok(List.take(&2, U32, ls, U32.to_nat((hlit + 257 : U32)))) == True{} : Bool}, +hd: {S.code_ok(List.drop(&2, U32, ls, U32.to_nat((hlit + 257 : U32)))) == True{} : Bool}, r: CW<List.take(&2, U32, ls, U32.to_nat((hlit + 257 : U32))), List.drop(&2, U32, ls, U32.to_nat((hlit + 257 : U32))), h, o, b6, o2, rest>) -> BW<h, o, bits, o2, rest>:
  match r:
    case CW{+y, +k, +e}:
      BW{y, S.Dynamic{b1, t, hlit, b2, h1, hr, hdist, b3, h2, hclen, b4, h3, cs, b5, h4, hk, ls, b6, h5, hn, hl, hd, k}, e}

def block.win(+h: List<&2, U32>, +o: List<&2, U32>, +O: List<&2, U32>, +eO: {O == List.append(&2, U32, h, o) : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +blk: S.Block<O, bits, o2, rest>, +hw: {Nat.is_le(32768n, List.length(&2, U32, o)) == True{} : Bool}) -> BW<h, o, bits, o2, rest>:
  match blk:
    case S.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      +eo = Equal.trans(List<&2, U32>, o2, List.append(&2, U32, O, ys), List.append(&2, U32, h, List.append(&2, U32, o, ys)), ho,
        Equal.trans(List<&2, U32>, List.append(&2, U32, O, ys), List.append(&2, U32, List.append(&2, U32, h, o), ys), List.append(&2, U32, h, List.append(&2, U32, o, ys)),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, ys), O, List.append(&2, U32, h, o), eO),
          Ls.app.assoc(h, o, ys)))
      BW{List.append(&2, U32, o, ys), S.Stored{b1, t, pad, b2, hp, hpl, ha, len, b3, l, nlen, b4, nl, hn, ys, hyb, hyl, hy, {==}}, eo}
    case S.Fixed{+b1, +t, +k}:
      bw.fixed(h, o, bits, o2, rest, b1, t, codes.win0(h, S.FIXED_LL(), S.FIXED_DL(), o, O, eO, b1, o2, rest, k, hw))
    case S.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      +N = U32.to_nat((hlit + 257 : U32))
      bw.dyn(h, o, bits, o2, rest, b1, t, hlit, b2, h1, hr, hdist, b3, h2, hclen, b4, h3, cs, b5, h4, hk, ls, b6, h5, hn, hl, hd, codes.win0(h, List.take(&2, U32, ls, N), List.drop(&2, U32, ls, N), o, O, eO, b6, o2, rest, k, hw))

# the output after o of a restricted block, as a function of mid
def drop.app(+h: List<&2, U32>, +y: List<&2, U32>) -> {List.drop(&2, U32, List.append(&2, U32, h, y), List.length(&2, U32, h)) == y : List<&2, U32>}:
  match h:
    case Nil{}:
      match y:
        case Nil{}:
          {==}
        case Con{+a, +t}:
          {==}
    case Con{+x, +t}:
      drop.app(t, y)

def bw.dy(+h: List<&2, U32>, +mid: List<&2, U32>, +y: List<&2, U32>, +e: {mid == List.append(&2, U32, h, y) : List<&2, U32>}) -> {List.drop(&2, U32, mid, List.length(&2, U32, h)) == y : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.drop(&2, U32, mid, List.length(&2, U32, h)), List.drop(&2, U32, List.append(&2, U32, h, y), List.length(&2, U32, h)), y,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, z, List.length(&2, U32, h)), mid, List.append(&2, U32, h, y), e),
    drop.app(h, y))

def bw.e(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +mid: List<&2, U32>, +b2: List<&2, Bool>, r: BW<h, o, bits, mid, b2>) -> {mid == List.append(&2, U32, h, List.drop(&2, U32, mid, List.length(&2, U32, h))) : List<&2, U32>}:
  match r:
    case BW{+y, +k, +e}:
      Equal.trans(List<&2, U32>, mid, List.append(&2, U32, h, y), List.append(&2, U32, h, List.drop(&2, U32, mid, List.length(&2, U32, h))), e,
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, h, z), y, List.drop(&2, U32, mid, List.length(&2, U32, h)), Equal.sym(List<&2, U32>, List.drop(&2, U32, mid, List.length(&2, U32, h)), y, bw.dy(h, mid, y, e))))

def bw.k(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +mid: List<&2, U32>, +b2: List<&2, Bool>, r: BW<h, o, bits, mid, b2>) -> S.Block<o, bits, List.drop(&2, U32, mid, List.length(&2, U32, h)), b2>:
  match r:
    case BW{+y, +k, +e}:
      +e2 = Equal.sym(List<&2, U32>, List.drop(&2, U32, mid, List.length(&2, U32, h)), y, bw.dy(h, mid, y, e))
      %e2 : S.Block<o, bits, _, b2>
      k

def wb.last(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +b1: List<&2, Bool>, +f: S.Bits<1n, bits, 1, b1>, r: BW<h, o, b1, o2, rest>) -> X.WinB<h, o, bits, o2, rest>:
  match r:
    case BW{+y, +k, +e}:
      X.WinB{y, S.Last{b1, f, k}, e}

def wb.more(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +b1: List<&2, Bool>, +f: S.Bits<1n, bits, 0, b1>, +y1: List<&2, U32>, +b2: List<&2, Bool>, +blk: S.Block<o, b1, y1, b2>, r: X.WinB<h, y1, b2, o2, rest>) -> X.WinB<h, o, bits, o2, rest>:
  match r:
    case X.WinB{+y, +k, +e}:
      X.WinB{y, S.More{b1, f, y1, b2, blk, k}, e}

def wr.con(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +b1: List<&2, Bool>, +f: S.Bits<1n, bits, 0, b1>, +y1: List<&2, U32>, +b2: List<&2, Bool>, +blk: S.Block<o, b1, y1, b2>, r: X.WinR<h, y1, b2, o2, rest>) -> X.WinR<h, o, bits, o2, rest>:
  match r:
    case X.WinR{+y, +k, +e}:
      X.WinR{y, X.RCon{b1, f, y1, b2, blk, k}, e}

def blocks.win(fu: Nat, +h: List<&2, U32>, +o: List<&2, U32>, +O: List<&2, U32>, +eO: {O == List.append(&2, U32, h, o) : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<O, bits, o2, rest>, +hw: {Nat.is_le(32768n, List.length(&2, U32, o)) == True{} : Bool}, +hf: {Nat.is_lt(Z.bsz(O, bits, o2, rest, kd), fu) == True{} : Bool}) -> X.WinB<h, o, bits, o2, rest>:
  match fu kd:
    case 0n kd:
      Rn.lt0.no(X.WinB<h, o, bits, o2, rest>, Z.bsz(O, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Last{+b1, +f, +blk}:
      wb.last(h, o, bits, o2, rest, b1, f, block.win(h, o, O, eO, b1, o2, rest, blk, hw))
    case 1n+(+u) S.More{+b1, +f, +mid, +b2, +blk, +k}:
      +y1 = List.drop(&2, U32, mid, List.length(&2, U32, h))
      +bk = bw.k(h, o, b1, mid, b2, block.win(h, o, O, eO, b1, mid, b2, blk, hw))
      wb.more(h, o, bits, o2, rest, b1, f, y1, b2, bk, blocks.win(u, h, y1, mid, bw.e(h, o, b1, mid, b2, block.win(h, o, O, eO, b1, mid, b2, blk, hw)), b2, o2, rest, k, le.grow(32768n, o, y1, Pe.block.grow(o, b1, y1, b2, bk), hw), hf))

def run.win(fu: Nat, +h: List<&2, U32>, +o: List<&2, U32>, +O: List<&2, U32>, +eO: {O == List.append(&2, U32, h, o) : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<O, bits, o2, rest>, +hw: {Nat.is_le(32768n, List.length(&2, U32, o)) == True{} : Bool}, +hf: {Nat.is_lt(X.rlen(O, bits, o2, rest, r), fu) == True{} : Bool}) -> X.WinR<h, o, bits, o2, rest>:
  match fu r:
    case 0n r:
      Rn.lt0.no(X.WinR<h, o, bits, o2, rest>, X.rlen(O, bits, o2, rest, r), hf)
    case 1n+(+u) X.RNil{+ho, +hb}:
      X.WinR{o, X.RNil{{==}, hb}, Equal.trans(List<&2, U32>, o2, O, List.append(&2, U32, h, o), Equal.sym(List<&2, U32>, O, o2, ho), eO)}
    case 1n+(+u) X.RCon{+b1, +f, +mid, +b2, +blk, +k}:
      +y1 = List.drop(&2, U32, mid, List.length(&2, U32, h))
      +bk = bw.k(h, o, b1, mid, b2, block.win(h, o, O, eO, b1, mid, b2, blk, hw))
      wr.con(h, o, bits, o2, rest, b1, f, y1, b2, bk, run.win(u, h, y1, mid, bw.e(h, o, b1, mid, b2, block.win(h, o, O, eO, b1, mid, b2, blk, hw)), b2, o2, rest, k, le.grow(32768n, o, y1, Pe.block.grow(o, b1, y1, b2, bk), hw), hf))

def blocks.win0(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<List.append(&2, U32, h, o), bits, o2, rest>, +hw: {Nat.is_le(32768n, List.length(&2, U32, o)) == True{} : Bool}) -> X.WinB<h, o, bits, o2, rest>:
  blocks.win(1n+Z.bsz(List.append(&2, U32, h, o), bits, o2, rest, kd), h, o, List.append(&2, U32, h, o), {==}, bits, o2, rest, kd, hw, Rn.lt.self(Z.bsz(List.append(&2, U32, h, o), bits, o2, rest, kd)))

def run.win0(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<List.append(&2, U32, h, o), bits, o2, rest>, +hw: {Nat.is_le(32768n, List.length(&2, U32, o)) == True{} : Bool}) -> X.WinR<h, o, bits, o2, rest>:
  run.win(1n+X.rlen(List.append(&2, U32, h, o), bits, o2, rest, r), h, o, List.append(&2, U32, h, o), {==}, bits, o2, rest, r, hw, Rn.lt.self(X.rlen(List.append(&2, U32, h, o), bits, o2, rest, r)))
