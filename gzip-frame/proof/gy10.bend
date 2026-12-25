# decode_verified's output array over a good file: after the bytes
# [0, P) of the output out are copied, it is out's first P bytes packed at
# its depth d (A(d, P)); growing it keeps that (GROW), and a window that
# holds out's bytes from its base copies [P, e) on (CPW).
import Base
import ../gzip.bend as Gz
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../u64/u64.bend as U64
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ./gy0.bend as Y0
import ./gy1.bend as Y1
import ./gy2.bend as Y2
import ./gy3.bend as Y3
import ./gy8.bend as Y8
import ./gy7.bend as Y7
import ./gy9.bend as Y9
import ./gsf.bend as Gf
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

def R(+out: List<&2, U32>, +P: Nat) -> List<&2, U32>:
  Lk.rev_onto(List.take(&2, U32, out, P), [])

def A(+out: List<&2, U32>, +d: Nat, +P: Nat) -> Array<U32>:
  Arr.AR.toArr(Pk.packr(d, R(out, P)))

def dm(less: Bool, +d: Nat, +d2: Nat) -> Nat:
  match less:
    case True{}:
      d2
    case False{}:
      d

# |take(out, P)| = P
def LT0(+out: List<&2, U32>, +P: Nat, +h: {Nat.is_lt(Pk.lenn(out), P) == False{} : Bool}) -> {Pk.lenn(List.take(&2, U32, out, P)) == P : Nat}:
  Equal.trans(Nat, Pk.lenn(List.take(&2, U32, out, P)), Pk.lenn(R(out, P)), P, Equal.sym(Nat, Pk.lenn(R(out, P)), Pk.lenn(List.take(&2, U32, out, P)), Lk.ro.len0(List.take(&2, U32, out, P))), Y8.LTK(out, P, h))

# the array grown to d2 holds the same bytes
def GROW.t(+out: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +d2: Nat, +hd2: {Nat.is_lt(d2, 32n) == True{} : Bool}, +h22: {Nat.is_lt(2n+d2, 32n) == True{} : Bool}, +pe: U32, +hpo: {Nat.is_lt(Pk.lenn(out), U32.to_nat(pe)) == False{} : Bool}, +hPd: {Nat.is_lt(U32.to_nat(pe), Lk.Bd(d)) == True{} : Bool}, +hPd2: {Nat.is_lt(U32.to_nat(pe), Lk.Bd(d2)) == True{} : Bool}) -> {Gz.cp_dst(Gz.copy(Gz.Cp{A(out, d, U32.to_nat(pe)), Array.new(U32, d2, 0)}, 0, 0, pe)) == A(out, d2, U32.to_nat(pe)) : Array<U32>}:
  +P = U32.to_nat(pe)
  +tk = List.take(&2, U32, out, P)
  +hl = LT0(out, P, hpo)
  +room = Equal.trans(Bool, Nat.is_lt(Pk.lenn(tk), Lk.Bd(d)), Nat.is_lt(P, Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Lk.Bd(d)), Pk.lenn(tk), P, hl), hPd)
  +hk = Equal.trans(Bool, Nat.is_lt(Pk.lenn(tk), P), Nat.is_lt(P, P), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, P), Pk.lenn(tk), P, hl), Pk.lt.irrefl(P))
  +hb = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(tk, [])), Lk.Bd(d2)), Nat.is_lt(P, Lk.Bd(d2)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Lk.Bd(d2)), Pk.lenn(Lk.rev_onto(tk, [])), P, Y8.LTK(out, P, hpo)), hPd2)
  -N = Array.new(U32, d2, 0)
  -PG = Dr.put_bytes(Y0.gbl(Dr.get_bytes(P, Dr.Gb{A(out, d, P), []}, 0)), N, 0)
  Equal.trans(Array<U32>, Gz.cp_dst(Gz.copy(Gz.Cp{A(out, d, P), N}, 0, 0, pe)), PG, A(out, d2, P),
    Equal.cong(Gz.Cp, Array<U32>, c => Gz.cp_dst(c), Gz.copy(Gz.Cp{A(out, d, P), N}, 0, 0, pe), Gz.Cp{A(out, d, P), PG}, Y3.CPA(A(out, d, P), Array.new(U32, d2, 0), 0, 0, pe)),
    Equal.trans(Array<U32>, PG, Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, tk, 0n), P), N, 0), A(out, d2, P),
      Y2.FILLZ(d, hd, h2, tk, room, 0, P, hk, Array.new(U32, d2, 0), 0),
      Equal.trans(Array<U32>, Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, tk, 0n), P), N, 0), Dr.put_bytes(tk, N, 0), A(out, d2, P),
        Equal.cong(List<&2, U32>, Array<U32>, l => Dr.put_bytes(l, N, 0), List.take(&2, U32, List.drop(&2, U32, tk, 0n), P), tk,
          Equal.trans(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, tk, 0n), P), List.take(&2, U32, tk, P), tk,
            Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, l, P), List.drop(&2, U32, tk, 0n), tk, Y8.D0(tk)),
            Y8.TT1(out, P))),
        Y2.DPB0(tk, d2, hd2, h22, hb))))

def GROW(less: Bool, +out: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +d2: Nat, +hd2: {Nat.is_lt(dm(less, d, d2), 32n) == True{} : Bool}, +h22: {Nat.is_lt(2n+dm(less, d, d2), 32n) == True{} : Bool}, +pe: U32, +hpo: {Nat.is_lt(Pk.lenn(out), U32.to_nat(pe)) == False{} : Bool}, +hPd: {Nat.is_lt(U32.to_nat(pe), Lk.Bd(d)) == True{} : Bool}, +hPd2: {Nat.is_lt(U32.to_nat(pe), Lk.Bd(dm(less, d, d2))) == True{} : Bool}) -> {Gz.dv_grow(less, A(out, d, U32.to_nat(pe)), d, d2, pe) == Gz.Og{A(out, dm(less, d, d2), U32.to_nat(pe)), dm(less, d, d2)} : Gz.Og}:
  match less:
    case True{}:
      Equal.cong(Array<U32>, Gz.Og, a => Gz.Og{a, d2}, Gz.cp_dst(Gz.copy(Gz.Cp{A(out, d, U32.to_nat(pe)), Array.new(U32, d2, 0)}, 0, 0, pe)), A(out, d2, U32.to_nat(pe)), GROW.t(out, d, hd, h2, d2, hd2, h22, pe, hpo, hPd, hPd2))
    case False{}:
      {==}

# the window's bytes as drive.bend's Wv holds them
def gbw(+t: Arr.D.BT, +m: U32) -> {Y0.gbl(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0)) == Y3.wbs(t, m) : List<&2, U32>}:
  Equal.cong(Dr.Gb, List<&2, U32>, g => Y0.gbl(g), Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0), Dr.Gb{Arr.AR.toArr(t), Y0.gbacc(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0))}, Y3.GBT(U32.to_nat(m), t, [], 0))

# (P - B) + (E - P) = E - B, for B <= P <= E
def XK(+B: Nat, +P: Nat, +M: Nat, +hBP: {Nat.is_lt(P, B) == False{} : Bool}, +hPE: {Nat.is_lt(Nat.add(B, M), P) == False{} : Bool}) -> {Nat.add(Nat.sub(P, B), Nat.sub(Nat.add(B, M), P)) == M : Nat}:
  +X = Nat.sub(P, B)
  +K = Nat.sub(Nat.add(B, M), P)
  Arr.V.Cancel(B, Nat.add(X, K), M,
    Equal.trans(Nat, Nat.add(B, Nat.add(X, K)), Nat.add(Nat.add(B, X), K), Nat.add(B, M),
      Equal.sym(Nat, Nat.add(Nat.add(B, X), K), Nat.add(B, Nat.add(X, K)), Arr.C4.Nat.add_assoc(B, X, K)),
      Equal.trans(Nat, Nat.add(Nat.add(B, X), K), Nat.add(P, K), Nat.add(B, M),
        Equal.cong(Nat, Nat, y => Nat.add(y, K), Nat.add(B, X), P, Arr.V.Sub.back(P, B, hBP)),
        Arr.V.Sub.back(Nat.add(B, M), P, hPE))))

def NOTT(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)
    case False{}:
      {==}

def ADD0(+x: Nat) -> {Nat.add(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, y => 1n+y, Nat.add(p, 0n), p, ADD0(p))

# Exported: the window's new bytes copied (c: whether pe <= e)
def CPW(c: Bool, +out: List<&2, U32>, +D: Nat, +hD: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2D: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +tw: Arr.D.BT, +m: U32, +base: U64.U64, +pe: U32, +b: U32, +e: U32, +hb: {U32.to_nat(b) == U64.to_nat(base) : Nat}, +he: {U32.to_nat(e) == Nat.add(U64.to_nat(base), U32.to_nat(m)) : Nat}, +hBS: {Y3.wbs(tw, m) == List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(base)), U32.to_nat(m)) : List<&2, U32>}, +hBM: {Nat.is_lt(Pk.lenn(out), Nat.add(U64.to_nat(base), U32.to_nat(m))) == False{} : Bool}, +hBP: {Nat.is_lt(U32.to_nat(pe), U64.to_nat(base)) == False{} : Bool}, +hpo: {Nat.is_lt(Pk.lenn(out), U32.to_nat(pe)) == False{} : Bool}, +hc: {U32.is_le(pe, e) == c : Bool}, +hED: {Nat.is_lt(U32.to_nat(e), Lk.Bd(D)) == True{} : Bool}) -> {Gz.copy(Gz.Cp{Arr.AR.toArr(tw), A(out, D, U32.to_nat(pe))}, (pe - b : U32), pe, Gz.pick(c, (e - pe : U32), 0)) == Gz.Cp{Arr.AR.toArr(tw), A(out, D, Nat.add(U32.to_nat(pe), U32.to_nat(Gz.pick(c, (e - pe : U32), 0))))} : Gz.Cp}:
  match c:
    case False{}:
      +P = U32.to_nat(pe)
      Equal.trans(Gz.Cp, Gz.copy(Gz.Cp{Arr.AR.toArr(tw), A(out, D, P)}, (pe - b : U32), pe, 0), Gz.Cp{Arr.AR.toArr(tw), A(out, D, P)}, Gz.Cp{Arr.AR.toArr(tw), A(out, D, Nat.add(P, 0n))},
        Y1.CPY(tw, Pk.packr(D, R(out, P)), (pe - b : U32), pe, 0),
        Equal.cong(Nat, Gz.Cp, x => Gz.Cp{Arr.AR.toArr(tw), A(out, D, x)}, P, Nat.add(P, 0n), Equal.sym(Nat, Nat.add(P, 0n), P, ADD0(P))))
    case True{}:
      +P = U32.to_nat(pe)
      +B = U64.to_nat(base)
      +M = U32.to_nat(m)
      +E = U32.to_nat(e)
      +k = (e - pe : U32)
      +K = U32.to_nat(k)
      +i = (pe - b : U32)
      +hPE0 = NOTT(Nat.is_lt(E, P), Equal.trans(Bool, Bool.not(Nat.is_lt(E, P)), U32.is_le(pe, e), True{}, Equal.sym(Bool, U32.is_le(pe, e), Bool.not(Nat.is_lt(E, P)), Arr.BP.U.le(pe, e)), hc))
      +hPE = Equal.trans(Bool, Nat.is_lt(Nat.add(B, M), P), Nat.is_lt(E, P), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, P), Nat.add(B, M), E, Equal.sym(Nat, E, Nat.add(B, M), he)), hPE0)
      +hK = Equal.trans(Nat, K, Nat.sub(E, P), Nat.sub(Nat.add(B, M), P), Y9.KV(pe, e, hc), Equal.cong(Nat, Nat, x => Nat.sub(x, P), E, Nat.add(B, M), he))
      +hbP = Equal.trans(Bool, Nat.is_lt(P, U32.to_nat(b)), Nat.is_lt(P, B), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(P, x), U32.to_nat(b), B, hb), hBP)
      +hi = Equal.trans(Nat, U32.to_nat(i), Nat.sub(P, U32.to_nat(b)), Nat.sub(P, B), Arr.BP.U.sub(pe, b, hbP), Equal.cong(Nat, Nat, x => Nat.sub(P, x), U32.to_nat(b), B, hb))
      +hXK = Equal.trans(Nat, Nat.add(U32.to_nat(i), K), Nat.add(Nat.sub(P, B), Nat.sub(Nat.add(B, M), P)), M,
        Equal.trans(Nat, Nat.add(U32.to_nat(i), K), Nat.add(Nat.sub(P, B), K), Nat.add(Nat.sub(P, B), Nat.sub(Nat.add(B, M), P)),
          Equal.cong(Nat, Nat, x => Nat.add(x, K), U32.to_nat(i), Nat.sub(P, B), hi),
          Equal.cong(Nat, Nat, x => Nat.add(Nat.sub(P, B), x), K, Nat.sub(Nat.add(B, M), P), hK)),
        XK(B, P, M, hBP, hPE))
      +hk = Equal.trans(Bool, Nat.is_lt(M, Nat.add(U32.to_nat(i), K)), Nat.is_lt(M, M), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(M, x), Nat.add(U32.to_nat(i), K), M, hXK), Pk.lt.irrefl(M))
      +hk2 = Equal.trans(Bool, Nat.is_lt(M, Nat.add(Nat.sub(P, B), K)), Nat.is_lt(M, Nat.add(U32.to_nat(i), K)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(M, Nat.add(x, K)), Nat.sub(P, B), U32.to_nat(i), Equal.sym(Nat, U32.to_nat(i), Nat.sub(P, B), hi)), hk)
      +hPKE = Equal.trans(Nat, Nat.add(P, K), Nat.add(P, Nat.sub(Nat.add(B, M), P)), Nat.add(B, M), Equal.cong(Nat, Nat, x => Nat.add(P, x), K, Nat.sub(Nat.add(B, M), P), hK), Arr.V.Sub.back(Nat.add(B, M), P, hPE))
      +hPKo = Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), Nat.add(P, K)), Nat.is_lt(Pk.lenn(out), Nat.add(B, M)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Pk.lenn(out), x), Nat.add(P, K), Nat.add(B, M), hPKE), hBM)
      -WB = Y0.gbl(Dr.get_bytes(M, Dr.Gb{Arr.AR.toArr(tw), []}, 0))
      +XS = List.take(&2, U32, List.drop(&2, U32, out, P), K)
      +eL = Equal.trans(List<&2, U32>, Y0.gbl(Dr.get_bytes(K, Dr.Gb{Arr.AR.toArr(tw), []}, i)), List.take(&2, U32, List.drop(&2, U32, WB, U32.to_nat(i)), K), XS,
        Y2.WIN(tw, m, i, K, hk),
        Equal.trans(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, WB, U32.to_nat(i)), K), List.take(&2, U32, List.drop(&2, U32, List.take(&2, U32, List.drop(&2, U32, out, B), M), Nat.sub(P, B)), K), XS,
          Equal.trans(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, WB, U32.to_nat(i)), K), List.take(&2, U32, List.drop(&2, U32, List.take(&2, U32, List.drop(&2, U32, out, B), M), U32.to_nat(i)), K), List.take(&2, U32, List.drop(&2, U32, List.take(&2, U32, List.drop(&2, U32, out, B), M), Nat.sub(P, B)), K),
            Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, List.drop(&2, U32, l, U32.to_nat(i)), K), WB, List.take(&2, U32, List.drop(&2, U32, out, B), M), Equal.trans(List<&2, U32>, WB, Y3.wbs(tw, m), List.take(&2, U32, List.drop(&2, U32, out, B), M), gbw(tw, m), hBS)),
            Equal.cong(Nat, List<&2, U32>, x => List.take(&2, U32, List.drop(&2, U32, List.take(&2, U32, List.drop(&2, U32, out, B), M), x), K), U32.to_nat(i), Nat.sub(P, B), hi)),
          Y8.TDT(out, B, M, P, K, hBP, hk2)))
      +hj = Equal.sym(Nat, Pk.lenn(R(out, P)), P, Y8.LTK(out, P, hpo))
      +hRO = Y8.ROA(out, P, K)
      +hbD = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(XS, R(out, P))), Lk.Bd(D)), Nat.is_lt(E, Lk.Bd(D)), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(x, Lk.Bd(D)), Pk.lenn(Lk.rev_onto(XS, R(out, P))), E,
          Equal.trans(Nat, Pk.lenn(Lk.rev_onto(XS, R(out, P))), Pk.lenn(R(out, Nat.add(P, K))), E,
            Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.rev_onto(XS, R(out, P)), R(out, Nat.add(P, K)), hRO),
            Equal.trans(Nat, Pk.lenn(R(out, Nat.add(P, K))), Nat.add(P, K), E, Y8.LTK(out, Nat.add(P, K), hPKo), Equal.trans(Nat, Nat.add(P, K), Nat.add(B, M), E, hPKE, Equal.sym(Nat, E, Nat.add(B, M), he))))),
        hED)
      -PG = Dr.put_bytes(Y0.gbl(Dr.get_bytes(K, Dr.Gb{Arr.AR.toArr(tw), []}, i)), A(out, D, P), pe)
      Equal.trans(Gz.Cp, Gz.copy(Gz.Cp{Arr.AR.toArr(tw), A(out, D, P)}, i, pe, k), Gz.Cp{Arr.AR.toArr(tw), PG}, Gz.Cp{Arr.AR.toArr(tw), A(out, D, Nat.add(P, K))},
        Y1.CPY(tw, Pk.packr(D, R(out, P)), i, pe, k),
        Equal.cong(Array<U32>, Gz.Cp, a => Gz.Cp{Arr.AR.toArr(tw), a}, PG, A(out, D, Nat.add(P, K)),
          Equal.trans(Array<U32>, PG, Dr.put_bytes(XS, A(out, D, P), pe), A(out, D, Nat.add(P, K)),
            Equal.cong(List<&2, U32>, Array<U32>, l => Dr.put_bytes(l, A(out, D, P), pe), Y0.gbl(Dr.get_bytes(K, Dr.Gb{Arr.AR.toArr(tw), []}, i)), XS, eL),
            Equal.trans(Array<U32>, Dr.put_bytes(XS, A(out, D, P), pe), Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(XS, R(out, P)))), A(out, D, Nat.add(P, K)),
              Gf.DPBS(XS, D, hD, h2D, R(out, P), pe, hj, hbD),
              Equal.cong(List<&2, U32>, Array<U32>, l => Arr.AR.toArr(Pk.packr(D, l)), Lk.rev_onto(XS, R(out, P)), R(out, Nat.add(P, K)), hRO)))))
