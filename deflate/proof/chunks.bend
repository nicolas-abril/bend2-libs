# Chunks: compress's parts are the chunks' streams in input order. See
# PROOF-PLAN.md.
import Base
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

# a chunk tree's chunks, in order, onto acc
def cflat(t: D.Cq, acc: List<&1, D.Ck>) -> List<&1, D.Ck>:
  match t:
    case D.CLeaf{ck}:
      Con{ck, acc}
    case D.CPair{l, r}:
      Con{l, Con{r, acc}}
    case D.CNode{l, r}:
      cflat(l, cflat(r, acc))

def lflat(l: List<&1, D.Cq>, acc: List<&1, D.Ck>) -> List<&1, D.Ck>:
  match l:
    case Nil{}:
      acc
    case Con{h, t}:
      cflat(h, lflat(t, acc))

# pairing two trees keeps their chunks in order
def pn.ok(a: D.Cq, b: D.Cq, -acc: List<&1, D.Ck>) -> {cflat(D.pair_node(a, b), acc) == cflat(a, cflat(b, acc)) : List<&1, D.Ck>}:
  match a b:
    case D.CLeaf{x} D.CLeaf{y}:
      {==}
    case D.CLeaf{x} D.CPair{l, r}:
      {==}
    case D.CLeaf{x} D.CNode{l, r}:
      {==}
    case D.CPair{l, r} b:
      {==}
    case D.CNode{l, r} b:
      {==}

def pu.ok(l: List<&1, D.Cq>, -acc: List<&1, D.Ck>) -> {lflat(D.pair_up(l), acc) == lflat(l, acc) : List<&1, D.Ck>}:
  match l:
    case Nil{}:
      {==}
    case Con{a, Nil{}}:
      {==}
    case Con{a, Con{b, t}}:
      Equal.trans(List<&1, D.Ck>, cflat(D.pair_node(a, b), lflat(D.pair_up(t), acc)), cflat(D.pair_node(a, b), lflat(t, acc)), cflat(a, cflat(b, lflat(t, acc))),
        Equal.cong(List<&1, D.Ck>, List<&1, D.Ck>, z => cflat(D.pair_node(a, b), z), lflat(D.pair_up(t), acc), lflat(t, acc), pu.ok(t, acc)),
        pn.ok(a, b, lflat(t, acc)))

# the chunks' streams, in order, onto rest
def runs(cks: List<&1, D.Ck>, +cf: D.Cf, rest: List<&1, Words.Sink>) -> List<&1, Words.Sink>:
  match cks:
    case Nil{}:
      rest
    case Con{c, t}:
      Con{D.ck_run(c, cf), runs(t, cf, rest)}

def pt.ok(t: D.Cq, +cf: D.Cf, -acc: List<&1, D.Ck>, -rest: List<&1, Words.Sink>) -> {D.parts_list(D.par_tree(t, cf), runs(acc, cf, rest)) == runs(cflat(t, acc), cf, rest) : List<&1, Words.Sink>}:
  match t:
    case D.CLeaf{ck}:
      {==}
    case D.CPair{l, r}:
      {==}
    case D.CNode{l, r}:
      Equal.trans(List<&1, Words.Sink>, D.parts_list(D.par_tree(l, cf), D.parts_list(D.par_tree(r, cf), runs(acc, cf, rest))), D.parts_list(D.par_tree(l, cf), runs(cflat(r, acc), cf, rest)), runs(cflat(l, cflat(r, acc)), cf, rest),
        Equal.cong(List<&1, Words.Sink>, List<&1, Words.Sink>, z => D.parts_list(D.par_tree(l, cf), z), D.parts_list(D.par_tree(r, cf), runs(acc, cf, rest)), runs(cflat(r, acc), cf, rest), pt.ok(r, cf, acc, rest)),
        pt.ok(l, cf, cflat(r, acc), rest))
