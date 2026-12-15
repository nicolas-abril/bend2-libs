# Huffman layer, the fixed tables: fixed_rich() is the two tables of
# RFC 1951's fixed lengths (stream.bend's fixlit / fixdst), both valid.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ./hmath.bend as H
import ./hcnt.bend as K
import ./henc.bend as E
import ./htab.bend as T
import ./stream.bend as St
import ../deflate.bend as D

# The arrays
# ----------

# the array of v's, as Array.new(U32, d, v) makes it
def Vt(+d: Nat, +v: U32) -> Arr.D.BT:
  match d:
    case 0n:
      Arr.BTL{v}
    case 1n+e:
      Arr.BTN{Vt(e, v), Vt(e, v)}

def Vt.perf(+d: Nat, +v: U32) -> {Arr.AR.perf(d, Vt(d, v)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      Arr.BP.and.mk(Arr.AR.perf(p, Vt(p, v)), Arr.AR.perf(p, Vt(p, v)), Vt.perf(p, v), Vt.perf(p, v))

# the fixed literal/length lengths' tree (8 up to 143, 9 to 255, 7 to 279,
# 8 to 287, 0 after), written out by proof/gen_fixtab.py
def FLT() -> Arr.D.BT:
  Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}, Arr.BTN{Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}, Arr.BTN{Arr.BTL{9}, Arr.BTL{9}}}}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{7}, Arr.BTL{7}}, Arr.BTN{Arr.BTL{7}, Arr.BTL{7}}}, Arr.BTN{Arr.BTN{Arr.BTL{7}, Arr.BTL{7}}, Arr.BTN{Arr.BTL{7}, Arr.BTL{7}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{7}, Arr.BTL{7}}, Arr.BTN{Arr.BTL{7}, Arr.BTL{7}}}, Arr.BTN{Arr.BTN{Arr.BTL{7}, Arr.BTL{7}}, Arr.BTN{Arr.BTL{7}, Arr.BTL{7}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{7}, Arr.BTL{7}}, Arr.BTN{Arr.BTL{7}, Arr.BTL{7}}}, Arr.BTN{Arr.BTN{Arr.BTL{7}, Arr.BTL{7}}, Arr.BTN{Arr.BTL{7}, Arr.BTL{7}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}, Arr.BTN{Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}, Arr.BTN{Arr.BTL{8}, Arr.BTL{8}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}, Arr.BTN{Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}, Arr.BTN{Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}, Arr.BTN{Arr.BTL{0}, Arr.BTL{0}}}}}}}}}}

def FDT() -> Arr.D.BT:
  Vt(5n, 5)

def FL.perf() -> {Arr.AR.perf(9n, FLT()) == True{} : Bool}:
  {==}

def FL.mirr() -> {K.mirr(9n, FLT(), St.fixlit(), 0n) == True{} : Bool}:
  {==}

def FD.mirr() -> {K.mirr(5n, FDT(), St.fixdst(), 0n) == True{} : Bool}:
  {==}

# Validity
# --------

# Kraft's sum in units of 2^-9 (every length at most 9)
def kr9(+xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+h, +t}:
      match h:
        case 0n:
          kr9(t)
        case 1n+(+m):
          Nat.add(S.p2(Nat.sub(9n, 1n+m)), kr9(t))

def all_le9(+xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(Nat.is_le(h, 9n), all_le9(t))

def subk(+k: Nat, +a: Nat, +m: Nat, +h: {Nat.is_lt(a, m) == False{} : Bool}) -> {Nat.sub(Nat.add(k, a), m) == Nat.add(k, Nat.sub(a, m)) : Nat}:
  match a m:
    case a 0n:
      Equal.trans(Nat, Nat.sub(Nat.add(k, a), 0n), Nat.add(k, a), Nat.add(k, Nat.sub(a, 0n)), Arr.AR.sub0(Nat.add(k, a)), Equal.cong(Nat, Nat, z => Nat.add(k, z), a, Nat.sub(a, 0n), Equal.sym(Nat, Nat.sub(a, 0n), a, Arr.AR.sub0(a))))
    case 0n 1n+(+y):
      Arr.C1.Bool.clash.tf({Nat.sub(Nat.add(k, 0n), 1n+y) == Nat.add(k, Nat.sub(0n, 1n+y)) : Nat}, h)
    case 1n+(+x) 1n+(+y):
      Equal.trans(Nat, Nat.sub(Nat.add(k, 1n+x), 1n+y), Nat.sub(1n+Nat.add(k, x), 1n+y), Nat.add(k, Nat.sub(x, y)), Equal.cong(Nat, Nat, z => Nat.sub(z, 1n+y), Nat.add(k, 1n+x), 1n+Nat.add(k, x), Arr.C4.Nat.add_succ(k, x)), subk(k, x, y, h))

# 2^(15 - L) = 2^6 2^(9 - L), for 1 <= L <= 9
def pw(+m: Nat, +hm: {Nat.is_lt(m, 9n) == True{} : Bool}) -> {S.p2(Nat.sub(15n, 1n+m)) == Arr.C4.Nat.up(6n, S.p2(Nat.sub(9n, 1n+m))) : Nat}:
  +e = subk(6n, 8n, m, Arr.BP.lt.succ.flip(m, 8n, hm))
  Equal.trans(Nat, S.p2(Nat.sub(14n, m)), S.p2(Nat.add(6n, Nat.sub(8n, m))), Arr.C4.Nat.up(6n, S.p2(Nat.sub(8n, m))), Equal.cong(Nat, Nat, z => S.p2(z), Nat.sub(14n, m), Nat.add(6n, Nat.sub(8n, m)), e), Equal.sym(Nat, Arr.C4.Nat.up(6n, S.p2(Nat.sub(8n, m))), S.p2(Nat.add(6n, Nat.sub(8n, m))), H.up.p2(6n, Nat.sub(8n, m))))

def up.add(+k: Nat, +a: Nat, +b: Nat) -> {Arr.C4.Nat.up(k, Nat.add(a, b)) == Nat.add(Arr.C4.Nat.up(k, a), Arr.C4.Nat.up(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Nat, Nat.double(Arr.C4.Nat.up(q, Nat.add(a, b))), Nat.double(Nat.add(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b))), Nat.add(Nat.double(Arr.C4.Nat.up(q, a)), Nat.double(Arr.C4.Nat.up(q, b))),
        Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(q, Nat.add(a, b)), Nat.add(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b)), up.add(q, a, b)),
        Arr.C4.Nat.double_add(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b)))

def up.le(+k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(Arr.C4.Nat.up(k, b), Arr.C4.Nat.up(k, a)) == False{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+q):
      H.dbl.le(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b), up.le(q, a, b, h))

def K9(+xs: List<&2, Nat>, +h: {all_le9(xs) == True{} : Bool}) -> {S.kraft_go(xs) == Arr.C4.Nat.up(6n, kr9(xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+hd, +t}:
      match hd:
        case 0n:
          K9(t, Arr.BP.and.r(Nat.is_le(0n, 9n), all_le9(t), h))
        case 1n+(+m):
          +hm = K.le.lt(1n+m, 9n, Arr.BP.and.l(Nat.is_le(1n+m, 9n), all_le9(t), h))
          +ih = K9(t, Arr.BP.and.r(Nat.is_le(1n+m, 9n), all_le9(t), h))
          +a = S.p2(Nat.sub(9n, 1n+m))
          Equal.trans(Nat, Nat.add(S.p2(Nat.sub(15n, 1n+m)), S.kraft_go(t)), Nat.add(Arr.C4.Nat.up(6n, a), Arr.C4.Nat.up(6n, kr9(t))), Arr.C4.Nat.up(6n, Nat.add(a, kr9(t))),
            Equal.trans(Nat, Nat.add(S.p2(Nat.sub(15n, 1n+m)), S.kraft_go(t)), Nat.add(Arr.C4.Nat.up(6n, a), S.kraft_go(t)), Nat.add(Arr.C4.Nat.up(6n, a), Arr.C4.Nat.up(6n, kr9(t))),
              Equal.cong(Nat, Nat, z => Nat.add(z, S.kraft_go(t)), S.p2(Nat.sub(15n, 1n+m)), Arr.C4.Nat.up(6n, a), pw(m, hm)),
              Equal.cong(Nat, Nat, z => Nat.add(Arr.C4.Nat.up(6n, a), z), S.kraft_go(t), Arr.C4.Nat.up(6n, kr9(t)), ih)),
            Equal.sym(Nat, Arr.C4.Nat.up(6n, Nat.add(a, kr9(t))), Nat.add(Arr.C4.Nat.up(6n, a), Arr.C4.Nat.up(6n, kr9(t))), up.add(6n, a, kr9(t))))

# a list whose sum in 2^-9 units is at most 2^9 is valid
def V9(+xs: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +h15: {S.all_le15(xs) == True{} : Bool}, +h9: {all_le9(xs) == True{} : Bool}, +hk: {Nat.is_lt(S.p2(9n), kr9(xs)) == False{} : Bool}) -> {S.hvalid(xs, P) == True{} : Bool}:
  +k9 = K9(xs, h9)
  +u = up.le(6n, kr9(xs), S.p2(9n), hk)
  +eP = Equal.trans(Nat, Arr.C4.Nat.up(6n, S.p2(9n)), S.p2(15n), P, Equal.trans(Nat, Arr.C4.Nat.up(6n, S.p2(9n)), S.p2(Nat.add(6n, 9n)), S.p2(15n), H.up.p2(6n, 9n), Equal.cong(Nat, Nat, z => S.p2(z), Nat.add(6n, 9n), 15n, {==})), hP)
  +nl = Equal.trans(Bool, Nat.is_lt(P, S.kraft_go(xs)), Nat.is_lt(Arr.C4.Nat.up(6n, S.p2(9n)), Arr.C4.Nat.up(6n, kr9(xs))), False{},
    Equal.trans(Bool, Nat.is_lt(P, S.kraft_go(xs)), Nat.is_lt(Arr.C4.Nat.up(6n, S.p2(9n)), S.kraft_go(xs)), Nat.is_lt(Arr.C4.Nat.up(6n, S.p2(9n)), Arr.C4.Nat.up(6n, kr9(xs))),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.kraft_go(xs)), P, Arr.C4.Nat.up(6n, S.p2(9n)), Equal.sym(Nat, Arr.C4.Nat.up(6n, S.p2(9n)), P, eP)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.C4.Nat.up(6n, S.p2(9n)), z), S.kraft_go(xs), Arr.C4.Nat.up(6n, kr9(xs)), k9)), u)
  Arr.BP.and.mk(S.all_le15(xs), Nat.is_le(S.kraft_go(xs), P), h15, E.le.of.nlt(P, S.kraft_go(xs), nl))

def FL.valid(+P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {S.hvalid(St.fixlit(), P) == True{} : Bool}:
  V9(St.fixlit(), P, hP, {==}, {==}, {==})

def FD.valid(+P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {S.hvalid(St.fixdst(), P) == True{} : Bool}:
  V9(St.fixdst(), P, hP, {==}, {==}, {==})

# fixed_rich()
# ------------

# fixed_rich() is written out; it is the two tables huf_build makes from
# the fixed lengths, made rich (rf_loop), here in spec terms (as htab's HB states huf_build's
# result): the counts and symbols of fixlit / fixdst, and hfast_of over the
# lengths' trees. One closed evaluation, of the right side.
def FT() -> {D.fixed_rich() == D.Hs{D.Huf{Arr.AR.toArr(K.Cz(St.fixlit())), Arr.AR.toArr(T.SY(St.fixlit())), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(FLT()), Arr.AR.toArr(K.Cz(St.fixlit())), 288)}, False{}, 0)}, D.Huf{Arr.AR.toArr(K.Cz(St.fixdst())), Arr.AR.toArr(T.SY(St.fixdst())), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(FDT()), Arr.AR.toArr(K.Cz(St.fixdst())), 30)}, True{}, 0)}} : D.Hs}:
  {==}
