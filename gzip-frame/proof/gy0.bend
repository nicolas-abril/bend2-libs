# decode_verified over the reader (gzip.bend's dv_*): shared names for its
# proofs (gy1 ..). A Gb's array, and its bytes in reading order.
import Base
import ../drive.bend as Dr
import ../../byte-words/words.bend as Words
import ../../proof-kit/packed.bend as Pk

def gba(g: Dr.Gb) -> Array<U32>:
  match g:
    case Dr.Gb{a, acc}:
      a

def gbl(g: Dr.Gb) -> List<&2, U32>:
  match g:
    case Dr.Gb{a, acc}:
      List.reverse(&2, U32, acc)

# the last ISIZE of a file of n bytes packed in a, s, at most out's length
type Isz<-a: Array<U32>, -n: U32, -out: List<&2, U32>> is Data:
  Isz{s: U32, he: {Words.le32_at(a, (n - 4 : U32)) == (a, s) : Array<U32> & U32}, hs: {Nat.is_lt(Pk.lenn(out), U32.to_nat(s)) == False{} : Bool}}

# a Gb's bytes as get_bytes collects them (last first)
def gbacc(g: Dr.Gb) -> List<&2, U32>:
  match g:
    case Dr.Gb{a, acc}:
      acc
