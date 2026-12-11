# head_spec, part 5: sums, strings as byte lists, fields. U32 addition is
# associative (UA: Word.adc over three words, carries tracked in pairs of
# equal count, WA.*), so ssum's left fold is SPEC's sum (SSUM, SS0); a
# string's bytes under append, stake, sdrop, sfill (SBA, STKB, SDR, SFR);
# octal's tail takes an append (OCA); scap counts min(k, length) (SCV),
# slen the length (SLV); Ustar.field(n, s) is SPEC's fieldn for any n and
# any s (FLDN).
# The WA.* section is printed by gen_wa.py (python3 gen_wa.py).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ../../u64/proof/nat.bend as Nx
import ../../u64/proof/word.bend as Wx
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# U32 sums
# --------

# the carries (left inner, left outer, right inner, right outer): pairs of
# equal count
type Cp is Data:
  CFFFF{}
  CFTFT{}
  CFTTF{}
  CTFFT{}
  CTFTF{}
  CTTTT{}

def cp1(c: Cp) -> Bool:
  match c:
    case CFFFF{}:
      False{}
    case CFTFT{}:
      False{}
    case CFTTF{}:
      False{}
    case CTFFT{}:
      True{}
    case CTFTF{}:
      True{}
    case CTTTT{}:
      True{}

def cp2(c: Cp) -> Bool:
  match c:
    case CFFFF{}:
      False{}
    case CFTFT{}:
      True{}
    case CFTTF{}:
      True{}
    case CTFFT{}:
      False{}
    case CTFTF{}:
      False{}
    case CTTTT{}:
      True{}

def cp3(c: Cp) -> Bool:
  match c:
    case CFFFF{}:
      False{}
    case CFTFT{}:
      False{}
    case CFTTF{}:
      True{}
    case CTFFT{}:
      False{}
    case CTFTF{}:
      True{}
    case CTTTT{}:
      True{}

def cp4(c: Cp) -> Bool:
  match c:
    case CFFFF{}:
      False{}
    case CFTFT{}:
      True{}
    case CFTTF{}:
      False{}
    case CTFFT{}:
      True{}
    case CTFTF{}:
      False{}
    case CTTTT{}:
      True{}

def WA(n: Nat, a: Word(n), b: Word(n), d: Word(n), c: Cp) -> {Word.adc(n, Word.adc(n, a, b, False{}, cp1(c)), d, False{}, cp2(c)) == Word.adc(n, a, Word.adc(n, b, d, False{}, cp3(c)), False{}, cp4(c)) : Word(n)}:
  match n:
    case 0n:
      match a b d:
        case WNil{} WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b d c:
        case WCon{False{}, at} WCon{False{}, bt} WCon{False{}, dt} CFFFF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, False{}), WA(p, at, bt, dt, CFFFF{}))
        case WCon{False{}, at} WCon{False{}, bt} WCon{True{}, dt} CFFFF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, False{}), WA(p, at, bt, dt, CFFFF{}))
        case WCon{False{}, at} WCon{True{}, bt} WCon{False{}, dt} CFFFF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, False{}), WA(p, at, bt, dt, CFFFF{}))
        case WCon{False{}, at} WCon{True{}, bt} WCon{True{}, dt} CFFFF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CFTTF{}))
        case WCon{True{}, at} WCon{False{}, bt} WCon{False{}, dt} CFFFF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, False{}), WA(p, at, bt, dt, CFFFF{}))
        case WCon{True{}, at} WCon{False{}, bt} WCon{True{}, dt} CFFFF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CFTFT{}))
        case WCon{True{}, at} WCon{True{}, bt} WCon{False{}, dt} CFFFF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CTFFT{}))
        case WCon{True{}, at} WCon{True{}, bt} WCon{True{}, dt} CFFFF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CTFTF{}))
        case WCon{False{}, at} WCon{False{}, bt} WCon{False{}, dt} CFTFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, False{}), WA(p, at, bt, dt, CFFFF{}))
        case WCon{False{}, at} WCon{False{}, bt} WCon{True{}, dt} CFTFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CFTFT{}))
        case WCon{False{}, at} WCon{True{}, bt} WCon{False{}, dt} CFTFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CFTFT{}))
        case WCon{False{}, at} WCon{True{}, bt} WCon{True{}, dt} CFTFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CFTTF{}))
        case WCon{True{}, at} WCon{False{}, bt} WCon{False{}, dt} CFTFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CFTFT{}))
        case WCon{True{}, at} WCon{False{}, bt} WCon{True{}, dt} CFTFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CFTFT{}))
        case WCon{True{}, at} WCon{True{}, bt} WCon{False{}, dt} CFTFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CTFFT{}))
        case WCon{True{}, at} WCon{True{}, bt} WCon{True{}, dt} CFTFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, True{}), WA(p, at, bt, dt, CTTTT{}))
        case WCon{False{}, at} WCon{False{}, bt} WCon{False{}, dt} CFTTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, False{}), WA(p, at, bt, dt, CFFFF{}))
        case WCon{False{}, at} WCon{False{}, bt} WCon{True{}, dt} CFTTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CFTTF{}))
        case WCon{False{}, at} WCon{True{}, bt} WCon{False{}, dt} CFTTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CFTTF{}))
        case WCon{False{}, at} WCon{True{}, bt} WCon{True{}, dt} CFTTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CFTTF{}))
        case WCon{True{}, at} WCon{False{}, bt} WCon{False{}, dt} CFTTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CFTFT{}))
        case WCon{True{}, at} WCon{False{}, bt} WCon{True{}, dt} CFTTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CFTTF{}))
        case WCon{True{}, at} WCon{True{}, bt} WCon{False{}, dt} CFTTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CTFTF{}))
        case WCon{True{}, at} WCon{True{}, bt} WCon{True{}, dt} CFTTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, True{}), WA(p, at, bt, dt, CTTTT{}))
        case WCon{False{}, at} WCon{False{}, bt} WCon{False{}, dt} CTFFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, False{}), WA(p, at, bt, dt, CFFFF{}))
        case WCon{False{}, at} WCon{False{}, bt} WCon{True{}, dt} CTFFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CFTFT{}))
        case WCon{False{}, at} WCon{True{}, bt} WCon{False{}, dt} CTFFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CTFFT{}))
        case WCon{False{}, at} WCon{True{}, bt} WCon{True{}, dt} CTFFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CTFTF{}))
        case WCon{True{}, at} WCon{False{}, bt} WCon{False{}, dt} CTFFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CTFFT{}))
        case WCon{True{}, at} WCon{False{}, bt} WCon{True{}, dt} CTFFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CTFFT{}))
        case WCon{True{}, at} WCon{True{}, bt} WCon{False{}, dt} CTFFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CTFFT{}))
        case WCon{True{}, at} WCon{True{}, bt} WCon{True{}, dt} CTFFT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, True{}), WA(p, at, bt, dt, CTTTT{}))
        case WCon{False{}, at} WCon{False{}, bt} WCon{False{}, dt} CTFTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, False{}), WA(p, at, bt, dt, CFFFF{}))
        case WCon{False{}, at} WCon{False{}, bt} WCon{True{}, dt} CTFTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CFTTF{}))
        case WCon{False{}, at} WCon{True{}, bt} WCon{False{}, dt} CTFTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CTFTF{}))
        case WCon{False{}, at} WCon{True{}, bt} WCon{True{}, dt} CTFTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CTFTF{}))
        case WCon{True{}, at} WCon{False{}, bt} WCon{False{}, dt} CTFTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CTFFT{}))
        case WCon{True{}, at} WCon{False{}, bt} WCon{True{}, dt} CTFTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CTFTF{}))
        case WCon{True{}, at} WCon{True{}, bt} WCon{False{}, dt} CTFTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CTFTF{}))
        case WCon{True{}, at} WCon{True{}, bt} WCon{True{}, dt} CTFTF{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, True{}), WA(p, at, bt, dt, CTTTT{}))
        case WCon{False{}, at} WCon{False{}, bt} WCon{False{}, dt} CTTTT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CFTFT{}))
        case WCon{False{}, at} WCon{False{}, bt} WCon{True{}, dt} CTTTT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CFTTF{}))
        case WCon{False{}, at} WCon{True{}, bt} WCon{False{}, dt} CTTTT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, False{}), WA(p, at, bt, dt, CTFTF{}))
        case WCon{False{}, at} WCon{True{}, bt} WCon{True{}, dt} CTTTT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, True{}), WA(p, at, bt, dt, CTTTT{}))
        case WCon{True{}, at} WCon{False{}, bt} WCon{False{}, dt} CTTTT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, False{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, False{}), False{}, True{}), WA(p, at, bt, dt, CTFFT{}))
        case WCon{True{}, at} WCon{False{}, bt} WCon{True{}, dt} CTTTT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, True{}), WA(p, at, bt, dt, CTTTT{}))
        case WCon{True{}, at} WCon{True{}, bt} WCon{False{}, dt} CTTTT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, True{}), WA(p, at, bt, dt, CTTTT{}))
        case WCon{True{}, at} WCon{True{}, bt} WCon{True{}, dt} CTTTT{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), dt, False{}, True{}), Word.adc(p, at, Word.adc(p, bt, dt, False{}, True{}), False{}, True{}), WA(p, at, bt, dt, CTTTT{}))

def UA(a: U32, b: U32, d: U32) -> {((a + b : U32) + d : U32) == (a + (b + d : U32) : U32) : U32}:
  match a b d:
    case U32{x} U32{y} U32{z}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.adc(32n, Word.adc(32n, x, y, False{}, False{}), z, False{}, False{}), Word.adc(32n, x, Word.adc(32n, y, z, False{}, False{}), False{}, False{}), WA(32n, x, y, z, CFFFF{}))

# a U32 is below 2^32 (as proof-kit's up)
def UVC(+a: U32) -> {Nat.is_lt(U32.to_nat(a), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(U32.to_nat(a), U64.up(32n, 1n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(a), z), Arr.C4.Nat.up(32n, 1n), U64.up(32n, 1n), Equal.sym(Nat, U64.up(32n, 1n), Arr.C4.Nat.up(32n, 1n), Nx.upE(32n, 1n))),
    Wx.uval(a))

def UZ(+a: U32) -> {(a + 0 : U32) == a : U32}:
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(0)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(U32.to_nat(a), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(a), U32.to_nat(0)), U32.to_nat(a), Arr.C4.Nat.add_zero(U32.to_nat(a))), UVC(a))
  +e = Equal.trans(Nat, U32.to_nat((a + 0 : U32)), Nat.add(U32.to_nat(a), U32.to_nat(0)), U32.to_nat(a), Arr.BP.U.add(a, 0, h), Arr.C4.Nat.add_zero(U32.to_nat(a)))
  Equal.trans(U32, (a + 0 : U32), U32.from_nat(U32.to_nat((a + 0 : U32))), a, Equal.sym(U32, U32.from_nat(U32.to_nat((a + 0 : U32))), (a + 0 : U32), Nt.fn.tn((a + 0 : U32))),
    Equal.trans(U32, U32.from_nat(U32.to_nat((a + 0 : U32))), U32.from_nat(U32.to_nat(a)), a, Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat((a + 0 : U32)), U32.to_nat(a), e), Nt.fn.tn(a)))

# ssum from a is a plus SPEC's sum
def SSUM(s: String, +a: U32) -> {Ustar.ssum(s, a) == (a + U.sum(BL.str_bytes(s)) : U32) : U32}:
  match s:
    case SNil{}:
      Equal.sym(U32, (a + 0 : U32), a, UZ(a))
    case SCon{Chr{+c}, +t}:
      Equal.trans(U32, Ustar.ssum(t, (a + c : U32)), ((a + c : U32) + U.sum(BL.str_bytes(t)) : U32), (a + (c + U.sum(BL.str_bytes(t)) : U32) : U32), SSUM(t, (a + c : U32)), UA(a, c, U.sum(BL.str_bytes(t))))

def SS0(+s: String) -> {Ustar.ssum(s, 0) == U.sum(BL.str_bytes(s)) : U32}:
  +X = U.sum(BL.str_bytes(s))
  Equal.trans(U32, Ustar.ssum(s, 0), (0 + X : U32), X, SSUM(s, 0), Equal.trans(U32, (0 + X : U32), (X + 0 : U32), X, U32.add_comm(0, X), UZ(X)))

# Strings as byte lists
# ---------------------

def SBA(a: String, +b: String) -> {BL.str_bytes(String.append(a, b)) == List.append(&2, U32, BL.str_bytes(a), BL.str_bytes(b)) : List<&2, U32>}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => c <> z, BL.str_bytes(String.append(t, b)), List.append(&2, U32, BL.str_bytes(t), BL.str_bytes(b)), SBA(t, b))

def ANL(x: List<&2, U32>) -> {List.append(&2, U32, x, []) == x : List<&2, U32>}:
  match x:
    case Nil{}:
      {==}
    case +h <> t:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => h <> z, List.append(&2, U32, t, []), t, ANL(t))

def SANL(s: String) -> {String.append(s, SNil{}) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+h, t}:
      Equal.cong(String, String, z => SCon{h, z}, String.append(t, SNil{}), t, SANL(t))

def SNL(s: String) -> {List.length(&2, U32, BL.str_bytes(s)) == String.length(s) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, BL.str_bytes(t)), String.length(t), SNL(t))

# the first n characters
def stk(s: String, n: Nat) -> String:
  match s n:
    case SNil{} k:
      SNil{}
    case SCon{h, t} 0n:
      SNil{}
    case SCon{h, t} 1n+p:
      SCon{h, stk(t, p)}

def SRT(n: Nat, s: String, +acc: String, +Y: String) -> {Ustar.srev(Ustar.stake_rev(n, s, acc), Y) == Ustar.srev(acc, String.append(stk(s, n), Y)) : String}:
  match n s:
    case 0n SNil{}:
      {==}
    case 0n SCon{h, t}:
      {==}
    case 1n+p SNil{}:
      {==}
    case 1n+p SCon{+h, t}:
      SRT(p, t, SCon{h, acc}, Y)

def STK(+n: Nat, +s: String) -> {Ustar.stake(n, s) == stk(s, n) : String}:
  Equal.trans(String, Ustar.stake(n, s), String.append(stk(s, n), SNil{}), stk(s, n), SRT(n, s, SNil{}, SNil{}), SANL(stk(s, n)))

def SBK(s: String, n: Nat) -> {BL.str_bytes(stk(s, n)) == List.take(&2, U32, BL.str_bytes(s), n) : List<&2, U32>}:
  match s n:
    case SNil{} k:
      {==}
    case SCon{Chr{c}, t} 0n:
      {==}
    case SCon{Chr{+c}, t} 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => c <> z, BL.str_bytes(stk(t, p)), List.take(&2, U32, BL.str_bytes(t), p), SBK(t, p))

def STKB(+n: Nat, +s: String) -> {BL.str_bytes(Ustar.stake(n, s)) == List.take(&2, U32, BL.str_bytes(s), n) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.stake(n, s)), BL.str_bytes(stk(s, n)), List.take(&2, U32, BL.str_bytes(s), n),
    Equal.cong(String, List<&2, U32>, z => BL.str_bytes(z), Ustar.stake(n, s), stk(s, n), STK(n, s)), SBK(s, n))

def SDR(n: Nat, s: String) -> {BL.str_bytes(Ustar.sdrop(n, s)) == List.drop(&2, U32, BL.str_bytes(s), n) : List<&2, U32>}:
  match n s:
    case 0n SNil{}:
      {==}
    case 0n SCon{Chr{c}, t}:
      {==}
    case 1n+p SNil{}:
      {==}
    case 1n+p SCon{Chr{c}, t}:
      SDR(p, t)

def RPC(p: Nat, +c: U32, +X: List<&2, U32>) -> {List.append(&2, U32, List.replicate(U32, p, c), c <> X) == c <> List.append(&2, U32, List.replicate(U32, p, c), X) : List<&2, U32>}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => c <> z, List.append(&2, U32, List.replicate(U32, q, c), c <> X), c <> List.append(&2, U32, List.replicate(U32, q, c), X), RPC(q, c, X))

def SFR(k: Nat, +c: U32, +s: String) -> {BL.str_bytes(Ustar.sfill(k, c, s)) == List.append(&2, U32, List.replicate(U32, k, c), BL.str_bytes(s)) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.sfill(p, c, SCon{Chr{c}, s})), List.append(&2, U32, List.replicate(U32, p, c), c <> BL.str_bytes(s)), c <> List.append(&2, U32, List.replicate(U32, p, c), BL.str_bytes(s)),
        SFR(p, c, SCon{Chr{c}, s}), RPC(p, c, BL.str_bytes(s)))

# octal's digits before t, then X: before t ++ X
def OCA(n: Nat, +v: U32, +t: String, +X: String) -> {String.append(Ustar.octal(n, v, t), X) == Ustar.octal(n, v, String.append(t, X)) : String}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      OCA(p, (v / 8 : U32), SCon{Chr{(48 + v % 8 : U32)}, t}, X)

# Counting
# --------

# scap counts min(k, length) (from A)
def SCV(k: Nat, s: String, +acc: U32, +A: Nat, +ha: {U32.to_nat(acc) == A : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(Nat.add(k, A), U) == True{} : Bool}) -> {U32.to_nat(Ustar.scap(k, s, acc)) == Nat.add(Nat.min(k, String.length(s)), A) : Nat}:
  match k s:
    case 0n r:
      ha
    case 1n+p SNil{}:
      ha
    case 1n+(+p) SCon{c, +t}:
      +hu = Nt.le.lt(1n+A, Nat.add(1n+p, A), U, Nt.le.addl(p, A), hb)
      +hu2 = Equal.trans(Bool, Nat.is_lt(1n+A, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+A, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+A, z), Arr.C4.Nat.up(32n, 1n), U, eU), hu)
      +ha1 = Nt.succ.gen(acc, A, ha, hu2)
      +hb1 = Nt.lt.sub(Nat.add(p, 1n+A), 1n+Nat.add(p, A), U, Arr.C4.Nat.add_succ(p, A), hb)
      +m = Nat.min(p, String.length(t))
      Equal.trans(Nat, U32.to_nat(Ustar.scap(p, t, (acc + 1 : U32))), Nat.add(m, 1n+A), 1n+Nat.add(m, A), SCV(p, t, (acc + 1 : U32), 1n+A, ha1, U, eU, hb1), Arr.C4.Nat.add_succ(m, A))

# slen counts the length (from A)
def SLV(s: String, +acc: U32, +A: Nat, +ha: {U32.to_nat(acc) == A : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(Nat.add(String.length(s), A), U) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(s, acc)) == Nat.add(String.length(s), A) : Nat}:
  match s:
    case SNil{}:
      ha
    case SCon{c, +t}:
      +l = String.length(t)
      +hu = Nt.le.lt(1n+A, Nat.add(1n+l, A), U, Nt.le.addl(l, A), hb)
      +hu2 = Equal.trans(Bool, Nat.is_lt(1n+A, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+A, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+A, z), Arr.C4.Nat.up(32n, 1n), U, eU), hu)
      +ha1 = Nt.succ.gen(acc, A, ha, hu2)
      +hb1 = Nt.lt.sub(Nat.add(l, 1n+A), 1n+Nat.add(l, A), U, Arr.C4.Nat.add_succ(l, A), hb)
      Equal.trans(Nat, U32.to_nat(Ustar.slen(t, (acc + 1 : U32))), Nat.add(l, 1n+A), 1n+Nat.add(l, A), SLV(t, (acc + 1 : U32), 1n+A, ha1, U, eU, hb1), Arr.C4.Nat.add_succ(l, A))

# a string below 2^32 bytes: slen is its length
def SL0(+s: String, +hb: {Nat.is_lt(String.length(s), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(s, 0)) == String.length(s) : Nat}:
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(s), 0n), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(String.length(s), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s))), hb)
  Equal.trans(Nat, U32.to_nat(Ustar.slen(s, 0)), Nat.add(String.length(s), 0n), String.length(s), SLV(s, 0, 0n, {==}, Arr.C4.Nat.up(32n, 1n), {==}, h), Arr.C4.Nat.add_zero(String.length(s)))

def MINLE(N: Nat, L: Nat) -> {Nat.is_lt(Nat.min(N, L), 1n+N) == True{} : Bool}:
  match N L:
    case 0n l:
      {==}
    case 1n+n 0n:
      {==}
    case 1n+n 1n+l:
      MINLE(n, l)

def MSUB(N: Nat, L: Nat) -> {Nat.sub(N, Nat.min(N, L)) == Nat.sub(N, L) : Nat}:
  match N L:
    case 0n l:
      {==}
    case 1n+n 0n:
      {==}
    case 1n+n 1n+l:
      MSUB(n, l)

# L < 1 + M and not L < M: L is M
def LTEQ(L: Nat, M: Nat, h1: {Nat.is_lt(L, 1n+M) == True{} : Bool}, h2: {Nat.is_lt(L, M) == False{} : Bool}) -> {L == M : Nat}:
  match L M:
    case 0n 0n:
      {==}
    case 0n 1n+(+m):
      Arr.C1.Bool.clash.tf({0n == 1n+m : Nat}, h2)
    case 1n+(+l) 0n:
      Arr.C1.Bool.clash.ft({1n+l == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(l, 0n), True{}, Equal.sym(Bool, Nat.is_lt(l, 0n), False{}, Arr.V.Lt.no0(l)), h1))
    case 1n+(+l) 1n+(+m):
      Equal.cong(Nat, Nat, z => 1n+z, l, m, LTEQ(l, m, h1, h2))

# field's padding count: n - M for a count M <= n
def FK(c: Bool, +n: U32, +len: U32, +M: Nat, +hM: {U32.to_nat(len) == M : Nat}, +hle: {Nat.is_lt(M, 1n+U32.to_nat(n)) == True{} : Bool}, +ec: {U32.is_lt(len, n) == c : Bool}) -> {U32.to_nat((n - Ustar.pick(c, len, n) : U32)) == Nat.sub(U32.to_nat(n), M) : Nat}:
  match c:
    case True{}:
      +N = U32.to_nat(n)
      +h = Equal.trans(Bool, Nat.is_lt(N, U32.to_nat(len)), Nat.is_lt(N, M), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), U32.to_nat(len), M, hM), Nt.le.flip(M, N, hle))
      Equal.trans(Nat, U32.to_nat((n - len : U32)), Nat.sub(N, U32.to_nat(len)), Nat.sub(N, M), Arr.BP.U.sub(n, len, h), Equal.cong(Nat, Nat, z => Nat.sub(N, z), U32.to_nat(len), M, hM))
    case False{}:
      +N = U32.to_nat(n)
      +h2 = Equal.trans(Bool, Nat.is_lt(M, N), Nat.is_lt(U32.to_nat(len), N), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, N), M, U32.to_nat(len), Equal.sym(Nat, U32.to_nat(len), M, hM)), Nt.u.nlt(len, n, ec))
      +e = LTEQ(M, N, hle, h2)
      Equal.trans(Nat, U32.to_nat((n - n : U32)), Nat.sub(N, N), Nat.sub(N, M), Arr.BP.U.sub(n, n, Nt.le.flip(N, N, Nt.le.refl(N))), Equal.cong(Nat, Nat, z => Nat.sub(N, z), N, M, Equal.sym(Nat, M, N, e)))

# Ustar.field(n, s) is SPEC's fieldn: s cut to n bytes, NULs after
def FLDN(+n: U32, +s: String) -> {BL.str_bytes(Ustar.field(n, s)) == U.fieldn(U32.to_nat(n), BL.str_bytes(s)) : List<&2, U32>}:
  +N = U32.to_nat(n)
  +L = String.length(s)
  +S = BL.str_bytes(s)
  +len = Ustar.scap(N, s, 0)
  +M = Nat.min(N, L)
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(n), 0n), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(U32.to_nat(n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), Arr.C4.Nat.add_zero(U32.to_nat(n))), UVC(n))
  +hM = Equal.trans(Nat, U32.to_nat(len), Nat.add(M, 0n), M, SCV(N, s, 0, 0n, {==}, Arr.C4.Nat.up(32n, 1n), {==}, hb), Arr.C4.Nat.add_zero(M))
  +K = U32.to_nat((n - Ustar.pick(U32.is_lt(len, n), len, n) : U32))
  +LS = List.length(&2, U32, S)
  +ek = Equal.trans(Nat, K, Nat.sub(N, M), Nat.sub(N, LS), FK(U32.is_lt(len, n), n, len, M, hM, MINLE(N, L), {==}),
    Equal.trans(Nat, Nat.sub(N, M), Nat.sub(N, L), Nat.sub(N, LS), MSUB(N, L), Equal.cong(Nat, Nat, z => Nat.sub(N, z), L, LS, Equal.sym(Nat, LS, L, SNL(s)))))
  +T = List.take(&2, U32, S, N)
  +F = Ustar.sfill(K, 0, SNil{})
  Equal.trans(List<&2, U32>, BL.str_bytes(String.append(Ustar.stake(N, s), F)), List.append(&2, U32, BL.str_bytes(Ustar.stake(N, s)), BL.str_bytes(F)), U.fieldn(N, S), SBA(Ustar.stake(N, s), F),
    Equal.trans(List<&2, U32>, List.append(&2, U32, BL.str_bytes(Ustar.stake(N, s)), BL.str_bytes(F)), List.append(&2, U32, T, BL.str_bytes(F)), U.fieldn(N, S),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, BL.str_bytes(F)), BL.str_bytes(Ustar.stake(N, s)), T, STKB(N, s)),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, T, z), BL.str_bytes(F), List.replicate(U32, Nat.sub(N, LS), 0),
        Equal.trans(List<&2, U32>, BL.str_bytes(F), List.append(&2, U32, List.replicate(U32, K, 0), []), List.replicate(U32, Nat.sub(N, LS), 0), SFR(K, 0, SNil{}),
          Equal.trans(List<&2, U32>, List.append(&2, U32, List.replicate(U32, K, 0), []), List.replicate(U32, K, 0), List.replicate(U32, Nat.sub(N, LS), 0), ANL(List.replicate(U32, K, 0)),
            Equal.cong(Nat, List<&2, U32>, z => List.replicate(U32, z, 0), K, Nat.sub(N, LS), ek))))))
