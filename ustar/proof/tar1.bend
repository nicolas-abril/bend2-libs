# tar laws, part 1: strings. String.append's unit, associativity and
# length (sapp.nil, sapp.assoc, slen.app); ustar.bend's srev, stake_rev and
# sdrop past a known prefix (srr, srt, sdr).
import Base
import ../ustar.bend as Ustar

# Byte lists
# ----------

# Strings
# -------

def sapp.nil(s: String) -> {String.append(s, SNil{}) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %sapp.nil(t) : {SCon{h, String.append(t, SNil{})} == SCon{h, _} : String}
      {==}

def sapp.assoc(a: String, +b: String, +c: String) -> {String.append(String.append(a, b), c) == String.append(a, String.append(b, c)) : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %sapp.assoc(t, b, c) : {SCon{h, String.append(String.append(t, b), c)} == SCon{h, _} : String}
      {==}

def slen.app(a: String, +b: String) -> {String.length(String.append(a, b)) == Nat.add(String.length(a), String.length(b)) : Nat}:
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %slen.app(t, b) : {1n+String.length(String.append(t, b)) == 1n+_ : Nat}
      {==}

# srev(srev(F, A), Y) is A reversed, then F, then Y
def srr(F: String, +A: String, +Y: String) -> {Ustar.srev(Ustar.srev(F, A), Y) == Ustar.srev(A, String.append(F, Y)) : String}:
  match F:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      srr(t, SCon{h, A}, Y)

def srt(F: String, +m: Nat, +K: String, +acc: String) -> {Ustar.stake_rev(Nat.add(String.length(F), m), String.append(F, K), acc) == Ustar.stake_rev(m, K, Ustar.srev(F, acc)) : String}:
  match F:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      srt(t, m, K, SCon{h, acc})

def sdr(F: String, +m: Nat, +K: String) -> {Ustar.sdrop(Nat.add(String.length(F), m), String.append(F, K)) == Ustar.sdrop(m, K) : String}:
  match F:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      sdr(t, m, K)

# Names
# -----

# The header
# ----------
# bytes 100..123, and 136..511 before the checksum goes in
