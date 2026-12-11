# Sizes of 8 GiB and more: decimal and octal digits of U64s, the size
# field and pax size record entry_head writes, and header_at_x reading
# them back (in a window holding just the head). Prints one line per
# check, "ok" at the end when all hold.
import Base
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ../../byte-words/words.bend as W

def show64(+v: U64.U64) -> String:
  Ustar.dec64(v)

def str_eq(a: String, b: String) -> Bool:
  String.eq(a, b)

# the bytes [i, i + k) of s
def mid(+i: Nat, +k: Nat, s: String) -> String:
  Ustar.cut(k, Ustar.sdrop(i, s))

def oct_str(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{Chr{c}, t}:
      U32.show(c) ++ " " ++ oct_str(t)

# header_at_x over a window holding head (and zeros up to 64 KiB)
def read_sink(st: W.Sink) -> Ustar.Hdr:
  match st:
    case W.Sink{a, cap, pos}:
      +p = pos
      Ustar.header_at_x(a, 0, p)

def read(+head: String) -> Ustar.Hdr:
  read_sink(W.put_zeros(W.put_str(head, W.sink_new()), 4096))

def hdr_line(h: Ustar.Hdr) -> String:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      name ++ " " ++ Ustar.dec64(size) ++ " " ++ U32.show(kind) ++ " " ++ U32.show(off)

def pair_line(r: U64.U64 & Bool) -> String:
  (v, ov) = r
  Ustar.dec64(v) ++ " " ++ Bool.show(ov)

def undec_line(+s: String) -> String:
  pair_line(Ustar.undec(s, U64.zero(), False{}, Ustar.head_digit_dec(s)))

def check_if(same: Bool, +label: String, +got: String, +want: String) -> String:
  match same:
    case True{}:
      label ++ ": " ++ got ++ "\n"
    case False{}:
      label ++ ": " ++ got ++ " (want " ++ want ++ ") FAIL\n"

def check(+label: String, +got: String, +want: String) -> String:
  check_if(String.eq(got, want), label, got, want)

def g9() -> U64.U64:
  U64.U64{2, 1073741824}

def g70() -> U64.U64:
  U64.U64{17, 2147483648}

def gmax() -> U64.U64:
  U64.U64{4294967295, 4294967295}

def long_name() -> String:
  "nnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnn"

def main() -> String:
  check("dec 0", show64(U64.zero()), "0")
    ++ check("dec 10", show64(U64.from_u32(10)), "10")
    ++ check("dec 2^32", show64(U64.U64{1, 0}), "4294967296")
    ++ check("dec 9 GiB", show64(g9()), "9663676416")
    ++ check("dec max", show64(gmax()), "18446744073709551615")
    ++ check("undec max", undec_line("18446744073709551615"), "18446744073709551615 False")
    ++ check("undec 2^64", undec_line("18446744073709551616"), "0 True")
    ++ check("undec 9 GiB", undec_line("9663676416\n"), "9663676416 False")
    ++ check("field 3", Ustar.size_field(U64.from_u32(3)), "00000000003\0")
    ++ check("field 2^32", Ustar.size_field(U64.U64{1, 0}), "40000000000\0")
    ++ check("field 8 GiB - 1", Ustar.size_field(U64.U64{1, 4294967295}), "77777777777\0")
    ++ check("field 9 GiB", Ustar.size_field(g9()), "110000000000")
    ++ check("field 70 GiB", oct_str(Ustar.size_field(g70())), "128 0 0 0 0 0 0 17 128 0 0 0 ")
    ++ check("record 9 GiB", Ustar.size_record(g9()), "19 size=9663676416\n")
    ++ check("record 70 GiB", Ustar.size_record(g70()), "20 size=75161927680\n")
    ++ check("needs_x small", Bool.show(Ustar.needs_x("a", U64.U64{1, 4294967295})), "False")
    ++ check("needs_x 8 GiB", Bool.show(Ustar.needs_x("a", U64.U64{2, 0})), "True")
    ++ check("len 9 GiB", U32.show(Ustar.entry_len("big9", g9())), "1536")
    ++ check("head len 9 GiB", Nat.show(String.length(Ustar.entry_head("big9", g9()))), "1536")
    ++ check("read 5", hdr_line(read(Ustar.entry_head("small", U64.from_u32(5)))), "small 5 48 0")
    ++ check("read 6 GiB", hdr_line(read(Ustar.entry_head("six", U64.U64{1, 2147483648}))), "six 6442450944 48 0")
    ++ check("read 9 GiB", hdr_line(read(Ustar.entry_head("big9", g9()))), "big9 9663676416 48 1024")
    ++ check("read 70 GiB", hdr_line(read(Ustar.entry_head("big70", g70()))), "big70 75161927680 48 1024")
    ++ check("read max", hdr_line(read(Ustar.entry_head("m", gmax()))), "m 18446744073709551615 48 1024")
    ++ check("read long 9 GiB", hdr_line(read(Ustar.entry_head(long_name(), g9()))), long_name() ++ " 9663676416 48 1024")
    ++ check("records long 9 GiB", Ustar.pax_recs(long_name(), g9()), "130 path=" ++ long_name() ++ "\n19 size=9663676416\n")
