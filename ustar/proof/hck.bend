# header_at's checksum check (LAWS' bad_sum): a live header (it ends within
# the archive, its 512 bytes not all zero) whose checksum field does not
# agree with the sum of its bytes reads as kind bad_kind(). The steps of
# tar5's HDRM.g, stopped at hdr_ok's False branch.
import Base
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64

def BADS(-arr: Array<U32>, +off: U32, +n: U32, +X148: U32, +X356: U32, +F: String,
    +hge: {U32.is_ge((off + 512 : U32), (n + 1 : U32)) == False{} : Bool},
    +hz: {Ustar.hz_loop(128n, Ustar.Hz{arr, True{}}, (off >> 2n : U32)) == Ustar.Hz{arr, False{}} : Ustar.Hz},
    +e148: {Ustar.hk_loop(148n, Ustar.Hk{arr, 0}, off) == Ustar.Hk{arr, X148} : Ustar.Hk},
    +e356: {Ustar.hk_loop(356n, Ustar.Hk{arr, Ustar.ssum("        ", X148)}, (off + 156 : U32)) == Ustar.Hk{arr, X356} : Ustar.Hk},
    +eF: {Ustar.bytes_str(arr, (off + 148 : U32), 8) == (arr, F) : Array<U32> & String},
    +bad: {Ustar.sum_ok(F, X356) == False{} : Bool}) -> {Ustar.header_at(arr, off, n) == Ustar.Hdr{arr, "", U64.zero(), Ustar.bad_kind(), off, False{}} : Ustar.Hdr}:
  %Equal.sym(Bool, U32.is_ge((off + 512 : U32), (n + 1 : U32)), False{}, hge) : {Ustar.hdr_go(arr, off, _) == Ustar.Hdr{arr, "", U64.zero(), Ustar.bad_kind(), off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hz, Ustar.hz_loop(128n, Ustar.Hz{arr, True{}}, (off >> 2n : U32)), Ustar.Hz{arr, False{}}, hz) : {Ustar.hdr_live(Ustar.hz_of(_), off) == Ustar.Hdr{arr, "", U64.zero(), Ustar.bad_kind(), off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hk, Ustar.hk_loop(148n, Ustar.Hk{arr, 0}, off), Ustar.Hk{arr, X148}, e148) : {Ustar.hdr_sum(Ustar.hk_of(Ustar.hk_loop(356n, Ustar.hk_field(_), (off + 156 : U32))), off) == Ustar.Hdr{arr, "", U64.zero(), Ustar.bad_kind(), off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hk, Ustar.hk_loop(356n, Ustar.Hk{arr, Ustar.ssum("        ", X148)}, (off + 156 : U32)), Ustar.Hk{arr, X356}, e356) : {Ustar.hdr_sum(Ustar.hk_of(_), off) == Ustar.Hdr{arr, "", U64.zero(), Ustar.bad_kind(), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(arr, (off + 148 : U32), 8), (arr, F), eF) : {Ustar.hdr_cmp(_, X356, off) == Ustar.Hdr{arr, "", U64.zero(), Ustar.bad_kind(), off, False{}} : Ustar.Hdr}
  %Equal.sym(Bool, Ustar.sum_ok(F, X356), False{}, bad) : {Ustar.hdr_ok(_, arr, off) == Ustar.Hdr{arr, "", U64.zero(), Ustar.bad_kind(), off, False{}} : Ustar.Hdr}
  {==}
