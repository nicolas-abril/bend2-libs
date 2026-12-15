import Base
import ./Word64.bend as W

# The laws of Word64.bend.

# --- Laws ---------------------------------------------------------------------

law checked_sums_stop_at_the_range:
  {[
    W.i64_add_checked(W.W64{2147483647, 4294967295}, W.W64{0, 1}),
    W.i64_add_checked(W.W64{2147483648, 0}, W.W64{0, 1}),
    W.i64_sub_checked(W.W64{2147483648, 0}, W.W64{0, 1}),
    W.i64_sub_checked(W.W64{0, 0}, W.W64{2147483648, 0}),
    W.i64_add_checked(W.W64{4294967295, 4294967295}, W.W64{4294967295, 4294967295}),
  ] == [
    None{},
    Some{W.W64{2147483648, 1}},
    None{},
    None{},
    Some{W.W64{4294967295, 4294967294}},
  ] : List<&2, Maybe<&2, W.W64>>}

def checked_sums_stop_at_the_range():
  {==}

law checked_products_stop_at_the_range:
  {[
    W.i64_mul_checked(W.W64{4294967295, 0}, W.W64{0, 2147483648}),
    W.i64_mul_checked(W.W64{1, 0}, W.W64{0, 2147483648}),
    W.i64_mul_checked(W.W64{4294967295, 4294967293}, W.W64{0, 7}),
  ] == [
    Some{W.W64{2147483648, 0}},
    None{},
    Some{W.W64{4294967295, 4294967275}},
  ] : List<&2, Maybe<&2, W.W64>>}

def checked_products_stop_at_the_range():
  {==}

law checked_division_truncates:
  {[
    W.i64_divmod_checked(W.W64{4294967295, 4294967289}, W.W64{0, 2}),
    W.i64_divmod_checked(W.W64{0, 7}, W.W64{4294967295, 4294967294}),
    W.i64_divmod_checked(W.W64{2147483648, 0}, W.W64{4294967295, 4294967295}),
    W.i64_divmod_checked(W.W64{0, 7}, W.W64{0, 0}),
    W.i64_divmod_checked(W.W64{2147483647, 4294967295}, W.W64{0, 10}),
  ] == [
    Some{W.W128{W.W64{4294967295, 4294967293}, W.W64{4294967295, 4294967295}}},
    Some{W.W128{W.W64{4294967295, 4294967293}, W.W64{0, 1}}},
    None{},
    None{},
    Some{W.W128{W.W64{214748364, 3435973836}, W.W64{0, 7}}},
  ] : List<&2, Maybe<&2, W.W128>>}

def checked_division_truncates():
  {==}

law checked_powers_stop_at_the_range:
  {[
    W.i64_pow_checked(W.W64{0, 2}, 62),
    W.i64_pow_checked(W.W64{0, 2}, 63),
    W.i64_pow_checked(W.W64{4294967295, 4294967294}, 63),
    W.i64_pow_checked(W.W64{4294967295, 4294967295}, 4294967295),
    W.i64_pow_checked(W.W64{0, 3}, 0),
  ] == [
    Some{W.W64{1073741824, 0}},
    None{},
    Some{W.W64{2147483648, 0}},
    Some{W.W64{4294967295, 4294967295}},
    Some{W.W64{0, 1}},
  ] : List<&2, Maybe<&2, W.W64>>}

def checked_powers_stop_at_the_range():
  {==}

law shows_the_extremes:
  {[W.i64_show(W.W64{2147483648, 0}), W.i64_show(W.W64{2147483647, 4294967295}), W.i64_show(W.W64{0, 0})]
    == ["-9223372036854775808", "9223372036854775807", "0"] : List<&2, String>}

def shows_the_extremes():
  {==}
