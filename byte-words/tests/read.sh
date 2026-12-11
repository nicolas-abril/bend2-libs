#!/bin/sh
# read.sh PROG: PROG is tests/read.bend built (a binary, or `node read.js`
# style command in quotes); runs it on regular files whose sizes end in
# each of 0..3 bytes of a word, ones that fill a 2^d-word array exactly
# (but its three spare words), an empty file, and a pipe of 5 MB (past
# the first 2^19 words, and around their fill), comparing each with the file's count and
# FNV-1a; prints ok or the first mismatch.
set -eu
prog=$1
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
fnv() { # byte count and FNV-1a 32 of a file
  python3 -c 'import sys
d=open(sys.argv[1],"rb").read()
h=2166136261
for b in d: h=((h^b)*16777619)&0xffffffff
print(len(d),h,"pad ok")' "$1"
}
fail=0
check() { # check FILE [pipe]
  want=$(fnv "$1")
  if [ "${2:-}" = pipe ]; then
    got=$(cat "$1" | $prog /dev/stdin)
  else
    got=$($prog "$1")
  fi
  if [ "$got" != "$want" ]; then
    echo "FAIL $(basename "$1") ${2:-}: got '$got', want '$want'"
    fail=1
  fi
}
: > "$dir/empty"
check "$dir/empty"
for n in 1 2 3 4 5 6 7 1000 1001 1002 1003 52 55 56 116 244 4194292 4194295 4194296; do
  head -c "$n" /dev/urandom > "$dir/f$n"
  check "$dir/f$n"
done
head -c 5000001 /dev/urandom > "$dir/big"
check "$dir/big"
check "$dir/big" pipe
check "$dir/f1003" pipe
for n in 2097139 2097143 2097144 2097152; do # around the first pipe array's fill
  head -c "$n" /dev/urandom > "$dir/p$n"
  check "$dir/p$n" pipe
done
[ $fail -eq 0 ] && echo ok
exit $fail
