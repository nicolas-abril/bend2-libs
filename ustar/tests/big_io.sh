#!/bin/bash
# Byte-compares the size field and pax size record of big_io.bend's archive
# head with bsdtar --format pax's, for sparse files of 5, 9 and 70 GiB
# (created in a scratch directory, deleted afterwards).
# usage: tests/big_io.sh SCRATCH_DIR   (from ustar/)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
dir=$1
mkdir -p "$dir"
bend "$here/big_io.bend" -o "$dir/big_io.js"
cd "$dir"
fail=0
for g in 5 9 70; do
  rm -f big big.head
  mkfile -n ${g}g big
  bun big_io.js
  bsdtar --format pax --no-read-sparse -cf - big 2>/dev/null | head -c 4096 > bsd.head || true
  # bsdtar's pax format always writes a pax block (times); ours only from
  # 8 GiB
  theirs=1024
  if [ "$g" -lt 8 ]; then ours=0; else ours=1024; fi
  # below 8 GiB the 11 digits (the terminator: ours NUL, as always; bsdtar's
  # a space), else all 12 bytes
  if [ "$g" -lt 8 ]; then k=11; else k=12; fi
  a=$(xxd -s $((ours + 124)) -l $k -p big.head)
  b=$(xxd -s $((theirs + 124)) -l $k -p bsd.head)
  echo "$g GiB size field: ours $a bsdtar $b"
  [ "$a" = "$b" ] || fail=1
  if [ "$g" -ge 8 ]; then
    ra=$(dd if=big.head bs=1 skip=512 count=512 2>/dev/null | tr -d '\0')
    rb=$(dd if=bsd.head bs=1 skip=512 count=512 2>/dev/null | tr -d '\0' | grep -a ' size=')
    echo "$g GiB record: ours [$ra] bsdtar size record [$rb]"
    [ "$ra" = "$rb" ] || fail=1
  fi
done
rm -f big big.head bsd.head
[ $fail = 0 ] && echo ok || { echo FAIL; exit 1; }
