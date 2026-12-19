#!/usr/bin/env bash
# pgzip/tools/gen-check.sh: rerun every pgzip proof generator into a scratch
# copy of the bend2-libs tree and diff each output against the committed
# file. Prints one line per difference and a total; exit status 1 if any
# output differs or a generator fails.
#
#   GEN_CHECK_DIR=<scratch dir> pgzip/tools/gen-check.sh
#
# The copy is the working tree's tracked and untracked (not ignored) files
# (generators read deflate/, gzip-frame/ and pgzip/ sources). Every
# generator runs in the copy, so the working tree is never written.
#
# Kinds of entries below:
#   SO dir out cmd..: run cmd in dir, its stdout is out.
#   WR dir "outs" cmd..: run cmd in dir, it writes the files outs itself.
#   dir is `root` (the libs root) or `par` (pgzip/par/proof).
#   pgzip/par/proof/gen_X.py not named below: `python3 gen_X.py X.bend` in
#     pgzip/par/proof (the common case: a new generator of this shape needs
#     no entry).
#   HELPERS: exec'd or imported by generators; not run on their own.
#     gen_lloop2.py, gen_lloop3.py, gen_lloop4.py: parts of gen_lloop.py
#     (it execs gen_lloop2.py, which execs 3, which execs 4).
#     genlib.py, lsym_fsym2.py: imported by generators.
#   gen_lreg.py expands each NAME.in that says "Written by gen_lreg.py"
#     (lvk.in and lvw4.in belong to gen_lvk.py and gen_lvw4.py).
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
S=${GEN_CHECK_DIR:?set GEN_CHECK_DIR to a scratch directory}
export PYTHONDONTWRITEBYTECODE=1
rm -rf "$S/libs" "$S/out"
mkdir -p "$S/libs" "$S/out"
(cd "$ROOT" && git ls-files -co --exclude-standard -z | xargs -0 tar -cf -) | tar -xf - -C "$S/libs"
T=$S/libs
P=pgzip/par/proof

HELPERS="gen_lloop2.py gen_lloop3.py gen_lloop4.py genlib.py lsym_fsym2.py"

ENTRIES=$(cat <<'EOF'
SO root pgzip/proof/seg.bend|python3 pgzip/proof/gen_seg.py
WR root pgzip/proof/aview.bend|python3 pgzip/proof/gen_aview.py
WR root pgzip/proof/pair.bend|python3 pgzip/proof/gen_pair.py
SO par pgzip/par/proof/lmseg.bend|python3 gen_lmseg.py
SO par pgzip/par/proof/lvk.bend|python3 gen_lvk.py
WR par pgzip/par/proof/ladvn.bend|python3 gen_ladvn.py
WR par pgzip/par/proof/lrnd.bend|python3 gen_lrnd.py
WR par pgzip/par/proof/lful1.bend|python3 gen_lful1.py
WR par pgzip/par/proof/lful2.bend|python3 gen_lful2.py
WR par pgzip/par/proof/lful3.bend|python3 gen_lful3.py
WR par pgzip/par/proof/lhf.bend|python3 gen_lhf.py
WR par pgzip/par/proof/lhr.bend|python3 gen_lhr.py
WR par pgzip/par/proof/lhu.bend|python3 gen_lhu.py
WR par pgzip/par/proof/lhy.bend|python3 gen_lhy.py
WR par pgzip/par/proof/lhv.bend pgzip/par/proof/lrd.bend|python3 gen_lhv.py
WR par pgzip/par/proof/lvw4.bend|python3 gen_lvw4.py
WR par pgzip/par/proof/lws.bend|python3 gen_lws.py
WR par pgzip/par/proof/lrg.bend pgzip/par/proof/lrun1.bend pgzip/par/proof/lrun2.bend pgzip/par/proof/lrun3.bend pgzip/par/proof/lrun4.bend pgzip/par/proof/lrun5.bend pgzip/par/proof/lrun6.bend|python3 gen_lrg.py
WR par pgzip/par/proof/lloop.bend|python3 -I gen_lloop.py lloop.bend
WR par pgzip/par/proof/lsym.bend|python3 -I gen_lsym.py lsym.bend
EOF
)

fails=0; n=0
named=" $HELPERS gen_lreg.py "
while IFS= read -r line; do
  cmd=${line#*|}; set -- $cmd
  [ "$2" = -I ] && g=$3 || g=$2
  named="$named ${g##*/} "
done <<< "$ENTRIES"
for g in "$T/$P"/*.py "$T"/pgzip/proof/*.py; do
  r=${g##*/}
  case "$named" in *" $r "*) continue;; esac
  case "$g" in "$T"/pgzip/proof/*) echo "UNLISTED pgzip/proof/$r (add it to pgzip/tools/gen-check.sh)"; fails=$((fails+1)); continue;; esac
  case "$r" in gen_*.py) ;; *) echo "UNLISTED $P/$r (add it to pgzip/tools/gen-check.sh)"; fails=$((fails+1)); continue;; esac
  b=${r#gen_}; b=${b%.py}
  ENTRIES="$ENTRIES
WR par $P/$b.bend|python3 $r $b.bend"
done
for i in "$T/$P"/*.in; do
  b=${i##*/}; b=${b%.in}
  grep -q "gen_lreg.py" "$i" || continue
  ENTRIES="$ENTRIES
WR par $P/$b.bend|python3 gen_lreg.py $b.in $b.bend"
done

check() {  # committed path, regenerated file
  if [ ! -f "$ROOT/$1" ]; then echo "MISSING $1 (no committed file)"; return 1; fi
  if cmp -s "$2" "$ROOT/$1"; then return 0; fi
  echo "DIFF $1 ($(diff "$2" "$ROOT/$1" | grep -c '^[<>]') lines)"; return 1
}

while IFS= read -r line; do
  [ -z "$line" ] && continue
  head=${line%%|*}; cmd=${line#*|}
  set -- $head; kind=$1; dir=$2; shift 2; outs="$*"
  [ "$dir" = root ] && wd=$T || wd=$T/$P
  n=$((n+1))
  if [ "$kind" = SO ]; then
    o=$S/out/$(echo "$outs" | tr '/' '_')
    if ! (cd "$wd" && $cmd > "$o" 2> "$o.err"); then echo "FAIL $cmd: $(tail -1 "$o.err")"; fails=$((fails+1)); continue; fi
    check "$outs" "$o" || fails=$((fails+1))
  else
    if ! (cd "$wd" && $cmd > "$S/out/last.log" 2>&1); then echo "FAIL $cmd: $(tail -1 "$S/out/last.log")"; fails=$((fails+1)); continue; fi
    for f in $outs; do check "$f" "$T/$f" || fails=$((fails+1)); done
  fi
done <<< "$ENTRIES"
echo "gen-check: $n generator runs, $fails differences"
[ "$fails" = 0 ]
