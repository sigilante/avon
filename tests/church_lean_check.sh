#!/usr/bin/env bash
# The Church numeral operations, proved: lean/Church.lean, checked against
# lean-ski, proves each of ADD, MUL, EXP, PRED and SUB's pinned terms
# computes its function on every input, a held numeral a numeral, the unfold
# a reduct, and a Lean model of church_fire's arithmetic sound
# (DESIGN.md §6.16), on Lean's axioms only, and prints the pins; the print
# must be src/church_pins.h, byte for byte.
#
# Run from the repository root.  LEAN_SKI defaults to ~/Code/ski/lean-ski.

set -euo pipefail

export LEAN_SKI=${LEAN_SKI:-$HOME/Code/ski/lean-ski}
. tests/pins.sh
pin_check lean-ski "$LEAN_SKI" "$LEAN_SKI_PIN"
OUT=${OUT:-build/church-lean}

rm -rf "$OUT"
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)
ROOT=$(pwd)
fail=0

# Every theorem the file prints must rest on Lean's own axioms alone:
# propext and Quot.sound, never sorryAx or Lean.ofReduceBool.
THEOREMS="held_rep unfold_steps add_spec mul_spec exp_spec pred_spec sub_spec expLoop_eq expLoop_no_overflow fire_sound"
axioms_ok() {
    local t
    for t in $THEOREMS; do
        grep -qE "^'AvonChurch\.$t' (depends on axioms: \[propext(, Quot\.sound)?\]|does not depend on any axioms)$" "$OUT/lean.txt" || return 1
    done
}
if (cd "$LEAN_SKI" && lake env lean --run "$ROOT/lean/Church.lean" "$OUT/church_pins.h") > "$OUT/lean.txt" 2>&1 &&
    axioms_ok; then
    if cmp -s "$OUT/church_pins.h" src/church_pins.h; then
        echo "AvonChurch: $(echo $THEOREMS) checked; src/church_pins.h is their print, byte for byte"
    else
        echo "FAIL: src/church_pins.h is not lean/Church.lean's print"
        fail=1
    fi
else
    echo "FAIL: lean/Church.lean: $(head -c 400 "$OUT/lean.txt")"
    fail=1
fi

if [ "$fail" -eq 0 ]; then echo "PASS"; else echo "FAIL"; exit 1; fi
