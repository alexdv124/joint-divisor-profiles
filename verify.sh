#!/bin/sh
set -eu
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
if [ "${SKIP_CACHE:-0}" != 1 ]; then
    modules=$(awk '/^import Mathlib[.]/ {print $2}' JointProfiles.lean | sort -u)
    lake exe cache get $modules
fi
log=$(mktemp)
trap 'rm -f "$log"' EXIT
if ! sh verify-joint.sh > "$log"; then
    cat "$log"
    exit 1
fi
cat "$log"
grep -Fqx "'Window.Joint.point_four' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log"
grep -Fq "accepted JointProfiles (" "$log"
echo 'All checks passed.'
