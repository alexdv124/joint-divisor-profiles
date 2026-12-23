#!/bin/sh
set -eu
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lean --version
tmp=$(mktemp -d)
trap 'find "$tmp" -maxdepth 1 -type f -name "JointProfiles.*" -delete; rmdir "$tmp"' EXIT
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
echo 'Checking JointProfiles.lean'
lean -DwarningAsError=true -o "$tmp/JointProfiles.olean" JointProfiles.lean
echo 'Replaying JointProfiles'
LEAN_PATH="$tmp:$LEAN_PATH" lean -DwarningAsError=true --run Replay.lean JointProfiles
