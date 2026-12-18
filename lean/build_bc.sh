#!/bin/sh
# Reproduce every Lean result of the paper from a clean checkout (see README.md for the list).
# Prerequisites (same pins as Tariolle's replay):
#   Lean 4.34.1 on PATH; OAI_LEAN = openai/math lean/ at d8a83e95f2784780115951f4e26343f0de305676;
#   MATHLIB = mathlib4 at d13f23b723b8a846827a245b89c10fc7d3f11612 with `lake exe cache get` run;
#   TARIOLLE = Tariolle/brocard-ramanujan checkout (verified with 8b32ea8, Lean sources as at 72a35d0);
#   HERE = the directory containing this script.
set -e
: "${OAI_LEAN:?}" "${MATHLIB:?}" "${TARIOLLE:?}"
HERE=$(cd "$(dirname "$0")" && pwd)
# 1. Tariolle's replay builds OpenAI's library and his large-case proof; keep the build directory.
python3 "$TARIOLLE/lean/replay.py" "$OAI_LEAN" "$MATHLIB" --full --skip-sieve --keep-temp --jobs=2 | tee replay.log
R=$(sed -n 's/^Kept temporary build directory: //p' replay.log)
LP=$R:$MATHLIB/.lake/build/lib/lean
for d in "$MATHLIB"/.lake/packages/*; do LP=$LP:$d/.lake/build/lib/lean; done
export LEAN_PATH=$LP
cd "$R"
L="lean -j2 -s65536 -DautoImplicit=false"
# 2. Certificates. Theorem A uses Tariolle's (built by his own files); Theorems B and C use our
#    modular scans. All data is regenerated here and re-checked by the kernel, never trusted.
python3 "$TARIOLLE/lean/make_certificate.py"
cp "$TARIOLLE"/lean/KernelSound.lean "$TARIOLLE"/lean/KernelSmall.lean "$TARIOLLE"/lean/Erdos398Pure.lean .
cp "$HERE"/*.lean "$HERE"/gen_scan.py .
K=BrocardKernel
$L -o $K/Base.olean $K/Base.lean
for f in $K/Part*.lean; do $L -o "${f%.lean}.olean" "$f"; done
$L -o $K/Certificate.olean $K/Certificate.lean
for m in ScanDefs ScanCore ScanBDefs ScanB ScanCDefs ScanC; do $L -o $m.olean $m.lean; done
for K in B C; do
  python3 gen_scan.py $K Scan${K}Data
  # each part needs about 3 GB; run them one at a time
  for f in Scan${K}Data/Part*.lean; do lean -j1 -s65536 -o "${f%.lean}.olean" "$f"; done
  $L -o Scan${K}Data/All.olean Scan${K}Data/All.lean
done
# 3. Proof modules, in dependency order.
for m in KernelSound KernelSmall FiniteBC PrimeSumMono FactorPairs EndpointBC \
         TheoremsBC Erdos398Pure Erdos393 CorollaryE Height3 FnInfinity \
         TwoAdic PairRefined WindowPair RadSum WindowCore WindowFinal Erdos393Limit Erdos393Gap GapLemmas Erdos393GapUpper Dabrowski Erdos977 Mertens Pow2Window FactProd; do
  echo "== $m"; $L -o $m.olean $m.lean | grep "depends on\|error" || true
done
# 4. Axioms of every headline theorem.
$L AxAll.lean
