# Reproduce the M06 results

From the repository root, use Lean 4.19.0, Python 3 and a C++17 compiler (GCC or Clang). The Lean files depend on the bundled Lean standard library. No Mathlib checkout or data download is required by the proofs. With elan installed, the toolchain can be obtained using `elan toolchain install leanprover/lean4:v4.19.0`.

```sh
python3 scripts/verify.py
```

For the two parts separately, use `--lean-only` and `--experiments-only`. Inspect the axiom output for the final theorems in ZhangOriginal.lean. The main results are established for arbitrary positive parameters by Lean. Direct enumeration tests ordinary permutations through length ten and quotient words through length sixteen. The largest quotient row contains 57,657,600 words. The test harness compares computed results with the stored rows.

The recorded local checks and the GitHub Actions runs are separate evidence. See the [CI history](https://github.com/Ts1ngyun/123-132-Avoiding-Stack-Extremality/actions) for the run associated with the revision used.

The initial public proof commit `b16effaba917d695585d64ca8afcb9bb19b1c428` passed the complete workflow on a GitHub-hosted Ubuntu runner on 27 November 2026. [Run 45949358144](https://github.com/Ts1ngyun/123-132-Avoiding-Stack-Extremality/actions/runs/45949358144). The version tag and any later commits have their own workflow records.
