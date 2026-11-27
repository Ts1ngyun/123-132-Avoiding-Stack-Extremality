# Reproduce the finite counts

Run `python3 scripts/verify.py --experiments-only` from the repository root. Python 3.9 or later and a C++17 compiler (GCC or Clang) are sufficient. Set `CXX` to select the compiler. The largest independent quotient graph needs about 0.8 GB of memory on the tested arm64 machine. All compiled programs are built in a temporary directory.

| Implementation | Range | Independent checks |
|---|---|---|
| `check_boundary.py` | Ordinary orders 1–8 | Searches for the two forbidden classical subsequences in the entire proposed stack, follows actual cycles, and checks the original signed-index conditions and the pointwise deletion test. |
| `audit_zhang.py` | Ordinary orders 1–8 and 29,800 generalized quotient words | Compares 409,112 projected one-step outputs and compares first entrance with the midpoint, tail and insertion conditions at several cutoffs. |
| `paired_depth.cpp`, `M06_census.cpp` | Ordinary orders 1–10 and paired-cutoff quotients of orders 3–16 | Counts ordinary extremizers and compares true quotient target depths with a recursive recognizer. |
| `independent/ordinary.cpp` | Every ordinary permutation through order 10 | Implements a literal three-subsequence stack. Removing zero-indegree vertices in its function graph reveals all cycles and transients without assuming the target criterion. |
| `independent/quotient.cpp`, `independent/grammar.hpp` | Every word at the paired cutoff through order 16, including orders 1–2 | Numbers words by their low-position mask and low-order permutation. It follows complete paths to detect cycles and compares each depth with the grammar, midpoint, tail, head and even extension tests. |
| `independent/rotation.cpp` | All target lifts through order 16 | Compares the actual labelled stack output with the predicted rotation of the high entries. |

The verifier compares fresh output with the [expected results](expected/). It also parses all eight rows of the manuscript directly and checks each complete ordinary depth distribution against the quotient distribution multiplied by its fibre size. Counts in the manuscript beyond order ten use those fibre sizes. The formal proofs do not read the finite tables.
