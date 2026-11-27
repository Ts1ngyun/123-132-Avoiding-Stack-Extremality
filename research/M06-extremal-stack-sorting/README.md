# M06 · A quotient-word proof and Lean verification of extremality for the (123,132)-avoiding stack

Start with the [manuscript](manuscript/paper.pdf). Section 1 sets out the source conjectures and credits Patel's earlier solution. The proof identifies the high ranks, tracks the remaining letters to their target slots, recognizes the extremizers recursively and then recovers ordinary permutations.

| For this question | Read |
|---|---|
| What was known before the project? | [Originality search](originality/) and the paper's introduction |
| Which predicate is actually checked? | [ZhangOriginal.lean](lean/ZhangOriginal.lean) |
| Why is it a theorem for every positive order? | [Proof guide](proofs/) and the general Lean statements |
| How were the finite tables reproduced? | [Experiments](experiments/) and [verification records](verification/) |
| What kind of review was performed? | [Internal reviews](reviews/) |
| How can I follow the stack step by step? | [Chinese learning materials](learning/) |

The formal verification starts from the literal classical-pattern guard and the first entrance into a positive cycle. The final statements treat all positive sizes and include the exceptional boundary cases for the structural conjecture. See the [reproduction guide](../../REPRODUCIBILITY.md) for a clean build.
