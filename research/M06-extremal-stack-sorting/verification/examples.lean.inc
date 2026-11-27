open Prometheus.ExtremalStack Prometheus.ExtremalStack.ZhangOriginal
private def ranks (xs : List Nat) : Word := xs.map Letter.low
-- Zhang's Fig. 2, subtracting one from every printed value.
example : pass (ranks [4,1,3,2,0]) = ranks [3,2,1,0,4] := by decide
-- The proposed stack 2,4,1,3 has a nonconsecutive 132 in positions 1,2,4.
example : pass (ranks [2,0,3,1]) = ranks [3,1,0,2] := by decide
-- Distinct-rank three-pattern avoidance and the quotient rule diverge on ties.
example : pass [Letter.high,.high,.low 0] = [.low 0,.high,.high] := by decide
example : machine 2 [Letter.high,.high,.low 0] = [.high,.low 0,.high] := by decide
-- A wrapped position at size two.
example : valueAt (ranks [1,0]) (-1) = 2 := by decide

-- The singleton and the entire symmetric group have the same least entrance time.
example (N : Nat) (w : Word) :
    MinimallySorted N w ↔ Ordinary N w ∧ ∃ t, FirstAt t w ∧
      (∀ v, Ordinary N v → Cyclic (run t v)) ∧
      (∀ s < t, ¬ (∀ v, Ordinary N v → Cyclic (run s v))) := by
  constructor
  · rintro ⟨ord, t, first, all⟩
    exact ⟨ord, t, first, all, fun s hs earlier => first.2 s hs (earlier w ord)⟩
  · rintro ⟨ord, t, first, all, _⟩
    exact ⟨ord, t, first, all⟩
