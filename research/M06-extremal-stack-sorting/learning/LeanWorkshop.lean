import ZhangOriginal

namespace Prometheus.ExtremalStack.Workshop
open Letter ZhangOriginal

def sample : Word := [low 2, low 1, low 0]

#check @List.Perm
#check @legal_push_iff
#check @last_rank_bijection
#eval pass sample
#eval run 2 sample
#eval countAbove (low 0) [high, high]
#eval valueAt [low 1,low 0] (-1)

example : Above (low 0) (low 2) = true := rfl
example : countAbove (low 0) [high, high] = 2 := by decide
example : ¬NewTriple (low 0) [high, high] := by
  rintro ⟨b,c,sub,bc⟩
  have hb := sub.subset (by simp : b ∈ [b,c])
  have hc := sub.subset (by simp : c ∈ [b,c])
  simp at hb hc
  subst b
  subst c
  simp [Above,atMost] at bc

theorem lengths (w : Word) (t : Nat) :
    (iterateMachine t w).length = w.length :=
  (iterate_perm t w).length_eq

theorem joinTime (u v : Nat) (w : Word) :
    iterateMachine (u+v) w = iterateMachine v (iterateMachine u w) := by
  induction u generalizing w with
  | zero => simp [iterateMachine]
  | succ u ih =>
    simpa [Nat.succ_add,iterateMachine] using ih (machine 2 w)

theorem cancelTail {n j r : Nat} {w : Word} :
    Extreme (n+2) j r (w ++ [high]) ↔ Extreme (n+1) j r w := by
  constructor
  · intro h
    obtain ⟨v,e,hv⟩ := delete_high h
    have same : w = v := List.append_cancel_right e
    simpa [same] using hv
  · exact append_high

theorem firstUnique {t u : Nat} {w : Word}
    (ht : FirstAt t w) (hu : FirstAt u w) : t=u := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun h => ht.2 _ h hu.1)
  · exact Nat.le_of_not_gt (fun h => hu.2 _ h ht.1)

theorem sixCount : (maximizers 6).length = 4 * (maximizers 5).length := by
  exact count_even 3 (by decide)

example : MinimallySorted 2 [low 1,low 0] ∧ ¬Structure43 2 [low 1,low 0] := by
  obtain ⟨hm,_,_,_,_,hf⟩ := wrapped_two_counterexample
  exact ⟨hm,hf⟩

#print axioms cancelTail
#print axioms firstUnique
#print axioms sixCount
end Prometheus.ExtremalStack.Workshop
