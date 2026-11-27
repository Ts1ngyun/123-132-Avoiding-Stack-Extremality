import HighFactor
namespace Prometheus.ExtremalStack
open Letter

/-- A forbidden classical pattern whose first position is the proposed top x. -/
def NewTriple (x : Letter) (s : Word) : Prop :=
  ∃b c,[b,c].Sublist s ∧ ((Above x b=true ∧ Above b c=true) ∨
                              (Above x c=true ∧ Above c b=true))

def AvoidClassical (s : Word) : Prop :=
  ¬∃x b c,[x,b,c].Sublist s ∧ ((Above x b=true ∧ Above b c=true) ∨
                                  (Above x c=true ∧ Above c b=true))

private theorem above_chain {x y z : Letter} (h : Above x y=true) (k : Above y z=true) :
    Above x z=true := by cases x <;> cases y <;> cases z <;> simp [Above,atMost] at * <;> omega

private theorem above_compares {x y : Letter} (ne : x≠y) : Above x y=true ∨ Above y x=true := by
  cases x <;> cases y <;> simp [Above,atMost] at * <;> omega

theorem count_threshold_iff_new_triple (x : Letter) (s : Word) (nd : s.Nodup) :
    2≤countAbove x s ↔ NewTriple x s := by
  constructor
  · intro h
    cases eq:s.filter (Above x) with
    | nil => simp [countAbove,eq] at h
    | cons b t => cases t with
      | nil => simp [countAbove,eq] at h
      | cons c u =>
        have fp : [b,c].Sublist (s.filter (Above x)) := by
          rw [eq];exact ((List.nil_sublist u).cons₂ c).cons₂ b
        have pair:=fp.trans List.filter_sublist
        have no:=nd.sublist pair
        have bGood : b∈s.filter (Above x):=by rw [eq];simp
        have cGood : c∈s.filter (Above x):=by rw [eq];simp
        have xb:=(List.mem_filter.mp bGood).2
        have xc:=(List.mem_filter.mp cGood).2
        have diff : b≠c := by simpa using no
        rcases above_compares diff with bc|cb
        · exact ⟨b,c,pair,Or.inl ⟨xb,bc⟩⟩
        · exact ⟨b,c,pair,Or.inr ⟨xc,cb⟩⟩
  · rintro ⟨b,c,pair,h⟩
    have both : Above x b=true ∧ Above x c=true := by
      rcases h with ⟨xb,bc⟩|⟨xc,cb⟩
      · exact ⟨xb,above_chain xb bc⟩
      · exact ⟨above_chain xc cb,xc⟩
    have sub := pair.filter (Above x)
    simpa [countAbove,List.filter_cons,both] using sub.length_le

theorem legal_push_iff (x : Letter) (s : Word) (old : AvoidClassical s) (nd : s.Nodup) :
    AvoidClassical (x::s) ↔ countAbove x s<2 := by
  rw [←Nat.not_le, count_threshold_iff_new_triple x s nd]
  constructor
  · intro ok bad
    obtain ⟨b,c,pair,pat⟩:=bad
    exact ok ⟨x,b,c,pair.cons₂ x,pat⟩
  · rintro no ⟨a,b,c,sub,pattern⟩
    cases sub with
    | cons _ prior => exact old ⟨a,b,c,prior,pattern⟩
    | cons₂ _ pair => exact no ⟨b,c,pair,pattern⟩

#print axioms legal_push_iff
end Prometheus.ExtremalStack
