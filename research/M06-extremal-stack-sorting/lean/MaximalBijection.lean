import ExtremalTime
import HighFactor
namespace Prometheus.ExtremalStack
open Letter

/-- The Domain has r+1 singleton lows and n+2+r highs.
Thus length is at least twice the low count plus one. -/
def InDomain (n r : Nat) (w : Word) : Prop := Bag 0 (r+1) (n+2+r) w

def MaximalWord (n r : Nat) (w : Word) : Prop := InDomain n r w ∧ MaximumTime (r+1) w

theorem maximum_language {n r : Nat} {w : Word} (b : InDomain n r w) :
    MaximumTime (r+1) w ↔ Extreme (n+2) 0 r w := by
  rw [max_iff_midpoint b (by omega)]
  simpa using actual_midpoint_iff (by omega : 0<n+2) b

theorem domain_append_iff {n r : Nat} {w : Word} :
    InDomain (n+1) r (w++[high]) ↔ InDomain n r w := by
  constructor <;> intro b <;> obtain ⟨a,c,e⟩:=b <;> constructor
  all_goals simp [List.countP_append,List.count_append,isLow] at *
  all_goals first | assumption | omega

theorem maximal_append_iff {n r : Nat} {w : Word} :
    MaximalWord (n+1) r (w++[high]) ↔ MaximalWord n r w := by
  constructor
  · intro ⟨b,m⟩
    have smaller:=domain_append_iff.mp b
    have x:=(maximum_language b).mp m
    exact ⟨smaller,(maximum_language smaller).mpr (trailing_high_iff.mp x)⟩
  · intro ⟨b,m⟩
    have big:=domain_append_iff.mpr b
    have x:=(maximum_language b).mp m
    exact ⟨big,(maximum_language big).mpr (trailing_high_iff.mpr x)⟩

/-- Complete surjectivity as well as the pointwise extension criterion. -/
theorem maximal_delete {n r : Nat} {v : Word} (h : MaximalWord (n+1) r v) :
    ∃ w,v=w++[high] ∧ MaximalWord n r w := by
  have x:=(maximum_language h.1).mp h.2
  obtain ⟨w,eq,_⟩:=delete_high x
  exact ⟨w,eq,maximal_append_iff.mp (eq ▸ h)⟩

theorem maximal_suffix {n r : Nat} {w : Word} (h : MaximalWord n r w) :
    ∃P,w=P++low 0::highs (n+2) := extreme_suffix ((maximum_language h.1).mp h.2)

theorem maximal_head {n r : Nat} {w : Word} (h : MaximalWord n (r+1) w) :
    w.head?=some high := by
  cases (maximum_language h.1).mp h.2 with
  | step => rfl

/-- Target slots tested after each actual pass on a word of distinct ranks.
The projection retains lows 0,...,r. -/
def RawMaximum (r : Nat) (w : Word) : Prop :=
  Settled (r+1) ((iterateMachine (2*(r+1)) w).map (clip r)) ∧
    ∀t<2*(r+1), ¬Settled (r+1) ((iterateMachine t w).map (clip r))

theorem maximum_factor {r : Nat} {w : Word} :
    RawMaximum r w ↔ MaximumTime (r+1) (w.map (clip r)) := by
  simp only [RawMaximum,MaximumTime,iterate_factor]

#print axioms maximal_append_iff
#print axioms maximal_delete
#print axioms maximum_factor
end Prometheus.ExtremalStack
