import PeriodicTargets
namespace Prometheus.ExtremalStack
open Letter

/-- Descending consecutive ranks j+k-1,...,j. -/
def rankBand (j : Nat) : Nat → Word
  | 0 => []
  | k+1 => rankBand (j+1) k++[low j]

theorem band_mem {j k i : Nat} : low i∈rankBand j k ↔ j≤i ∧ i<j+k := by
  induction k generalizing j with
  | zero => simp [rankBand]
  | succ k ih => simp [rankBand,ih];omega

theorem band_no_high (j k : Nat) : high∉rankBand j k := by
  induction k generalizing j with
  | zero => simp [rankBand]
  | succ k ih => simp [rankBand,ih]

theorem band_count (j k i : Nat) :
    (rankBand j k).count (low i)=if j≤i ∧ i<j+k then 1 else 0 := by
  induction k generalizing j with
  | zero => simp [rankBand,show ¬(j≤i ∧ i<j) by omega]
  | succ k ih =>
    simp only [rankBand,List.count_append,List.count_cons,List.count_nil,ih]
    by_cases eq : i=j
    · subst i;simp [show ¬j+1≤j by omega]
    · simp [eq,Ne.symm eq];split <;> split <;> omega

theorem band_west (a j k : Nat) : west (highs a++rankBand j k)=highs a++rankBand j k := by
  induction k generalizing j with
  | zero => simp [rankBand]
  | succ k ih =>
    have lt : Smaller (low j) (highs a++rankBand (j+1) k) := by
      intro y hy
      rcases List.mem_append.mp hy with h|h
      · have e: y=high := (List.mem_replicate.mp h).2
        subst y;rfl
      · cases y with
        | high => rfl
        | low i => have ij:=band_mem.mp h;simp [Above,atMost];omega
    have split:=actual_one_split (highs a++rankBand (j+1) k) [] (low j) lt (by simp)
    simp only [actual_one_west] at split
    rw [rankBand,←List.append_assoc,split,ih];simp [show west []=[] by rfl]

theorem staircase (h j r : Nat) :
    Extreme h j r (highs r++rankBand j (r+1)++highs h) := by
  induction r generalizing j with
  | zero => simpa [highs,rankBand] using (Extreme.one (h:=h) j)
  | succ r ih =>
    let L:=highs r++rankBand (j+1) (r+1)
    have child : Extreme h (j+1) r (west L++west (highs h)) := by
      simpa [L,band_west] using ih (j+1)
    have step:=Extreme.step (j:=j) (r:=r) (L:=L) (R:=highs h) child
    simpa only [L,show highs (r+1)=high::highs r from rfl,rankBand,List.cons_append,
      List.append_assoc,List.singleton_append] using step

theorem band_len (j k : Nat) : (rankBand j k).length=k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [rankBand,ih]

theorem band_clip_high {r j : Nat} (gt : r<j) (k : Nat) :
    (rankBand j k).map (clip r)=highs k := by
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp [band_len],?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
  cases x with
  | high => rfl
  | low i => have hh:=band_mem.mp hx;simp [clip,show ¬i≤r by omega]

theorem band_clip_low (r : Nat) : (rankBand 0 (r+1)).map (clip r)=rankBand 0 (r+1) := by
  have e : (rankBand 0 (r+1)).map (clip r)=(rankBand 0 (r+1)).map id := by
    apply List.map_inj_left.mpr
    intro y hy;cases y with
    | high => rfl
    | low i => have ii:=band_mem.mp hy;simp [clip,show i≤r by omega]
  simpa using e

def maxExample (n r : Nat) := rankBand (r+1+(n+2)) r++rankBand 0 (r+1)++rankBand (r+1) (n+2)

theorem example_ordinary (n r : Nat) : Ordinary (Size n r) (maxExample n r) := by
  apply List.perm_iff_count.mpr
  intro x;cases x with
  | high => simp [maxExample,List.count_append,List.count_eq_zero.mpr (band_no_high _ _),
      List.count_eq_zero.mpr (no_high_descent _)]
  | low i =>
    simp only [maxExample,List.count_append,band_count,descent_count,Size]
    split <;> split <;> split <;> split <;> omega

theorem example_maximal (n r : Nat) : RawMaximal n r (maxExample n r) := by
  have p:=example_ordinary n r
  apply (raw_project p).mpr
  have b:=ordinary_projection p
  refine ⟨b,(maximum_language b).mpr ?_⟩
  simp only [maxExample,List.map_append,band_clip_high (by omega : r<r+1+(n+2)),
    band_clip_high (by omega : r<r+1),band_clip_low]
  exact staircase _ _ _

/-- The uniform upper bound is attained on an explicit ordinary permutation
and is the true maximum first entrance into a cycle at odd and even lengths. -/
theorem exact_worst_time (n r : Nat) (parity : n≤1) :
    (∀w,Ordinary (Size n r) w → Periodic (iterateMachine (2*(r+1)) w)) ∧
    (∃w,Ordinary (Size n r) w ∧ FirstPeriodicAt (2*(r+1)) w) := by
  constructor
  · intro w pw
    have pi: Ordinary (Size n r) (iterateMachine (2*(r+1)) w) := (iterate_perm _ w).trans pw
    apply (target_iff_periodic parity pi).mp
    rw [←iterate_factor]
    exact all_converge (ordinary_projection pw) (by omega)
  · have h:=example_maximal n r
    exact ⟨_,h.1,(raw_maximum_is_cyclic parity h.1).mp h.2⟩

#print axioms exact_worst_time
end Prometheus.ExtremalStack
