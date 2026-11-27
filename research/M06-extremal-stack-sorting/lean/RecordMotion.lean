import RecordSuffix
namespace Prometheus.ExtremalStack
open Letter

/-- Distance from the right end, in zero-based indexing. -/
def rightDist (i : Nat) (w : Word) : Nat := w.reverse.idxOf (low i)

/-- Letters strictly preceding the first occurrence of the indicated low. -/
def before (i : Nat) : Word → Word
  | [] => []
  | a::w => if a=low i then [] else a::before i w

def IsRecord (i : Nat) (w : Word) : Prop := Smaller (low i) (before i w)

theorem distinct_sides {i : Nat} {P R : Word} (s : Simple (P++low i::R)) :
    low i∉P ∧ low i∉R := by
  have c:=s i
  simp [List.count_append,List.count_cons] at c
  constructor <;> intro h <;> have hp:=List.count_pos_iff.mpr h <;> omega

theorem right_at {i : Nat} {P R : Word} (s : Simple (P++low i::R)) :
    rightDist i (P++low i::R)=R.length := by
  have no := (distinct_sides s).2
  simp [rightDist,List.reverse_append,List.idxOf_append,no,List.append_assoc]

theorem before_at {i : Nat} (P R : Word) (no : low i∉P) :
    before i (P++low i::R)=P := by
  induction P with
  | nil => simp [before]
  | cons a P ih =>
    have ne : a≠low i := by intro e;subst a;exact no (by simp)
    have n : low i∉P := fun h => no (by simp [h])
    simp [before,ne,ih n]

theorem record_at {i : Nat} {P R : Word} (s : Simple (P++low i::R)) :
    IsRecord i (P++low i::R) ↔ Smaller (low i) P := by
  simp [IsRecord,before_at _ _ (distinct_sides s).1]

theorem interleave_append (ls rs : Blocks) :
    interleave (ls++rs)=interleave ls++interleave rs := by
  induction ls with
  | nil => simp [interleave]
  | cons x ls h => simp [interleave,h,List.append_assoc]

theorem shift_append (ls rs : Blocks) :
    shiftCarriers (ls++rs)=shiftCarriers ls++shiftCarriers rs := by
  induction ls with
  | nil => simp [shiftCarriers]
  | cons x ls h => simp [shiftCarriers,h,List.append_assoc]

theorem shift_perm (bs : Blocks) : (shiftCarriers bs).Perm (interleave bs) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    exact ((ih.cons (low b.rank)).append_left b.carrier.toList).trans List.perm_middle

theorem ordered_earlier {ps : Word} {b : Block} {ls rs : Blocks}
    (o : Ordered ps (ls++b::rs)) :
    Smaller (low b.rank) (ps++interleave ls) := by
  induction ls generalizing ps with
  | nil => simpa [interleave] using o.1
  | cons d ls ih =>
    obtain ⟨less,suit,tail⟩ := o
    have inner := ih tail
    have bd := inner (low d.rank) (by simp)
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact above_comp bd (less y h)
    · rcases List.mem_cons.mp h with e|h
      · simpa [e] using bd
      · rcases List.mem_append.mp h with h|h
        · exact above_then_weak bd (suit y h)
        · exact inner y (by simp [h])

theorem find_block {i : Nat} {bs : Blocks} (h : low i∈interleave bs) :
    ∃ ls b rs, bs=ls++b::rs ∧ (b.rank=i ∨ b.carrier=some (low i)) := by
  induction bs with
  | nil => simp [interleave] at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with e|h
    · exact ⟨[],b,bs,rfl,Or.inl (by injection e with e; exact e.symm)⟩
    · rcases List.mem_append.mp h with hc|h
      · refine ⟨[],b,bs,rfl,Or.inr ?_⟩
        cases c : b.carrier with
        | none => simp [c] at hc
        | some a => simpa [c,eq_comm] using hc
      · obtain ⟨l,d,r,eq,why⟩ := ih h
        exact ⟨b::l,d,r,by simp [eq],why⟩

theorem perm_simple {v w : Word} (p : v.Perm w) (s : Simple w) : Simple v :=
  fun i => (p.count_eq (low i)) ▸ s i

/-- At a fully captured state every small moves left by at most two positions.
Any small which is nonrecord after a pass was nonrecord before and moved exactly two. -/
theorem motion {i : Nat} {w : Word} (f : Full w) (s : Simple w) (mem : low i∈w) :
    rightDist i (machine 2 w)≤rightDist i w+2 ∧
    (¬IsRecord i (machine 2 w) → ¬IsRecord i w ∧ rightDist i (machine 2 w)=rightDist i w+2) := by
  obtain ⟨p,bs,rfl,ord⟩ := f
  have ss := perm_simple (machine_perm 2 _) s
  rw [full_formula p bs ord] at ss ⊢
  have inb : low i∈interleave bs := by simpa [highs] using mem
  obtain ⟨l,b,r,eq,which⟩ := find_block inb
  subst bs
  have hr := shift_perm r
  have hl := shift_perm l
  have sB := strong_blocks _ _ ord (simple_right s)
  have prior := ordered_earlier ord
  have sLen := hr.length_eq
  rw [interleave_append] at s ⊢
  rw [shift_append] at ss ⊢
  rcases which with h|h
  · have old : highs (p+1) ++ (interleave l++interleave (b::r)) =
        (highs (p+1) ++ interleave l)++low i::(b.carrier.toList++interleave r) := by
      simp [interleave,List.append_assoc,h]
    have new : highs p++(shiftCarriers l++shiftCarriers (b::r))++[high] =
        (highs p++shiftCarriers l++b.carrier.toList)++low i::(shiftCarriers r++[high]) := by
      simp [shiftCarriers,List.append_assoc,h]
    rw [old] at s ⊢;rw [new] at ss ⊢
    have rec : IsRecord i ((highs p++shiftCarriers l++b.carrier.toList)++low i::(shiftCarriers r++[high])) := by
      apply (record_at ss).mpr
      intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · rcases List.mem_append.mp hy with hy|hy
        · have yy : y=high := (List.mem_replicate.mp hy).2
          subst y;rfl
        · have inL := hl.mem_iff.mp hy
          simpa [h] using prior y (by simp [inL])
      · simpa [h] using sB b (by simp) y hy
    rw [right_at s,right_at ss]
    constructor
    · simp only [List.length_append,List.length_cons,List.length_nil,sLen];omega
    · exact fun no => False.elim (no rec)
  · rcases b with ⟨v,c⟩
    cases h
    have old : highs (p+1) ++ (interleave l++interleave (⟨v,some (low i)⟩::r)) =
        (highs (p+1) ++ interleave l++[low v])++low i::interleave r := by
      simp [interleave,List.append_assoc]
    have new : highs p++(shiftCarriers l++shiftCarriers (⟨v,some (low i)⟩::r))++[high] =
        (highs p++shiftCarriers l)++low i::low v::(shiftCarriers r++[high]) := by
      simp [shiftCarriers,List.append_assoc]
    rw [old] at s ⊢;rw [new] at ss ⊢
    have nr : ¬IsRecord i ((highs (p+1)++interleave l++[low v])++low i::interleave r) := by
      intro rec
      have vi := sB ⟨v,some (low i)⟩ (by simp) (low i) (by simp)
      have iv := (record_at s).mp rec (low v) (by simp)
      simp [Above,atMost] at vi iv;omega
    rw [right_at s,right_at ss]
    constructor
    · simp [sLen]
    · exact fun _ => ⟨nr,by simp [sLen]⟩

#print axioms motion
end Prometheus.ExtremalStack
