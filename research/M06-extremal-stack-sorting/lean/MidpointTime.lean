import TargetPositions
namespace Prometheus.ExtremalStack
open Letter

theorem iterate_add (u v : Nat) (w : Word) :
    iterateMachine (u+v) w=iterateMachine v (iterateMachine u w) := by
  induction u generalizing w with
  | zero => simp [iterateMachine]
  | succ u ih => simpa [Nat.succ_add,iterateMachine] using ih (machine 2 w)

theorem iterate_right (u : Nat) (w : Word) :
    iterateMachine (u+1) w=machine 2 (iterateMachine u w) := iterate_add u 1 w

theorem bag_iter {j k s : Nat} {w : Word} (b : Bag j k s w) (t : Nat) :
    Bag j k s (iterateMachine t w) := by
  induction t generalizing w with
  | zero => exact b
  | succ t ih => exact ih (bag_pass b)

theorem full_stays {j k s : Nat} {w : Word} (b : Bag j k s w) (sk : k<s) (f : Full w) (t : Nat) :
    Full (iterateMachine t w) := by
  induction t generalizing w with
  | zero => exact f
  | succ t ih => exact ih (bag_pass b) (full_pass b sk f)

theorem contains_low {k s i : Nat} {w : Word} (b : Bag 0 k s w) (h : i<k) : low i∈w := by
  apply List.count_pos_iff.mp
  rw [b.each];simp [h]

theorem dist_upper {k s i : Nat} {w : Word} (b : Bag 0 k s w) (sk : k<s) (f : Full w)
    (iok : i<k) (t : Nat) : rightDist i (iterateMachine t w)≤rightDist i w+2*t := by
  induction t with
  | zero => simp [iterateMachine]
  | succ t ih =>
    rw [iterate_right]
    have bb:=bag_iter b t
    have m:= (motion (full_stays b sk f t) bb.simple (contains_low bb iok)).1
    omega

theorem dist_nonrecord {k s i : Nat} {w : Word} (b : Bag 0 k s w) (sk : k<s) (f : Full w)
    (iok : i<k) (t : Nat) (no : ¬IsRecord i (iterateMachine t w)) :
    rightDist i (iterateMachine t w)=rightDist i w+2*t := by
  induction t with
  | zero => simp [iterateMachine]
  | succ t ih =>
    rw [iterate_right] at no ⊢
    have bb:=bag_iter b t
    have m:= (motion (full_stays b sk f t) bb.simple (contains_low bb iok)).2 no
    rw [m.2,ih m.1];omega

theorem ordered_after {P : Word} {l r : Blocks} {b : Block} (o : Ordered P (l++b::r)) :
    Ordered [low b.rank] r := by
  induction l generalizing P with
  | nil => exact o.2.2
  | cons d l ih => exact ih o.2.2

theorem full_end_high {k s : Nat} {w : Word} (b : Bag 0 k s w) (nz : 0<k) (f : Full w)
    (eh : w.getLast?=some high) : ∃P,w=P++[low 0,high] := by
  obtain ⟨p,bs,rfl,ord⟩:=f
  have simple:=b.simple
  have has0:=contains_low b nz
  have h0 : low 0∈interleave bs := by simpa [highs] using has0
  obtain ⟨l,bl,r,rfl,id⟩ := find_block h0
  rcases id with hr|hc
  · cases r with
    | cons d rs =>
      have later:=ordered_after ord
      have bad:=later.1 (low bl.rank) (by simp)
      simp [hr,Above,atMost] at bad
    | nil =>
      rw [interleave_append] at eh ⊢
      rw [interleave] at eh ⊢
      cases cs : bl.carrier with
      | none => simp [cs,interleave,hr,List.getLast?_append] at eh
      | some z =>
        have zh : z=high := by simpa [cs,interleave,hr,List.getLast?_append] using eh
        exact ⟨highs (p+1)++interleave l,by simp [cs,zh,hr,interleave,List.append_assoc]⟩
  · have str:=strong_blocks _ _ ord (simple_right simple)
    have bad:=str bl (by simp) (low 0) (by simp [hc])
    simp [Above,atMost] at bad

theorem settle_zero (w : Word) : Settled 0 w :=
  ⟨w,[],by simp [interleave],.nil⟩

theorem pair_dist {i : Nat} {w : Word} (s : Simple w) (hi : 0<i) (hm : low i∈w)
    (pair : ∃P,w=P++[low 0,high]) : 2≤rightDist i w := by
  obtain ⟨P,rfl⟩ := pair
  have inside : low i∈P := by simpa [show i≠0 by omega] using hm
  obtain ⟨L,R,rfl⟩:=List.append_of_mem inside
  have eq : (L++low i::R)++[low 0,high]=L++low i::(R++[low 0,high]) := by simp
  rw [eq] at s ⊢;rw [right_at s];simp

/-- d=0 gives j passes from full capture. With a terminal (0,H) pair,
d=1 saves a pass for all ranks at the same time. -/
theorem full_convergence {k s d : Nat} {w : Word} (b : Bag 0 k s w) (sk : k<s) (f : Full w)
    (bonus : d≤1) (pair : d=1 → ∃P,w=P++[low 0,high]) :
    ∀ r≤k, ∀ n, r≤n+d → Settled r (iterateMachine n w) := by
  intro r
  induction r with
  | zero => exact fun _ n _ => settle_zero _
  | succ i ih =>
    intro ik n bound
    cases n with
    | zero =>
      have zz : i=0 := by omega
      subst i
      obtain ⟨P,eq⟩:=pair (by omega)
      exact ⟨P,[⟨0,some high⟩],eq,.cons high .nil⟩
    | succ m =>
      have ik':i<k:=by omega
      have old:=ih (by omega) m (by omega)
      rw [iterate_right]
      have bb:=bag_iter b m
      apply settle_step old bb.simple (full_stays b sk f m) (contains_low bb ik')
      by_cases yes : IsRecord i (iterateMachine m w)
      · exact Or.inl yes
      · right;rw [dist_nonrecord b sk f ik' m yes]
        by_cases delay : i≤m
        · omega
        · have ge:=pair_dist b.simple (by omega : 0<i) (contains_low b ik') (pair (by omega))
          omega

#print axioms full_convergence
end Prometheus.ExtremalStack
