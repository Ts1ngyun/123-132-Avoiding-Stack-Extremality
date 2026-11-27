import MidpointTime
namespace Prometheus.ExtremalStack
open Letter

def normalBlocks : Nat → Blocks
  | 0 => []
  | r+1 => ⟨r,some high⟩::normalBlocks r

theorem normal_fixed (r : Nat) : FixedBlocks r (normalBlocks r) := by
  induction r with
  | zero => exact .nil
  | succ r ih => exact .cons high ih

theorem normal_cars (r : Nat) : carriers (normalBlocks r)=highs r := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [normalBlocks,carriers,ih] using (show high::highs r=highs (r+1) from rfl)

theorem normal_count (r : Nat) : (interleave (normalBlocks r)).count high=r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [normalBlocks,interleave,List.count_cons,ih]

theorem normal_shift (r : Nat) :
    shiftCarriers (normalBlocks r)++[high]=high::interleave (normalBlocks r) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [normalBlocks,shiftCarriers,interleave,ih]

theorem normal_order (p r : Nat) : Ordered (highs p) (normalBlocks r) := by
  apply fixed_order (normal_fixed r)
  intro y hy
  have same : y=high := by
    rw [normal_cars] at hy
    rcases List.mem_append.mp hy with hh|hh <;> exact (List.mem_replicate.mp hh).2
  subst y;trivial

theorem canonical_fixed (p r : Nat) :
    machine 2 (highs (p+1)++interleave (normalBlocks r))=highs (p+1)++interleave (normalBlocks r) := by
  rw [full_formula p _ (normal_order _ _),List.append_assoc,normal_shift]
  simp [show highs (p+1)=highs p++[high] from List.replicate_succ']

theorem clean_fixed_blocks {k : Nat} {bs : Blocks} (h : FixedBlocks k bs)
    (hc : ∀y∈carriers bs,y=high) : bs=normalBlocks k := by
  induction h with
  | nil => rfl
  | @cons r bs c h ih =>
    have eq : c=high := hc _ (by simp [carriers])
    have e := ih (fun y hy => hc y (by simp [carriers,hy]))
    simp [eq,e,normalBlocks]

theorem settled_canonical {k s : Nat} {w : Word} (b : Bag 0 k s w) (old : Settled k w) :
    w=highs (s-k)++interleave (normalBlocks k) := by
  obtain ⟨P,bs,rfl,h⟩:=old
  have c:= clean_remainder b.simple h
  have rearr := ((fixed_perm h).append_left P).trans (List.perm_append_comm_assoc P (descent k) (carriers bs))
  have highRest : ∀y∈P++carriers bs,y=high := by
    intro y hy;cases y with
    | high => rfl
    | low i =>
      have min := c (low i) hy
      have inp := rearr.mem_iff.mpr (List.mem_append_right _ hy)
      have counted:=List.count_pos_iff.mpr inp
      rw [b.each] at counted
      change k≤i at min;split at counted <;> omega
  have beforeHigh : P=highs P.length := List.eq_replicate_of_mem
    (fun _ hy => highRest _ (List.mem_append_left _ hy))
  have normal := clean_fixed_blocks h (fun _ hy => highRest _ (List.mem_append_right _ hy))
  have highCount:=b.highs
  rw [normal,List.count_append,normal_count] at highCount
  have prefixCount : P.count high=P.length := by
    conv => lhs; rw [beforeHigh]
    simp [highs]
  rw [prefixCount] at highCount
  rw [normal,show s-k=P.length by omega]
  exact congrArg (·++interleave (normalBlocks k)) beforeHigh

theorem settled_forever {k s : Nat} {w : Word} (b : Bag 0 k s w) (sk : k<s) (old : Settled k w)
    (t : Nat) : Settled k (iterateMachine t w) := by
  have stable : machine 2 w=w := by
    rw [settled_canonical b old]
    obtain ⟨p,ep⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : s-k≠0)
    rw [ep,canonical_fixed]
  have itr : iterateMachine t w=w := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_right,ih,stable]
  rwa [itr]

theorem fixed_dist {k i : Nat} {bs : Blocks} {P : Word} (ord : FixedBlocks k bs)
    (lt : i<k) (s : Simple (P++interleave bs)) : rightDist i (P++interleave bs)=2*i+1 := by
  induction ord generalizing P with
  | nil => omega
  | @cons r bs c h ih =>
    by_cases e : i=r
    · subst i
      change rightDist r (P++low r::(c::interleave bs))=2*r+1
      change Simple (P++low r::(c::interleave bs)) at s
      rw [right_at s];simp [fixed_size h]
    · have eq : P++interleave (⟨r,some c⟩::bs)=(P++[low r,c])++interleave bs := by simp [interleave]
      rw [eq] at s ⊢;exact ih (by omega) s

theorem midpoint_alternatives {r s : Nat} {w : Word} (b : Bag 0 (r+1) s w) (sk : r+1<s) :
    (iterateMachine r w).head?=some high ∨ (iterateMachine r w).head?=some (low r) := by
  have cap:=capture_from_start b sk r
  obtain ⟨P,bs,eq,ord,clean⟩:=cap
  have bb:=bag_iter b r
  cases P with
  | nil =>
    have clen:=count_letters (iterateMachine r w)
    have sz:=blocks_size bs
    simp only [List.nil_append] at eq
    rw [←eq,bb.lows] at sz;rw [bb.lows,bb.highs] at clen;omega
  | cons a P =>
    rw [eq];cases a with
    | high => exact Or.inl rfl
    | low z =>
      have ge:=clean (low z) (by simp)
      have ex : low z∈iterateMachine r w := by rw [eq];simp
      have cnt:=List.count_pos_iff.mpr ex
      rw [bb.each] at cnt
      simp [Allowed] at ge
      split at cnt <;> (try omega)
      have zz : z=r := by omega
      subst z;exact Or.inr rfl

theorem last_is_head (a : Letter) (w : Word) : (machine 2 (a::w)).getLast?=some a := by
  have e:=block_transition a w [] trivial
  simp only [interleave,shiftCarriers,List.append_nil] at e
  rw [e];simp

theorem after_midpoint_last {t : Nat} {w : Word} {a : Letter}
    (h : (iterateMachine t w).head?=some a) : (iterateMachine (t+1) w).getLast?=some a := by
  obtain ⟨v,eq⟩:=List.head?_eq_some_iff.mp h
  rw [iterate_right,eq,last_is_head]

/-- First entrance into the target slots at the extremal time, using zero-based low ranks. -/
def MaximumTime (k : Nat) (w : Word) : Prop :=
  Settled k (iterateMachine (2*k) w) ∧ ∀t<2*k,¬Settled k (iterateMachine t w)

theorem all_converge {k s : Nat} {w : Word} (b : Bag 0 k s w) (sk : k<s) :
    Settled k (iterateMachine (2*k) w) := by
  have t:= full_convergence (d:=0) (bag_iter b k) sk (full_iter b sk) (by omega)
    (by intro h;omega) k (Nat.le_refl _) k (by omega)
  rwa [Nat.mul_comm, Nat.mul_two,iterate_add] 

theorem max_iff_midpoint {r s : Nat} {w : Word} (b : Bag 0 (r+1) s w) (sk : r+1<s) :
    MaximumTime (r+1) w ↔ (iterateMachine r w).head?=some (low r) := by
  have cap:=full_iter b sk
  have bag:=bag_iter b (r+1)
  constructor
  · intro max
    rcases midpoint_alternatives b sk with hh|h
    · have pair:=full_end_high bag (by omega) cap (after_midpoint_last hh)
      have soon:=full_convergence (d:=1) bag sk cap (by omega) (fun _ => pair)
        (r+1) (Nat.le_refl _) r (by omega)
      have fail:=max.2 ((r+1)+r) (by omega)
      rw [iterate_add] at fail
      exact False.elim (fail soon)
    · exact h
  · intro head
    refine ⟨all_converge b sk,?_⟩
    have last:=after_midpoint_last head
    obtain ⟨P,eq⟩:=List.getLast?_eq_some_iff.mp last
    have pos : rightDist r (iterateMachine (r+1) w)=0 := by
      rw [eq];simp [rightDist,List.reverse_append,List.idxOf_append]
    have endbound:=dist_upper bag sk cap (by omega : r<r+1) r
    rw [pos,Nat.zero_add] at endbound
    have late : ¬Settled (r+1) (iterateMachine ((r+1)+r) w) := by
      rw [iterate_add]
      intro fixed
      have lastBag:=bag_iter bag r
      obtain ⟨Q,bs,eqw,ord⟩:=fixed
      have simple:=lastBag.simple
      rw [eqw] at simple
      have dpos:=fixed_dist ord (by omega : r<r+1) simple
      rw [←eqw] at dpos;omega
    intro n early fixed
    have stable:=settled_forever (bag_iter b n) sk fixed ((r+1)+r-n)
    rw [←iterate_add,show n+((r+1)+r-n)=(r+1)+r by omega] at stable
    exact late stable

#print axioms all_converge
#print axioms max_iff_midpoint
end Prometheus.ExtremalStack
