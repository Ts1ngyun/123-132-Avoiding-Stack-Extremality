import RecordMotion
namespace Prometheus.ExtremalStack
open Letter

/-- The initial r low ranks in their alternating target slots. -/
inductive FixedBlocks : Nat → Blocks → Prop
  | nil : FixedBlocks 0 []
  | cons {r bs} (c : Letter) (tail : FixedBlocks r bs) :
      FixedBlocks (r+1) (⟨r,some c⟩::bs)

def Settled (r : Nat) (w : Word) : Prop :=
  ∃ P bs,w=P++interleave bs ∧ FixedBlocks r bs

def carriers : Blocks → Word
  | [] => []
  | b::bs => b.carrier.toList++carriers bs

def descent : Nat → Word
  | 0 => []
  | r+1 => low r::descent r

theorem descent_has {z r : Nat} (h : z<r) : low z∈descent r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases e : z=r
    · simp [descent,e]
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem fixed_perm {r : Nat} {bs : Blocks} (o : FixedBlocks r bs) :
    (interleave bs).Perm (descent r++carriers bs) := by
  induction o with
  | nil => exact .nil
  | @cons r bs c h ih =>
    simp only [interleave,carriers,descent,Option.toList,List.singleton_append,List.cons_append]
    exact ((ih.cons c).trans List.perm_middle.symm).cons (low r)

theorem clean_remainder {r : Nat} {bs : Blocks} {P : Word}
    (s : Simple (P++interleave bs)) (o : FixedBlocks r bs) :
    ∀y∈P++carriers bs,Allowed r y := by
  have p := ((fixed_perm o).append_left P).trans (List.perm_append_comm_assoc P (descent r) (carriers bs))
  have ss := perm_simple p.symm s
  intro y hy
  cases y with
  | high => trivial
  | low i =>
    change r≤i
    apply Nat.le_of_not_gt
    intro lt
    have ha := List.count_pos_iff.mpr (descent_has lt)
    have hb := List.count_pos_iff.mpr hy
    have too := ss i
    rw [List.count_append] at too;omega

theorem fixed_order {r : Nat} {P : Word} {bs : Blocks} (o : FixedBlocks r bs)
    (clean : ∀y∈P++carriers bs,Allowed r y) : Ordered P bs := by
  induction o generalizing P with
  | nil => trivial
  | @cons r bs c h ih =>
    have next (z : Letter) (hh : Allowed (r+1) z) : Above (low r) z=true := by
      cases z <;> simp [Allowed,Above,atMost] at * <;> omega
    refine ⟨fun y hy => next _ (clean _ (by simp [hy])),?_,?_⟩
    · intro y hy;have e : y=c := by simpa using hy
      exact less_implies_atMost (next _ (clean _ (by simp [e,carriers])))
    · apply ih
      intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · have e : y=low r := by simpa using hy
        simp [e,Allowed]
      · have t:=clean y (by simp [carriers,hy])
        cases y <;> simp [Allowed] at * <;> omega

theorem fixed_size {r : Nat} {bs : Blocks} (o : FixedBlocks r bs) :
    (interleave bs).length=2*r := by
  induction o with
  | nil => rfl
  | cons c h ih => simp [interleave,ih];omega

def rotateBlocks (i : Nat) (a : Letter) : Blocks → Blocks
  | [] => [⟨i,some a⟩]
  | b::bs => ⟨i,b.carrier⟩::rotateBlocks b.rank a bs

theorem rotate_form (i : Nat) (a : Letter) (bs : Blocks) :
    interleave (rotateBlocks i a bs)=low i::(shiftCarriers bs++[a]) := by
  induction bs generalizing i with
  | nil => simp [rotateBlocks,interleave,shiftCarriers]
  | cons b bs ih => simp [rotateBlocks,interleave,shiftCarriers,ih,List.append_assoc]

theorem rotate_fixed {r : Nat} {bs : Blocks} (h : FixedBlocks r bs) (a : Letter) :
    FixedBlocks (r+1) (rotateBlocks r a bs) := by
  induction h with
  | nil => exact .cons a .nil
  | cons c h ih => exact .cons c ih

theorem mem_prefix {r : Nat} {P : Word} {bs : Blocks} (h : FixedBlocks r bs)
    (s : Simple (P++interleave bs)) (existsR : low r∈P++interleave bs)
    (located : IsRecord r (P++interleave bs) ∨ 2*r≤rightDist r (P++interleave bs)) :
    low r∈P := by
  rcases List.mem_append.mp existsR with hP|hT
  · exact hP
  · obtain ⟨L,R,eq⟩ := List.append_of_mem hT
    have eqw : P++interleave bs = (P++L)++low r::R := by rw [eq,List.append_assoc]
    rcases located with rec|far
    · cases h with
      | nil => simp [interleave] at hT
      | @cons t ts c tfix =>
        have shape : interleave (⟨t,some c⟩::ts)=low t::c::interleave ts := rfl
        have inTail : low (t+1)∈c::interleave ts := by simpa [shape] using hT
        obtain ⟨V,U,eq2⟩ := List.append_of_mem inTail
        have fullEq : P++interleave (⟨t,some c⟩::ts)=(P++[low t]++V)++low (t+1)::U := by
          simp [shape,eq2,List.append_assoc]
        rw [fullEq] at s rec
        have bad:=(record_at s).mp rec (low t) (by simp)
        simp [Above,atMost] at bad
    · rw [eqw] at s far
      rw [right_at s] at far
      have count:=fixed_size h
      rw [eq] at count;simp at count;omega

theorem place_next {r : Nat} {P : Word} {bs : Blocks} (h : FixedBlocks r bs)
    (s : Simple (P++interleave bs)) (f : Full (P++interleave bs)) (hin : low r∈P) :
    Settled (r+1) (machine 2 (P++interleave bs)) := by
  obtain ⟨p,ts,ef,ofull⟩ := f
  have cl := clean_remainder s h
  have order := fixed_order h cl
  cases P with
  | nil => simp at hin
  | cons a P =>
    have anchor : a=high := by
      have head := congrArg List.head? ef
      simpa [show highs (p+1)=high::highs p from rfl] using head
    have ne : a≠low r := by simp [anchor]
    have minA : ∀y∈a::P,atMost (low r) y=true :=
      fun y hy => allowed_weak (cl y (List.mem_append_left _ hy))
    obtain ⟨Q,hq⟩ := min_output a P r (simple_left s) hin minA
    simp only [if_neg ne] at hq
    have step := block_transition a P bs order
    refine ⟨Q,rotateBlocks r a bs,?_,rotate_fixed h a⟩
    rw [step,hq,rotate_form]
    simp [List.dropLast_append_cons,List.append_assoc]

theorem settle_step {r : Nat} {w : Word} (old : Settled r w) (s : Simple w)
    (f : Full w) (ex : low r∈w) (loc : IsRecord r w ∨ 2*r≤rightDist r w) :
    Settled (r+1) (machine 2 w) := by
  obtain ⟨P,bs,rfl,shape⟩ := old
  exact place_next shape s f (mem_prefix shape s ex loc)

#print axioms settle_step
end Prometheus.ExtremalStack
