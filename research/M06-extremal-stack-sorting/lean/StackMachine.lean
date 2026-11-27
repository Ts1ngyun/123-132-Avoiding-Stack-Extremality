import ExtremalStack
import Std

namespace Prometheus.ExtremalStack
open Letter Tree

def Above (x y : Letter) : Bool := !(atMost y x)
def countAbove (x : Letter) (s : Word) : Nat := (s.filter (Above x)).length

/-- capacity 2 is the simultaneous 123,132 guard, counting multiplicity;
capacity 1 is the mirror West guard. Stack order is top to bottom. -/
def trimAt (cap : Nat) (x : Letter) : Word → Word × Word
  | [] => ([], [])
  | b :: s =>
    if cap ≤ countAbove x (b::s) then
      let (out, rest) := trimAt cap x s
      (b::out, rest)
    else ([],b::s)

def process (cap : Nat) : Word → Word → Word × Word
  | [],s => ([],s)
  | x::w,s =>
    let (early,rest) := trimAt cap x s
    let (later,final) := process cap w (x::rest)
    (early++later,final)

def machine (cap : Nat) (w : Word) :=
  (process cap w []).1 ++ (process cap w []).2

@[simp] theorem countAbove_append (x : Letter) (s t : Word) :
    countAbove x (s++t) = countAbove x s + countAbove x t := by
  simp [countAbove,List.filter_append]

private theorem countAbove_cons (x y : Letter) (s : Word) :
    countAbove x (y::s) = (if Above x y then 1 else 0) + countAbove x s := by
  by_cases h : Above x y <;> simp [countAbove,List.filter_cons,h,Nat.add_comm]

@[simp] theorem countAbove_nil (x : Letter) : countAbove x [] = 0 := rfl

theorem trimAt_split (cap : Nat) (x : Letter) (s : Word) :
    (trimAt cap x s).1 ++ (trimAt cap x s).2 = s := by
  induction s with
  | nil => rfl
  | cons b s ih => rw [trimAt]; split <;> simp [ih]

theorem process_perm (cap : Nat) (w s : Word) :
    ((process cap w s).1 ++ (process cap w s).2).Perm (w ++ s) := by
  induction w generalizing s with
  | nil => simp [process]
  | cons x xs ih =>
    simp only [process,List.append_assoc]
    have h := (ih (x::(trimAt cap x s).2)).append_left (trimAt cap x s).1
    apply h.trans
    let popped := (trimAt cap x s).1
    let rest := (trimAt cap x s).2
    apply (List.perm_middle (a:=x) (l₁:=xs) (l₂:=rest)).append_left popped |>.trans
    apply (List.perm_middle (a:=x) (l₁:=popped) (l₂:=xs++rest)).trans
    simpa only [popped,rest,trimAt_split,List.cons_append] using
      (List.perm_append_comm_assoc popped xs rest).cons x

theorem process_append (cap : Nat) (u v s : Word) :
    process cap (u++v) s =
    ((process cap u s).1 ++ (process cap v (process cap u s).2).1,
     (process cap v (process cap u s).2).2) := by
  induction u generalizing s with
  | nil => simp [process]
  | cons x xs ih => simp only [List.cons_append,process,ih,List.append_assoc]

def Agrees (c d : Nat) (x a : Letter) : Prop :=
  ∀ s : Word, (c ≤ countAbove x (s++[a])) ↔ (d ≤ countAbove x s)

private theorem trim_anchor {c d : Nat} (hd : 0<d) {x a : Letter} (ha : Agrees c d x a)
    (s : Word) :
    trimAt c x (s++[a]) = ((trimAt d x s).1,(trimAt d x s).2++[a]) := by
  induction s with
  | nil =>
    have h : ¬ c ≤ countAbove x ([] ++ [a]) := fun hc => (Nat.not_le.mpr hd) ((ha []).mp hc)
    simpa [trimAt,h] using (show trimAt c x [a] = ([],[a]) by
      have hh : ¬ c ≤ countAbove x [a] := by simpa using h
      simp [trimAt,hh])
  | cons b s ih =>
    have h := ha (b::s)
    by_cases test : d ≤ countAbove x (b::s)
    · have hh := h.mpr test
      simp only [List.cons_append] at hh
      simp [trimAt,test,hh,ih]
    · have hh : ¬ c ≤ countAbove x ((b::s)++[a]) := fun hc => test (h.mp hc)
      simp only [List.cons_append] at hh
      simp [trimAt,test,hh]

theorem process_anchor {c d : Nat} (hd : 0<d) (a : Letter) (w s : Word)
    (h : ∀ x ∈ w, Agrees c d x a) :
    process c w (s++[a]) = ((process d w s).1,(process d w s).2++[a]) := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have g := h x (by simp)
    have hx : ∀ y ∈ xs, Agrees c d y a := fun y hy => h y (by simp [hy])
    simp only [process,trim_anchor hd g,Prod.fst,Prod.snd]
    rw [show x :: ((trimAt d x s).2 ++ [a]) = (x::(trimAt d x s).2)++[a] by rfl,ih _ hx]

theorem cap_high (x : Letter) : Agrees 2 1 x high := by
  intro s
  rcases x with x | _
  · rw [countAbove_append]; change (2 ≤ countAbove (low x) s+1) ↔ 1≤countAbove (low x) s
    omega
  · have hz : ∀ t : Word, countAbove high t=0 := by
      intro t; induction t with
      | nil => rfl
      | cons y ys ih => cases y <;> simp [countAbove_cons,Above,atMost,ih]
    simp [hz]

theorem cap_low (x a : Letter) (h : atMost a x = true) (cap : Nat) : Agrees cap cap x a := by
  intro s
  have hx : countAbove x [a]=0 := by simp [countAbove_cons,Above,h]
  simp [hx]

theorem actual_high_head (u : Word) : machine 2 (high::u) = machine 1 u ++ [high] := by
  have h := process_anchor (c:=2) (d:=1) (by decide) high u [] (fun x _ => cap_high x)
  simp only [List.nil_append] at h
  simp [machine,process,trimAt,h,List.append_assoc]

theorem actual_low_head (cap : Nat) (hc : 0<cap) (a : Letter) (u : Word)
    (h : ∀ x ∈ u, atMost a x = true) :
    machine cap (a::u) = machine cap u ++ [a] := by
  have h := process_anchor (c:=cap) (d:=cap) hc a u [] (fun x hx => cap_low x a (h x hx) cap)
  simp only [List.nil_append] at h
  simp [machine,process,trimAt,h,List.append_assoc]

private theorem trim_one_all (x : Letter) (s : Word) (h : ∀ y∈s, Above x y=true) :
    trimAt 1 x s=(s,[]) := by
  induction s with
  | nil => rfl
  | cons y ys ih =>
    have yx := h y (by simp)
    have test : 1 ≤ countAbove x (y::ys) := by rw [countAbove_cons,yx]; simp
    have tail : ∀ z∈ys, Above x z=true := fun z hz => h z (by simp [hz])
    simp [trimAt,test,ih tail]

theorem actual_one_split (L R : Word) (x : Letter)
    (hl : ∀ y∈L, Above x y=true)
    (hr : ∀ y∈R, atMost x y=true) :
    machine 1 (L++x::R)=machine 1 L++machine 1 R++[x] := by
  have hp := process_perm 1 L []
  have h : ∀ y∈(process 1 L []).2, Above x y=true := by
    intro y hy
    apply hl
    simpa using hp.mem_iff.mp (List.mem_append_right _ hy)
  have t := trim_one_all x _ h
  have r := process_anchor (c:=1) (d:=1) (by decide) x R [] (fun y hy => cap_low y x (hr y hy) 1)
  simp only [List.nil_append] at r
  simp [machine,process_append,process,t,r,List.append_assoc]


def inorder : Tree → Word
  | leaf => []
  | node l x r => inorder l ++ x :: inorder r

theorem inorder_insertFront (x : Letter) (t : Tree) :
    inorder (insertFront x t) = x::inorder t := by
  induction t with
  | leaf => rfl
  | node l y r ih _ =>
    simp only [insertFront]; split <;> simp [inorder,ih]

theorem inorder_cartesian (w : Word) : inorder (cartesian w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [cartesian,inorder_insertFront,ih]

private theorem atMost_refl (x : Letter) : atMost x x = true := by
  cases x <;> simp [atMost]

private theorem atMost_total (x y : Letter) :
    atMost x y=true ∨ atMost y x=true := by
  cases x <;> cases y <;> simp [atMost] <;> omega

private theorem atMost_transitive {x y z : Letter}
    (h : atMost x y=true) (g : atMost y z=true) : atMost x z=true := by
  cases x <;> cases y <;> cases z <;> simp [atMost] at * <;> omega

def Heap : Tree → Prop
  | leaf => True
  | node l x r => Heap l ∧ Heap r ∧
      (∀ y∈inorder l, Above x y=true) ∧ (∀ y∈inorder r, atMost x y=true)

theorem less_implies_atMost {x y : Letter} (h : Above x y=true) :
    atMost x y=true := by
  rcases atMost_total x y with h'|h'
  · exact h'
  · simp [Above,h'] at h

theorem heap_insertFront (x : Letter) (t : Tree) (ht : Heap t) : Heap (insertFront x t) := by
  induction t with
  | leaf => simp [insertFront,Heap,inorder]
  | node l y r ih _ =>
    obtain ⟨hl,hr,al,ar⟩ := ht
    simp only [insertFront]
    by_cases hxy : atMost x y=true
    · simp only [hxy,if_true,Heap,inorder,List.not_mem_nil,false_implies,
        implies_true,true_and]
      refine ⟨⟨hl,hr,al,ar⟩,?_⟩
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact atMost_transitive hxy (less_implies_atMost (al z h))
      · rcases List.mem_cons.mp h with h | h
        · simpa [h] using hxy
        · exact atMost_transitive hxy (ar z h)
    · simp only [hxy,if_false,Heap]
      refine ⟨ih hl,hr,?_,ar⟩
      intro z hz
      rw [inorder_insertFront] at hz
      rcases List.mem_cons.mp hz with rfl | h
      · simpa [Above] using hxy
      · exact al z h

theorem heap_cartesian (w : Word) : Heap (cartesian w) := by
  induction w with
  | nil => trivial
  | cons x xs ih => exact heap_insertFront x _ ih

theorem actual_one_heap (t : Tree) (ht : Heap t) :
    machine 1 (inorder t) = postorder t := by
  induction t with
  | leaf => rfl
  | node l x r ihl ihr =>
    obtain ⟨hl,hr,al,ar⟩ := ht
    simp only [inorder,postorder,actual_one_split _ _ _ al ar,ihl hl,ihr hr]

/-- The concrete one-larger-entry stack computes exactly the Cartesian postorder. -/
theorem actual_one_west (w : Word) : machine 1 w = west w := by
  simpa [inorder_cartesian,west] using actual_one_heap (cartesian w) (heap_cartesian w)

/-- The first transition used by the recursive extremal parser follows from
the actual two-larger-entries guard, including repeated high letters. -/
theorem actual_west_reduction (L R : Word) (x : Letter)
    (hl : ∀ y∈L, Above x y=true) (hr : ∀ y∈R, atMost x y=true) :
    machine 2 (high :: (L++x::R)) = west L ++ west R ++ [x,high] := by
  rw [actual_high_head,actual_one_split _ _ _ hl hr,actual_one_west,actual_one_west]
  simp


private theorem singleton_count (x a : Letter) : countAbove x [a] ≤ 1 := by
  rw [countAbove_cons,countAbove_nil];split <;> omega

private theorem trim_two_bottom (x a : Letter) (t : Word) :
    ∃ u, (trimAt 2 x (t++[a])).2 = u++[a] := by
  induction t with
  | nil =>
    have hx : ¬2 ≤ countAbove x [a] := by have := singleton_count x a; omega
    exact ⟨[],by simp [trimAt,hx]⟩
  | cons b t ih =>
    simp only [List.cons_append,trimAt]
    split
    · simpa using ih
    · exact ⟨b::t,rfl⟩

theorem process_two_bottom (w t : Word) (a : Letter) :
    ∃ u, (process 2 w (t++[a])).2=u++[a] := by
  induction w generalizing t with
  | nil => exact ⟨t,rfl⟩
  | cons x xs ih =>
    obtain ⟨p,hp⟩ := trim_two_bottom x a t
    simpa only [process,hp,List.cons_append] using ih (x::p)

theorem trim_two_all (x a : Letter) (t : Word)
    (h : ∀ y∈t++[a], Above x y=true) : trimAt 2 x (t++[a])=(t,[a]) := by
  induction t with
  | nil =>
    have hx : ¬2 ≤ countAbove x [a] := by have := singleton_count x a; omega
    simp [trimAt,hx]
  | cons b bs ih =>
    have hb := h b (by simp)
    have ha := h a (by simp)
    have test : 2 ≤ countAbove x (b::(bs++[a])) := by
      rw [countAbove_cons,countAbove_append,countAbove_cons,hb,ha];simp; omega
    have ht : ∀ y∈bs++[a], Above x y=true := fun y hy => h y (by simp [hy])
    simp [trimAt,test,ih ht]

/-- Reading a strictly smaller input after a nonempty prefix exposes the exact
standalone output prefix before the latter's final bottom anchor. -/
theorem sentinel_output (a d : Letter) (u rest : Word)
    (h : ∀ y∈a::u, Above d y=true) :
    machine 2 ((a::u)++d::rest) = (machine 2 (a::u)).dropLast ++
      ((process 2 rest [d,a]).1 ++ (process 2 rest [d,a]).2) := by
  obtain ⟨p,hp⟩ := process_two_bottom u [] a
  have hs : (process 2 (a::u) []).2=p++[a] := by simpa [process,trimAt] using hp
  have pp := process_perm 2 (a::u) []
  have all : ∀ y∈p++[a], Above d y=true := by
    intro y hy;apply h
    rw [← hs] at hy
    simpa using pp.mem_iff.mp (List.mem_append_right _ hy)
  have ht := trim_two_all d a p all
  have hc : process 2 (d::rest) (p++[a]) =
      (p++(process 2 rest [d,a]).1,(process 2 rest [d,a]).2) := by
    simp only [process,ht]
  simp only [machine,process_append,hs,hc]
  rw [← List.append_assoc (process 2 (a::u) []).1 p [a],List.dropLast_append_cons]
  simp [List.append_assoc]

theorem guarded_prefix (a d : Letter) (u rest : Word)
    (h : ∀ y∈a::u, Above d y=true) :
    ∃ tail, machine 2 ((a::u)++d::rest) = (machine 2 (a::u)).dropLast ++ tail :=
  ⟨_,sentinel_output a d u rest h⟩

/-- P is an active prefix and its next letter, when present, is a smaller sentinel. -/
def Boundary (P w : Word) : Prop := w=P ∨
  ∃ d t, w=P++d::t ∧ ∀ y∈P, Above d y=true

def Allowed (j : Nat) : Letter → Prop
  | high => True
  | low z => j≤z

theorem low_succ (j : Nat) (x : Letter) (h : Allowed (j+1) x) :
    Above (low j) x=true ∧ atMost (low j) x=true := by
  cases x with
  | high => exact ⟨rfl,rfl⟩
  | low z => simp [Allowed,Above,atMost] at *;omega

private theorem allowed_weaken {j : Nat} {x : Letter} (h : Allowed (j+1) x) : Allowed j x := by
  cases x <;> simp [Allowed] at * <;> omega

theorem west_perm (w : Word) : (west w).Perm w := by
  have h := process_perm 1 w []
  rw [← actual_one_west]
  simpa [machine] using h

theorem extreme_allowed {n j r : Nat} {w : Word} (h : Extreme n j r w) :
    ∀ a∈w, Allowed j a := by
  induction h with
  | one j =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact Nat.le_refl _
    · have : z=high := (List.mem_replicate.mp hz).2;cases this;trivial
  | @step j r L R child ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · trivial
    rcases List.mem_append.mp hz with h|h
    · exact allowed_weaken (ih z (List.mem_append_left _ ((west_perm L).mem_iff.mpr h)))
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · exact allowed_weaken (ih z (List.mem_append_right _ ((west_perm R).mem_iff.mpr h)))

theorem reduce_boundary_of_allowed {j : Nat} {L R w : Word}
    (allowed : ∀ z∈west L++west R, Allowed (j+1) z)
    (hb : Boundary (high::(L++low j::R)) w) : Boundary (west L++west R) (machine 2 w) := by
  have hL : ∀ y∈L, Above (low j) y=true := fun y hy =>
    (low_succ j y (allowed y (List.mem_append_left _ ((west_perm L).mem_iff.mpr hy)))).1
  have hR : ∀ y∈R, atMost (low j) y=true := fun y hy =>
    (low_succ j y (allowed y (List.mem_append_right _ ((west_perm R).mem_iff.mpr hy)))).2
  have lowBound : ∀ y∈west L++west R, Above (low j) y=true := fun y hy =>
    (low_succ j y (allowed y hy)).1
  have red := actual_west_reduction L R (low j) hL hR
  rcases hb with rfl|⟨d,t,rfl,g⟩
  · exact Or.inr ⟨low j,[high],red,lowBound⟩
  · obtain ⟨tail,e⟩ := guarded_prefix high d (L++low j::R) t g
    refine Or.inr ⟨low j,tail,?_,lowBound⟩
    simpa [red,List.dropLast_append_cons,List.append_assoc] using e

theorem reduce_boundary {n j r : Nat} {L R w : Word}
    (ext : Extreme n (j+1) r (west L++west R))
    (hb : Boundary (high::(L++low j::R)) w) : Boundary (west L++west R) (machine 2 w) :=
  reduce_boundary_of_allowed (extreme_allowed ext) hb

def iterateMachine : Nat → Word → Word
  | 0,w => w
  | r+1,w => iterateMachine r (machine 2 w)

/-- Every word in the computed extremal language has the predicted actual
midpoint letter. Applies also with an arbitrary shielded continuation. -/
theorem grammar_actual_midpoint {h j r : Nat} {P w : Word} (hw : Extreme h j r P)
    (hb : Boundary P w) : (iterateMachine r w).head? = some (low (j+r)) := by
  induction hw generalizing w with
  | one j =>
    rcases hb with rfl|⟨d,t,rfl,_⟩ <;> rfl
  | @step j r L R child ih =>
    have h := ih (reduce_boundary child hb)
    simpa [iterateMachine,show j+1+r=j+(r+1) by omega] using h


private theorem trim_shield (cap : Nat) (x : Letter) (base : Word)
    (ok : countAbove x base < cap) (top : Word) :
    ∃ g, (trimAt cap x (top++base)).2=g++base := by
  induction top with
  | nil =>
    cases base with
    | nil => exact ⟨[],rfl⟩
    | cons b bs => exact ⟨[],by simp [trimAt,Nat.not_le.mpr ok]⟩
  | cons b bs ih =>
    simp only [List.cons_append,trimAt];split
    · simpa using ih
    · exact ⟨b::bs,rfl⟩

private theorem process_shield (cap : Nat) (w top base : Word)
    (h : ∀ x∈w, countAbove x base < cap) :
    ∃ g, (process cap w (top++base)).2=g++base := by
  induction w generalizing top with
  | nil => exact ⟨top,rfl⟩
  | cons x xs ih =>
    obtain ⟨b,hb⟩ := trim_shield cap x base (h x (by simp)) top
    simpa only [process,hb,List.cons_append] using ih (x::b) (fun y hy => h y (by simp [hy]))

private theorem min_before_anchor (a m : Letter) (L R : Word)
    (h : ∀ y∈a::L, Above m y=true) (hr : ∀ y∈R, atMost m y=true) :
    ∃ Q, machine 2 ((a::L)++m::R)=Q++[m,a] := by
  obtain ⟨t,ht⟩ := process_two_bottom L [] a
  have hs : (process 2 (a::L) []).2=t++[a] := by simpa [process,trimAt] using ht
  have pp := process_perm 2 (a::L) []
  have hg : ∀ y∈t++[a], Above m y=true := by
    intro y hy;apply h
    rw [← hs] at hy
    simpa using pp.mem_iff.mp (List.mem_append_right _ hy)
  have trim := trim_two_all m a t hg
  have protect : ∀ x∈R, countAbove x [m,a]<2 := by
    intro x hx
    have hn : Above x m=false := by simp [Above,hr x hx]
    have ha := singleton_count x a
    rw [countAbove_cons,hn];simp;omega
  obtain ⟨g,hg⟩ := process_shield 2 R [] [m,a] protect
  simp only [List.nil_append] at hg
  have hc : process 2 (m::R) (t++[a])=
      (t++(process 2 R [m,a]).1,(process 2 R [m,a]).2) := by simp only [process,trim]
  exact ⟨(process 2 (a::L) []).1++t++(process 2 R [m,a]).1++g,
    by simp only [machine,process_append,hs,hc,hg,List.append_assoc]⟩

def isLow : Letter → Bool
  | low _ => true
  | high => false

def rankList : Word → List Nat
  | [] => []
  | high :: w => rankList w
  | low z :: w => z::rankList w

private theorem mem_rank {k : Nat} {w : Word} : k∈rankList w ↔ low k∈w := by
  induction w with
  | nil => simp [rankList]
  | cons x xs ih => cases x <;> simp [rankList,ih]

theorem rank_count (w : Word) : (rankList w).length=w.countP isLow := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [rankList,isLow,ih,List.countP_cons]

theorem minimum_exists (w : Word) (h : 0<w.countP isLow) :
    ∃ k, low k∈w ∧ ∀y∈w,atMost (low k) y=true := by
  cases he : (rankList w).min? with
  | none =>
    have hz := List.min?_eq_none_iff.mp he
    have eq := rank_count w
    rw [hz] at eq
    simp at eq
    omega
  | some k =>
    have cs := (List.min?_eq_some_iff Nat.le_refl
      (fun a b => by by_cases h : a≤b <;> simp [Nat.min_def,h])
      (fun _ _ _ => Nat.le_min)).mp he
    refine ⟨k,mem_rank.mp cs.1,?_⟩
    intro y hy;cases y with
    | high => rfl
    | low y => simpa [atMost] using cs.2 y (mem_rank.mpr hy)

def Simple (w : Word) : Prop := ∀ z, w.count (low z)≤1

theorem strict_of_weak {i : Nat} {y : Letter} (h : atMost (low i) y=true)
    (hne : y≠low i) : Above (low i) y=true := by
  cases y with
  | high => rfl
  | low t => simp [atMost,Above] at *;omega

theorem min_output (a : Letter) (u : Word) (i : Nat)
    (simple : Simple (a::u)) (him : low i∈a::u)
    (hm : ∀y∈a::u, atMost (low i) y=true) :
    ∃ Q, machine 2 (a::u)=Q++low i::(if a=low i then [] else [a]) := by
  by_cases ha : a=low i
  · subst a
    exact ⟨machine 2 u, by simp [actual_low_head 2 (by decide) (low i) u (fun y hy => hm y (by simp [hy]))]⟩
  · have hi : low i∈u := (List.mem_cons.mp him).resolve_left (Ne.symm ha)
    obtain ⟨L,R,rfl⟩ := List.append_of_mem hi
    have none : low i∉L := by
      intro h
      have hp := List.count_pos_iff.mpr h
      have cap := simple i
      simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at cap
      omega
    have hL : ∀y∈a::L, Above (low i) y=true := by
      intro y hy
      have inW : y∈a::(L++low i::R) := by
        rcases List.mem_cons.mp hy with h|h <;> simp [h]
      apply strict_of_weak (hm y inW)
      intro e
      subst y
      rcases List.mem_cons.mp hy with h|h
      · exact ha h.symm
      · exact none h
    obtain ⟨Q,e⟩ := min_before_anchor a (low i) L R hL
      (fun y hy => hm y (by simp [hy]))
    exact ⟨Q,by simpa [ha] using e⟩

theorem machine_perm (cap : Nat) (w : Word) : (machine cap w).Perm w := by
  simpa [machine] using process_perm cap w []

#print axioms min_output
#print axioms grammar_actual_midpoint
end Prometheus.ExtremalStack
