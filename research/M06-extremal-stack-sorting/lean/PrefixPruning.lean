import StackMachine
import Std
namespace Prometheus.ExtremalStack
open Letter

abbrev Starts (P w : Word) : Prop := ∃ t, w=P++t

private theorem starts_step (a : Letter) {u w : Word} (hb : Boundary (a::u) w) :
    Starts (machine 2 (a::u)).dropLast (machine 2 w) := by
  rcases hb with rfl|⟨d,t,rfl,h⟩
  · obtain ⟨Q,hQ⟩ := process_two_bottom u [] a
    have h := show (process 2 (a::u) []).2=Q++[a] by simpa [process,trimAt] using hQ
    exact ⟨[a],by simp [machine,h,←List.append_assoc,List.dropLast_append_cons]⟩
  · exact guarded_prefix a d u t h

private theorem no_lows {w : Word} (h : w.countP isLow=0) : w=highs (w.count high) := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | low s => simp [List.countP_cons,isLow] at h
    | high =>
      have hz : u.countP isLow=0 := by simpa [List.countP_cons,isLow] using h
      simpa [List.count_cons,highs,List.replicate_succ] using congrArg (high::·) (ih hz)

private theorem split_initial (w : Word) :
    (∃ t,w=highs t) ∨ ∃ t x r, w=highs t++low x::r := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons a xs ih =>
    cases a with
    | low j => exact Or.inr ⟨0,j,xs,rfl⟩
    | high =>
      rcases ih with ⟨p,rfl⟩|⟨p,i,v,rfl⟩
      · exact Or.inl ⟨p+1,rfl⟩
      · exact Or.inr ⟨p+1,i,v,rfl⟩

private theorem no_higher (s : Word) : countAbove high s=0 := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp [countAbove,Above,atMost] at * <;> exact ih

private theorem high_process (n m : Nat) :
    process 2 (highs n) (highs m)=([],highs (n+m)) := by
  induction n generalizing m with
  | zero => simp [highs,process]
  | succ n ih =>
    have g : trimAt 2 high (highs m)=([],highs m) := by
      cases m with
      | zero => rfl
      | succ m => simp [highs,List.replicate_succ,trimAt,no_higher]
    change (let (out,remain):=trimAt 2 high (highs m)
            let (after,last):=process 2 (highs n) (high::remain)
            (out++after,last)) = _
    rw [g]
    change process 2 (highs n) (highs (m+1)) = ([],highs (n+1+m))
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (m+1)

private theorem highs_add (a b : Nat) : highs (a+b)=highs a++highs b := by
  induction a with
  | zero => simp [highs]
  | succ a ih => simp [Nat.succ_add,highs,List.replicate_succ]

theorem keep_highs (p : Nat) {w : Word} (hw : Starts (highs (p+1)) w) :
    Starts (highs p) (machine 2 w) := by
  obtain ⟨tail,rfl⟩ := hw
  rcases split_initial tail with ⟨t,rfl⟩|⟨t,x,r,rfl⟩
  · rw [← highs_add]
    have h := high_process (p+1+t) 0
    change process 2 (highs _) [] = ([],highs _) at h
    refine ⟨highs (t+1),?_⟩
    simp only [machine,h,List.nil_append,Nat.add_zero,←highs_add];congr 1;omega
  · rw [← List.append_assoc,←highs_add]
    let q := p+t
    have sz : p+1+t=q+1 := by dsimp [q];omega
    rw [sz]
    have run : process 2 (highs (q+1)) []=([],highs (q+1)) := by
      simpa [Nat.add_zero] using high_process (q+1) 0
    have clear : trimAt 2 (low x) (highs (q+1))=(highs q,[high]) := by
      have h := trim_two_all (low x) high (highs q) (by
        intro y hy; have : y=high := by
          rcases List.mem_append.mp hy with z|z
          · exact (List.mem_replicate.mp z).2
          · simpa using z
        simp [this,Above,atMost])
      rwa [show highs (q+1)=highs q++[high] from List.replicate_succ'] 
    have out : process 2 (low x::r) (highs (q+1)) =
        (highs q++(process 2 r [low x,high]).1,(process 2 r [low x,high]).2) := by
      simp [process,clear]
    refine ⟨highs t++(process 2 r [low x,high]).1++(process 2 r [low x,high]).2,?_⟩
    simp only [machine,process_append,run,out,List.nil_append]
    simp only [q,highs_add p t,List.append_assoc]

theorem high_prefix_after (t p : Nat) {w : Word} (hp : t<p) (hw : Starts (highs p) w) :
    (iterateMachine t w).head? = some high := by
  induction t generalizing p w with
  | zero =>
    cases p with
    | zero => omega
    | succ p => obtain ⟨v,rfl⟩ := hw;rfl
  | succ t ih =>
    cases p with
    | zero => omega
    | succ p => exact ih p (by omega) (keep_highs p hw)


private structure MinCut (a : Letter) (u : Word) (i : Nat) (Q : Word) : Prop where
  eqn : machine 2 (a::u) = Q ++ low i :: (if a=low i then [] else [a])
  clean : Simple Q
  strict : ∀y∈Q, Above (low i) y=true
  lows : Q.countP isLow + 1 + (if isLow a && !(a==low i) then 1 else 0) = (a::u).countP isLow
  highs : Q.count high + (if a=high then 1 else 0) = (a::u).count high

private theorem min_cut (a : Letter) (u : Word) (cl : Simple (a::u))
    (lo : 0<(a::u).countP isLow) : ∃ i Q, MinCut a u i Q := by
  obtain ⟨i,im,le⟩ := minimum_exists (a::u) lo
  obtain ⟨Q,eqn⟩ := min_output a u i cl im le
  have perm := machine_perm 2 (a::u)
  rw [eqn] at perm
  have counts := fun x => perm.count_eq x
  refine ⟨i,Q,eqn,?_,?_,?_,?_⟩
  · intro z
    have hc := counts (low z)
    have hl := cl z
    simp only [List.count_append,List.count_cons] at hc hl
    omega
  · intro y hy
    apply strict_of_weak (le y (perm.mem_iff.mp (List.mem_append_left _ hy)))
    intro e;subst y
    have hc := counts (low i)
    have hl := cl i
    have hm := List.count_pos_iff.mpr hy
    simp only [List.count_append,List.count_cons,beq_self_eq_true,if_true] at hc hl
    omega
  · have num := List.Perm.countP_eq isLow perm
    rcases a with z|_
    · by_cases hz : z=i <;> simp [List.countP_append,List.countP_cons,isLow,hz] at * <;> omega
    · simpa [List.countP_append,List.countP_cons,isLow,Nat.add_comm] using num
  · have num := counts high
    rcases a with z|_
    · by_cases hz : z=i <;> simp [List.count_append,List.count_cons,hz] at * <;> omega
    · simpa [List.count_append,List.count_cons] using num

private def Reduces (P w : Word) (a : Letter) : Prop :=
  (∃ Q, Boundary Q (machine 2 w) ∧ Simple Q ∧ Q.countP isLow < P.countP isLow ∧
    P.count high≤Q.count high+1 ∧
    (isLow a=true → Q.countP isLow+2≤P.countP isLow)) ∨
  (P.countP isLow=1 ∧ Starts (highs (P.count high)) (machine 2 w))

private theorem prune (a : Letter) (u w : Word) (hb : Boundary (a::u) w)
    (cl : Simple (a::u)) (lp : 0<(a::u).countP isLow) : Reduces (a::u) w a := by
  obtain ⟨i,Q,b⟩ := min_cut a u cl lp
  obtain ⟨after,hout⟩ := starts_step a hb
  by_cases h : a=low i
  · subst a
    have all : ∀ y∈u, atMost (low i) y=true := by
      intro y hy
      have m := machine_perm 2 (low i::u)
      have hh := b.eqn
      simp at hh
      have hq : y∈Q := by
        by_cases yi : y=low i
        · subst y
          have g := cl i
          have n := List.count_pos_iff.mpr hy
          simp [List.count_cons] at g;omega
        · have mem := m.mem_iff.mpr (List.mem_cons_of_mem _ hy)
          simpa [hh,yi] using mem
      exact (less_implies_atMost (b.strict y hq))
    have eqQ : Q=machine 2 u := by
      have eqn := b.eqn
      simp only [if_pos rfl] at eqn
      rw [actual_low_head 2 (by decide) (low i) u all] at eqn
      exact (List.append_cancel_right eqn).symm
    rw [b.eqn] at hout
    simp [List.dropLast_append_cons] at hout
    rw [eqQ] at hout
    by_cases zero : u.countP isLow=0
    · have hu := no_lows zero
      have keep : machine 2 u=u := by
        rw [hu]
        have g : process 2 (highs (u.count high)) []=([],highs (u.count high)) := by
          simpa [Nat.add_zero] using high_process (u.count high) 0
        simp [machine,g]
      refine Or.inr ⟨by simp [List.countP_cons,isLow,zero],?_⟩
      rw [keep] at hout
      exact ⟨after,by simpa [List.count_cons,←hu] using hout⟩
    · cases u with
      | nil => simp at zero
      | cons f fs =>
        have sub : Simple (f::fs) := by
          intro z;have g := cl z;simp only [List.count_cons] at g ⊢;omega
        obtain ⟨j,R,c⟩ := min_cut f fs sub (by omega)
        rw [c.eqn] at hout
        refine Or.inl ⟨R,Or.inr ⟨low j,_,by simpa [List.append_assoc] using hout,c.strict⟩,
          c.clean,?_,?_,?_⟩
        · have v := c.lows
          have e : (low i::f::fs).countP isLow=(f::fs).countP isLow+1 := by simp [List.countP_cons,isLow]
          rw [e];omega
        · have v := c.highs
          have e : (low i::f::fs).count high=(f::fs).count high := by simp
          rw [e];split at v <;> omega
        · intro _
          have v := c.lows
          have e : (low i::f::fs).countP isLow=(f::fs).countP isLow+1 := by simp [List.countP_cons,isLow]
          rw [e];omega
  · rw [b.eqn] at hout
    simp [h,List.dropLast_append_cons,List.dropLast] at hout
    refine Or.inl ⟨Q,Or.inr ⟨low i,after,?_,b.strict⟩,b.clean,?_,?_,?_⟩
    · simpa [List.dropLast,List.append_assoc] using hout
    · have g:=b.lows;omega
    · have g:=b.highs;split at g <;> omega
    · intro l;have g:=b.lows
      simpa [l,beq_eq_false_iff_ne.mpr h] using Nat.le_of_eq g


private theorem start_of_boundary {P w : Word} (hb : Boundary P w) : Starts P w := by
  rcases hb with rfl|⟨d,t,rfl,_⟩
  · exact ⟨[],by simp⟩
  · exact ⟨_,rfl⟩

theorem too_few_lows (t : Nat) {P w : Word} (hb : Boundary P w) (cl : Simple P)
    (lp : P.countP isLow≤t) (hp : t<P.count high) :
    (iterateMachine t w).head?=some high := by
  by_cases none : P.countP isLow=0
  · apply high_prefix_after t (P.count high) hp
    rw [←no_lows none]
    exact start_of_boundary hb
  induction t generalizing P w with
  | zero => omega
  | succ t ih =>
    cases P with
    | nil => simp at none
    | cons a u =>
      rcases prune a u w hb cl (by omega) with ⟨Q,b,c,l,g,_⟩|⟨_,hiStart⟩
      · by_cases hq : Q.countP isLow=0
        · apply high_prefix_after t (Q.count high) (by omega)
          rw [←no_lows hq];exact start_of_boundary b
        · exact ih b c (by omega) (by omega) hq
      · exact high_prefix_after t ((a::u).count high) (by omega) hiStart

private theorem must_high_anchor (r z : Nat) {a : Letter} {P w : Word}
    (b : Boundary (a::P) w) (simple : Simple (a::P))
    (lp : (a::P).countP isLow=r+2) (hp : r+1<(a::P).count high)
    (head : (iterateMachine (r+1) w).head?=some (low z)) : a=high := by
  rcases a with x|_
  · rcases prune (low x) P w b simple (by omega) with ⟨Q,b',c,_,g,l⟩|⟨once,_⟩
    · have limited := l rfl
      have h := too_few_lows r b' c (by omega) (by omega)
      change (iterateMachine r (machine 2 w)).head? = some (low z) at head
      rw [h] at head;cases head
    · omega
  · rfl

/-- One copy of each of j,...,j+k-1, together with exactly s high letters. -/
structure Bag (j k s : Nat) (w : Word) : Prop where
  lows : w.countP isLow=k
  highs : w.count high=s
  each : ∀ z, w.count (low z) = if j≤z ∧ z<j+k then 1 else 0

theorem Bag.simple {j k s : Nat} {w : Word} (b : Bag j k s w) : Simple w := by
  intro z;rw [b.each];split <;> omega

theorem Bag.allowed {j k s : Nat} {w : Word} (b : Bag j k s w) : ∀ y∈w, Allowed j y := by
  intro y hy
  cases y with
  | high => trivial
  | low z =>
    have h := List.count_pos_iff.mpr hy
    rw [b.each] at h
    split at h <;> simp [Allowed] at * <;> omega

private theorem child_bag {h j r : Nat} {L R : Word}
    (b : Bag j (r+2) (h+r+1) (high::(L++low j::R))) :
    Bag (j+1) (r+1) (h+r) (west L++west R) := by
  have lc := b.lows
  have hc := b.highs
  have pl := west_perm L
  have pr := west_perm R
  constructor
  · rw [List.countP_append,List.Perm.countP_eq isLow pl,List.Perm.countP_eq isLow pr]
    simp [List.countP_cons,List.countP_append,isLow] at lc;omega
  · rw [List.count_append,pl.count_eq,pr.count_eq]
    simp [List.count_cons,List.count_append] at hc;omega
  · intro z
    rw [List.count_append,pl.count_eq,pr.count_eq]
    have a := b.each z
    by_cases zj : z=j
    · subst z
      rw [if_neg (by omega)]
      simp [List.count_cons,List.count_append] at a
      omega
    · simp [List.count_cons,List.count_append,Ne.symm zj] at a
      by_cases hz : j+1≤z ∧ z<j+1+(r+1)
      · rw [if_pos hz]
        have ha : j≤z ∧ z<j+(r+2) := by omega
        simpa [ha] using a
      · rw [if_neg hz]
        have ha : ¬(j≤z ∧ z<j+(r+2)) := by omega
        simpa [ha] using a

/-- The reverse bridge from the true machine's midpoint letter to the grammar.
The parameter h is the number of terminal highs and needs only be positive. -/
theorem actual_midpoint_grammar (r : Nat) {j h : Nat} {P w : Word} (hpos : 0<h)
    (b : Bag j (r+1) (h+r) P) (bound : Boundary P w)
    (head : (iterateMachine r w).head?=some (low (j+r))) : Extreme h j r P := by
  induction r generalizing j P w with
  | zero =>
    have len := b.lows
    cases P with
    | nil => simp at len
    | cons a u =>
      have ha : a=low j := by
        obtain ⟨v,rfl⟩ := start_of_boundary bound
        simpa [iterateMachine] using head
      subst a
      have no : u.countP isLow=0 := by simpa [List.countP_cons,isLow] using len
      have hi : u.count high=h := by simpa using b.highs
      have eq : u=highs h := by simpa [hi] using no_lows no
      rw [eq];exact Extreme.one j
  | succ r ih =>
    have count := b.lows
    cases P with
    | nil => simp at count
    | cons a u =>
      have ha := must_high_anchor r (j+(r+1)) bound b.simple count (by have := b.highs;omega) head
      subst a
      have present : low j∈u := by
        have m := b.each j
        simp at m
        apply List.count_pos_iff.mp
        omega
      obtain ⟨L,R,rfl⟩ := List.append_of_mem present
      have child := child_bag (h:=h) (r:=r) (by simpa [Nat.add_assoc] using b)
      have bb := reduce_boundary_of_allowed child.allowed bound
      have next : (iterateMachine r (machine 2 w)).head?=some (low ((j+1)+r)) := by
        simpa [iterateMachine,show j+(r+1)=j+1+r by omega] using head
      exact Extreme.step (ih child bb next)

theorem actual_midpoint_iff {h j r : Nat} {w : Word} (hpos : 0<h)
    (shape : Bag j (r+1) (h+r) w) :
    (iterateMachine r w).head?=some (low (j+r)) ↔ Extreme h j r w :=
  ⟨actual_midpoint_grammar r hpos shape (Or.inl rfl),
   fun q => grammar_actual_midpoint q (Or.inl rfl)⟩

#print axioms actual_midpoint_iff
end Prometheus.ExtremalStack
