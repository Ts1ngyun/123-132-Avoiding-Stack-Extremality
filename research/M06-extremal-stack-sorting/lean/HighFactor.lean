import StackMachine
import Std

namespace Prometheus.ExtremalStack
open Letter

/-- Coalesce every finite rank above k with the existing largest letter H. -/
def clip (k : Nat) : Letter → Letter
  | high => high
  | low i => if i≤k then low i else high

def stackOK : Word → Prop
  | [] => True
  | b::s => countAbove b s<2 ∧ stackOK s

private theorem safe_remainder (x : Letter) (s : Word) (hs : stackOK s) :
    stackOK ((trimAt 2 x s).2) := by
  induction s with
  | nil => trivial
  | cons b s ih =>
    rw [trimAt];split
    · exact ih hs.2
    · exact hs

private theorem ready_stack (x : Letter) (s : Word) : countAbove x (trimAt 2 x s).2 < 2 := by
  induction s with
  | nil => simp [trimAt]
  | cons b s ih =>
    rw [trimAt];split
    · exact ih
    · simp only [Prod.snd]; omega

private theorem safe_push (x : Letter) {s : Word} (hs : stackOK s) :
    stackOK (x::(trimAt 2 x s).2) := ⟨ready_stack x s,safe_remainder x s hs⟩

private theorem count_cons' (x y : Letter) (s : Word) :
    countAbove x (y::s)=(if Above x y then 1 else 0)+countAbove x s := by
  by_cases h : Above x y <;> simp [countAbove,List.filter_cons,h,Nat.add_comm]

private theorem above_monotone {x y z : Letter} (h : atMost x y=true) (g : Above y z=true) :
    Above x z=true := by cases x <;> cases y <;> cases z <;> simp [atMost,Above] at * <;> omega

private theorem count_monotone {x y : Letter} (h : atMost x y=true) (s : Word) :
    countAbove y s≤countAbove x s := by
  induction s with
  | nil => simp
  | cons z s ih =>
    rw [count_cons',count_cons']
    by_cases hy : Above y z=true
    · simp [hy,above_monotone h hy,ih]
    · simp [hy];split <;> omega

private theorem retained_smaller {k : Nat} {x a : Letter}
    (hx : clip k x=high) (ha : clip k a≠high) : atMost a x=true := by
  cases a <;> cases x <;> simp [clip,atMost] at * <;> omega

private theorem high_emissions (k : Nat) (x : Letter) (hx : clip k x=high) (s : Word) (hs : stackOK s) :
    ∀ z∈(trimAt 2 x s).1, clip k z=high := by
  induction s with
  | nil => simp [trimAt]
  | cons b s ih =>
    rw [trimAt];split
    · rename_i blocked
      have hb : clip k b=high := by
        by_cases hn : clip k b=high
        · exact hn
        exfalso
        have ax := retained_smaller hx hn
        have az : Above x b=false := by simp [Above,ax]
        have cc := count_monotone ax s
        have hbase := hs.1
        rw [count_cons',az] at blocked;simp at blocked;omega
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hb
      · exact ih hs.2 z hz
    · simp

private theorem clip_above {k : Nat} {x : Letter} (hx : clip k x≠high) (y : Letter) :
    Above (clip k x) (clip k y)=Above x y := by
  cases x <;> cases y <;> simp [clip,atMost,Above] at * <;>
    split at * <;> split at * <;> simp_all [atMost] <;> omega

private theorem clip_count {k : Nat} {x : Letter} (hx : clip k x≠high) (s : Word) :
    countAbove (clip k x) (s.map (clip k))=countAbove x s := by
  induction s with
  | nil => rfl
  | cons y s ih => simp only [List.map_cons,count_cons',clip_above hx,ih]

private theorem clip_trim {k : Nat} {x : Letter} (hx : clip k x≠high) (s : Word) :
    trimAt 2 (clip k x) (s.map (clip k)) =
    ((trimAt 2 x s).1.map (clip k),(trimAt 2 x s).2.map (clip k)) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    have e := clip_count hx (b::s)
    by_cases h : 2≤countAbove x (b::s)
    · have g : 2≤countAbove (clip k x) (clip k b::s.map (clip k)) := by simpa only [List.map_cons,←e] using h
      simp [trimAt,g,h,ih]
    · have g : ¬2≤countAbove (clip k x) (clip k b::s.map (clip k)) := by simpa only [List.map_cons,←e] using h
      simp [trimAt,g,h]

private theorem no_high_block (s : Word) : countAbove high s=0 := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [count_cons',Above,atMost,ih]

private theorem trim_high (s : Word) : trimAt 2 high s=([],s) := by
  cases s <;> simp [trimAt,no_high_block]

private theorem trim_low_buffer (j d : Nat) (s : Word) :
    trimAt 2 (low j) (highs d ++ high::s)=
      (highs d ++ (trimAt 2 (low j) (high::s)).1,(trimAt 2 (low j) (high::s)).2) := by
  induction d with
  | zero => simp [highs]
  | succ d ih =>
    have yes : 2≤countAbove (low j) (high::(highs d++high::s)) := by
      simp [count_cons',countAbove_append,Above,atMost];omega
    change trimAt 2 (low j) (high::(highs d++high::s))=_
    rw [trimAt,if_pos yes,ih];rfl

private theorem trim_buffer {x : Letter} (hx : x≠high) (d : Nat) (s : Word)
    (condition : 0<d → ∃ t,s=high::t) :
    trimAt 2 x (highs d++s)=(highs d++(trimAt 2 x s).1,(trimAt 2 x s).2) := by
  cases d with
  | zero => simp [highs]
  | succ d =>
    obtain ⟨t,rfl⟩ := condition (by omega)
    cases x with
    | high => contradiction
    | low j => exact trim_low_buffer j _ _

def runFrom (w s : Word) : Word := (process 2 w s).1++(process 2 w s).2

private theorem runFrom_cons (x : Letter) (u s : Word) :
    runFrom (x::u) s=(trimAt 2 x s).1 ++ runFrom u (x::(trimAt 2 x s).2) := by
  simp [runFrom,process,List.append_assoc]

private theorem highs_add' (a b : Nat) : highs (a+b)=highs a++highs b := by
  induction a with
  | zero => simp [highs]
  | succ a ih => simp [Nat.succ_add,highs,List.replicate_succ]

private theorem highs_commute (n : Nat) (s : Word) :
    high::(highs n++s)=highs n++high::s := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (high::·) ih

/-- Immediately after a run of large input letters, d earlier large emissions
can instead still be waiting at the top of the coalesced stack. -/
theorem factor_buffer (k : Nat) (w s : Word) (d : Nat) (hs : stackOK s)
    (buffer : 0<d → ∃ t,s.map (clip k)=high::t) :
    runFrom (w.map (clip k)) (highs d ++ s.map (clip k))
      = highs d ++ (runFrom w s).map (clip k) := by
  induction w generalizing s d with
  | nil => simp [runFrom,process]
  | cons x u ih =>
    simp only [List.map_cons,runFrom_cons,List.map_append]
    let out := (trimAt 2 x s).1
    let rest := (trimAt 2 x s).2
    have hr := safe_push x hs
    by_cases big : clip k x=high
    · have all := high_emissions k x big s hs
      have hO : out.map (clip k)=highs out.length := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp,?_⟩
        intro y hy
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
        exact all _ hb
      have split : s.map (clip k)=out.map (clip k)++rest.map (clip k) := by
        rw [←List.map_append,trimAt_split]
      have shape : high::(highs d++s.map (clip k)) =
          highs (d+out.length) ++ (x::rest).map (clip k) := by
        rw [split,hO,highs_add',List.map_cons,big,List.append_assoc]
        rw [highs_commute d,highs_commute out.length]
      have g := ih (x::rest) (d+out.length) hr
        (by intro _;exact ⟨rest.map (clip k),by simp [big]⟩)
      rw [big,trim_high];simp only [List.nil_append]
      change runFrom (u.map (clip k)) (high::(highs d++s.map (clip k))) =
        highs d ++ (out.map (clip k) ++ (runFrom u (x::rest)).map (clip k))
      rw [shape,g,hO,highs_add',List.append_assoc]
    · have small := clip_trim big s
      have buf := trim_buffer big d (s.map (clip k)) buffer
      rw [buf,small]
      have g := ih (x::rest) 0 hr (by omega)
      simp only [highs,List.replicate_zero,List.nil_append,List.map_cons] at g
      simp only [Prod.fst,Prod.snd,List.append_assoc]
      rw [g]

theorem high_factor (k : Nat) (w : Word) :
    machine 2 (w.map (clip k)) = (machine 2 w).map (clip k) := by
  simpa [runFrom,machine,highs] using factor_buffer k w [] 0 (by trivial) (by omega)

theorem iterate_factor (k n : Nat) (w : Word) :
    iterateMachine n (w.map (clip k))=(iterateMachine n w).map (clip k) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [iterateMachine,high_factor,ih]

#print axioms high_factor
#print axioms iterate_factor
end Prometheus.ExtremalStack
