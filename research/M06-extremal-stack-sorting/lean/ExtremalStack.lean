import Std

/-!
The recursive extremal language and its trailing-high bijection.
The mirror West map is evaluated as postorder on its minimum Cartesian tree.
The correspondence with maximal first entrance into a cycle of the original
stack is proved downstream in PrefixPruning, ExtremalTime and PeriodicTargets.
-/
namespace Prometheus.ExtremalStack

inductive Letter where
  | low (rank : Nat)
  | high
deriving DecidableEq, Repr
open Letter
abbrev Word := List Letter
def highs (n : Nat) : Word := List.replicate n high

inductive Tree where
  | leaf
  | node (left : Tree) (root : Letter) (right : Tree)
deriving Repr
open Tree

def atMost : Letter → Letter → Bool
  | low a, low b => decide (a ≤ b)
  | low _, high => true
  | high, low _ => false
  | high, high => true

def insertFront (x : Letter) : Tree → Tree
  | leaf => node leaf x leaf
  | node l y r =>
    if atMost x y then node leaf x (node l y r)
    else node (insertFront x l) y r

def cartesian : Word → Tree
  | [] => leaf
  | x :: xs => insertFront x (cartesian xs)

def postorder : Tree → Word
  | leaf => []
  | node l x r => postorder l ++ postorder r ++ [x]

def west (w : Word) : Word := postorder (cartesian w)

def highChain : Nat → Tree
  | 0 => leaf
  | n+1 => node leaf high (highChain n)

private theorem front_highChain (n : Nat) :
    insertFront high (highChain n) = highChain (n+1) := by
  cases n <;> rfl

private theorem cartesian_highs (n : Nat) : cartesian (highs n) = highChain n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change insertFront high (cartesian (highs n)) = highChain (n+1)
    rw [ih, front_highChain]

private theorem post_highChain (n : Nat) : postorder (highChain n) = highs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [] ++ postorder (highChain n) ++ [high] = highs (n+1)
    simp [ih, highs, List.replicate_succ']

@[simp] theorem west_highs (n : Nat) : west (highs n) = highs n := by
  simp [west, cartesian_highs, post_highChain]

private theorem insert_low_root (x : Nat) (t : Tree) :
    ∃ l y r, insertFront (low x) t = node l (low y) r := by
  cases t with
  | leaf => exact ⟨_, _, _, rfl⟩
  | node l y r =>
    cases y with
    | high => exact ⟨_, _, _, rfl⟩
    | low y =>
      simp only [insertFront, atMost]
      split <;> exact ⟨_, _, _, rfl⟩

private theorem word_shape (w : Word) :
    (∃ n, w = highs n ∧ cartesian w = highChain n) ∨
    ∃ l x r, cartesian w = node l (low x) r := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl,rfl⟩
  | cons x xs ih =>
    cases x with
    | low x => exact Or.inr (insert_low_root x (cartesian xs))
    | high =>
      rcases ih with ⟨n,rfl,h⟩ | ⟨l,x,r,h⟩
      · exact Or.inl ⟨n+1,rfl,cartesian_highs (n+1)⟩
      · exact Or.inr ⟨insertFront high l,x,r,by simp [cartesian,h,insertFront,atMost]⟩

theorem west_shape (w : Word) :
    (∃ n, w = highs n ∧ west w = highs n) ∨
    ∃ p x, west w = p ++ [low x] := by
  rcases word_shape w with ⟨n,rfl,_⟩ | ⟨l,x,r,h⟩
  · exact Or.inl ⟨n,rfl,west_highs n⟩
  · exact Or.inr ⟨postorder l ++ postorder r,x,by simp [west,h,postorder]⟩

private def frontCount : Word → Nat
  | high :: w => 1 + frontCount w
  | _ => 0

private theorem count_highs_low (p : Word) (x n : Nat) :
    frontCount (List.replicate n high ++ low x :: p) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + frontCount (List.replicate n high ++ low x :: p) = n+1
    omega

private theorem suffix_length (p q : Word) (x y n m : Nat)
    (h : p ++ low x :: highs n = q ++ low y :: highs m) : n = m := by
  have e := congrArg (fun w : Word => frontCount w.reverse) h
  simpa [List.reverse_append, List.reverse_cons, highs, List.append_assoc,
    ← List.cons_append, count_highs_low] using e

private theorem highs_succ (n : Nat) : highs (n+1) = highs n ++ [high] := List.replicate_succ'

private theorem highs_last (n : Nat) : (highs (n+1)).getLast? = some high := by
  simp [highs,List.replicate_succ',List.getLast?_append]

/-- If concatenated West outputs end in a low and a positive run of high
letters, the entire right input is exactly that high run. -/
theorem right_input {L R q : Word} {x n : Nat}
    (e : west L ++ west R = q ++ low x :: highs (n+1)) : R = highs (n+1) := by
  have last : (q ++ low x :: highs (n+1)).getLast? = some high := by
    rw [show q ++ low x :: highs (n+1) = (q ++ [low x]) ++ highs (n+1) by simp]
    rw [List.getLast?_append,highs_last]
    rfl
  rcases west_shape R with ⟨m,hr,hwr⟩ | ⟨p,y,hr⟩
  · rcases west_shape L with ⟨t,_,hwl⟩ | ⟨p,y,hwl⟩
    · have hmem : low x ∈ west L ++ west R := e ▸ List.mem_append_cons_self
      simp [hwl,hwr,highs,List.mem_replicate] at hmem
    · rw [hwr,hwl,List.append_assoc] at e
      have hm := suffix_length p q y x m (n+1) (by simpa using e)
      simpa [hm] using hr
  · rw [← e,hr,List.getLast?_append] at last
    simp [List.getLast?_append] at last

/-- r counts the remaining low letters after the current least low j.
h counts the high letters following that least low in an extremal word. -/
inductive Extreme (h : Nat) : Nat → Nat → Word → Prop where
  | one (j : Nat) : Extreme h j 0 (low j :: highs h)
  | step {j r : Nat} {L R : Word} :
      Extreme h (j+1) r (west L ++ west R) →
      Extreme h j (r+1) (high :: (L ++ low j :: R))

theorem extreme_suffix {n j r : Nat} {w : Word} (hw : Extreme (n+1) j r w) :
    ∃ q, w = q ++ low j :: highs (n+1) := by
  induction hw with
  | one j => exact ⟨[],rfl⟩
  | @step j r L R child ih =>
    obtain ⟨q,e⟩ := ih
    exact ⟨high::L,by simp [right_input e]⟩

theorem append_high {n j r : Nat} {w : Word} (hw : Extreme (n+1) j r w) :
    Extreme (n+2) j r (w ++ [high]) := by
  induction hw with
  | one j =>
    simpa only [highs_succ (n+1),List.cons_append] using Extreme.one (h:=n+2) j
  | @step j r L R child ih =>
    obtain ⟨q,e⟩ := extreme_suffix child
    have hr := right_input e
    subst R
    have h := Extreme.step (h:=n+2) (j:=j) (r:=r) (L := L) (R := highs (n+2))
      (by
        simp only [west_highs] at ih ⊢
        simpa only [highs_succ (n+1),List.append_assoc] using ih)
    simpa only [highs_succ (n+1),List.cons_append,List.append_assoc] using h

theorem delete_high {n j r : Nat} {v : Word} (hv : Extreme (n+2) j r v) :
    ∃ w, v = w ++ [high] ∧ Extreme (n+1) j r w := by
  induction hv with
  | one j =>
    exact ⟨low j :: highs (n+1), by simp only [highs_succ (n+1),List.cons_append], Extreme.one (h:=n+1) j⟩
  | @step j r L R child ih =>
    obtain ⟨q,e⟩ := extreme_suffix child
    have hr := right_input e
    subst R
    obtain ⟨w,he,hw⟩ := ih
    have heq : west L ++ highs (n+1) = w := by
      apply List.append_cancel_right (bs := [high])
      simp only [west_highs] at he
      simpa only [highs_succ (n+1),List.append_assoc] using he
    have ch : Extreme (n+1) (j+1) r (west L ++ west (highs (n+1))) := by
      simpa [west_highs,heq] using hw
    exact ⟨high :: (L ++ low j :: highs (n+1)),by simp only [highs_succ (n+1),List.cons_append,List.append_assoc],Extreme.step ch⟩

theorem trailing_high_iff {n j r : Nat} {w : Word} :
    Extreme (n+2) j r (w ++ [high]) ↔ Extreme (n+1) j r w := by
  constructor
  · intro h
    obtain ⟨v,e,hv⟩ := delete_high h
    have : w = v := List.append_cancel_right e
    simpa [this] using hv
  · exact append_high

#print axioms trailing_high_iff
end Prometheus.ExtremalStack
