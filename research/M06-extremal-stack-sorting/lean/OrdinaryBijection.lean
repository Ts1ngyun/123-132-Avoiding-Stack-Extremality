import MaximalBijection
namespace Prometheus.ExtremalStack
open Letter

/-- A permutation of finite ranks 0,...,N-1, in an arbitrary order. -/
def Ordinary (N : Nat) (w : Word) : Prop := w.Perm (descent N)

theorem mem_descent {N i : Nat} : low i∈descent N ↔ i<N := by
  induction N with
  | zero => simp [descent]
  | succ N ih => simp [descent,ih];omega

theorem no_high_descent (N : Nat) : high∉descent N := by
  induction N with
  | zero => simp [descent]
  | succ N ih => simp [descent,ih]

theorem descent_count (N i : Nat) : (descent N).count (low i) = if i<N then 1 else 0 := by
  induction N with
  | zero => simp [descent]
  | succ N ih =>
    by_cases e : i=N
    · subst i;simp [descent,List.count_cons,ih]
    · by_cases t : i<N
      · simp [descent,List.count_cons,ih,e,Ne.symm e,t,show i<N+1 by omega]
      · simp [descent,List.count_cons,ih,e,Ne.symm e,t,show ¬i<N+1 by omega]

theorem descent_lows (N : Nat) : (descent N).countP isLow=N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [descent,isLow,List.countP_cons,ih]

theorem descent_clip_first (r : Nat) : (descent (r+1)).map (clip r)=descent (r+1) := by
  have eq:(descent (r+1)).map (clip r)=(descent (r+1)).map id := by
    apply List.map_inj_left.mpr
    intro a ha
    cases a with
    | high => rfl
    | low i => simp [clip,show i≤r by have :=mem_descent.mp ha;omega]
  simpa using eq

theorem clip_alphabet (r s : Nat) :
    (descent ((r+1)+s)).map (clip r)=highs s++descent (r+1) := by
  induction s with
  | zero => simpa [highs] using descent_clip_first r
  | succ s ih =>
    simp [descent,clip,show ¬r+1+s≤r by omega,ih,show highs (s+1)=high::highs s from rfl]

theorem ordinary_projection {r s : Nat} {w : Word} (p : Ordinary (r+1+s) w) :
    Bag 0 (r+1) s (w.map (clip r)) := by
  have pp:=List.Perm.map (clip r) p
  rw [clip_alphabet] at pp
  constructor
  · rw [List.Perm.countP_eq isLow pp,List.countP_append,descent_lows]
    simp [highs,isLow]
  · rw [pp.count_eq,List.count_append,List.count_eq_zero.mpr (no_high_descent _)]
    simp [highs]
  · intro z;rw [pp.count_eq,List.count_append,descent_count,List.count_eq_zero.mpr (by simp [highs])];simp

def bump (v : Nat) : Letter → Letter
  | high => high
  | low i => low (if i<v then i else i+1)

def lowerAt (v : Nat) : Letter → Letter
  | high => high
  | low i => low (if i<v then i else i-1)

theorem lower_bump (v : Nat) (a : Letter) : lowerAt v (bump v a)=a := by
  cases a with
  | high => rfl
  | low i =>
    by_cases h : i<v
    · simp [lowerAt,bump,h]
    · simp [lowerAt,bump,h,show ¬i+1<v by omega]

theorem bump_lower {v : Nat} {a : Letter} (ne : a≠low v) : bump v (lowerAt v a)=a := by
  cases a with
  | high => rfl
  | low i =>
    by_cases h : i<v
    · simp [lowerAt,bump,h]
    · have less : ¬i-1<v := by simp at ne;omega
      have pos : 0<i := by simp at ne;omega
      simp [lowerAt,bump,h,less,show i-1+1=i by omega]

def insertLast (v : Nat) (w : Word) : Word := w.map (bump v)++[low v]

theorem bump_alphabet {N v : Nat} (bound : v≤N) : Ordinary (N+1) (insertLast v (descent N)) := by
  induction N with
  | zero =>
    have e : v=0 := by omega
    subst v;exact .refl _
  | succ N ih =>
    by_cases top : v=N+1
    · subst v
      have noChange : (descent (N+1)).map (bump (N+1))=descent (N+1) := by
        have e : (descent (N+1)).map (bump (N+1))=(descent (N+1)).map id := by
          apply List.map_inj_left.mpr
          intro x hx;cases x with
          | high => rfl
          | low i => simp [bump,mem_descent.mp hx]
        simpa using e
      change ((descent (N+1)).map (bump (N+1))++[low (N+1)]).Perm (low (N+1)::descent (N+1))
      rw [noChange]
      simpa only [List.append_nil] using (List.perm_middle (l₁:=descent (N+1)) (l₂:=[]) (a:=low (N+1)))
    · have sm := ih (by omega)
      have nv : ¬N<v := by omega
      simpa only [Ordinary,insertLast,descent,List.map_cons,bump,if_neg nv,List.cons_append]
        using (List.Perm.cons (low (N+1)) sm)

theorem ordinary_insert_iff {N v : Nat} {w : Word} (bound : v≤N) :
    Ordinary (N+1) (insertLast v w) ↔ Ordinary N w := by
  have model:=bump_alphabet bound
  constructor
  · intro p
    have a:=p.trans model.symm
    have cancel : (w.map (bump v)).Perm ((descent N).map (bump v)) := by
      apply List.perm_iff_count.mpr
      intro x
      have c:=a.count_eq x
      simp [insertLast,List.count_append] at c;omega
    have lowered:=List.Perm.map (lowerAt v) cancel
    simpa [List.map_map,Function.comp_def,lower_bump] using lowered
  · intro p
    exact ((List.Perm.map (bump v) p).append_right [low v]).trans model

theorem clip_bump {r v : Nat} (lt : r<v) (x : Letter) : clip r (bump v x)=clip r x := by
  cases x with
  | high => rfl
  | low i =>
    by_cases h : i<v
    · simp [clip,bump,h]
    · simp [clip,bump,h,show ¬i≤r by omega,show ¬i+1≤r by omega]

theorem insert_clip {r v : Nat} {w : Word} (lt : r<v) :
    (insertLast v w).map (clip r)=w.map (clip r)++[high] := by
  simp only [insertLast,List.map_append,List.map_map,List.map_cons,List.map_nil]
  have cc : clip r (low v)=high := by simp [clip,Nat.not_le.mpr lt]
  rw [cc];congr 1;exact List.map_inj_left.mpr (fun a _ => clip_bump lt a)

def Size (n r : Nat) := (r+1)+(n+2+r)

def RawMaximal (n r : Nat) (w : Word) : Prop := Ordinary (Size n r) w ∧ RawMaximum r w

theorem raw_project {n r : Nat} {w : Word} (p : Ordinary (Size n r) w) :
    RawMaximal n r w ↔ MaximalWord n r (w.map (clip r)) := by
  have b:=ordinary_projection p
  simp only [RawMaximal,MaximalWord,InDomain,p,true_and,b,maximum_factor]

theorem raw_append_iff {n r v : Nat} {w : Word} (inRange : r<v ∧ v≤Size n r) :
    RawMaximal (n+1) r (insertLast v w) ↔ RawMaximal n r w := by
  have se : Size (n+1) r=Size n r+1 := by simp [Size];omega
  have pchange : Ordinary (Size (n+1) r) (insertLast v w) ↔ Ordinary (Size n r) w :=
    se ▸ ordinary_insert_iff inRange.2
  by_cases p : Ordinary (Size n r) w
  · rw [raw_project (pchange.mpr p),raw_project p,insert_clip inRange.1,maximal_append_iff]
  · have no : ¬ Ordinary (Size (n+1) r) (insertLast v w) := fun h => p (pchange.mp h)
    simp [RawMaximal,p,no]

theorem insert_injective {v u : Nat} {w z : Word} (e : insertLast v w=insertLast u z) :
    v=u ∧ w=z := by
  have last:=congrArg List.getLast? e
  simp [insertLast] at last
  subst u
  have same := List.append_cancel_right e
  have lower:=congrArg (List.map (lowerAt v)) same
  exact ⟨rfl,by simpa [List.map_map,Function.comp_def,lower_bump] using lower⟩

theorem raw_delete {n r : Nat} {z : Word} (h : RawMaximal (n+1) r z) :
    ∃v w, r<v ∧ v≤Size n r ∧ z=insertLast v w ∧ RawMaximal n r w := by
  have q:=(raw_project h.1).mp h
  obtain ⟨P,eq,_⟩:=maximal_delete q
  have last : (z.map (clip r)).getLast?=some high := by simp [eq]
  cases hz : z.getLast? with
  | none =>
    have nil := List.getLast?_eq_none_iff.mp hz
    simp [nil] at last
  | some a =>
    obtain ⟨B,BE⟩:=List.getLast?_eq_some_iff.mp hz
    have mem : a∈descent (Size (n+1) r) := h.1.mem_iff.mp (by simp [BE])
    cases a with
    | high => exact False.elim ((no_high_descent _) mem)
    | low v =>
      have high := mem_descent.mp mem
      have cuts : r<v := by
        by_cases small : v≤r
        · simp [BE,clip,small] at last
        · omega
      have upper : v≤Size n r := by simp [Size] at high ⊢;omega
      have ne : low v∉B := by
        intro yes
        have p:=List.count_pos_iff.mpr yes
        have c:=h.1.count_eq (low v)
        rw [BE,List.count_append,descent_count] at c
        simp [high] at c;omega
      have ideal : (B.map (lowerAt v)).map (bump v)=B := by
        rw [List.map_map]
        have e : B.map (bump v ∘ lowerAt v)=B.map id := by
          apply List.map_inj_left.mpr
          intro a ha
          exact bump_lower (fun ea => ne (ea ▸ ha))
        simpa using e
      have e : z=insertLast v (B.map (lowerAt v)) := by simp [insertLast,BE,ideal]
      exact ⟨v,_,cuts,upper,e,(raw_append_iff ⟨cuts,upper⟩).mp (e ▸ h)⟩

#print axioms raw_append_iff
#print axioms raw_delete
#print axioms insert_injective
end Prometheus.ExtremalStack
