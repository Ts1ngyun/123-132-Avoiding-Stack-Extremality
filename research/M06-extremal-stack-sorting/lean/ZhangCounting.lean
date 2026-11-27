import MaximalWitness
namespace Prometheus.ExtremalStack
open Letter

/-- Enumerate each ordinary permutation exactly once by successively inserting
a final value and standardizing the previous entries. -/
def permutations : Nat → List Word
  | 0 => [[]]
  | N+1 => (List.range (N+1)).flatMap (fun v => (permutations N).map (insertLast v))

theorem ordinary_undo {N : Nat} {z : Word} (p : Ordinary (N+1) z) :
    ∃v w,v≤N ∧ z=insertLast v w ∧ Ordinary N w := by
  cases h : z.getLast? with
  | none =>
    have he := List.getLast?_eq_none_iff.mp h
    have pl:=p.length_eq
    simp [he,descent] at pl
  | some a =>
    obtain ⟨B,be⟩:=List.getLast?_eq_some_iff.mp h
    have mem : a∈descent (N+1) := p.mem_iff.mp (by simp [be])
    cases a with
    | high => exact False.elim ((no_high_descent _) mem)
    | low v =>
      have small := mem_descent.mp mem
      have ne : low v∉B := by
        intro yes
        have cnt:=List.count_pos_iff.mpr yes
        have total:=p.count_eq (low v)
        simp [be,List.count_append,descent_count,small] at total;omega
      have undo : (B.map (lowerAt v)).map (bump v)=B := by
        rw [List.map_map]
        have e : B.map (bump v ∘ lowerAt v)=B.map id := by
          apply List.map_inj_left.mpr;intro a ha
          exact bump_lower (fun ea => ne (ea ▸ ha))
        simpa using e
      have eq : z=insertLast v (B.map (lowerAt v)) := by simp [insertLast,be,undo]
      exact ⟨v,_,by omega,eq,(ordinary_insert_iff (by omega)).mp (eq ▸ p)⟩

theorem permutations_complete {N : Nat} {w : Word} : w∈permutations N ↔ Ordinary N w := by
  induction N generalizing w with
  | zero => simp [permutations,Ordinary,descent]
  | succ N ih =>
    constructor
    · intro h
      obtain ⟨v,mem,ins⟩:=List.mem_flatMap.mp h
      obtain ⟨u,valid,rfl⟩:=List.mem_map.mp ins
      exact (ordinary_insert_iff (by have :=List.mem_range.mp mem;omega)).mpr (ih.mp valid)
    · intro p
      obtain ⟨v,u,below,rfl,perm⟩:=ordinary_undo p
      exact List.mem_flatMap.mpr ⟨v,List.mem_range.mpr (by omega),List.mem_map_of_mem (ih.mpr perm)⟩

theorem permutations_nodup (N : Nat) : (permutations N).Nodup := by
  induction N with
  | zero => simp [permutations]
  | succ N ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro v _
      apply List.pairwise_map.mpr
      exact ih.imp (fun ne eq => ne (insert_injective eq).2)
    · apply List.nodup_range.imp
      intro u v ne x hx y hy eq
      obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩:=List.mem_map.mp hy
      exact ne (insert_injective eq).1

noncomputable section
open Classical

/-- The definition in Zhang's paper for ordinary permutations, using exact
first entrance into an actual cycle at the maximal time. -/
def minimalList (N : Nat) : List Word := (permutations N).filter
  (fun w => decide (FirstPeriodicAt (2*((N-1)/2)) w))

theorem minimalList_spec {N : Nat} {w : Word} :
    w∈minimalList N ↔ Ordinary N w ∧ FirstPeriodicAt (2*((N-1)/2)) w := by
  simp [minimalList,permutations_complete]

theorem minimalList_nodup (N : Nat) : (minimalList N).Nodup :=
  (permutations_nodup N).filter _

def accepted (n r : Nat) (ws : List Word) : List Word := ws.filter (fun w => decide (RawMaximal n r w))

theorem minimal_accepted {n r : Nat} (parity : n≤1) :
    minimalList (Size n r)=accepted n r (permutations (Size n r)) := by
  have tgt : 2*((Size n r-1)/2)=2*(r+1) := by simp [Size];omega
  unfold minimalList accepted
  apply List.filter_congr
  intro x h
  have ord:=permutations_complete.mp h
  simp [RawMaximal,ord,raw_maximum_is_cyclic parity ord,tgt]

theorem lifted_iff {n r v : Nat} {w : Word} (val : v≤Size n r) :
    RawMaximal (n+1) r (insertLast v w) ↔ r<v ∧ RawMaximal n r w := by
  by_cases ge : r<v
  · simp [ge,raw_append_iff ⟨ge,val⟩]
  · simp only [ge,false_and,iff_false]
    intro h
    obtain ⟨u,z,gt,_,eq,_⟩:=raw_delete h
    obtain ⟨uv,_⟩:=insert_injective eq
    omega

theorem accepted_insert (n r v : Nat) (ws : List Word) (bound : v≤Size n r) :
    accepted (n+1) r (ws.map (insertLast v))=
      if r<v then (accepted n r ws).map (insertLast v) else [] := by
  induction ws with
  | nil => simp [accepted]
  | cons w ws ih =>
    by_cases m : RawMaximal n r w <;> by_cases t : r<v <;>
      simp [accepted,List.filter_cons,lifted_iff bound,m,t] at ih ⊢ <;> exact ih

theorem accepted_family (n r : Nat) (ws : List Word) (vs : List Nat) (ok : ∀v∈vs,v≤Size n r) :
    (accepted (n+1) r (vs.flatMap (fun v => ws.map (insertLast v)))).length=
      (vs.filter (fun v => decide (r<v))).length*(accepted n r ws).length := by
  induction vs with
  | nil => simp [accepted]
  | cons v vs ih =>
    have rest:=ih (fun u hu => ok u (by simp [hu]))
    have dup : ∀a b,accepted (n+1) r (a++b)=accepted (n+1) r a++accepted (n+1) r b :=
      fun a b => List.filter_append a b
    rw [List.flatMap_cons,dup,List.length_append,accepted_insert n r v ws (ok _ (by simp)),rest]
    by_cases less : r<v <;> simp [List.filter_cons,less,Nat.succ_mul,Nat.add_mul,Nat.add_comm]

theorem count_choices {r N : Nat} (hi : r≤N) :
    ((List.range (N+1)).filter (fun v => decide (r<v))).length=N-r := by
  have decomp : N+1=(r+1)+(N-r) := by omega
  rw [decomp,List.range_add,List.filter_append]
  have dis : (List.range (r+1)).filter (fun v=>decide (r<v))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx;have :=List.mem_range.mp hx;simp;omega
  let all : List Nat := (List.range (N-r)).map ((r+1)+·)
  have every : all.filter (fun v=>decide (r<v))=all := by
    apply List.filter_eq_self.mpr
    intro x hx;dsimp [all] at hx;obtain ⟨t,_,rfl⟩:=List.mem_map.mp hx;simp;omega
  rw [dis,every];simp [all]

theorem count_extension (n r : Nat) :
    (accepted (n+1) r (permutations (Size (n+1) r))).length=
      (Size n r-r)*(accepted n r (permutations (Size n r))).length := by
  rw [show Size (n+1) r=Size n r+1 by simp [Size];omega,permutations,accepted_family]
  · rw [count_choices (by simp [Size];omega)]
  · intro v hv;have :=List.mem_range.mp hv;omega

theorem zhang_large (r : Nat) :
    (minimalList (2*(r+2))).length=(r+3)*(minimalList (2*(r+2)-1)).length := by
  have e := count_extension 0 r
  have a : Size 0 r=2*(r+2)-1 := by simp [Size];omega
  have b : Size 1 r=2*(r+2) := by simp [Size];omega
  rw [←a,←b,minimal_accepted (by omega : 1≤1),minimal_accepted (by omega : 0≤1)]
  simpa [show Size 0 r-r=r+3 by simp [Size];omega] using e

theorem zhang_base : (minimalList 2).length=2*(minimalList 1).length := by
  let a : Word := [low 0]
  let b : Word := [low 1,low 0]
  let c : Word := [low 0,low 1]
  have enum1 : permutations 1=[a] := by decide
  have enum2 : permutations 2=[b,c] := by decide
  have fa : FirstPeriodicAt 0 a := by
    exact ⟨⟨1,by decide,by decide⟩,by intro t ht;omega⟩
  have fb : FirstPeriodicAt 0 b := by
    exact ⟨⟨2,by decide,by decide⟩,by intro t ht;omega⟩
  have fc : FirstPeriodicAt 0 c := by
    exact ⟨⟨2,by decide,by decide⟩,by intro t ht;omega⟩
  simp [minimalList,enum1,enum2,fa,fb,fc]

/-- Zhang, Enumerative Combinatorics and Applications 5 (2025), Conjecture 4.4. -/
theorem zhang_conjecture_4_4 (m : Nat) (hm : 0<m) :
    (minimalList (2*m)).length=(m+1)*(minimalList (2*m-1)).length := by
  cases m with
  | zero => omega
  | succ m => cases m with
    | zero => exact zhang_base
    | succ r => exact zhang_large r

#print axioms permutations_complete
#print axioms permutations_nodup
#print axioms zhang_conjecture_4_4
end
end Prometheus.ExtremalStack
