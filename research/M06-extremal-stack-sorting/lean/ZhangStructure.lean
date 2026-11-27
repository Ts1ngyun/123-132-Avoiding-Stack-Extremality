import ZhangCounting
namespace Prometheus.ExtremalStack
open Letter

def LargeRank (cutoff : Nat) (a : Letter) : Prop := ∃z,a=low z ∧ cutoff≤z

theorem putative_high {r N : Nat} {w : Word} (p : Ordinary N w) {x : Letter} (m : x∈w)
    (h : clip r x=high) : LargeRank (r+1) x := by
  cases x with
  | high => exact False.elim (no_high_descent _ (p.mem_iff.mp m))
  | low i =>
    have ge:= above_clip h
    exact ⟨i,rfl,ge⟩

theorem raw_extremal_suffix {n r : Nat} {w : Word} (m : RawMaximal n r w) :
    ∃P Q,w=P++low 0::Q ∧ Q.length=n+2 ∧ ∀x∈Q,LargeRank (r+1) x := by
  have collapsed := (raw_project m.1).mp m
  obtain ⟨T,eq⟩ := maximal_suffix collapsed
  obtain ⟨P,R,eqw,_,eqR⟩:=List.map_eq_append_iff.mp eq
  cases R with
  | nil => simp at eqR
  | cons z Q =>
    obtain ⟨head,tail⟩:= List.cons.inj eqR
    have h0 := recover_low head
    have size:=congrArg List.length tail
    refine ⟨P,Q,by simpa [h0] using eqw,by simpa [highs] using size,?_⟩
    intro y hy
    have clipH:=List.mem_map_of_mem (f:=clip r) hy
    rw [tail] at clipH
    exact putative_high m.1 (by rw [eqw];simp [hy]) (List.mem_replicate.mp clipH).2

theorem raw_extremal_head {n r : Nat} {w : Word} (m : RawMaximal n (r+1) w) :
    ∃a V,w=a::V ∧ LargeRank (r+2) a := by
  have head:=maximal_head ((raw_project m.1).mp m)
  cases w with
  | nil => simp at head
  | cons a V => exact ⟨a,V,rfl,putative_high m.1 (by simp) (by simpa using head)⟩

/-- Zhang's three structural conditions, for every meaningful length from five.
Ranks here are 0,...,N-1, so the least symbol is low 0. -/
theorem zhang_conjecture_4_3 {N : Nat} {w : Word} (atleast : 5≤N) (m : w∈minimalList N) :
    (∃a V,w=a::V ∧ LargeRank ((N-1)/2) a) ∧
    (∃P Q,w=P++low 0::Q ∧ Q.length=(if N%2=1 then 2 else 3) ∧
       ∀x∈Q,LargeRank ((N-1)/2) x) := by
  let n:=1-(N%2)
  let r:=(N-3)/2
  have sz : Size n r=N := by simp [Size,n,r];omega
  have small : n≤1 := by dsimp [n];omega
  have cut : r+1=(N-1)/2 := by dsimp [r];omega
  have on : 0<r := by dsimp [r];omega
  obtain ⟨ord,t⟩:=minimalList_spec.mp m
  have ord' : Ordinary (Size n r) w:=sz.symm ▸ ord
  have max : RawMaximal n r w := ⟨ord',(raw_maximum_is_cyclic small ord').mpr (by rwa [cut])⟩
  have tail := raw_extremal_suffix max
  have pos : n+2=(if N%2=1 then 2 else 3) := by dsimp [n];split <;> omega
  rw [cut,pos] at tail
  refine ⟨?_,tail⟩
  obtain ⟨s,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  have hd := raw_extremal_head (eq ▸ max)
  rwa [show s+2=(N-1)/2 by omega] at hd

theorem small_head_exceptions :
    ([low 0,low 1,low 2] : Word)∈minimalList 3 ∧
    ([low 0,low 1,low 2,low 3] : Word)∈minimalList 4 := by
  have oddP : Ordinary (Size 0 0) [low 0,low 1,low 2] := permutations_complete.mp (by decide)
  have evenP : Ordinary (Size 1 0) [low 0,low 1,low 2,low 3] := permutations_complete.mp (by decide)
  have x : Extreme 2 0 0 ([low 0,low 1,low 2].map (clip 0)) := Extreme.one 0
  have y : Extreme 3 0 0 ([low 0,low 1,low 2,low 3].map (clip 0)) := Extreme.one 0
  have a := (raw_maximum_is_cyclic (by decide) oddP).mp (maximum_factor.mpr ((maximum_language (ordinary_projection oddP)).mpr x))
  have b := (raw_maximum_is_cyclic (by decide) evenP).mp (maximum_factor.mpr ((maximum_language (ordinary_projection evenP)).mpr y))
  exact ⟨minimalList_spec.mpr ⟨oddP,a⟩,minimalList_spec.mpr ⟨evenP,b⟩⟩

#print axioms zhang_conjecture_4_3
#print axioms small_head_exceptions
end Prometheus.ExtremalStack
