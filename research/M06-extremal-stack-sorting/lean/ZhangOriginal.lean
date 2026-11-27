import ClassicalGuardAudit
import ZhangStructure

/-! Zhang's original map tests the entire proposed stack for classical subsequences.
    Ranks in Word are zero-based. The statement of 4.3 below uses the paper's
    one-based values and its convention that position indices are taken modulo N. -/
namespace Prometheus.ExtremalStack.ZhangOriginal
open Letter

private def triple (a b c : Letter) : Prop :=
  (Above a b=true ∧ Above b c=true) ∨ (Above a c=true ∧ Above c b=true)

private instance (a b c : Letter) : Decidable (triple a b c) := by
  unfold triple
  infer_instance

private instance (s : Word) : Decidable (AvoidClassical s) :=
  decidable_of_iff (¬ ∃a∈s, ∃b∈s, ∃c∈s, [a,b,c].Sublist s ∧ triple a b c) (by
    constructor
    · intro ok ⟨a,b,c,sub,pat⟩
      exact ok ⟨a,sub.subset (by simp),b,sub.subset (by simp),c,sub.subset (by simp),sub,pat⟩
    · intro ok ⟨a,_,b,_,c,_,sub,pat⟩
      exact ok ⟨a,b,c,sub,pat⟩)

def trim (x : Letter) : Word → Word × Word
  | [] => ([],[])
  | b::s =>
    if AvoidClassical (x::b::s) then ([],b::s)
    else let (out,rest) := trim x s; (b::out,rest)

def feed : Word → Word → Word × Word
  | [], s => ([],s)
  | x::w, s =>
    let (out,rest) := trim x s
    let (later,final) := feed w (x::rest)
    (out++later,final)

def pass (w : Word) := (feed w []).1 ++ (feed w []).2

private theorem avoid_sublist {s u : Word} (ok : AvoidClassical s) (sub : u.Sublist s) :
    AvoidClassical u := by
  rintro ⟨a,b,c,pat,ord⟩
  exact ok ⟨a,b,c,pat.trans sub,ord⟩

private theorem legal_short (s : Word) (short : s.length<3) : AvoidClassical s := by
  rintro ⟨a,b,c,sub,_⟩
  have len:=sub.length_le
  simp at len
  omega

private theorem trim_agrees (x : Letter) (s : Word) (ok : AvoidClassical s) (nd : s.Nodup) :
    trim x s=trimAt 2 x s ∧ AvoidClassical (x::(trimAt 2 x s).2) := by
  induction s with
  | nil => exact ⟨rfl,legal_short _ (by simp [trimAt])⟩
  | cons b s ih =>
    have legal := legal_push_iff x _ ok nd
    by_cases h : AvoidClassical (x::b::s)
    · have small := legal.mp h
      simp [trim,trimAt,h,Nat.not_le.mpr small]
    · have large : 2≤countAbove x (b::s) := by
        have := mt legal.mpr h
        omega
      obtain ⟨eq,st⟩:=ih (avoid_sublist ok (List.sublist_cons_self ..)) (List.nodup_cons.mp nd).2
      simp [trim,trimAt,h,large,eq,st]

private theorem feed_agrees (w s : Word) (ok : AvoidClassical s) (nd : (w++s).Nodup) :
    feed w s=process 2 w s := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    have div := trimAt_split 2 x s
    let rest := (trimAt 2 x s).2
    have sub : rest.Sublist s := div ▸ List.sublist_append_right _ _
    have stackND := nd.sublist (List.sublist_append_right (x::w) s)
    obtain ⟨eq,st⟩ := trim_agrees x s ok stackND
    have smallND := nd.sublist (sub.append_left (x::w))
    have nextND : (w++x::rest).Nodup :=
      (List.perm_middle (l₁:=w) (l₂:=rest) (a:=x)).nodup_iff.mpr smallND
    simp only [feed,process,eq,ih _ st nextND]

theorem pass_agrees {w : Word} (nd : w.Nodup) : pass w=machine 2 w := by
  simp only [pass,machine,feed_agrees w [] (legal_short _ (by decide)) (by simpa using nd)]

private theorem ordinary_nodup {N : Nat} {w : Word} (p : Ordinary N w) : w.Nodup := by
  apply p.nodup_iff.mpr
  clear p w
  induction N with
  | zero => exact List.nodup_nil
  | succ n ih => exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl n (mem_descent.mp h),ih⟩

def run : Nat → Word → Word
  | 0,w => w
  | t+1,w => run t (pass w)

theorem run_agrees (t : Nat) {w : Word} (nd : w.Nodup) : run t w=iterateMachine t w := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih => simp only [run,iterateMachine,pass_agrees nd,ih ((machine_perm 2 w).nodup_iff.mpr nd)]

def Cyclic (w : Word) := ∃t, 0<t ∧ run t w=w
def FirstAt (t : Nat) (w : Word) := Cyclic (run t w) ∧ ∀s<t, ¬Cyclic (run s w)

/-- Zhang defines minimal sorting by equality between the order of the singleton
    and the order of the full symmetric group. At the singleton's first entrance
    time every other input must therefore already be on a cycle. -/
def MinimallySorted (N : Nat) (w : Word) : Prop :=
  Ordinary N w ∧ ∃t, FirstAt t w ∧ ∀v, Ordinary N v → Cyclic (run t v)

private theorem cyclic_iff {w : Word} (nd : w.Nodup) : Cyclic w ↔ Periodic w := by
  simp only [Cyclic,Periodic,run_agrees _ nd]

private theorem cyclic_run {N : Nat} {w : Word} (p : Ordinary N w) (t : Nat) :
    Cyclic (run t w) ↔ Periodic (iterateMachine t w) := by
  rw [run_agrees _ (ordinary_nodup p)]
  exact cyclic_iff (ordinary_nodup ((iterate_perm _ w).trans p))

private theorem first_iff {N : Nat} {w : Word} (p : Ordinary N w) (t : Nat) :
    FirstAt t w ↔ FirstPeriodicAt t w := by
  simp only [FirstAt,FirstPeriodicAt,cyclic_run p]

private theorem short_periodic {N : Nat} (pos : 0<N) (short : N≤2) {w : Word}
    (p : Ordinary N w) : Periodic w := by
  have h:=permutations_complete.mpr p
  have casesN : N=1 ∨ N=2 := by omega
  rcases casesN with rfl|rfl
  · have e : permutations 1=[[low 0]] := by decide
    simp [e] at h
    exact h ▸ ⟨1,by decide,by decide⟩
  · have e : permutations 2=[[low 1,low 0],[low 0,low 1]] := by decide
    simp [e] at h
    rcases h with rfl|rfl <;> exact ⟨2,by decide,by decide⟩

private theorem worst_order {N : Nat} (pos : 0<N) :
    (∀v, Ordinary N v → Periodic (iterateMachine (2*((N-1)/2)) v)) ∧
    ∃v, Ordinary N v ∧ FirstPeriodicAt (2*((N-1)/2)) v := by
  by_cases small : N≤2
  · rw [show 2*((N-1)/2)=0 by omega]
    have idp := short_periodic pos small (List.Perm.refl (descent N))
    exact ⟨fun _ p => short_periodic pos small p,descent N,List.Perm.refl _,idp,
      fun s hs => False.elim (Nat.not_lt_zero _ hs)⟩
  · let n:=1-N%2
    let r:=(N-3)/2
    have size : Size n r=N := by simp [Size,n,r];omega
    have time : (N-1)/2=r+1 := by dsimp [r];omega
    simpa only [size,←time] using exact_worst_time n r (by dsimp [n];omega)

theorem minimally_sorted_iff {N : Nat} (pos : 0<N) (w : Word) :
    MinimallySorted N w ↔ w∈minimalList N := by
  obtain ⟨all,ex⟩:=worst_order pos
  rw [minimalList_spec]
  constructor
  · rintro ⟨p,t,first,every⟩
    have f:=(first_iff p t).mp first
    obtain ⟨v,pv,vfirst⟩:=ex
    have time : t=2*((N-1)/2) := by
      apply Nat.le_antisymm
      · exact Nat.le_of_not_gt (fun h => f.2 _ h (all w p))
      · exact Nat.le_of_not_gt (fun h => vfirst.2 _ h ((cyclic_run pv t).mp (every v pv)))
    exact ⟨p,time ▸ f⟩
  · rintro ⟨p,f⟩
    exact ⟨p,_,(first_iff p _).mpr f,fun v pv => (cyclic_run pv _).mpr (all v pv)⟩

noncomputable section
open Classical

def maximizers (N : Nat) := (permutations N).filter (fun w => decide (MinimallySorted N w))

theorem maximizers_eq {N : Nat} (pos : 0<N) : maximizers N=minimalList N := by
  unfold maximizers minimalList
  apply List.filter_congr
  intro w member
  have p:=permutations_complete.mp member
  simp only [minimally_sorted_iff pos,minimalList_spec,p,true_and]

theorem count_even (m : Nat) (pos : 0<m) :
    (maximizers (2*m)).length=(m+1)*(maximizers (2*m-1)).length := by
  rw [maximizers_eq (by omega),maximizers_eq (by omega)]
  exact zhang_conjecture_4_4 _ pos
end

private theorem short_extreme {N : Nat} (pos : 0<N) (short : N≤2) (w : Word) :
    MinimallySorted N w ↔ Ordinary N w := by
  rw [minimally_sorted_iff pos,minimalList_spec,show 2*((N-1)/2)=0 by omega]
  refine ⟨And.left,fun p => ⟨p,short_periodic pos short p,?_⟩⟩
  intro t ht
  omega

private theorem raw_extreme {n r : Nat} (parity : n≤1) (w : Word) :
    MinimallySorted (Size n r) w ↔ RawMaximal n r w := by
  rw [minimally_sorted_iff (by simp [Size];omega),minimalList_spec]
  have time : (Size n r-1)/2=r+1 := by simp [Size];omega
  simp only [time,RawMaximal]
  exact and_congr_right (fun p => (raw_maximum_is_cyclic parity p).symm)

/-- Insertion of the final zero-based rank v into an odd-length permutation.
    The new value is v+1 in the paper's notation. -/
theorem last_rank_iff {m v : Nat} (pos : 0<m) (bound : v<2*m) (w : Word) :
    MinimallySorted (2*m) (insertLast v w) ↔ m≤v+1 ∧ MinimallySorted (2*m-1) w := by
  cases m with
  | zero => omega
  | succ m => cases m with
    | zero =>
      rw [short_extreme (by decide) (by decide),short_extreme (by decide) (by decide)]
      simpa using (ordinary_insert_iff (N:=1) (w:=w) (v:=v) (by omega))
    | succ r =>
      have even : 2*(r+2)=Size 1 r := by simp [Size];omega
      have odd : 2*(r+2)-1=Size 0 r := by simp [Size];omega
      rw [odd,even,raw_extreme (by decide),raw_extreme (by decide)]
      simpa only [show r+2≤v+1 ↔ r<v by omega] using
        lifted_iff (n:=0) (r:=r) (w:=w) (v:=v) (by simp [Size];omega)

/-- Every extremal even permutation occurs once in the last-rank construction.
    Pairwise uniqueness is stated for the pair of rank and odd permutation. -/
theorem last_rank_bijection {m : Nat} (pos : 0<m) (z : Word) :
    MinimallySorted (2*m) z ↔
    ∃ pair : Nat × Word,
      (m≤pair.1+1 ∧ pair.1<2*m ∧ MinimallySorted (2*m-1) pair.2 ∧
        z=insertLast pair.1 pair.2) ∧
      ∀ other : Nat × Word, z=insertLast other.1 other.2 → other=pair := by
  have size : 2*m=(2*m-1)+1 := by omega
  constructor
  · intro max
    obtain ⟨v,w,bd,eq,_⟩:=ordinary_undo (size ▸ max.1)
    have br : v<2*m := by omega
    obtain ⟨rank,old⟩:=(last_rank_iff pos br w).mp (eq ▸ max)
    refine ⟨(v,w),⟨rank,br,old,eq⟩,?_⟩
    rintro ⟨u,y⟩ hy
    obtain ⟨rfl,rfl⟩:=insert_injective (hy.symm.trans eq)
    rfl
  · rintro ⟨⟨v,w⟩,⟨rank,bd,old,rfl⟩,_⟩
    exact (last_rank_iff pos bd w).mpr ⟨rank,old⟩

private theorem prefix_inverse {N v : Nat} {P : Word} (ord : Ordinary (N+1) (P++[low v])) :
    v≤N ∧ Ordinary N (P.map (lowerAt v)) ∧ P=(P.map (lowerAt v)).map (bump v) := by
  obtain ⟨u,w,bd,eq,pw⟩:=ordinary_undo ord
  have last:=congrArg List.getLast? eq
  simp [insertLast] at last
  subst u
  have preEq := List.append_cancel_right (show P++[low v]=w.map (bump v)++[low v] from eq)
  have undo : P.map (lowerAt v)=w := by
    simp [preEq,List.map_map,Function.comp_def,lower_bump]
  exact ⟨bd,undo ▸ pw,undo ▸ preEq⟩

/-- The deleted prefix is standardized in Zhang's sense: it has every rank in
    the smaller range exactly once and all pairwise comparisons are preserved. -/
theorem standardizes_prefix {N v : Nat} {P : Word} (ord : Ordinary (N+1) (P++[low v])) :
    Ordinary N (P.map (lowerAt v)) ∧
    ∀a∈P, ∀b∈P, Above (lowerAt v a) (lowerAt v b)=Above a b := by
  obtain ⟨_,perm,preEq⟩:=prefix_inverse ord
  refine ⟨perm,?_⟩
  intro a ha b hb
  have lift {x : Letter} (hx : x∈P) : ∃y, x=bump v y := by
    rw [preEq] at hx
    obtain ⟨y,_,eq⟩:=List.mem_map.mp hx
    exact ⟨y,eq.symm⟩
  obtain ⟨i,rfl⟩:=lift ha
  obtain ⟨j,rfl⟩:=lift hb
  simp only [lower_bump]
  cases i <;> cases j <;> simp [Above,bump,atMost] <;> split <;> split <;> (try simp) <;> omega

/-- Deleting the last entry of rank v closes the unique gap in the prefix. -/
theorem standardized_prefix_iff {m v : Nat} (pos : 0<m) {P : Word}
    (ord : Ordinary (2*m) (P++[low v])) :
    MinimallySorted (2*m) (P++[low v]) ↔
      m≤v+1 ∧ MinimallySorted (2*m-1) (P.map (lowerAt v)) := by
  have size : 2*m=(2*m-1)+1 := by omega
  obtain ⟨bd,_,preEq⟩:=prefix_inverse (size ▸ ord)
  have inflate : P++[low v]=insertLast v (P.map (lowerAt v)) :=
    congrArg (· ++ [low v]) preEq
  rw [inflate]
  exact last_rank_iff pos (by omega) _

private def oneBased : Letter → Nat
  | low i => i+1
  | high => 0

/-- At signed paper position i, retrieve the one-based value. The default is
    relevant only for empty or nonordinary words outside the statements. -/
def valueAt (w : Word) (i : Int) : Nat :=
  (w[((i-1) % (w.length : Int)).toNat]?).elim 0 oneBased

/-- The parity-dependent clauses of Conjecture 4.3. -/
def Tail43 (N : Nat) (w : Word) : Prop :=
  let large := (N+1)/2
  let n : Int := N
  if N%2=1 then valueAt w (n-2)=1 ∧ large≤valueAt w (n-1) ∧ large≤valueAt w n
  else valueAt w (n-3)=1 ∧ large≤valueAt w (n-2) ∧ large≤valueAt w (n-1) ∧
    large≤valueAt w n

/-- Conjecture 4.3 as printed, with all three clauses. -/
def Structure43 (N : Nat) (w : Word) : Prop :=
  (N+1)/2≤valueAt w 1 ∧ Tail43 N w

private theorem descent_length (N : Nat) : (descent N).length=N := by
  induction N with
  | zero => rfl
  | succ n ih => simp [descent,ih]

private theorem in_range (w : Word) {i : Nat} (valid : i<w.length) :
    valueAt w ((i: Int)+1) = oneBased w[i] := by
  simp [valueAt,Int.emod_eq_of_lt (by omega : 0≤(i:Int)) (by omega : (i:Int)<w.length),
    List.getElem?_eq_getElem valid]

private theorem large_value {N : Nat} {a : Letter} (h : LargeRank ((N-1)/2) a) (pos : 0<N) :
    (N+1)/2≤oneBased a := by
  obtain ⟨z,rfl,ge⟩:=h
  simp [oneBased]
  omega

/-- The parity-dependent clauses already hold from size three. -/
theorem tail_from_three {N : Nat} {w : Word} (big : 3≤N) (max : MinimallySorted N w) :
    Tail43 N w := by
  have len : w.length=N := max.1.length_eq.trans (descent_length N)
  let n:=1-N%2
  let r:=(N-3)/2
  have size : Size n r=N := by simp [Size,n,r];omega
  have parity : n≤1 := by dsimp [n];omega
  have raw : RawMaximal n r w := (raw_extreme parity w).mp (size ▸ max)
  obtain ⟨P,Q,tail,ql,all⟩ := raw_extremal_suffix raw
  have cut : r+1=(N-1)/2 := by dsimp [r];omega
  have tailSize : n+2=(if N%2=1 then 2 else 3) := by dsimp [n];split <;> omega
  rw [cut] at all
  rw [tailSize] at ql
  have bounds := congrArg List.length tail
  simp [len] at bounds
  have one : valueAt w ((P.length:Int)+1)=1 := by
    rw [tail,in_range _ (by simp)]
    simp [oneBased]
  have suffix (j : Nat) (hj : j<Q.length) :
      (N+1)/2≤valueAt w (((P.length+1+j:Nat):Int)+1) := by
    rw [tail,in_range _ (by simp;omega)]
    have atJ : (P++low 0::Q)[P.length+1+j]'(by simp;omega)=Q[j] := by
      simp only [List.getElem_append_right (by omega : P.length≤P.length+1+j),
        show P.length+1+j-P.length=j+1 by omega,List.getElem_cons_succ]
    rw [atJ]
    exact large_value (all _ (List.getElem_mem hj)) (by omega)
  unfold Tail43
  dsimp only
  split
  · rename_i odd
    rw [if_pos odd] at ql
    have last1 := suffix 0 (by omega)
    have last2 := suffix 1 (by omega)
    rw [show (N:Int)-2=P.length+1 by omega,show (N:Int)-1=((P.length+1+0:Nat):Int)+1 by omega,
      show (N:Int)=((P.length+1+1:Nat):Int)+1 by omega]
    exact ⟨one,last1,last2⟩
  · rename_i even
    rw [if_neg even] at ql
    have last1 := suffix 0 (by omega)
    have last2 := suffix 1 (by omega)
    have last3 := suffix 2 (by omega)
    rw [show (N:Int)-3=P.length+1 by omega,show (N:Int)-2=((P.length+1+0:Nat):Int)+1 by omega,
      show (N:Int)-1=((P.length+1+1:Nat):Int)+1 by omega,
      show (N:Int)=((P.length+1+2:Nat):Int)+1 by omega]
    exact ⟨one,last1,last2,last3⟩

theorem structure_large {N : Nat} {w : Word} (big : 5≤N) (max : MinimallySorted N w) :
    Structure43 N w := by
  obtain ⟨⟨a,V,head,large⟩,_⟩ :=
    zhang_conjecture_4_3 big ((minimally_sorted_iff (by omega) _).mp max)
  refine ⟨?_,tail_from_three (by omega) max⟩
  rw [head]
  simpa [oneBased,valueAt] using large_value large (by omega)

private instance (N : Nat) (w : Word) : Decidable (Structure43 N w) := by
  unfold Structure43 Tail43
  infer_instance

theorem structure_one {w : Word} (max : MinimallySorted 1 w) : Structure43 1 w := by
  have enum : permutations 1=[[low 0]] := by decide
  have mem:=permutations_complete.mpr max.1
  simp [enum] at mem
  exact mem ▸ (by decide : Structure43 1 [low 0])

theorem structure_two {w : Word} (max : MinimallySorted 2 w) :
    Structure43 2 w ↔ w≠[low 1,low 0] := by
  have enum : permutations 2=[[low 1,low 0],[low 0,low 1]] := by decide
  have mem:=permutations_complete.mpr max.1
  simp [enum] at mem
  rcases mem with rfl|rfl <;> decide

/-- At n=2 the even minimum slot is -1, which represents position one.
    The other value inequalities in the even clause all hold. -/
theorem wrapped_two_counterexample :
    let w : Word := [low 1,low 0]
    MinimallySorted 2 w ∧ valueAt w (-1)=2 ∧ valueAt w 1=2 ∧
      1≤valueAt w 0 ∧ 1≤valueAt w 2 ∧ ¬Structure43 2 w := by
  refine ⟨(short_extreme (by decide) (by decide) _).mpr (List.Perm.refl _),?_⟩
  decide

/-- Every maximizer at sizes three and four has first value one. -/
theorem first_at_three_four {N : Nat} (small : N=3 ∨ N=4) {w : Word}
    (max : MinimallySorted N w) : valueAt w 1=1 := by
  let n:=N-3
  have size : Size n 0=N := by rcases small with rfl|rfl <;> rfl
  have parity : n≤1 := by dsimp [n];omega
  have raw: RawMaximal n 0 w := (raw_extreme parity w).mp (size ▸ max)
  obtain ⟨P,Q,tail,ql,_⟩:=raw_extremal_suffix raw
  have len := max.1.length_eq.trans (descent_length N)
  have lens:=congrArg List.length tail
  simp only [List.length_append,List.length_cons,len] at lens
  have pl : P.length=0 := by dsimp [n] at ql;omega
  have pe := List.length_eq_zero_iff.mp pl
  simp [valueAt,tail,pe,oneBased]

theorem structure_three_four {N : Nat} (small : N=3 ∨ N=4) {w : Word}
    (max : MinimallySorted N w) : ¬Structure43 N w := by
  intro yes
  have first:=yes.1
  rw [first_at_three_four small max] at first
  omega

/-- Precisely the positive sizes at which all of Zhang's three clauses hold,
    retaining the paper's cyclic-index convention even at lengths one and two. -/
theorem structure_all_iff {N : Nat} (pos : 0<N) :
    (∀w, MinimallySorted N w → Structure43 N w) ↔ N=1 ∨ 5≤N := by
  constructor
  · intro all
    by_cases big : 5≤N
    · exact Or.inr big
    by_cases one : N=1
    · exact Or.inl one
    exfalso
    have sizes : N=2 ∨ N=3 ∨ N=4 := by omega
    rcases sizes with rfl|rfl|rfl
    · have p : Ordinary 2 [low 1,low 0] := List.Perm.refl _
      have max:=(short_extreme (by decide : 0<2) (by decide) _).mpr p
      exact ((structure_two max).mp (all _ max)) rfl
    · have max:=(minimally_sorted_iff (by decide) _).mpr small_head_exceptions.1
      exact structure_three_four (Or.inl rfl) max (all _ max)
    · have max:=(minimally_sorted_iff (by decide) _).mpr small_head_exceptions.2
      exact structure_three_four (Or.inr rfl) max (all _ max)
  · rintro (rfl|big) w max
    · exact structure_one max
    · exact structure_large big max

#print axioms pass_agrees
#print axioms minimally_sorted_iff
#print axioms count_even
#print axioms last_rank_bijection
#print axioms standardizes_prefix
#print axioms standardized_prefix_iff
#print axioms tail_from_three
#print axioms wrapped_two_counterexample
#print axioms structure_two
#print axioms first_at_three_four
#print axioms structure_all_iff
end Prometheus.ExtremalStack.ZhangOriginal
