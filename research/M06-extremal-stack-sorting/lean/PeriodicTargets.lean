import OrdinaryBijection
namespace Prometheus.ExtremalStack
open Letter

/-- Preserve the finite ranks that coalesce to H, in reading order. -/
def marked (r : Nat) (w : Word) : Word := w.filter (fun x => clip r x==high)

def cycleLabels : Word → Word
  | [] => []
  | a::l => l++[a]

def rotateN : Nat → Word → Word
  | 0,w => w
  | n+1,w => rotateN n (cycleLabels w)

theorem rotate_prefix (l v : Word) : rotateN l.length (l++v)=v++l := by
  induction l generalizing v with
  | nil => simp [rotateN]
  | cons a l ih => simpa [rotateN,cycleLabels,List.append_assoc] using ih (v++[a])

theorem rotate_complete (w : Word) : rotateN w.length w=w := by simpa using rotate_prefix w []

theorem recover_low {q a : Nat} {x : Letter} (c : clip q x=low a) : x=low a := by
  cases x with
  | high => cases c
  | low i =>
    simp only [clip] at c
    split at c
    · exact c
    · cases c

theorem labels_determine {r : Nat} {u v : Word}
    (a : u.map (clip r)=v.map (clip r)) (b : marked r u=marked r v) : u=v := by
  induction u generalizing v with
  | nil => simpa using a.symm
  | cons x u ih =>
    cases v with
    | nil => simp at a
    | cons y v =>
      obtain ⟨head,tail⟩ := List.cons.inj a
      by_cases m : clip r x=high
      · have n : clip r y=high := head ▸ m
        simp [marked,List.filter_cons,m,n] at b
        rw [b.1,ih tail b.2]
      · have n : clip r y≠high := fun z=>m (head.trans z)
        have rest : marked r u=marked r v := by simpa [marked,List.filter_cons,m,n] using b
        cases e : clip r x with
        | high => contradiction
        | low i =>
          have xy := (recover_low e).trans (recover_low (head.symm.trans e)).symm
          rw [xy,ih tail rest]

theorem raw_blocks {r k : Nat} {v : Word} (small : k≤r+1)
    (e : v.map (clip r)=interleave (normalBlocks k)) :
    ∃bs,v=interleave bs ∧ FixedBlocks k bs ∧ ∀y∈carriers bs,clip r y=high := by
  induction k generalizing v with
  | zero =>
    have emp : v=[] := by simpa [normalBlocks,interleave] using e
    exact ⟨[],emp,.nil,by simp [carriers]⟩
  | succ k ih =>
    cases v with
    | nil => simp [normalBlocks,interleave] at e
    | cons a v =>
      cases v with
      | nil => simp [normalBlocks,interleave] at e
      | cons c v =>
        simp only [List.map_cons,normalBlocks,interleave,Option.toList,List.singleton_append,
          List.cons.injEq] at e
        obtain ⟨bs,eq,h,mark⟩:=ih (by omega) e.2.2
        refine ⟨⟨k,some c⟩::bs,by simp [interleave,eq,recover_low e.1],.cons c h,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with same|inside
        · simpa [same] using e.2.1
        · exact mark y inside

theorem marked_all {r : Nat} {w : Word} (yes : ∀y∈w,clip r y=high) : marked r w=w := by
  apply List.filter_eq_self.mpr
  intro x hx;simp [yes _ hx]

theorem marked_blocks {r k : Nat} {bs : Blocks} (size : k≤r+1) (h : FixedBlocks k bs)
    (allH : ∀y∈carriers bs,clip r y=high) :
    marked r (interleave bs)=carriers bs ∧ marked r (shiftCarriers bs)=carriers bs := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons k bs c old ih =>
    have cc := allH c (by simp [carriers])
    have rest := ih (by omega) (by intro y hy;exact allH y (by simp [carriers,hy]))
    have lc : clip r (low k)=low k := by simp [clip,show k≤r by omega]
    simpa [marked,interleave,shiftCarriers,carriers,List.filter_cons,lc,cc] using rest

theorem marked_count (r : Nat) (w : Word) : (marked r w).length=(w.map (clip r)).count high := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases m : clip r a=high <;> simp [marked,List.filter_cons,m,List.count_cons] at * <;> omega

theorem above_clip {r : Nat} {x : Letter} (c : clip r x=high) : Allowed (r+1) x := by
  cases x with
  | high => trivial
  | low i =>
    simp [clip] at c
    simp [Allowed];omega

theorem mark_formula {r n : Nat} {w : Word} (sz : n≤1) (p : Ordinary (Size n r) w)
    (fixed : Settled (r+1) (w.map (clip r))) :
    marked r (machine 2 w)=cycleLabels (marked r w) := by
  have b:=ordinary_projection p
  have eq:=settled_canonical b fixed
  have len : n+2+r-(r+1)=n+1 := by omega
  rw [len] at eq
  obtain ⟨P,V,wEq,hP,hV⟩:=List.map_eq_append_iff.mp eq
  obtain ⟨bs,rfl,shape,mC⟩:=raw_blocks (by omega : r+1≤r+1) hV
  subst w
  have pHigh : ∀y∈P,clip r y=high := by
    intro y hy
    have mm:=List.mem_map_of_mem (f:=clip r) hy
    rw [hP] at mm;exact (List.mem_replicate.mp mm).2
  have plen : P.length=n+1 := by
    have rr:=congrArg List.length hP
    simpa [highs] using rr
  have marks:=marked_blocks (by omega : r+1≤r+1) shape mC
  have order : Ordered P bs := by
    apply fixed_order shape
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact above_clip (pHigh y h)
    · exact above_clip (mC y h)
  have preMark:=marked_all pHigh
  have inp : marked r (P++interleave bs)=P++carriers bs := by
    simp only [marked,List.filter_append] at preMark marks ⊢
    rw [preMark,marks.1]
  rw [inp]
  cases P with
  | nil => simp at plen
  | cons a P =>
    have head:=pHigh a (by simp)
    have step:=block_transition a P bs order
    rw [step]
    have e : P.length≤1 := by simp at plen;omega
    have keep : (machine 2 (a::P)).dropLast=P := by
      cases P with
      | nil => rfl
      | cons d R =>
        have nil : R=[] := List.length_eq_zero_iff.mp (by simpa using e)
        subst R
        have stop : ¬2≤countAbove d [a] := by
          have upper:=List.length_filter_le (Above d) [a]
          change ¬2≤([a].filter (Above d)).length
          simp only [List.length_cons,List.length_nil] at upper;omega
        simp [machine,process,trimAt,stop]
    have pt := marked_all (r:=r) (w:=P) (fun y hy => pHigh y (List.mem_cons_of_mem a hy))
    rw [keep]
    simp only [marked,List.filter_append] at marks pt ⊢
    rw [pt,marks.2]
    simp [cycleLabels,List.filter_cons,head,List.append_assoc]

def Periodic (w : Word) : Prop := ∃t,0<t ∧ iterateMachine t w=w

theorem iterate_perm (t : Nat) (w : Word) : (iterateMachine t w).Perm w := by
  induction t generalizing w with
  | zero => exact .refl _
  | succ t ih => exact (ih (machine 2 w)).trans (machine_perm 2 w)

theorem pass_still_settled {r n : Nat} {w : Word} (p : Ordinary (Size n r) w)
    (settled : Settled (r+1) (w.map (clip r))) (t : Nat) :
    Settled (r+1) ((iterateMachine t w).map (clip r)) := by
  rw [←iterate_factor]
  exact settled_forever (ordinary_projection p) (by omega) settled t

theorem multiple_return {t : Nat} {w : Word} (ret : iterateMachine t w=w) (q : Nat) :
    iterateMachine (q*t) w=w := by
  induction q with
  | zero => simp [iterateMachine]
  | succ q ih => rw [Nat.succ_mul,iterate_add,ih,ret]

theorem target_iff_periodic {r n : Nat} {w : Word} (sz : n≤1) (p : Ordinary (Size n r) w) :
    Settled (r+1) (w.map (clip r)) ↔ Periodic w := by
  have b:=ordinary_projection p
  constructor
  · intro fixed
    have mask := settled_canonical b fixed
    let m := (marked r w).length
    have positive : 0<m := by dsimp [m];rw [marked_count,b.highs];omega
    have rot : ∀t u, Ordinary (Size n r) u → Settled (r+1) (u.map (clip r)) →
        marked r (iterateMachine t u)=rotateN t (marked r u) := by
      intro t;induction t with
      | zero => exact fun _ _ _ => rfl
      | succ t ih =>
        intro u pu fu
        have nextP := (machine_perm 2 u).trans pu
        have ff := pass_still_settled pu fu 1
        exact (ih _ nextP ff).trans (by rw [mark_formula sz pu fu];rfl)
    refine ⟨m,positive,labels_determine (r:=r) ?_ ?_⟩
    · have future:=pass_still_settled p fixed m
      have pp:Ordinary (Size n r) (iterateMachine m w):=(iterate_perm m w).trans p
      exact (settled_canonical (ordinary_projection pp) future).trans mask.symm
    · rw [rot m w p fixed,rotate_complete]
  · intro ⟨t,pos,ret⟩
    let start:=2*(r+1)
    have doneT:=all_converge b (by omega)
    have later:=settled_forever (bag_iter b start) (by omega) doneT (start*t-start)
    have pl : start≤start*t := Nat.le_mul_of_pos_right start pos
    rw [←iterate_add,show start+(start*t-start)=start*t by omega,iterate_factor,multiple_return ret] at later
    exact later

def FirstPeriodicAt (u : Nat) (w : Word) : Prop :=
  Periodic (iterateMachine u w) ∧ ∀t<u,¬Periodic (iterateMachine t w)

theorem raw_maximum_is_cyclic {r n : Nat} {w : Word} (sz : n≤1) (p : Ordinary (Size n r) w) :
    RawMaximum r w ↔ FirstPeriodicAt (2*(r+1)) w := by
  have f (t : Nat) := target_iff_periodic sz (show Ordinary (Size n r) (iterateMachine t w) from (iterate_perm t w).trans p)
  simp only [RawMaximum,FirstPeriodicAt,f]

#print axioms target_iff_periodic
#print axioms raw_maximum_is_cyclic
end Prometheus.ExtremalStack
