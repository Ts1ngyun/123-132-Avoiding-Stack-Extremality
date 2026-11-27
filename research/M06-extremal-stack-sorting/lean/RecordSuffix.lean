import PrefixPruning
import Std
namespace Prometheus.ExtremalStack
open Letter

structure Block where
  rank : Nat
  carrier : Option Letter
deriving Repr
abbrev Blocks := List Block

def interleave : Blocks → Word
  | [] => []
  | b::bs => low b.rank :: (b.carrier.toList ++ interleave bs)

def shiftCarriers : Blocks → Word
  | [] => []
  | b::bs => b.carrier.toList ++ low b.rank :: shiftCarriers bs

def Smaller (a : Letter) (W : Word) : Prop := ∀ y∈W, Above a y=true

def Suitable (b : Block) : Prop := ∀ y∈b.carrier.toList, atMost (low b.rank) y=true

def Ordered : Word → Blocks → Prop
  | _,[] => True
  | P,b::bs => Smaller (low b.rank) P ∧ Suitable b ∧ Ordered [low b.rank] bs

theorem above_comp {x y z : Letter} (xy : Above x y=true) (yz : Above y z=true) :
    Above x z=true := by
  cases x <;> cases y <;> cases z <;> simp [Above,atMost] at * <;> omega

theorem above_then_weak {x y z : Letter}
    (xy : Above x y=true) (yz : atMost y z=true) : Above x z=true := by
  cases x <;> cases y <;> cases z <;> simp [Above,atMost] at * <;> omega

private theorem count_pair (x a b : Letter) (h : atMost a x=true) : countAbove x [a,b]<2 := by
  simp [countAbove,List.filter_cons,Above,h]
  split <;> simp

private theorem pair_carrier (a:Letter) (i : Nat) (c : Option Letter)
    (h : ∀y∈c.toList, atMost (low i) y=true) :
    process 2 c.toList [low i,a] = ([],c.toList++[low i,a]) := by
  cases c with
  | none => rfl
  | some y =>
    have hx := h y (by simp)
    have stop := Nat.not_le.mpr (count_pair y (low i) a hx)
    simp [Option.toList,process,trimAt,stop]

/-- Exact processing of a descending record suffix, with the previous record
already pushed immediately above the bottom anchor. -/
private theorem blocks_run (a : Letter) (b : Block) (bs : Blocks) (h : Suitable b)
    (order : Ordered [low b.rank] bs) (anchor : Above (low b.rank) a=true) :
    (process 2 (b.carrier.toList++interleave bs) [low b.rank,a]).1 ++
    (process 2 (b.carrier.toList++interleave bs) [low b.rank,a]).2 =
    b.carrier.toList++low b.rank::(shiftCarriers bs++[a]) := by
  induction bs generalizing b with
  | nil =>
    simp only [interleave,List.append_nil,shiftCarriers,List.nil_append,pair_carrier a _ _ h]
  | cons d ds ih =>
    obtain ⟨less,ok,ordered⟩ := order
    have lt := less (low b.rank) (by simp)
    have da := above_comp lt anchor
    have cle : ∀y∈(b.carrier.toList++[low b.rank])++[a], Above (low d.rank) y=true := by
      intro y hy;rcases List.mem_append.mp hy with h1|h1
      · rcases List.mem_append.mp h1 with h2|h2
        · exact above_then_weak lt (h y h2)
        · have e : y=low b.rank := by simpa using h2
          simpa [e] using lt
      · have e : y=a := by simpa using h1
        simpa [e] using da
    have trim := trim_two_all (low d.rank) a (b.carrier.toList++[low b.rank]) cle
    have tc : trimAt 2 (low d.rank) (b.carrier.toList++[low b.rank,a]) =
      (b.carrier.toList++[low b.rank],[a]) := by simpa [List.append_assoc] using trim
    have flow : process 2 (interleave (d::ds)) (b.carrier.toList++[low b.rank,a]) =
        (b.carrier.toList++[low b.rank]++(process 2 (d.carrier.toList++interleave ds) [low d.rank,a]).1,
         (process 2 (d.carrier.toList++interleave ds) [low d.rank,a]).2) := by
      simp [interleave,process,tc]
    have smaller := ih d ok ordered da
    simp only [process_append,pair_carrier a _ _ h,flow,List.nil_append,List.append_assoc]
    simp only [process_append] at smaller
    simp only [List.singleton_append,←List.cons_append] at *
    simpa [shiftCarriers,List.append_assoc] using congrArg (fun t => b.carrier.toList++low b.rank::t) smaller

theorem block_transition (a : Letter) (P : Word) (bs : Blocks) (h : Ordered (a::P) bs) :
    machine 2 ((a::P)++interleave bs) = (machine 2 (a::P)).dropLast++shiftCarriers bs++[a] := by
  cases bs with
  | nil =>
    obtain ⟨top,ht⟩ := process_two_bottom P [] a
    have hs : (process 2 (a::P) []).2=top++[a] := by simpa [process,trimAt] using ht
    simp [machine,interleave,shiftCarriers,hs,←List.append_assoc,List.dropLast_append_cons]
  | cons b bs =>
    obtain ⟨less,ok,order⟩ := h
    have e := sentinel_output a (low b.rank) P (b.carrier.toList++interleave bs) less
    have run := blocks_run a b bs ok order (less a (by simp))
    rw [run] at e
    simpa [interleave,shiftCarriers,List.append_assoc] using e


theorem simple_right {P Q : Word} (h : Simple (P++Q)) : Simple Q := by
  intro z; have c:=h z;rw [List.count_append] at c;omega

theorem simple_left {P Q : Word} (h : Simple (P++Q)) : Simple P := by
  intro z; have c:=h z;rw [List.count_append] at c;omega

theorem weak_trans {x y z : Letter} (a : atMost x y=true)
    (b : atMost y z=true) : atMost x z=true := by
  cases x <;> cases y <;> cases z <;> simp [atMost] at * <;> omega

def StrongBlocks (bs : Blocks) : Prop :=
  ∀ b∈bs, ∀ y∈b.carrier.toList, Above (low b.rank) y=true

theorem strong_blocks (P : Word) (bs : Blocks) (ord : Ordered P bs)
    (nd : Simple (interleave bs)) : StrongBlocks bs := by
  induction bs generalizing P with
  | nil => simp [StrongBlocks]
  | cons b bs ih =>
    obtain ⟨lt,good,tail⟩ := ord
    intro d hd y hy
    rcases List.mem_cons.mp hd with rfl|hd
    · apply strict_of_weak (good y hy)
      intro h;subst y
      have m := List.count_pos_iff.mpr hy
      have c := nd d.rank
      simp [interleave,List.count_cons,List.count_append] at c
      omega
    · have hs : Simple (interleave bs) := by
        intro z;have c:=nd z
        simp only [interleave,List.count_cons,List.count_append] at c;omega
      exact ih _ tail hs d hd y hy

private theorem arrange (P : Word) (i : Nat) (a : Letter) (bs : Blocks)
    (start : Smaller (low i) P) (ord : Ordered [low i] bs)
    (hh : StrongBlocks bs) (endOK : atMost (low i) a=true) :
    ∃ B, Ordered P B ∧ interleave B = low i :: (shiftCarriers bs++[a]) := by
  induction bs generalizing P i with
  | nil =>
    refine ⟨[⟨i,some a⟩],⟨start,?_,trivial⟩,rfl⟩
    intro y hy;simpa [show y=a by simpa using hy] using endOK
  | cons d ds ih =>
    obtain ⟨lt,ok,od⟩ := ord
    have di := lt (low i) (by simp)
    have da := weak_trans (less_implies_atMost di) endOK
    have str : StrongBlocks ds := fun b hb y hy => hh b (by simp [hb]) y hy
    rcases d with ⟨j,c⟩
    cases c with
    | none =>
      obtain ⟨B,hB,eq⟩ := ih [low i] j lt od str da
      exact ⟨⟨i,none⟩::B,⟨start,by simp [Suitable],hB⟩,by simp [interleave,shiftCarriers,eq]⟩
    | some y =>
      by_cases fits : atMost (low i) y=true
      · obtain ⟨B,hB,eq⟩ := ih [low i] j lt od str da
        refine ⟨⟨i,some y⟩::B,⟨start,?_,hB⟩,by simp [interleave,shiftCarriers,eq]⟩
        intro z hz;simpa [show z=y by simpa using hz] using fits
      · cases y with
        | high => exact False.elim (fits rfl)
        | low v =>
          have vi : Above (low v) (low i)=true := by simp [Above,fits]
          have jv := hh ⟨j,some (low v)⟩ (by simp) (low v) (by simp)
          have jv' : Smaller (low j) [low v] := by intro z hz;simpa [show z=low v by simpa using hz] using jv
          obtain ⟨B,hB,eq⟩ := ih [low v] j jv' od str da
          refine ⟨⟨i,none⟩::⟨v,none⟩::B,
            ⟨start,by simp [Suitable],⟨?_,by simp [Suitable],hB⟩⟩,
            by simp [interleave,shiftCarriers,eq]⟩
          intro z hz;simpa [show z=low i by simpa using hz] using vi

theorem blocks_size (bs : Blocks) :
    (interleave bs).length ≤ 2*(interleave bs).countP isLow := by
  induction bs with
  | nil => simp [interleave]
  | cons b bs ih =>
    rcases b with ⟨i,c⟩
    cases c with
    | none => simp [interleave,List.countP_cons,isLow];omega
    | some y =>
      cases y <;> simp [interleave,List.countP_cons,isLow] <;> omega

theorem count_letters (w : Word) : w.countP isLow + w.count high = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [List.countP_cons,List.count_cons,isLow] <;> omega

/-- All low ranks below j lie in the record suffix. In particular its preceding
prefix contains only high letters once j exceeds the largest low rank. -/
def Captured (j : Nat) (w : Word) : Prop :=
  ∃ P bs, w=P++interleave bs ∧ Ordered P bs ∧ ∀y∈P,Allowed j y

theorem body_perm (a : Letter) (P : Word) :
    ((machine 2 (a::P)).dropLast).Perm P := by
  obtain ⟨q,h⟩ := process_two_bottom P [] a
  have ht : (process 2 (a::P) []).2=q++[a] := by simpa [process,trimAt] using h
  have e : machine 2 (a::P)=((process 2 (a::P) []).1++q)++[a] := by simp [machine,ht,List.append_assoc]
  have hp := machine_perm 2 (a::P)
  rw [e] at hp ⊢
  simp only [List.dropLast_append_cons,List.dropLast,List.append_nil]
  have swap := (List.perm_middle (a:=a) (l₁:=((process 2 (a::P) []).1++q)) (l₂:=[]))
  simp only [List.append_nil] at swap
  exact (swap.symm.trans hp).cons_inv

private theorem stronger {j : Nat} {P : Word} (lo : ∀y∈P,Allowed j y)
    (notHere : low j∉P) : ∀ y∈P,Allowed (j+1) y := by
  intro y hy
  cases y with
  | high => trivial
  | low z =>
    have s := lo _ hy
    have nz : z≠j := by intro h;subst z;exact notHere hy
    simp [Allowed] at *;omega

private theorem low_of_outside {j : Nat} {x : Letter} (h : ¬Allowed (j+1) x) :
    ∃ v,x=low v ∧ v≤j := by
  cases x with
  | high => exact False.elim (h trivial)
  | low v => exact ⟨v,rfl,by simp [Allowed] at h;omega⟩

private theorem below_allowed {j v : Nat} (h : v≤j) {z : Letter} (g : Allowed (j+1) z) :
    Above (low v) z=true := by
  cases z <;> simp [Allowed,Above,atMost] at * <;> omega

private theorem arrange_present (P : Word) (a : Letter) (bs : Blocks) (j : Nat)
    (clean : ∀y∈P,Allowed (j+1) y) (order : Ordered P bs)
    (anch : Ordered [a] bs) (strong : StrongBlocks bs) :
    Captured (j+1) (P++shiftCarriers bs++[a]) := by
  cases bs with
  | nil =>
    by_cases ha : Allowed (j+1) a
    · refine ⟨P++[a],[],by simp [shiftCarriers,interleave],trivial,?_⟩
      intro y hy;rcases List.mem_append.mp hy with h|h
      · exact clean y h
      · simpa [show y=a by simpa using h] using ha
    · obtain ⟨v,rfl,hv⟩ := low_of_outside ha
      refine ⟨P,[⟨v,none⟩],by simp [shiftCarriers,interleave],⟨?_,by simp [Suitable],trivial⟩,clean⟩
      exact fun y hy => below_allowed hv (clean y hy)
  | cons b ds =>
    obtain ⟨pre,_,tail⟩ := order
    have ea := less_implies_atMost (anch.1 a (by simp))
    have sub : StrongBlocks ds := fun z hz y hy => strong z (by simp [hz]) y hy
    rcases b with ⟨s,c⟩
    cases c with
    | none =>
      obtain ⟨B,ok,eq⟩ := arrange P s a ds pre tail sub ea
      exact ⟨P,B,by simp [eq,shiftCarriers,List.append_assoc],ok,clean⟩
    | some y =>
      have yr := strong ⟨s,some y⟩ (by simp) y (by simp)
      by_cases good : Allowed (j+1) y
      · have both : Smaller (low s) (P++[y]) := by
          intro z hz;rcases List.mem_append.mp hz with h|h
          · exact pre z h
          · simpa [show z=y by simpa using h] using yr
        obtain ⟨B,ok,eq⟩ := arrange (P++[y]) s a ds both tail sub ea
        refine ⟨P++[y],B,by simp [eq,shiftCarriers,List.append_assoc],ok,?_⟩
        intro z hz;rcases List.mem_append.mp hz with h|h
        · exact clean z h
        · simpa [show z=y by simpa using h] using good
      · obtain ⟨v,rfl,hv⟩ := low_of_outside good
        have sy : Smaller (low s) [low v] := by intro z hz;simpa [show z=low v by simpa using hz] using yr
        obtain ⟨B,ok,eq⟩ := arrange [low v] s a ds sy tail sub ea
        exact ⟨P,⟨v,none⟩::B,by simp [eq,interleave,shiftCarriers,List.append_assoc],
          ⟨fun y hy => below_allowed hv (clean y hy),by simp [Suitable],ok⟩,clean⟩

theorem ordered_subset {P Q : Word} {bs : Blocks} (ord : Ordered P bs)
    (sub : ∀y∈Q,y∈P) : Ordered Q bs := by
  cases bs with
  | nil => trivial
  | cons b ds => exact ⟨fun y hy => ord.1 y (sub y hy),ord.2⟩

theorem allowed_weak {j : Nat} {y : Letter} (h : Allowed j y) :
    atMost (low j) y=true := by cases y <;> simp [Allowed,atMost] at * <;> omega

theorem capture_step {j : Nat} {w : Word} (h : Captured j w)
    (simple : Simple w) (surplus : w.countP isLow<w.count high) :
    Captured (j+1) (machine 2 w) := by
  obtain ⟨P,bs,rfl,ord,lo⟩ := h
  cases P with
  | nil =>
    have len := count_letters (interleave bs)
    have cap := blocks_size bs
    simp at surplus;omega
  | cons a L =>
    have sp := simple_left simple
    have sb := simple_right simple
    have strong := strong_blocks _ bs ord sb
    have step := block_transition a L bs ord
    let E := (machine 2 (a::L)).dropLast
    have permE : E.Perm L := body_perm a L
    by_cases hj : low j∈L
    · have ne : a≠low j := by
        intro e;subst a;have hc := sp j;have pos := List.count_pos_iff.mpr hj
        simp [List.count_cons] at hc;omega
      obtain ⟨Q,eq⟩ := min_output a L j sp (by simp [hj])
        (fun y hy => allowed_weak (lo y hy))
      simp only [if_neg ne] at eq
      have qq : E=Q++[low j] := by simp [E,eq,List.dropLast_append_cons]
      rw [qq] at permE
      have inL : ∀y∈Q,y∈L := fun y hy => permE.mem_iff.mp (by simp [hy])
      have abs : low j∉Q := by
        intro m
        have pos := List.count_pos_iff.mpr m
        have upper := sp j
        have ff := permE.count_eq (low j)
        simp [List.count_cons,List.count_append] at upper ff;omega
      have clean := stronger (fun y hy => lo y (List.mem_cons_of_mem a (inL y hy))) abs
      have oo : Ordered [low j] bs := ordered_subset ord (by intro y hy;simpa [show y=low j by simpa using hy] using List.mem_cons_of_mem a hj)
      obtain ⟨B,ok,en⟩ := arrange Q j a bs (fun y hy => below_allowed (Nat.le_refl _) (clean y hy)) oo strong (allowed_weak (lo a (by simp)))
      refine ⟨Q,B,?_,ok,clean⟩
      rw [step,←show E=(machine 2 (a::L)).dropLast from rfl,qq,en]
      simp [List.append_assoc]
    · have clean := stronger (fun y hy => lo y (List.mem_cons_of_mem a hy)) hj
      have pre := ordered_subset ord (Q:=E) (fun y hy => List.mem_cons_of_mem a (permE.mem_iff.mp hy))
      have anch := ordered_subset ord (Q:=[a]) (by intro y hy;simp [show y=a by simpa using hy])
      rw [step]
      exact arrange_present E a bs j (fun y hy => clean y (permE.mem_iff.mp hy)) pre anch strong

theorem bag_pass {j k s : Nat} {w : Word} (b : Bag j k s w) : Bag j k s (machine 2 w) := by
  have p := machine_perm 2 w
  exact ⟨(p.countP_eq isLow).trans b.lows,(p.count_eq high).trans b.highs,
    fun z => (p.count_eq (low z)).trans (b.each z)⟩

theorem capture_iter {j k s t : Nat} {w : Word} (b : Bag j k s w) (sk : k<s)
    {u : Nat} (start : Captured u w) : Captured (u+t) (iterateMachine t w) := by
  induction t generalizing u w with
  | zero => exact start
  | succ t ih =>
    have next := capture_step start b.simple (by rw [b.lows,b.highs];exact sk)
    simpa [iterateMachine,show u+(t+1)=u+1+t by omega] using ih (bag_pass b) next

theorem capture_from_start {j k s : Nat} {w : Word} (b : Bag j k s w) (sk : k<s) (t : Nat) :
    Captured (j+t) (iterateMachine t w) :=
  capture_iter b sk ⟨w,[],by simp [interleave],trivial,b.allowed⟩

/-- The entire part outside the admissible record suffix consists of highs. -/
def Full (w : Word) : Prop :=
  ∃ p bs,w=highs (p+1)++interleave bs ∧ Ordered (highs (p+1)) bs

theorem full_of_captured {j k s u : Nat} {w : Word} (b : Bag j k s w)
    (surplus : k<s) (enough : j+k≤u) (cap : Captured u w) : Full w := by
  obtain ⟨P,bs,eq,ordered,clean⟩ := cap
  have highOnly : ∀y∈P,y=high := by
    intro y hy;cases y with
    | high => rfl
    | low z =>
      have pos : low z∈w := by rw [eq];simp [hy]
      have c := List.count_pos_iff.mpr pos
      rw [b.each] at c
      have al := clean _ hy
      simp [Allowed] at al
      split at c <;> omega
  have same : P=highs P.length := by
    apply List.eq_replicate_of_mem;exact highOnly
  have pos : 0<P.length := by
    apply Classical.byContradiction
    intro h
    have nul : P=[] := List.length_eq_zero_iff.mp (by omega)
    rw [nul,List.nil_append] at eq
    have hc := count_letters w
    have sc := blocks_size bs
    rw [←eq,b.lows] at sc
    rw [b.lows,b.highs] at hc;omega
  obtain ⟨p,hlen⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.length≠0)
  rw [hlen] at same
  exact ⟨p,bs,by simpa [←same] using eq,by simpa [←same] using ordered⟩

theorem full_iter {j k s : Nat} {w : Word} (b : Bag j k s w) (sk : k<s) :
    Full (iterateMachine k w) := by
  have bag_t : ∀ t v, Bag j k s v → Bag j k s (iterateMachine t v) := by
    intro t;induction t with
    | zero => exact fun _ h => h
    | succ n ih => exact fun _ h => ih _ (bag_pass h)
  exact full_of_captured (bag_t k w b) sk (Nat.le_refl _) (capture_from_start b sk k)

theorem full_pass {j k s : Nat} {w : Word} (b : Bag j k s w) (sk : k<s) (f : Full w) :
    Full (machine 2 w) := by
  obtain ⟨p,bs,eq,ord⟩ := f
  have old : Captured (j+k) w := by
    refine ⟨_,_,eq,ord,?_⟩
    intro y hy;have he : y=high := by simpa [highs] using hy
    subst y;trivial
  exact full_of_captured (bag_pass b) sk (by omega) (capture_step old b.simple (by rwa [b.lows,b.highs]))

theorem high_machine (p : Nat) : machine 2 (highs (p+1))=highs (p+1) := by
  rw [show highs (p+1)=high::highs p from rfl,actual_high_head,actual_one_west,west_highs]
  exact List.replicate_succ'.symm

theorem full_formula (p : Nat) (bs : Blocks) (ord : Ordered (highs (p+1)) bs) :
    machine 2 (highs (p+1)++interleave bs)=highs p++shiftCarriers bs++[high] := by
  have rule := block_transition high (highs p) bs ord
  change machine 2 (highs (p+1)++interleave bs)=(machine 2 (highs (p+1))).dropLast++shiftCarriers bs++[high] at rule
  rw [rule,high_machine,show highs (p+1)=highs p++[high] from List.replicate_succ']
  simp [List.dropLast_append_cons]

#print axioms block_transition
#print axioms capture_from_start
#print axioms full_iter
end Prometheus.ExtremalStack
