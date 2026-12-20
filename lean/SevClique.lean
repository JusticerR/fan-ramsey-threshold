import SevFloor
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z P Q I A B D R : Finset V}
  {x y z : V}
namespace SevClique
open TenCase

def Goal (E : V → V → Prop) (s : Finset V) : Prop :=
  ∃ Y ⊆ s, 15 ≤ Y.card ∧ ∀ y ∈ Y, (nb E Y y).card < 4

def Five (E : V → V → Prop) (s : Finset V) : Prop :=
  ∀ X ⊆ s, X.card = 10 → (∀ a ∈ X, ∀ b ∈ X, ¬ E a b) →
    ∀ L ⊆ s \ X, L.card = 5 → (∀ a ∈ L, (nb E X a).card ≤ 3) → False

structure Board (E : V → V → Prop) (s X : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 29
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 7
  deg : ∀ v ∈ s, 13 ≤ (nb E s v).card
  sub : X ⊆ s
  card : X.card = 10
  cl : ∀ v ∈ X, ∀ w ∈ X, ¬ E v w

namespace Board
variable (g : Board E s X)
include g

theorem hits (ax : A ⊆ X) (bt : B ⊆ s \ X)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) (ca : 4 ≤ A.card) (cb : 5 ≤ B.card) :
    ∀ a ∈ B, ∀ b ∈ B, a ≠ b → E a b := by
  intro a ha b hb ne
  by_contra bad
  have m1 : Mat (co E) B 1 := ⟨a,ha,b,hb,ne,⟨ne,bad⟩,True.intro⟩
  exact g.blue (rectangle_fan (r:=3) (l:=3) g.sym g.sub g.cl ax bt off m1
    (by decide) (by rw [g.card]) ca cb)

theorem miss (x) (hx : x ∈ X) (qt : Q ⊆ s \ X) :
    Q.card ≤ (nb E Q x).card + 6 := by
  have sub : nb E s x ⊆ s \ X := by
    intro v hv
    obtain ⟨hv,e⟩ := mem_nb.mp hv
    exact mem_sdiff.mpr ⟨hv,fun h => g.cl _ hx _ h e⟩
  have p := inter_est sub qt
  rw [card_sdiff_of_subset g.sub,g.size,g.card] at p
  have d := g.deg _ (g.sub hx)
  have w : nb E s x ∩ Q ⊆ nb E Q x :=
    fun _ h => mem_nb.mpr ⟨(mem_inter.mp h).2,(mem_nb.mp (mem_inter.mp h).1).2⟩
  have f := card_le_card w
  omega

theorem big_rect (ax : A ⊆ X) (qt : Q ⊆ s \ X)
    (ad : A ⊆ D) (qd : Q ⊆ D) (bq : B ⊆ Q)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    (ca : 4 ≤ A.card) (cq : 7 ≤ Q.card) (cb : 5 ≤ B.card) : Mat E D 4 := by
  let W := Q.filter (fun v => ∀ a ∈ A, ¬ E a v)
  let U := Q \ W
  have wq : W ⊆ Q := filter_subset _ _
  have bw : B ⊆ W := fun v hv =>
    mem_filter.mpr ⟨bq hv,fun a ha => off a ha v hv⟩
  have cw := le_trans cb (card_le_card bw)
  have cl := g.hits ax (Subset.trans wq qt)
    (fun _ ha _ hv => (mem_filter.mp hv).2 _ ha) ca cw
  have aq : Disjoint A Q := disjoint_left.mpr
    (fun _ h h' => (mem_sdiff.mp (qt h')).2 (ax h))
  have sep : Disjoint (A ∪ U) W := by
    apply disjoint_left.mpr
    intro v h hv
    rcases mem_union.mp h with h|h
    · exact disjoint_left.mp aq h (wq hv)
    exact (mem_sdiff.mp h).2 hv
  have row (a) (ha : a ∈ A) : ∃ u ∈ U, E a u := by
    have d := g.miss a (ax ha) qt
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (nb E Q a).card by omega)
    obtain ⟨hu,e⟩ := mem_nb.mp hu
    exact ⟨u,mem_sdiff.mpr ⟨hu,fun h => (mem_filter.mp h).2 _ ha e⟩,e⟩
  have sd : A ∪ U ⊆ D := union_subset ad (Subset.trans sdiff_subset qd)
  have wd := Subset.trans wq qd
  by_cases huge : 6 ≤ W.card
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨v,hv,e⟩ := row _ ha
    have ne : a ≠ v := by intro d; subst a; exact g.irr v e
    have m1 : Mat E (A ∪ U) 1 :=
      ⟨a,mem_union_left _ ha,v,mem_union_right _ hv,ne,e,True.intro⟩
    exact Witness.join m1 (Uniform.clique_matching (m:=3) huge cl) sd wd sep
  have cu : 2 ≤ U.card := by unfold U; rw [card_sdiff_of_subset wq]; omega
  have m2 : Mat E (A ∪ U) 2 := by
    apply cross_match (P:=A) (Q:=U) subset_union_left subset_union_right (Disjoint.mono_right sdiff_subset aq)
    intro F fa G gu h
    change G ⊆ U at gu
    have c1 := card_le_card fa
    have c2 := card_le_card gu
    change F.card + G.card + 2 ≤ A.card + U.card
    by_contra b
    by_cases f : F = A
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < G.card by omega)
      have u := gu hv
      exact (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,
        fun a ha => h a (f.symm ▸ ha) v hv⟩)
    have small := card_lt_card (show F ⊂ A from ⟨fa,fun sub => f (Subset.antisymm fa sub)⟩)
    have eq : G = U := eq_of_subset_of_card_le gu (by omega)
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < F.card by omega)
    obtain ⟨v,hv,e⟩ := row _ (fa ha)
    exact h a ha v (eq.symm ▸ hv) e
  exact Witness.join m2 (Uniform.clique_matching (m:=2) (by omega) cl) sd wd sep

theorem lower6 {a : V} (ha : a ∈ s \ X) (h : 4 ≤ (nb E X a).card) :
    6 ≤ (nb E X a).card := by
  by_contra bad
  let T := s \ X
  have ts : T ⊆ s := sdiff_subset
  have c := g.deg a (ts ha)
  have d := outside_count E s X a
  have q8 : 7 ≤ (nb E T a).card := by unfold T; omega
  have sep : Disjoint X T := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
  have rr := nb_mono E g.sub a
  have qq := nb_mono E ts a
  have no : ¬ Mat E (nb E s a) 4 := fun m => g.red ⟨a,ts ha,m⟩
  obtain ⟨A,ar,B,bq,off,p⟩ := absent_cross rr qq
    (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) sep) no
  have ax := Subset.trans ar (nb_sub _ _ _)
  have bt := Subset.trans bq (nb_sub _ _ _)
  have ca := card_le_card ar
  have cb := card_le_card bq
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
  have miss := g.miss u (ax hu) bt
  have nil : nb E B u = ∅ := eq_empty_of_forall_notMem (fun v hv =>
    off u hu v (mem_nb.mp hv).1 (mem_nb.mp hv).2)
  rw [nil,card_empty] at miss
  unfold T at *
  exact no (g.big_rect ax (nb_sub _ _ _) (Subset.trans ar rr) qq bq off
    (by omega) q8 (by omega))
theorem locked {L : Finset V} (ls : L ⊆ s \ X) (lc : L.card = 4)
    (nt : ∀ a ∈ L, (nb E X a).card ≤ 3) {u v : V}
    (ux : u ∈ X) (miss : ∀ a ∈ L, ¬ E u a)
    (vt : v ∈ s \ X) (vl : v ∉ L) (dv : (nb E X v).card ≤ 8) : E u v := by
  by_contra bad
  have xc := g.card
  have ve : co E u v := ⟨fun e => (mem_sdiff.mp vt).2 (e ▸ ux),bad⟩
  have vh := Witness.loss (E:=E) (mem_sdiff.mp vt).2
  obtain ⟨w,hw,wu⟩ := exists_mem_ne (show 1 < (nb (co E) X v).card by omega) u
  obtain ⟨wx,ew⟩ := mem_nb.mp hw
  let F := X \ {u,w}
  have fc : F.card = 8 := by have := NineCeiling.del2 ux wx wu.symm; unfold F; omega
  have su : L ⊆ nb (co E) s u \ {v,w} := by
    intro i hi
    obtain ⟨si,nx⟩ := mem_sdiff.mp (ls hi)
    refine mem_sdiff.mpr ⟨mem_nb.mpr ⟨si,fun e => nx (e ▸ ux),miss i hi⟩,?_⟩
    simp only [mem_insert,mem_singleton]
    grind
  have sq : F ⊆ nb (co E) s u \ {v,w} := by
    intro i hi
    obtain ⟨hi,no⟩ := mem_sdiff.mp hi
    have nv := (mem_sdiff.mp vt).2
    simp only [mem_insert,mem_singleton] at no
    refine mem_sdiff.mpr ⟨mem_nb.mpr ⟨g.sub hi,by grind,g.cl _ ux _ hi⟩,?_⟩
    simp only [mem_insert,mem_singleton]
    grind
  apply g.blue
  refine ⟨u,g.sub ux,v,mem_nb.mpr ⟨(mem_sdiff.mp vt).1,ve⟩,
    w,mem_nb.mpr ⟨g.sub wx,wu.symm,g.cl _ ux _ wx⟩,ew.1,ew,
    blue_mixed_match (m:=1) (r:=2) (k:=4) su sq ?_ (by decide) (by omega) ?_ lc.ge ?_⟩
  · exact disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (ls h)).2 (mem_sdiff.mp h').1)
  · intro x hx
    have nil : nb E F x = ∅ := eq_empty_of_forall_notMem
      (fun _ h => g.cl x (mem_sdiff.mp hx).1 _ (mem_sdiff.mp (mem_nb.mp h).1).1 (mem_nb.mp h).2)
    simp [nil]
  · intro v hv
    have q := Witness.loss (E:=E) (show v ∉ F from fun h =>
      (mem_sdiff.mp (ls hv)).2 (mem_sdiff.mp h).1)
    have p := le_trans (card_le_card (nb_mono E (show F ⊆ X from sdiff_subset) v)) (nt v hv)
    omega

theorem full (five : Five E s) : Goal E s := by
  let T := s \ X
  let H := T.filter (fun u => 4 ≤ (nb E X u).card)
  let L := T \ H
  have xc := g.card
  have ts : T ⊆ s := sdiff_subset
  have ht : H ⊆ T := filter_subset _ _
  have hs := Subset.trans ht ts
  have nt (a) (ha : a ∈ L) : (nb E X a).card ≤ 3 := by
    obtain ⟨ha,n⟩ := mem_sdiff.mp ha
    have neq : ¬ 4 ≤ (nb E X a).card := fun h => n (mem_filter.mpr ⟨ha,h⟩)
    omega
  have lc : L.card ≤ 4 := by
    by_contra bad
    obtain ⟨W,wl,cw⟩ := exists_subset_card_eq (show 5 ≤ L.card by omega)
    exact five X g.sub xc g.cl W (Subset.trans wl sdiff_subset) cw (fun i hi => nt i (wl hi))
  have hc : 15 ≤ H.card := by
    have c : L.card + H.card = T.card := card_sdiff_add_card_eq_card ht
    have tc : T.card = 19 := by unfold T; rw [card_sdiff_of_subset g.sub,g.size,xc]
    omega
  have rest : X ⊆ s \ H := fun _ h =>
    mem_sdiff.mpr ⟨g.sub h, fun h' => (mem_sdiff.mp (ht h')).2 h⟩
  suffices pair : ∀ u ∈ H, ∀ v ∈ H, 4 ≤ (nb E X u ∩ nb E X v).card by
    refine ⟨H,hs,hc,many_outside g.red hs ?_⟩
    intro u hu v hv
    exact le_trans (pair u hu v hv)
      (card_le_card (inter_subset_inter (nb_mono E rest u) (nb_mono E rest v)))
  by_cases strong : ∀ a ∈ H, 7 ≤ (nb E X a).card
  · intro u hu v hv
    have p := strong u hu
    have q := strong v hv
    have t := inter_est (nb_sub E X u) (nb_sub E X v)
    omega
  push Not at strong
  obtain ⟨a,ha,small⟩ := strong
  have low := g.lower6 (ht ha) (mem_filter.mp ha).2
  have deg := g.deg a (hs ha)
  have d := outside_count E s X a
  change (nb E s a).card ≤ (nb E T a).card + (nb E X a).card at d
  have cq : 7 ≤ (nb E T a).card := by omega
  have sep : Disjoint X T := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
  have rr := nb_mono E g.sub a
  have qq := nb_mono E ts a
  have no : ¬ Mat E (nb E s a) 4 := fun m => g.red ⟨a,hs ha,m⟩
  obtain ⟨A,ar,B,bq,off,p⟩ := absent_cross rr qq
    (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) sep) no
  have ax := Subset.trans ar (nb_sub _ _ _)
  have bt := Subset.trans bq (nb_sub _ _ _)
  have ca := card_le_card ar
  have cb := card_le_card bq
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
  have miss := g.miss u (ax hu) bt
  have nil : nb E B u = ∅ := eq_empty_of_forall_notMem (fun v hv =>
    off u hu v (mem_nb.mp hv).1 (mem_nb.mp hv).2)
  rw [nil,card_empty] at miss
  have little : ¬ 5 ≤ B.card := fun h => no (g.big_rect ax (nb_sub _ _ _)
    (Subset.trans ar rr) qq bq off (by omega) cq h)
  have ca6 : A.card = 6 := by omega
  have bl : B ⊆ L := by
    intro b hb
    refine mem_sdiff.mpr ⟨bt hb,?_⟩
    intro bh
    have big := g.lower6 (ht bh) (mem_filter.mp bh).2
    have sep' : Disjoint A (nb E X b) := disjoint_left.mpr
      (fun _ h h' => off _ h _ hb (g.sym (mem_nb.mp h').2))
    have c := card_le_card (union_subset ax (nb_sub E X b))
    rw [card_union_of_disjoint sep'] at c
    omega
  have eq := eq_of_subset_of_card_le bl (by omega)
  have lc4 : L.card = 4 := by rw [← eq]; omega
  have high (w) (hw : w ∈ H) : 5 ≤ (nb E A w).card := by
    by_cases large : 9 ≤ (nb E X w).card
    · have p1 := inter_est ax (nb_sub E X w)
      have f : A ∩ nb E X w ⊆ nb E A w :=
        fun _ h => mem_nb.mpr ⟨(mem_inter.mp h).1,(mem_nb.mp (mem_inter.mp h).2).2⟩
      have := card_le_card f
      omega
    have sub : A ⊆ nb E A w := by
      intro x hx
      have h : w ∉ L := fun h => (mem_sdiff.mp h).2 hw
      refine mem_nb.mpr ⟨hx,g.sym (g.locked (L:=L) sdiff_subset lc4 nt
        (ax hx) (fun i hi => off _ hx _ (eq.symm ▸ hi)) (ht hw) h (by omega))⟩
    have := card_le_card sub
    omega
  intro v hv w hw
  refine le_trans ?_ (card_le_card (inter_subset_inter (nb_mono E ax v) (nb_mono E ax w)))
  have p1 := high v hv
  have p2 := high w hw
  have p3 := inter_est (nb_sub E A v) (nb_sub E A w)
  omega
end Board

theorem clique10 (hs : Sym E) (hi : Irr E) (size : s.card = 29)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 7)
    (dg : ∀ x ∈ s, 13 ≤ (nb E s x).card)
    (five : Five E s) (xs : X ⊆ s) (xc : 10 ≤ X.card)
    (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) : Goal E s := by
  obtain ⟨R,rx,cr⟩ := exists_subset_card_eq xc
  have g : Board E s R :=
    ⟨hs,hi,size,red,blue,dg,Subset.trans rx xs,cr,fun a ha b hb => cl a (rx ha) b (rx hb)⟩
  exact g.full five

#print axioms clique10
end SevClique
end Fan
