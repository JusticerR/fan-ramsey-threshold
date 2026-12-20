import NineCeiling

/-! A putative counterexample to R(F₄, F₉) has a set of 19 vertices
whose induced red graph has maximum degree three. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s X Y Z L P Q A B I : Finset V} {x y z : V}

namespace NineFind
open TenCase

def Goal (E : V → V → Prop) (s : Finset V) : Prop :=
  ∃ Y ⊆ s, 19 ≤ Y.card ∧ ∀ y ∈ Y, (nb E Y y).card < 4

/-- For four pairs, the less flexible side needs at most two choices
if at least two of the vertices have seven choices. -/
theorem mixed_red (a : A ⊆ s) (b : B ⊆ s) (q : Q ⊆ s)
    (ab : Disjoint A B) (aq : Disjoint A Q) (bq : Disjoint B Q)
    (ca : 2 ≤ A.card) (da : A.card ≤ 3) (tot : 4 ≤ A.card + B.card)
    (outA : ∀ u ∈ A, 7 ≤ (nb E Q u).card)
    (outB : ∀ u ∈ B, 2 ≤ (nb E Q u).card) : Mat E s 4 := by
  let k := 4 - A.card
  have ck : k ≤ 2 := by unfold k; omega
  have mb : Mat E (B ∪ Q) k := across subset_union_left subset_union_right bq
    (by unfold k; omega) (fun v hv => le_trans ck (outB v hv))
  obtain ⟨W,wb,cw,mw⟩ := Witness.pack mb
  have ma : Mat E (A ∪ (Q \ W)) A.card := by
    apply across subset_union_left subset_union_right (Disjoint.mono_right sdiff_subset aq)
      (le_refl _)
    intro v hv
    have := outA v hv
    have f := margin (E:=E) (x:=v) (s:=Q) W
    omega
  have sep : Disjoint (A ∪ (Q \ W)) W := by
    apply disjoint_left.mpr
    intro u hu hw
    rcases mem_union.mp hu with h|h
    · rcases mem_union.mp (wb hw) with t|t
      · exact disjoint_left.mp ab h t
      exact disjoint_left.mp aq h t
    exact (mem_sdiff.mp h).2 hw
  have mt := Witness.join ma mw (union_subset a (Subset.trans sdiff_subset q))
    (Subset.trans wb (union_subset b q)) sep
  rwa [show k + A.card = 4 by unfold k; omega] at mt

structure Board (E : V → V → Prop) (s X : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 37
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 9
  deg : ∀ v ∈ s, 17 ≤ (nb E s v).card
  sub : X ⊆ s
  card : X.card = 14
  cl : ∀ v ∈ X, ∀ w ∈ X, ¬ E v w

namespace Board
variable (g : Board E s X)
include g

/-- Five low vertices must spend almost all of their red degrees covering
the blue clique. The resulting 19-set has small internal degree. -/
theorem five (ls : L ⊆ s \ X) (lc : L.card = 5)
    (nt : ∀ a ∈ L, (nb E X a).card ≤ 3)
    (cover : ∀ u ∈ X, 1 ≤ (nb E L u).card) : Goal E s := by
  have xc := g.card
  have acc := Witness.bill_lower X X (fun u => (nb E L u).card) (Subset.refl _) cover
  have tot : (∑ a ∈ L, (nb E X a).card) ≤ L.card * 3 := by
    rw [← sum_const_nat (s:=L) (m:=3) (f:=fun _ => 3) (by intros; rfl)]
    exact sum_le_sum nt
  have dx (u) (hu : u ∈ X) : (nb E L u).card ≤ 2 := by
    have u1 := Witness.bill_lower (X.erase u) (X.erase u) (fun v => (nb E L v).card)
      (Subset.refl _) (fun v hv => cover v (mem_erase.mp hv).2)
    have t := tot
    rw [degree_switch g.sym,← sum_erase_add _ _ hu] at t
    rw [card_erase_of_mem hu] at u1
    omega
  have dl (a) (ha : a ∈ L) : 2 ≤ (nb E X a).card := by
    have a1 : (∑ b ∈ L.erase a, (nb E X b).card) ≤ (L.erase a).card * 3 := by
      rw [← sum_const_nat (s:=L.erase a) (m:=3) (f:=fun _ => 3) (by intros; rfl)]
      exact sum_le_sum (fun b hb => nt b (mem_erase.mp hb).2)
    have t := acc
    rw [degree_switch g.sym,← sum_erase_add _ _ ha] at t
    rw [card_erase_of_mem ha] at a1
    omega
  let Z := X ∪ L
  let Y := s \ Z
  have sep : Disjoint X L :=
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (ls h')).2 h)
  have zs : Z ⊆ s := union_subset g.sub (Subset.trans ls sdiff_subset)
  have cz : Z.card = 19 := by unfold Z; rw [card_union_of_disjoint sep,xc,lc]
  have cy : Y.card = 18 := by unfold Y; rw [card_sdiff_of_subset zs,g.size,cz]
  have parts (a) : (nb E Z a).card ≤ (nb E X a).card + (nb E L a).card := by
    have h : nb E Z a ⊆ nb E X a ∪ nb E L a := by
      intro w hw
      simp only [mem_nb,mem_union,Z] at hw ⊢
      grind
    exact le_trans (card_le_card h) (card_union_le _ _)
  have smallX (a) (ha : a ∈ X) : (nb E Z a).card ≤ 2 := by
    have n : nb E X a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hb
      exact g.cl a ha b (mem_nb.mp hb).1 (mem_nb.mp hb).2
    have p := parts a
    rw [n,card_empty] at p
    have := dx a ha
    omega
  have toY (a) (ha : a ∈ L) : 10 ≤ (nb E Y a).card := by
    have bound : nb E L a ⊆ L.erase a := by
      intro b hb
      obtain ⟨hb,e⟩ := mem_nb.mp hb
      exact mem_erase.mpr ⟨by intro h; subst b; exact g.irr a e,hb⟩
    have u := card_le_card bound
    rw [card_erase_of_mem ha] at u
    have p := parts a
    have d := g.deg a (mem_sdiff.mp (ls ha)).1
    have m := nt a ha
    have h := outside_count E s Z a
    unfold Y
    omega
  refine ⟨Z,zs,cz.ge,?_⟩
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · exact lt_of_le_of_lt (smallX a ha) (by decide)
  by_contra bad
  have ax := dl a ha
  have xn := nt a ha
  have ay := toY a ha
  have pp := parts a
  apply g.red
  refine ⟨a,(mem_sdiff.mp (ls ha)).1,?_⟩
  have sy : Disjoint Z Y := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
  have xs : X ⊆ Z := subset_union_left
  have lz : L ⊆ Z := subset_union_right
  apply mixed_red (nb_mono E g.sub a) (nb_mono E (Subset.trans ls sdiff_subset) a)
    (nb_mono E (show Y ⊆ s from sdiff_subset) a)
    (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) sep)
    (Disjoint.mono (Subset.trans (nb_sub _ _ _) xs) (nb_sub _ _ _) sy)
    (Disjoint.mono (Subset.trans (nb_sub _ _ _) lz) (nb_sub _ _ _) sy)
    ax xn (by omega)
  · intro u hu
    have ux := (mem_nb.mp hu).1
    have d := g.deg u (g.sub ux)
    have sm := smallX u ux
    have c := outside_count E s Z u
    change (nb E s u).card ≤ (nb E Y u).card + (nb E Z u).card at c
    have t := inter_est (nb_sub E Y a) (nb_sub E Y u)
    rw [codeg]
    omega
  · intro u hu
    have d := toY u (mem_nb.mp hu).1
    have t := inter_est (nb_sub E Y a) (nb_sub E Y u)
    rw [codeg]
    omega
theorem full : Goal E s := by
  let T := s \ X
  let H := T.filter (fun u => 4 ≤ (nb E X u).card)
  let L := T \ H
  have ts : T ⊆ s := sdiff_subset
  have ht : H ⊆ T := filter_subset _ _
  have hs := Subset.trans ht ts
  have nt (a) (ha : a ∈ L) : (nb E X a).card ≤ 3 := by
    obtain ⟨ha,n⟩ := mem_sdiff.mp ha
    have neq : ¬ 4 ≤ (nb E X a).card := fun h => n (mem_filter.mpr ⟨ha,h⟩)
    omega
  have tc : T.card = 23 := by
    have h := card_sdiff_add_card_eq_card g.sub
    have s0 := g.size
    have x0 := g.card
    unfold T
    omega
  have dX (a) (ha : a ∈ X) : nb E s a ⊆ T := by
    intro b hb
    obtain ⟨hb,e⟩ := mem_nb.mp hb
    exact mem_sdiff.mpr ⟨hb,fun h => g.cl a ha b h e⟩
  have arms (P Q : Finset V) (px : P ⊆ X) (qt : Q ⊆ T) (a) (ha : a ∈ P) :
      Q.card ≤ (nb E Q a).card + 6 := by
    have b := g.deg a (g.sub (px ha))
    have r := inter_est (dX a (px ha)) qt
    have w : nb E s a ∩ Q ⊆ nb E Q a :=
      fun _ h => mem_nb.mpr ⟨(mem_inter.mp h).2,(mem_nb.mp (mem_inter.mp h).1).2⟩
    have f := card_le_card w
    omega
  have xc := g.card
  let P := T.filter (fun z => (nb E X z).card ≤ 8)
  have pt : P ⊆ T := filter_subset _ _
  have miss (u) (hu : u ∈ X) : (nb (co E) P u).card ≤ 4 := by
    by_contra bad
    have nq : X.erase u ⊆ nb (co E) s u := by
      intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      exact mem_nb.mpr ⟨g.sub hz,ne.symm,g.cl u hu z hz⟩
    have se : Disjoint (nb (co E) P u) (X.erase u) := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp (pt (mem_nb.mp h).1)).2 (mem_erase.mp h').2)
    apply g.blue
    refine ⟨u,g.sub hu,blue_mixed_match (m:=1) (r:=4) (k:=5)
      (nb_mono (co E) (Subset.trans pt ts) u) nq se (by decide)
      (by rw [card_erase_of_mem hu]; omega) ?_ (by omega) ?_⟩
    · intro v hv
      have nil : nb E (X.erase u) v = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        exact g.cl v (mem_erase.mp hv).2 w (mem_erase.mp (mem_nb.mp hw).1).2 (mem_nb.mp hw).2
      simp [nil]
    · intro v hv
      have vp := (mem_nb.mp hv).1
      have h := (mem_filter.mp vp).2
      have q := Witness.loss (E:=E) (mem_sdiff.mp (pt vp)).2
      have b : nb (co E) X v ⊆ insert u (nb (co E) (X.erase u) v) := by
        intro w hw
        simp only [mem_nb,mem_insert,mem_erase] at hw ⊢
        grind
      have p := le_trans (card_le_card b) (card_insert_le _ _)
      omega
  have floor' (a) (ha : a ∈ H) : 9 ≤ (nb E X a).card := by
    by_contra bad
    have c := g.deg a (hs ha)
    have d := outside_count E s X a
    have size : 9 ≤ (nb E T a).card := by unfold T; omega
    let R := nb E X a
    let Q := nb E T a
    have sep : Disjoint R Q := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp (mem_nb.mp h').1).2 (mem_nb.mp h).1)
    have rr : R ⊆ nb E s a := nb_mono E g.sub a
    have qq : Q ⊆ nb E s a := nb_mono E ts a
    have r4 : 4 ≤ R.card := (mem_filter.mp ha).2
    apply g.red
    refine ⟨a,hs ha,improve rr qq sep r4 ?_ ?_⟩
    · intro u hu
      have q := arms R Q (nb_sub _ _ _) (nb_sub _ _ _) u hu
      change 9 ≤ Q.card at size
      omega
    intro u hu sm
    by_contra no
    have r9 : 8 ≤ R.card := by
      have q := arms R Q (nb_sub _ _ _) (nb_sub _ _ _) u hu
      unfold R Q T at *
      omega
    have h : Q \ nb E Q u ⊆ nb (co E) P u := by
      intro b hb
      obtain ⟨hb,off⟩ := mem_sdiff.mp hb
      have bt := (mem_nb.mp hb).1
      have nil : nb E X a ∩ nb E X b = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        obtain ⟨hw,hb'⟩ := mem_inter.mp hw
        exact no ⟨b,hb,off,w,hw,g.sym (mem_nb.mp hb').2⟩
      have f := inter_est (nb_sub E X a) (nb_sub E X b)
      rw [nil,card_empty] at f
      have bp : b ∈ P := mem_filter.mpr ⟨bt,by unfold R at r9; omega⟩
      have ux := (mem_nb.mp hu).1
      exact mem_nb.mpr ⟨bp,fun e => (mem_sdiff.mp bt).2 (e ▸ ux),
        fun e => off (mem_nb.mpr ⟨hb,e⟩)⟩
    have b := le_trans (card_le_card h) (miss u (mem_nb.mp hu).1)
    have t := le_card_sdiff (nb E Q u) Q
    change 9 ≤ Q.card at size
    omega
  have rest : X ⊆ s \ H := fun _ h =>
    mem_sdiff.mpr ⟨g.sub h, fun h' => (mem_sdiff.mp (ht h')).2 h⟩
  have low := many_outside g.red hs (by
    intro u hu v hv
    refine le_trans ?_ (card_le_card (inter_subset_inter (nb_mono E rest u) (nb_mono E rest v)))
    have a := floor' u hu
    have b := floor' v hv
    have f := inter_est (nb_sub E X u) (nb_sub E X v)
    omega)
  by_cases large : 19 ≤ H.card
  · exact ⟨H,hs,large,low⟩
  have lp : L ⊆ P := fun _ h => mem_filter.mpr ⟨(mem_sdiff.mp h).1,
    le_trans (nt _ h) (by decide)⟩
  have small (u) (hu : u ∈ X) : (nb (co E) L u).card ≤ 4 :=
    le_trans (card_le_card (nb_mono _ lp u)) (miss u hu)
  have lc : L.card = 5 := by
    have k := Witness.cost (a:=11) (b:=4) (T:=X) (Z:=L) g.sym (by
      intro a ha
      have c := Witness.loss (E:=E) (mem_sdiff.mp (mem_sdiff.mp ha).1).2
      have h := nt _ ha
      omega) small
    have sum : L.card + H.card = T.card := card_sdiff_add_card_eq_card ht
    omega
  apply g.five (L:=L) sdiff_subset lc nt
  intro u hu
  have ul : u ∉ L := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hu
  have eq := Witness.loss (E:=E) ul
  have m := small u hu
  omega
end Board

theorem clique14 (hs : Sym E) (hi : Irr E) (size : s.card = 37)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 9)
    (xs : X ⊆ s) (xc : 14 ≤ X.card) (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) : Goal E s := by
  obtain ⟨R,rx,cr⟩ := exists_subset_card_eq xc
  have g : Board E s R :=
    ⟨hs,hi,size,red,blue,Nine.nine_floor hs hi size red blue,
      Subset.trans rx xs,cr,fun a ha b hb => cl a (rx ha) b (rx hb)⟩
  exact g.full

#print axioms clique14
/-- In a sparse 17-set with seven isolates, at most one outside vertex
can have at most three red edges to the isolates. -/
theorem near17 (hs : Sym E) (hi : Irr E) (size : s.card = 37)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 9)
    (zs : Z ⊆ s) (cz : Z.card = 17) (low : ∀ u ∈ Z, (nb E Z u).card < 7)
    (iz : I ⊆ Z) (ci : 7 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) :
    Goal E s := by
  have hd := Nine.nine_floor hs hi size red blue
  let Y := s \ Z
  let H := Y.filter (fun a => 4 ≤ (nb E I a).card)
  have cy : Y.card = 20 := by unfold Y; rw [card_sdiff_of_subset zs]; omega
  have hy : H ⊆ Y := filter_subset _ _
  have ys : Y ⊆ s := sdiff_subset
  have hsub := Subset.trans hy ys
  have hc : 19 ≤ H.card := by
    by_contra bad
    have sm (a) (ha : a ∈ Y \ H) : (nb E I a).card ≤ 3 := by
      have t : ¬ 4 ≤ (nb E I a).card :=
        fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
      omega
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp
      (show 1 < (Y \ H).card by rw [card_sdiff_of_subset hy]; omega)
    obtain ⟨u,hu,off⟩ := exists_mem_notMem_of_card_lt_card
      (show (nb E I a ∪ nb E I b).card < I.card by
        have p := card_union_le (nb E I a) (nb E I b)
        have f := sm a ha
        have h := sm b hb
        omega)
    have few (v) (hv : v ∈ ({a,b} : Finset V)) :
        v ∈ Y ∧ (nb E I v).card ≤ 3 ∧ ¬ E v u := by
      rcases mem_insert.mp hv with rfl|hv
      · exact ⟨(mem_sdiff.mp ha).1,sm _ ha,fun e => off (mem_union_left _ (mem_nb.mpr ⟨hu,e⟩))⟩
      obtain rfl := mem_singleton.mp hv
      exact ⟨(mem_sdiff.mp hb).1,sm _ hb,fun e => off (mem_union_right _ (mem_nb.mpr ⟨hu,e⟩))⟩
    have zu := iz hu
    have sub : ({a,b} : Finset V) ⊆ nb (co E) s u := by
      intro v hv
      obtain ⟨h,_,e⟩ := few v hv
      exact mem_nb.mpr ⟨ys h,fun eq => (mem_sdiff.mp h).2 (eq ▸ zu),fun k => e (hs k)⟩
    have zau : Z.erase u ⊆ nb (co E) s u := by
      intro v hv
      obtain ⟨ne,hv⟩ := mem_erase.mp hv
      exact mem_nb.mpr ⟨zs hv,ne.symm,isol u hu v hv⟩
    apply blue
    refine ⟨u,zs zu,blue_mixed_match (m:=7) (r:=7) (k:=2) sub zau ?_ (by decide)
      (by rw [card_erase_of_mem zu]; omega) ?_ (by simp [ab]) ?_⟩
    · exact disjoint_left.mpr (fun v hv hv' =>
        (mem_sdiff.mp (few v hv).1).2 (mem_erase.mp hv').2)
    · exact fun v hv => lt_of_le_of_lt (card_le_card (nb_mono E (erase_subset _ _) v))
        (low v (mem_erase.mp hv).2)
    · intro v hv
      obtain ⟨vy,dv,_⟩ := few v hv
      have vi : v ∉ I := fun h => (mem_sdiff.mp vy).2 (iz h)
      have q := Witness.loss (E:=E) vi
      have sub' : nb (co E) I v ⊆ insert u (nb (co E) (Z.erase u) v) := by
        intro w hw
        obtain ⟨hw,e⟩ := mem_nb.mp hw
        by_cases eq : w = u
        · exact mem_insert.mpr (Or.inl eq)
        exact mem_insert_of_mem (mem_nb.mpr ⟨mem_erase.mpr ⟨eq,iz hw⟩,e⟩)
      have f := le_trans (card_le_card sub') (card_insert_le _ _)
      omega
  have cross (a) (ha : a ∈ H) : 11 ≤ (nb E Z a).card := by
    by_contra bad
    have da := hd a (hsub ha)
    have s1 := outside_count E s Z a
    have ya : 7 ≤ (nb E Y a).card := by unfold Y; omega
    have sep : Disjoint I Y := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp h').2 (iz h))
    apply red
    refine ⟨a,hsub ha,across (nb_mono E (Subset.trans iz zs) a) (nb_mono E ys a)
      (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) sep) (mem_filter.mp ha).2 ?_⟩
    intro u hu
    have ui := (mem_nb.mp hu).1
    have du := hd u (zs (iz ui))
    have inY : nb E s u ⊆ Y := by
      intro v hv
      obtain ⟨hv,e⟩ := mem_nb.mp hv
      exact mem_sdiff.mpr ⟨hv,fun h => isol u ui v h e⟩
    have p := inter_est (nb_sub E Y a) inY
    have f : nb E Y a ∩ nb E s u ⊆ nb E (nb E Y a) u :=
      fun _ h => mem_nb.mpr ⟨(mem_inter.mp h).1,(mem_nb.mp (mem_inter.mp h).2).2⟩
    have t := card_le_card f
    omega
  have zh : Z ⊆ s \ H := fun _ h =>
    mem_sdiff.mpr ⟨zs h,fun h' => (mem_sdiff.mp (hy h')).2 h⟩
  refine ⟨H,hsub,hc,many_outside red hsub ?_⟩
  intro a ha b hb
  refine le_trans ?_ (card_le_card (inter_subset_inter (nb_mono E zh a) (nb_mono E zh b)))
  have l := cross a ha
  have r := cross b hb
  have t := inter_est (nb_sub E Z a) (nb_sub E Z b)
  omega

#print axioms near17
private theorem handshake (hs : Sym E) (hi : Irr E) (s : Finset V) :
    ∃ k : ℕ, (∑ x ∈ s, (nb E s x).card) = 2*k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k, hk⟩ := ih
    have self : nb E (insert a s) a = nb E s a := by
      ext x
      simp only [mem_nb, mem_insert]
      have := hi a
      grind
    have step (x : V) : (nb E (insert a s) x).card =
        (nb E s x).card + (if E a x then 1 else 0) := by
      by_cases h : E a x
      · have h' := hs h
        have pos : nb E (insert a s) x = insert a (nb E s x) := by
          ext z
          simp only [mem_nb, mem_insert]
          grind
        have na : a ∉ nb E s x := fun m => ha (mem_nb.mp m).1
        rw [pos, card_insert_of_notMem na, ite_eq_left h]
      · have h' : ¬ E x a := fun hxa => h (hs hxa)
        have neg : nb E (insert a s) x = nb E s x := by
          ext z
          simp only [mem_nb, mem_insert]
          grind
        rw [neg, ite_eq_right h, add_zero]
    have inc : (∑ x ∈ s, if E a x then 1 else 0 : ℕ) = (nb E s a).card := by
      rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), Nat.mul_one]
      rfl
    refine ⟨k + (nb E s a).card, ?_⟩
    rw [sum_insert ha, self, sum_congr rfl (fun x _ => step x), sum_add_distrib, hk, inc]
    omega

theorem parity37 (hs : Sym E) (hi : Irr E) (size : s.card = 37)
    (dg : ∀ x ∈ s, 17 ≤ (nb E s x).card) : ∃ x ∈ s, 18 ≤ (nb E s x).card := by
  by_contra bad
  have reg (x : V) (hx : x ∈ s) : (nb E s x).card = 17 := by
    have u : ¬ 18 ≤ (nb E s x).card := fun h => bad ⟨x, hx, h⟩
    have l := dg x hx
    omega
  obtain ⟨k, hk⟩ := handshake hs hi s
  rw [sum_const_nat reg, size] at hk
  omega

open NineCeiling LocalDegree
variable {U T : Finset V} {f : V → V} {p q i j : V}

structure Core (E : V → V → Prop) (s U T : Finset V) (f : V → V) : Prop where
  sym : Sym E
  irr : Irr E
  blue : ¬ Mat E s 4
  us : U ⊆ s
  ts : T ⊆ s
  nt : T.card = 6
  dis : Disjoint U T
  tri : ∀ i ∈ U, ∀ j ∈ U, ¬ E i j
  pairing : Paired E T f

namespace Core
variable (C : Core E s U T f)
include C

theorem mate (hx : x ∈ T) : f x ∈ T := (C.pairing x hx).1
theorem invol (hx : x ∈ T) : f (f x) = x := (C.pairing x hx).2.1
theorem diff (hx : x ∈ T) : x ≠ f x := (C.pairing x hx).2.2.1
theorem off (hi : i ∈ U) : i ∉ T := disjoint_left.mp C.dis hi
theorem sep (hx : x ∈ T) (hi : i ∈ U) : x ≠ i := fun e => C.off hi (e ▸ hx)
theorem clean (hx : x ∈ T) (hy : y ∈ T) (d : x ≠ y) : f x ≠ f y := by
  have h1 := C.invol hx
  have h2 := C.invol hy
  grind


theorem partner (hx : x ∈ T) (hi : i ∈ U) (hj : j ∈ U) (d : i ≠ j)
    (m : E x i) : ¬ E (f x) j := by
  by_contra mf
  have p := C.mate hx
  have dx := C.diff hx
  have cx := del2 hx p dx
  have size := C.nt
  have one := read_pairs (n := 2) (delete_pair C.pairing hx) (by omega)
  have io := C.off hi
  have jo := C.off hj
  have js := C.us hj
  have ps := C.ts p
  apply C.blue
  refine ⟨x,C.ts hx,i,C.us hi,C.sep hx hi,m,
          f x,?_,j,?_,C.sep p hj,mf,shrink one ?_⟩
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · intro t ht
    have ts := C.ts (mem_sdiff.mp ht).1
    simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
    grind


theorem cross (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ U) (hj : j ∈ U)
    (xy : x ≠ y) (ij : i ≠ j) (mx : E x i) (my : E y j) : ¬ E (f x) (f y) := by
  by_contra bad
  have np : y ≠ f x := fun h => (C.partner hx hi hj ij mx) (h ▸ my)
  have nq : x ≠ f y := fun h => (C.partner hy hj hi ij.symm my) (h ▸ mx)
  have px := C.mate hx
  have py := C.mate hy
  have dx := C.diff hx
  have dy := C.diff hy
  have pq := C.clean hx hy xy
  have hy' : y ∈ T \ {x,f x} := by simp [hy, xy.symm, np]
  have h1 := delete_pair C.pairing hx
  have c1 := del2 hx px dx
  have c2 := del2 hy' (h1 y hy').1 dy
  have size := C.nt
  have two := read_pairs (n := 1) (delete_pair h1 hy') (by omega)
  have io := C.off hi
  have jo := C.off hj
  have js := C.us hj
  have ys := C.ts hy
  have ps := C.ts px
  have qs := C.ts py
  apply C.blue
  refine ⟨x,C.ts hx,i,C.us hi,C.sep hx hi,mx,
          y,?_,j,?_,C.sep hy hj,my,
          f x,?_,f y,?_,pq,bad,shrink two ?_⟩
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · intro t ht
    have ts := C.ts (mem_sdiff.mp (mem_sdiff.mp ht).1).1
    simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
    grind

theorem two (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y)
    (dx : 1 < (nb E U x).card) (dy : 1 < (nb E U y).card) :
    ∃ W ⊆ s, U.card+2 ≤ W.card ∧ ∀ a ∈ W, ∀ b ∈ W, ¬ E a b := by
  have q (w) (hw : w ∈ T) (d : 1 < (nb E U w).card) (u) (hu : u ∈ U) : ¬ E (f w) u := by
    obtain ⟨v,hv,vu⟩ := exists_mem_ne d u
    exact C.partner hw (mem_nb.mp hv).1 hu vu (mem_nb.mp hv).2
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (nb E U x).card)
  obtain ⟨v,hv,vu⟩ := exists_mem_ne dy u
  have c := C.cross hx hy (mem_nb.mp hu).1 (mem_nb.mp hv).1 ne vu.symm
    (mem_nb.mp hu).2 (mem_nb.mp hv).2
  have e := C.clean hx hy ne
  have a := disjoint_right.mp C.dis (C.mate hx)
  have b := disjoint_right.mp C.dis (C.mate hy)
  refine ⟨insert (f x) (insert (f y) U),
    insert_subset (C.ts (C.mate hx)) (insert_subset (C.ts (C.mate hy)) C.us),?_,?_⟩
  · simp [e,a,b, Nat.add_assoc]
  intro z hz w hw
  have l := q x hx dx
  have r := q y hy dy
  have sym := C.sym
  have irr := C.irr
  have tri := C.tri
  simp only [mem_insert] at hz hw
  unfold Sym at sym
  unfold Irr at irr
  grind
end Core

end NineFind

open NineFind NineCeiling LocalDegree in
theorem find_small19 (hs : Sym E) (hi : Irr E) (size : s.card = 37)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 9) :
    ∃ Y ⊆ s, 19 ≤ Y.card ∧ ∀ y ∈ Y, (nb E Y y).card < 4 := by
  by_contra badgoal
  have hd := Nine.nine_floor hs hi size red blue
  obtain ⟨x,hx,dx⟩ := parity37 hs hi size hd
  obtain ⟨Y,yn,cy⟩ := exists_subset_card_eq dx
  have ys := Subset.trans yn (nb_sub _ _ _)
  have no : ¬ Mat E Y 4 := fun p => red ⟨x,hx,mat_mono p yn⟩
  obtain ⟨k,hk,mk,nk⟩ := getMax no
  obtain ⟨U,uy,cu,mu⟩ := unused mk
  have us := Subset.trans uy ys
  have cl (u) (hu : u ∈ U) (v) (hv : v ∈ U) : ¬ E u v := by
    intro e
    apply nk
    refine ⟨u,uy hu,v,uy hv,by intro eq; subst v; exact hi u e,e,mat_mono mu ?_⟩
    intro t ht
    simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
    grind
  have lim : ¬ 14 ≤ U.card := fun h => badgoal (clique14 hs hi size red blue us h cl)
  obtain rfl : k = 3 := by omega
  let R := Y \ U
  have ry : R ⊆ Y := sdiff_subset
  have cr : R.card = 6 := by unfold R; rw [card_sdiff_of_subset uy]; omega
  obtain ⟨g,hg⟩ := make_pairs hs mu (by change R.card = 2*3; omega)
  have C : Core E Y U R g :=
    ⟨hs,hi,no,uy,ry,cr,disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp h').2 h),cl,hg⟩
  have high : ∃ a ∈ R, ∀ v ∈ R, 1 < (nb E U v).card → 1 < (nb E U a).card := by
    by_cases h : ∃ a ∈ R, 1 < (nb E U a).card
    · obtain ⟨a,ha,h⟩ := h
      exact ⟨a,ha,fun _ _ _ => h⟩
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < R.card by omega)
    exact ⟨a,ha,fun v hv d => False.elim (h ⟨v,hv,d⟩)⟩
  obtain ⟨a,ha,mx⟩ := high
  let P := R.erase a
  have cp : P.card = 5 := by unfold P; rw [card_erase_of_mem ha,cr]
  have pr : P ⊆ R := erase_subset _ _
  have low (b) (hb : b ∈ P) : (nb E U b).card ≤ 1 := by
    by_contra bad
    have t := mx b (pr hb) (by omega)
    obtain ⟨W,wy,cw,l⟩ := C.two (pr hb) ha (mem_erase.mp hb).1 (by omega) (by omega)
    exact badgoal (clique14 hs hi size red blue (Subset.trans wy ys) (by omega) l)
  let Z := U ∪ P
  have zs : Z ⊆ s := union_subset us (Subset.trans pr (Subset.trans ry ys))
  have cz : Z.card = 17 := by
    unfold Z
    rw [card_union_of_disjoint (Disjoint.mono_right pr C.dis)]
    omega
  let I := U \ P.biUnion (nb E U)
  have ci : 7 ≤ I.card := by
    have b : (P.biUnion (nb E U)).card ≤ P.card * 1 := by
      refine le_trans card_biUnion_le ?_
      rw [← sum_const_nat (s:=P) (m:=1) (f:=fun _ => 1) (by intros; rfl)]
      exact sum_le_sum low
    have := le_card_sdiff (P.biUnion (nb E U)) U
    unfold I
    omega
  have iz : I ⊆ Z := Subset.trans sdiff_subset subset_union_left
  apply badgoal
  apply near17 hs hi size red blue zs cz _ iz ci
  · intro u hu v hv e
    obtain ⟨hu,no⟩ := mem_sdiff.mp hu
    rcases mem_union.mp hv with hv|hv
    · exact cl u hu v hv e
    exact no (mem_biUnion.mpr ⟨v,hv,mem_nb.mpr ⟨hu,hs e⟩⟩)
  · intro u hu
    have ub : nb E Z u ⊆ nb E U u ∪ P := by
      intro v hv
      obtain ⟨hv,e⟩ := mem_nb.mp hv
      rcases mem_union.mp hv with h|h
      · exact mem_union_left _ (mem_nb.mpr ⟨h,e⟩)
      exact mem_union_right _ h
    have d : (nb E U u).card ≤ 1 := by
      rcases mem_union.mp hu with h|h
      · have e : nb E U u = ∅ := by
          apply eq_empty_of_forall_notMem
          intro v hv
          exact cl u h v (mem_nb.mp hv).1 (mem_nb.mp hv).2
        simp [e]
      exact low u h
    have := le_trans (card_le_card ub) (card_union_le _ _)
    omega
#print axioms find_small19
end Fan
