import NineLow

/-! A blue 15-clique is impossible in any counterexample on 37 vertices. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z P Q I : Finset V}
  {x y z : V}
namespace NineSmall
variable {n : ℕ}
open TenCase

/-- In a 2n-set Z of small internal red degree, a point outside Z missing
a red isolate of Z must see every other point in Z in red. -/
theorem near_clique8 (hs : Sym E) (hn : 9 ≤ n) (blue : ¬ Has (co E) s n)
    (zs : Z ⊆ s) (cz : Z.card = 2*n) (low : ∀ u ∈ Z, (nb E Z u).card < 8)
    (iss : I ⊆ Z) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v)
    (hx : x ∈ s \ Z) :
    I ⊆ nb E Z x ∨ 2*n ≤ (nb E Z x).card + 1 := by
  by_cases k : I ⊆ nb E Z x
  · exact Or.inl k
  right
  obtain ⟨a,ha,na⟩ := not_subset.mp k
  have az := iss ha
  obtain ⟨hx,nx⟩ := mem_sdiff.mp hx
  have ax : co E a x :=
    ⟨fun h => nx (h ▸ az),fun e => na (mem_nb.mpr ⟨az,hs e⟩)⟩
  by_contra bad
  have ineq := le_card_sdiff (nb E Z x) Z
  obtain ⟨b,hb,ba⟩ := exists_mem_ne (show 1 < (Z \ nb E Z x).card by omega) a
  obtain ⟨hb,nb'⟩ := mem_sdiff.mp hb
  have xb : co E x b :=
    ⟨fun h => nx (h.symm ▸ hb),fun e => nb' (mem_nb.mpr ⟨hb,e⟩)⟩
  have left : 2*(n-1) ≤ (Z \ {a,b}).card := by
    have hd := le_card_sdiff ({a,b} : Finset V) Z
    have hp : ({a,b} : Finset V).card ≤ 2 := card_le_two
    omega
  have small (u) (hu : u ∈ Z \ {a,b}) : (nb E (Z \ {a,b}) u).card < 8 :=
    lt_of_le_of_lt (card_le_card (nb_mono E sdiff_subset u)) (low u (mem_sdiff.mp hu).1)
  have mat := blue_match_general (by omega : 8 ≤ n-1) left small
  have rem : Z \ {a,b} ⊆ nb (co E) s a \ {x,b} := by
    intro u hu
    obtain ⟨hu,hout⟩ := mem_sdiff.mp hu
    have hu' := zs hu
    have ne := isol a ha u hu
    simp only [mem_insert,mem_singleton] at hout
    simp only [mem_sdiff,mem_nb,mem_insert,mem_singleton,co]
    grind
  apply blue
  refine ⟨a,zs az,?_⟩
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),Mat]
  exact ⟨x,mem_nb.mpr ⟨hx,ax⟩,b,mem_nb.mpr ⟨zs hb,ba.symm,isol a ha b hb⟩,
    xb.1,xb,mat_mono mat rem⟩

theorem near18 (hs : Sym E) (hi : Irr E) (size : s.card = 37)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 9)
    (zs : Z ⊆ s) (cz : Z.card = 18) (low : ∀ u ∈ Z, (nb E Z u).card < 8)
    (iz : I ⊆ Z) (ci : 6 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) :
    False := by
  let Y := s \ Z
  have ys : Y ⊆ s := sdiff_subset
  have ysize : Y.card = 19 := by
    have h := card_sdiff_add_card_eq_card zs
    have f := size
    unfold Y
    omega
  have yz : s \ Y = Z := by
    ext u
    simp only [Y,mem_sdiff]
    exact ⟨fun h => by by_contra no; exact h.2 ⟨h.1,no⟩, fun h => ⟨zs h,fun h' => h'.2 h⟩⟩
  have split (u) (hu : u ∈ Y) := near_clique8 hs (by decide) blue zs cz low iz isol hu
  have cross (u) (hu : u ∈ Y) (v) (hv : v ∈ Y) :
      4 ≤ (nb E (s \ Y) u ∩ nb E (s \ Y) v).card := by
    rw [yz]
    have p := inter_est (nb_sub E Z u) (nb_sub E Z v)
    have out (w) (hw : w ∈ Y) : 6 ≤ (nb E Z w).card := by
      rcases split w hw with h|h
      · exact le_trans ci (card_le_card h)
      · omega
    have u1 := out u hu
    have v1 := out v hv
    rcases split u hu with su|su
    · rcases split v hv with sv|sv
      · exact le_trans (by decide : 4 ≤ 6) (le_trans ci (card_le_card (subset_inter su sv)))
      omega
    omega
  have lowY := many_outside red ys cross
  have match5 : Mat E Y 5 := by
    by_contra bad
    have b := active_bound (m:=4) (d:=3) hs hi bad (fun y hy => by have := lowY y hy; omega)
    obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
      (show (active E Y).card < Y.card by omega)
    have e : (nb E Y y).card = 0 :=
      Nat.eq_zero_of_not_pos (fun p => ny (mem_active.mpr ⟨hy,p⟩))
    exact blue (finish_blue_general hs hi (by decide : 2 ≤ 4) (by decide) ys
      (by omega) lowY ⟨y,hy,e⟩)
  obtain ⟨R,ry,cr,mr⟩ := Witness.pack match5
  have cost := Witness.cost (a := 2) (b := 1) (T := R) (Z := I) hs (by
    intro u hu
    by_contra bad
    have sub : R \ nb E s u ⊆ nb (co E) R u := by
      intro v hv
      obtain ⟨hv,no⟩ := mem_sdiff.mp hv
      refine mem_nb.mpr ⟨hv,?_,fun e => no (mem_nb.mpr ⟨ys (ry hv),e⟩)⟩
      intro e
      exact (mem_sdiff.mp (ry hv)).2 (e ▸ iz hu)
    have := card_le_card sub
    exact red ⟨u,zs (iz hu),Witness.shrink mr (by omega)⟩) (by
    intro u hu
    rcases split u (ry hu) with h|h
    · have empty : nb (co E) I u = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨hv,_,ne⟩ := mem_nb.mp hv
        exact ne (mem_nb.mp (h hv)).2
      simp [empty]
    have f := Witness.loss (E:=E) (mem_sdiff.mp (ry hu)).2
    have z := card_le_card (nb_mono (co E) iz u)
    omega)
  omega

structure Board (E : V → V → Prop) (s X : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 37
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 9
  deg : ∀ v ∈ s, 17 ≤ (nb E s v).card
  sub : X ⊆ s
  card : X.card = 15
  cl : ∀ v ∈ X, ∀ w ∈ X, ¬ E v w

namespace Board
variable (g : Board E s X)
include g

theorem few_low {L : Finset V} (ls : L ⊆ s \ X)
    (nt : ∀ u ∈ L, (nb E X u).card ≤ 3) : L.card ≤ 2 := by
  by_contra bad
  obtain ⟨R,rl,cr⟩ := exists_subset_card_eq (show 3 ≤ L.card by omega)
  have rt := Subset.trans rl ls
  let Z := X ∪ R
  let I := X \ R.biUnion (nb E X)
  have xc := g.card
  have sep : Disjoint X R :=
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (rt h')).2 h)
  have zs : Z ⊆ s := union_subset g.sub (Subset.trans rt sdiff_subset)
  have cz : Z.card = 18 := by unfold Z; rw [card_union_of_disjoint sep,xc,cr]
  have ci : 6 ≤ I.card := by
    have b : (R.biUnion (nb E X)).card ≤ R.card * 3 := by
      refine le_trans card_biUnion_le ?_
      rw [← sum_const_nat (s:=R) (m:=3) (f:=fun _ => 3) (by intros; rfl)]
      exact sum_le_sum (fun i hi => nt _ (rl hi))
    have := le_card_sdiff (R.biUnion (nb E X)) X
    unfold I
    omega
  have iz : I ⊆ Z := Subset.trans sdiff_subset subset_union_left
  apply near18 g.sym g.irr g.size g.red g.blue zs cz _ iz ci
  · intro u hu v hv e
    obtain ⟨hu,no⟩ := mem_sdiff.mp hu
    rcases mem_union.mp hv with hv|hv
    · exact g.cl u hu v hv e
    exact no (mem_biUnion.mpr ⟨v,hv,mem_nb.mpr ⟨hu,g.sym e⟩⟩)
  · intro u hu
    have ub : nb E Z u ⊆ nb E X u ∪ R := by
      intro v hv
      obtain ⟨hv,e⟩ := mem_nb.mp hv
      rcases mem_union.mp hv with h|h
      · exact mem_union_left _ (mem_nb.mpr ⟨h,e⟩)
      exact mem_union_right _ h
    have d : (nb E X u).card ≤ 3 := by
      rcases mem_union.mp hu with h|h
      · have e : nb E X u = ∅ := by
          apply eq_empty_of_forall_notMem
          intro v hv
          exact g.cl u h v (mem_nb.mp hv).1 (mem_nb.mp hv).2
        simp [e]
      exact nt u (rl h)
    have := le_trans (card_le_card ub) (card_union_le _ _)
    omega

theorem full : False := by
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
  have lc : L.card ≤ 2 := g.few_low sdiff_subset nt
  have tc : T.card = 22 := by
    have h := card_sdiff_add_card_eq_card g.sub
    have s0 := g.size
    have x0 := g.card
    unfold T
    omega
  have hc : 20 ≤ H.card := by
    have h : L.card + H.card = T.card := card_sdiff_add_card_eq_card ht
    omega
  have dX (a) (ha : a ∈ X) : nb E s a ⊆ T := by
    intro b hb
    obtain ⟨hb,e⟩ := mem_nb.mp hb
    exact mem_sdiff.mpr ⟨hb,fun h => g.cl a ha b h e⟩
  have arms (P Q : Finset V) (px : P ⊆ X) (qt : Q ⊆ T) (a) (ha : a ∈ P) :
      Q.card ≤ (nb E Q a).card + 5 := by
    have b := g.deg a (g.sub (px ha))
    have r := inter_est (dX a (px ha)) qt
    have w : nb E s a ∩ Q ⊆ nb E Q a :=
      fun _ h => mem_nb.mpr ⟨(mem_inter.mp h).2,(mem_nb.mp (mem_inter.mp h).1).2⟩
    have f := card_le_card w
    omega
  have xc := g.card
  let P := T.filter (fun z => (nb E X z).card ≤ 10)
  have pt : P ⊆ T := filter_subset _ _
  have miss (u) (hu : u ∈ X) : (nb (co E) P u).card ≤ 3 := by
    by_contra bad
    have nq : X.erase u ⊆ nb (co E) s u := by
      intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      exact mem_nb.mpr ⟨g.sub hz,ne.symm,g.cl u hu z hz⟩
    have se : Disjoint (nb (co E) P u) (X.erase u) := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp (pt (mem_nb.mp h).1)).2 (mem_erase.mp h').2)
    apply g.blue
    refine ⟨u,g.sub hu,blue_mixed_match (m:=1) (r:=5) (k:=4)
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
  have floor' (a) (ha : a ∈ H) : 10 ≤ (nb E X a).card := by
    by_contra bad
    have c := g.deg a (hs ha)
    have d := outside_count E s X a
    have size : 8 ≤ (nb E T a).card := by unfold T; omega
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
      change 8 ≤ Q.card at size
      omega
    intro u hu sm
    by_contra no
    have r9 : 9 ≤ R.card := by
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
    change 8 ≤ Q.card at size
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
  have bound : (L.biUnion (nb E X)).card ≤ L.card * 3 := by
    refine le_trans card_biUnion_le ?_
    rw [← sum_const_nat (s:=L) (m:=3) (f:=fun _ => 3) (by intros; rfl)]
    exact sum_le_sum nt
  obtain ⟨u,hu,off⟩ := exists_mem_notMem_of_card_lt_card
    (show (L.biUnion (nb E X)).card < X.card by omega)
  have pass : nb E s u ⊆ nb E H u := by
    intro b hb
    refine mem_nb.mpr ⟨?_,(mem_nb.mp hb).2⟩
    by_contra bad
    exact off (mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨dX _ hu hb,bad⟩,
      mem_nb.mpr ⟨hu,g.sym (mem_nb.mp hb).2⟩⟩)
  exact Nine.limit16 g.sym g.irr g.red g.blue hs hc low (g.sub hu)
    (le_trans (show 16 ≤ (nb E s u).card by have := g.deg u (g.sub hu); omega)
      (card_le_card pass))
end Board

theorem no_clique15 (hs : Sym E) (hi : Irr E) (size : s.card = 37)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 9)
    (xs : X ⊆ s) (xc : 15 ≤ X.card) (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) : False := by
  obtain ⟨R,rx,cr⟩ := exists_subset_card_eq xc
  have g : Board E s R :=
    ⟨hs,hi,size,red,blue,Nine.nine_floor hs hi size red blue,
      Subset.trans rx xs,cr,fun a ha b hb => cl a (rx ha) b (rx hb)⟩
  exact g.full

#print axioms no_clique15
end NineSmall
end Fan
