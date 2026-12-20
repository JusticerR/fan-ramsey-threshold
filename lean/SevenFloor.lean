import FourCritical
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z P Q I : Finset V}
namespace SevenFloor
open TenCase
theorem near14 (hs : Sym E) (hi : Irr E) (size : s.card = 29)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 7)
    (zs : Z ⊆ s) (cz : Z.card = 14) (low : ∀ u ∈ Z, (nb E Z u).card < 5)
    (iz : I ⊆ Z) (ci : 10 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) :
    False := by
  let Y := s \ Z
  have ys : Y ⊆ s := sdiff_subset
  have ysize : Y.card = 15 := by
    have h := card_sdiff_add_card_eq_card zs
    have f := size
    unfold Y
    omega
  have yz : s \ Y = Z := by
    ext u
    simp only [Y,mem_sdiff]
    exact ⟨fun h => by by_contra no; exact h.2 ⟨h.1,no⟩, fun h => ⟨zs h,fun h' => h'.2 h⟩⟩
  have split (u) (hu : u ∈ Y) := near_clique hs (by decide) blue zs cz low iz isol hu
  have cross (u) (hu : u ∈ Y) (v) (hv : v ∈ Y) :
      4 ≤ (nb E (s \ Y) u ∩ nb E (s \ Y) v).card := by
    rw [yz]
    have p := inter_est (nb_sub E Z u) (nb_sub E Z v)
    have out (w) (hw : w ∈ Y) : 10 ≤ (nb E Z w).card := by
      rcases split w hw with h|h
      · exact le_trans ci (card_le_card h)
      · omega
    have u1 := out u hu
    have v1 := out v hv
    rcases split u hu with su|su
    · rcases split v hv with sv|sv
      · exact le_trans (by decide : 4 ≤ 10) (le_trans ci (card_le_card (subset_inter su sv)))
      omega
    omega
  have lowY := many_outside red ys cross
  obtain ⟨R,ry,cr,mr⟩ := Witness.pack (NarrowFloor.exists_edges hs hi (by decide : 2 ≤ 4) (by decide) (by decide) blue ys (by omega) lowY)
  have cost := Witness.cost (a := 1) (b := 1) (T := R) (Z := I) hs (by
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
  size : s.card = 29
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 7
  deg : ∀ v ∈ s, 12 ≤ (nb E s v).card
  sub : X ⊆ s
  card : X.card = 13
  cl : ∀ v ∈ X, ∀ w ∈ X, ¬ E v w

namespace Board
variable (g : Board E s X)
include g

theorem basic (a) (ha : a ∈ s \ X) : 4 ≤ (nb E X a).card := by
  by_contra bad
  obtain ⟨ha,na⟩ := mem_sdiff.mp ha
  have xc := g.card
  apply near14 g.sym g.irr g.size g.red g.blue (insert_subset ha g.sub)
    (by rw [card_insert_of_notMem na,xc]) _ (I:=X \ nb E X a)
    (Subset.trans sdiff_subset (subset_insert _ _)) (by
      have := le_card_sdiff (nb E X a) X
      omega)
  · intro u hu v hv e
    obtain ⟨hu,n⟩ := mem_sdiff.mp hu
    rcases mem_insert.mp hv with rfl|h
    · exact n (mem_nb.mpr ⟨(mem_sdiff.mp hu).1,g.sym e⟩)
    exact g.cl u hu v h e
  · intro u hu
    have p : nb E (insert a X) u ⊆ insert a (nb E X u) := by
      intro t ht
      simp only [mem_nb,mem_insert] at ht ⊢
      grind
    have b := le_trans (card_le_card p) (card_insert_le _ _)
    rcases mem_insert.mp hu with rfl|h
    · omega
    have f : nb E X u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      exact g.cl u h v (mem_nb.mp hv).1 (mem_nb.mp hv).2
    rw [f,card_empty] at b
    omega
theorem full : False := by
  let T := s \ X
  have ts : T ⊆ s := sdiff_subset
  have tc : T.card = 16 := by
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
      Q.card ≤ (nb E Q a).card + 4 := by
    have b := g.deg a (g.sub (px ha))
    have r := inter_est (dX a (px ha)) qt
    have w : nb E s a ∩ Q ⊆ nb E Q a :=
      fun _ h => mem_nb.mpr ⟨(mem_inter.mp h).2,(mem_nb.mp (mem_inter.mp h).1).2⟩
    have f := card_le_card w
    omega
  have xc := g.card
  let P := T.filter (fun z => (nb E X z).card ≤ 10)
  have pt : P ⊆ T := filter_subset _ _
  have miss (u) (hu : u ∈ X) : (nb (co E) P u).card ≤ 1 := by
    by_contra bad
    have nq : X.erase u ⊆ nb (co E) s u := by
      intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      exact mem_nb.mpr ⟨g.sub hz,ne.symm,g.cl u hu z hz⟩
    have se : Disjoint (nb (co E) P u) (X.erase u) := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp (pt (mem_nb.mp h).1)).2 (mem_erase.mp h').2)
    apply g.blue
    refine ⟨u,g.sub hu,blue_mixed_match (m:=1) (r:=5) (k:=2)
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
  have floor' (a) (ha : a ∈ T) : 8 ≤ (nb E X a).card := by
    by_contra bad
    have c := g.deg a (ts ha)
    have d := outside_count E s X a
    have size : 5 ≤ (nb E T a).card := by unfold T; omega
    let R := nb E X a
    let Q := nb E T a
    have sep : Disjoint R Q := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp (mem_nb.mp h').1).2 (mem_nb.mp h).1)
    have rr : R ⊆ nb E s a := nb_mono E g.sub a
    have qq : Q ⊆ nb E s a := nb_mono E ts a
    have r4 : 4 ≤ R.card := g.basic a ha
    apply g.red
    refine ⟨a,ts ha,?_⟩
    by_cases large : 6 ≤ R.card
    · apply EightFloor.asymmetric (b:=1) rr qq sep r4 size
      intro u hu
      refine le_trans (card_le_card ?_) (miss u (mem_nb.mp hu).1)
      intro v hv
      obtain ⟨hv,small,ne⟩ := mem_filter.mp hv
      have vt := (mem_nb.mp hv).1
      have vu : u ≠ v := by intro e; exact (mem_sdiff.mp vt).2 (e ▸ (mem_nb.mp hu).1)
      have p := inter_est (nb_sub E X a) (nb_sub E X v)
      unfold R at small large
      rw [codeg] at small
      exact mem_nb.mpr ⟨mem_filter.mpr ⟨vt,by omega⟩,vu,ne⟩
    have q8 : 7 ≤ Q.card := by unfold Q T; unfold R at large; omega
    apply improve rr qq sep r4
    · intro u hu
      have q := arms R Q (nb_sub _ _ _) (nb_sub _ _ _) u hu
      change 5 ≤ Q.card at size
      omega
    intro u hu sm
    by_contra no
    have r9 : 5 ≤ R.card := by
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
    change 5 ≤ Q.card at size
    omega
  have low (a) (ha : a ∈ T) : (nb E T a).card < 4 := by
    by_contra bad
    have da := floor' a ha
    have sep : Disjoint T X := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp h).2 h')
    apply g.red
    refine ⟨a,ts ha,improve (nb_mono E ts a) (nb_mono E g.sub a)
      (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) sep) (by omega) ?_ ?_⟩
    · intro v hv
      have b := floor' v (mem_nb.mp hv).1
      have t := inter_est (nb_sub E X a) (nb_sub E X v)
      rw [codeg]
      omega
    intro u hu d
    by_contra no
    obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
      (show (nb E (nb E X a) u).card < (nb E X a).card by omega)
    have wx := (mem_nb.mp hw).1
    have sub : nb E T a ⊆ nb (co E) P w := by
      intro v hv
      have vt := (mem_nb.mp hv).1
      have p : nb E (nb E X a) v ⊆ nb E (nb E X a) u := by
        intro i hi
        by_contra f
        exact no ⟨i,(mem_nb.mp hi).1,f,v,hv,(mem_nb.mp hi).2⟩
      have b := le_trans (card_le_card p) d
      rw [codeg] at b
      have t := inter_est (nb_sub E X a) (nb_sub E X v)
      exact mem_nb.mpr ⟨mem_filter.mpr ⟨vt,by omega⟩,fun e => (mem_sdiff.mp vt).2 (e ▸ wx),
        fun e => nw (p (mem_nb.mpr ⟨hw,g.sym e⟩))⟩
    have := le_trans (card_le_card sub) (miss w wx)
    omega
  obtain ⟨R,rt,cr,mr⟩ := Witness.pack (NarrowFloor.exists_edges g.sym g.irr
    (by decide : 2 ≤ 4) (by decide) (by decide) g.blue ts (by omega) low)
  have co1 (y) (hy : y ∈ T) : (nb (co E) X y).card ≤ 1 := by
    by_contra bad
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (Nat.lt_of_not_ge bad)
    have q := colour_balance E hy
    have r := low _ hy
    have sub : nb (co E) T y ⊆ nb (co E) s y \ {u,v} := by
      intro z hz
      have zt := (mem_nb.mp hz).1
      have ux := (mem_nb.mp hu).1
      have vx := (mem_nb.mp hv).1
      have out := (mem_sdiff.mp zt).2
      exact mem_sdiff.mpr ⟨nb_mono _ ts _ hz,by simp only [mem_insert,mem_singleton]; grind⟩
    apply g.blue
    refine ⟨y,ts hy,u,nb_mono _ g.sub _ hu,v,nb_mono _ g.sub _ hv,uv,
      ⟨uv,g.cl u (mem_nb.mp hu).1 v (mem_nb.mp hv).1⟩,
      mat_mono (blue_match_general (by decide : 4 ≤ 6) (by change 12 ≤ (nb (co E) T y).card; omega) ?_) sub⟩
    exact fun z hz => lt_of_le_of_lt (card_le_card (nb_mono E (nb_sub _ _ _) z))
      (low z (mem_nb.mp hz).1)
  have c := Witness.cost (a:=1) (b:=1) (T:=R) (Z:=X) g.sym (by
    intro u hu
    exact (Witness.at_least_one g.red (g.sub hu) (Subset.trans rt ts) mr).resolve_right
      (fun h => (mem_sdiff.mp (rt h)).2 hu)) (fun u hu => co1 u (rt hu))
  omega
end Board
theorem no_clique13 (hs : Sym E) (hi : Irr E) (size : s.card = 29)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 7)
    (xs : X ⊆ s) (xc : 13 ≤ X.card) (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) : False := by
  obtain ⟨R,rx,cr⟩ := exists_subset_card_eq xc
  have g : Board E s R :=
    ⟨hs,hi,size,red,blue,NarrowFloor.four_floor hs hi (by decide) size red blue,
      Subset.trans rx xs,cr,fun a ha b hb => cl a (rx ha) b (rx hb)⟩
  exact g.full

open NineCeiling LocalDegree in
theorem max16 (hs : Sym E) (hi : Irr E) (size : s.card = 29)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 7) (x) (hx : x ∈ s) :
    (nb E s x).card ≤ 16 := by
  by_contra h0
  obtain ⟨Y,yn,cy⟩ := exists_subset_card_eq (show 17 ≤ (nb E s x).card by omega)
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
  have lim : ¬ 13 ≤ U.card := fun h => (no_clique13 hs hi size red blue us h cl)
  obtain rfl : k = 3 := by omega
  let R := Y \ U
  have ry : R ⊆ Y := sdiff_subset
  have cr : R.card = 6 := by unfold R; rw [card_sdiff_of_subset uy]; omega
  obtain ⟨g,hg⟩ := make_pairs hs mu (by change R.card = 2*3; omega)
  have C : NineFind.Core E Y U R g :=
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
    exact (no_clique13 hs hi size red blue (Subset.trans wy ys) (by omega) l)
  let Z := U ∪ P
  have zs : Z ⊆ s := union_subset us (Subset.trans pr (Subset.trans ry ys))
  have cz : Z.card = 16 := by
    unfold Z
    rw [card_union_of_disjoint (Disjoint.mono_right pr C.dis)]
    omega
  let I := U \ P.biUnion (nb E U)
  have ci : 7 ≤ I.card := by
    have b : (P.biUnion (nb E U)).card ≤ 3 := EightFind.seen C ha low
    have := le_card_sdiff (P.biUnion (nb E U)) U
    unfold I
    omega
  have iz : I ⊆ Z := Subset.trans sdiff_subset subset_union_left
  apply blue
  apply NarrowFloor.finish hs hi (by decide : 2 ≤ 7) (by decide) zs (by omega)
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
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < I.card by omega)
  refine ⟨u,iz hu,card_eq_zero.mpr ?_⟩
  apply eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hv,e⟩ := mem_nb.mp hv
  obtain ⟨hu,no⟩ := mem_sdiff.mp hu
  rcases mem_union.mp hv with hv|hv
  · exact cl u hu v hv e
  exact no (mem_biUnion.mpr ⟨v,hv,mem_nb.mpr ⟨hu,hs e⟩⟩)
#print axioms no_clique13
#print axioms max16
end SevenFloor
end Fan
