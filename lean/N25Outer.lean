import N25Pair

namespace Fan.N25.Link
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s U R Y Z I D : Finset V} {x y z : V} {g : V → V}
variable (G : Link E s x U R)
include G

theorem seen_on_edge (iu : I ⊆ U) (iso : ∀ i ∈ I, ∀ r ∈ R, ¬ E i r)
    (ci : 3 ≤ I.card) (hy : y ∈ s \ (U ∪ R)) (hz : z ∈ s \ (U ∪ R))
    (yz : E y z) (i) (hi : i ∈ I) : E y i := by
  by_contra miss
  have cov := G.cover iu iso hy i hi miss
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp
    (show 1 < (I.erase i).card by rw [card_erase_of_mem hi]; omega)
  obtain ⟨w,hw,zw⟩ : ∃ w ∈ I.erase i, E z w := by
    by_cases p : E z a
    · exact ⟨a,ha,p⟩
    exact ⟨b,hb,G.no_double iu iso hz (mem_erase.mp ha).2 p (iu (mem_erase.mp hb).2) ne⟩
  obtain ⟨wi,hw⟩ := mem_erase.mp hw
  have yw := G.no_double iu iso hy hi miss (iu hw) wi.symm
  have zn := (mem_sdiff.mp hz).2
  have zr : z ∉ R := fun h => zn (mem_union_right _ h)
  have wr := disjoint_left.mp G.sep (iu hw)
  have ne : z ≠ w := fun e => zn (e.symm ▸ mem_union_left _ (iu hw))
  apply G.red
  refine ⟨y,(mem_sdiff.mp hy).1,z,mem_nb.mpr ⟨(mem_sdiff.mp hz).1,yz⟩,
    w,mem_nb.mpr ⟨G.subU (iu hw),yw⟩,ne,zw,mat_mono G.mat ?_⟩
  intro r hr
  exact mem_sdiff.mpr ⟨cov hr,by simp only [mem_insert,mem_singleton]; grind⟩

theorem outside_small (iu : I ⊆ U) (iso : ∀ i ∈ I, ∀ r ∈ R, ¬ E i r)
    (ci : 4 ≤ I.card) :
    ∃ Y ⊆ s, Y.card = 13 ∧ ∀ y ∈ Y, (nb E Y y).card < 4 := by
  let Y := s \ (U ∪ R)
  have zs := Subset.trans G.sub (nb_sub _ _ _)
  have cy : Y.card = 13 := by
    unfold Y
    rw [card_sdiff_of_subset zs,card_union_of_disjoint G.sep,G.cu,G.cr,G.size]
  refine ⟨Y,sdiff_subset,cy,?_⟩
  intro y hy
  by_contra! p
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (nb E Y y).card by omega)
  obtain ⟨hz,yz⟩ := mem_nb.mp hz
  have IY : I ⊆ nb E s y := fun i hi =>
    mem_nb.mpr ⟨G.subU (iu hi),G.seen_on_edge iu iso (by omega) hy hz yz i hi⟩
  have dis : Disjoint (nb E Y y) I := disjoint_left.mpr (fun i hi h =>
    (mem_sdiff.mp (mem_nb.mp hi).1).2 (mem_union_left _ (iu h)))
  apply G.red
  refine ⟨y,(mem_sdiff.mp hy).1,across (nb_mono E (show Y ⊆ s from sdiff_subset) y)
    IY dis p ?_⟩
  intro t ht
  obtain ⟨ht,yt⟩ := mem_nb.mp ht
  exact le_trans ci (card_le_card (fun i hi =>
    mem_nb.mpr ⟨hi,G.seen_on_edge iu iso (by omega) ht hy (G.sym yt) i hi⟩))

#print axioms outside_small

theorem off_rest (iu : I ⊆ U) (iso : ∀ i ∈ I, ∀ r ∈ R, ¬ E i r)
    (ci : 3 ≤ I.card) (hy : y ∈ s \ (U ∪ R))
    {a b : V} (ha : a ∈ nb E s y \ I) (hb : b ∈ nb E s y \ I)
    (cnt : 3 ≤ (nb E (s \ (U ∪ R)) y \ {a,b}).card) : ¬ E a b := by
  intro ab
  have ne : a ≠ b := fun eq => G.irr _ (eq ▸ ab)
  let Q := nb E (s \ (U ∪ R)) y \ {a,b}
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Q.card from lt_of_lt_of_le (by decide : 0 < 3) cnt)
  obtain ⟨hz,yz⟩ := mem_nb.mp (mem_sdiff.mp hz).1
  have sub : I ⊆ nb E s y \ {a,b} := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_nb.mpr ⟨G.subU (iu hi),G.seen_on_edge iu iso ci hy hz yz _ hi⟩,?_⟩
    have h1 := (mem_sdiff.mp ha).2
    have h2 := (mem_sdiff.mp hb).2
    simp only [mem_insert,mem_singleton]
    grind
  have subQ : Q ⊆ nb E s y \ {a,b} :=
    sdiff_subset_sdiff (nb_mono E sdiff_subset y) (Subset.refl _)
  have dis : Disjoint Q I := disjoint_left.mpr (fun i hi h =>
    (mem_sdiff.mp (mem_nb.mp (mem_sdiff.mp hi).1).1).2 (mem_union_left _ (iu h)))
  apply G.red
  refine ⟨y,(mem_sdiff.mp hy).1,a,(mem_sdiff.mp ha).1,b,(mem_sdiff.mp hb).1,ne,ab,
    across subQ sub dis cnt ?_⟩
  intro t ht
  obtain ⟨ht,yt⟩ := mem_nb.mp (mem_sdiff.mp ht).1
  exact le_trans ci (card_le_card (fun i hi =>
    mem_nb.mpr ⟨hi,G.seen_on_edge iu iso ci ht hy (G.sym yt) i hi⟩))

theorem large_blue (iu : I ⊆ U) (iso : ∀ i ∈ I, ∀ r ∈ R, ¬ E i r)
    (ci : I.card = 3) (hy : y ∈ s \ (U ∪ R))
    (hc : 5 ≤ (nb E (s \ (U ∪ R)) y).card) :
    ∃ X ⊆ s, 8 ≤ X.card ∧ ∀ a ∈ X, ∀ b ∈ X, ¬ E a b := by
  have ha := G.deg y (mem_sdiff.mp hy).1
  have hb := le_card_sdiff I (nb E s y)
  refine ⟨nb E s y \ I,Subset.trans sdiff_subset (nb_sub _ _ _),by omega,?_⟩
  intro a ha b hb
  apply G.off_rest iu iso (by omega) hy ha hb
  have := le_card_sdiff ({a,b} : Finset V) (nb E (s \ (U ∪ R)) y)
  have : ({a,b} : Finset V).card ≤ 2 := card_le_two
  omega

#print axioms large_blue

open NineFind NineCeiling

theorem active_bound (iu : I ⊆ U) (ci : I.card = 3)
    (act : ∀ i ∈ U \ I, ∃ r ∈ R, E i r) {A : Finset V}
    (sub : A ⊆ (U \ I) ∪ R) (cl : ∀ a ∈ A, ∀ b ∈ A, ¬ E a b)
    (degree : ∀ u ∈ U \ I, u ∈ A → 2 ≤ (nb E R u).card) : A.card ≤ 3 := by
  let T := U \ I
  have ct : T.card = 3 := by unfold T;rw [card_sdiff_of_subset iu,G.cu,ci]
  obtain ⟨f,p⟩ := make_pairs G.sym G.mat G.cr
  have C : Core E (nb E s x) U R f :=
    ⟨G.sym,G.irr,fun m => G.red ⟨x,G.hx,m⟩,Subset.trans subset_union_left G.sub,
      Subset.trans subset_union_right G.sub,G.cr,G.sep,G.cl,p⟩
  have tu : T ⊆ U := sdiff_subset
  have : Nonempty V := ⟨x⟩
  choose! r hr er using act
  let B (t) := ({r t, f (r t)} : Finset V)
  have br (u) (hu : u ∈ T) : B u ⊆ R := by
    exact insert_subset (hr u hu) (singleton_subset_iff.mpr (C.mate (hr u hu)))
  have unique (u) (hu : u ∈ T) (v) (hv : v ∈ T) (a) (ha : a ∈ B u) (e : E v a) : u = v := by
    have eq : a = r u ∨ a = f (r u) := by simpa [B] using ha
    rcases eq with rfl|rfl
    · exact card_le_one.mp (G.low _ (hr u hu)) u (mem_nb.mpr ⟨tu hu,G.sym (er u hu)⟩)
        v (mem_nb.mpr ⟨tu hv,G.sym e⟩)
    exact Classical.byContradiction (fun d =>
      C.partner (hr u hu) (tu hu) (tu hv) d (G.sym (er u hu)) (G.sym e))
  have dis : (T : Set V).PairwiseDisjoint B := by
    intro u hu v hv ne
    apply disjoint_left.mpr
    intro w hw hw'
    apply ne
    apply unique u hu v hv (r v) _ (er v hv)
    have wr : w = r v ∨ w = f (r v) := by simpa [B] using hw'
    have t : w = r u ∨ w = f (r u) := by simpa [B] using hw
    have h1 := C.invol (hr u hu)
    have h2 := C.invol (hr v hv)
    simp only [B,mem_insert,mem_singleton]
    grind
  have eq : T.biUnion B = R := by
    apply eq_of_subset_of_card_le (fun w hw => by
      obtain ⟨u,hu,hw⟩ := mem_biUnion.mp hw
      exact br u hu hw)
    rw [card_biUnion dis,sum_const_nat (m:=2) (by
      intro u hu
      simp [B,C.diff (hr u hu)]),ct,G.cr]
  have cover (u) (hu : u ∈ T) : nb E R u ⊆ B u := by
    intro a ha
    obtain ⟨ha,e⟩ := mem_nb.mp ha
    obtain ⟨v,hv,hv'⟩ := mem_biUnion.mp (show a ∈ T.biUnion B from eq.symm ▸ ha)
    exact unique v hv u hu a hv' e ▸ hv'
  let D (u) := A ∩ insert u (B u)
  have one (u) (hu : u ∈ T) : (D u).card ≤ 1 := by
    have nr : ¬ (r u ∈ A ∧ f (r u) ∈ A) :=
      fun h => cl _ h.1 _ h.2 (p _ (hr u hu)).2.2.2
    have uf (ha : u ∈ A) : r u ∉ A ∧ f (r u) ∉ A := by
      have full := eq_of_subset_of_card_le (cover u hu)
        (le_trans (show (B u).card ≤ 2 from card_le_two) (degree u hu ha))
      have h (t) (ht : t ∈ B u) (a : t ∈ A) : False :=
        cl u ha t a (mem_nb.mp (full.symm ▸ ht)).2
      exact ⟨h _ (by simp [B]),h _ (by simp [B])⟩
    apply card_le_one.mpr
    intro a ha b hb
    simp only [D,mem_inter,mem_insert,B,mem_singleton] at ha hb
    grind
  have ad : A ⊆ T.biUnion D := by
    intro a ha
    rcases mem_union.mp (sub ha) with h|h
    · exact mem_biUnion.mpr ⟨a,h,mem_inter.mpr ⟨ha,mem_insert_self _ _⟩⟩
    obtain ⟨u,hu,h⟩ := mem_biUnion.mp (show a ∈ T.biUnion B from eq.symm ▸ h)
    exact mem_biUnion.mpr ⟨u,hu,mem_inter.mpr ⟨ha,mem_insert_of_mem h⟩⟩
  have b : (T.biUnion D).card ≤ T.card * 1 := by
    refine le_trans card_biUnion_le ?_
    rw [← sum_const_nat (s:=T) (m:=1) (f:=fun _ => 1) (by intros; rfl)]
    exact sum_le_sum one
  have := card_le_card ad
  omega
#print axioms active_bound

theorem dichotomy (iu : I ⊆ U) (iso : ∀ i ∈ I, ∀ r ∈ R, ¬ E i r)
    (ci : I.card = 3) (act : ∀ i ∈ U \ I, ∃ r ∈ R, E i r) :
    (∃ Y ⊆ s, Y.card = 13 ∧ ∀ y ∈ Y, (nb E Y y).card < 4) ∨
    (∃ X ⊆ s, 8 ≤ X.card ∧ ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) := by
  let Z := U ∪ R
  let Y := s \ Z
  have zs : Z ⊆ s := Subset.trans G.sub (nb_sub _ _ _)
  have cy : Y.card = 13 := by
    unfold Y Z
    rw [card_sdiff_of_subset zs,card_union_of_disjoint G.sep,G.cu,G.cr,G.size]
  by_cases g : ∃ y ∈ Y, 5 ≤ (nb E Y y).card
  · obtain ⟨y,hy,p⟩ := g
    exact Or.inr (G.large_blue iu iso ci hy p)
  left
  refine ⟨Y,sdiff_subset,cy,?_⟩
  intro y hy
  by_contra! high
  let Q := nb E Y y
  have cq : Q.card = 4 := by
    have h : ¬ 5 ≤ (nb E Y y).card := fun k => g ⟨y,hy,k⟩
    unfold Q; omega
  let A := (nb E s y \ I) \ Q
  have asub : A ⊆ (U \ I) ∪ R := by
    intro a ha
    obtain ⟨ha,nq⟩ := mem_sdiff.mp ha
    obtain ⟨ha,n⟩ := mem_sdiff.mp ha
    obtain ⟨ha,e⟩ := mem_nb.mp ha
    have hz : a ∈ Z := Classical.byContradiction (fun h =>
      nq (mem_nb.mpr ⟨mem_sdiff.mpr ⟨ha,h⟩,e⟩))
    exact mem_union.mpr ((mem_union.mp hz).imp_left (fun hu => mem_sdiff.mpr ⟨hu,n⟩))
  have off (a) (ha : a ∈ A) (b) (hb : b ∈ nb E s y \ I) : ¬ E a b := by
    apply G.off_rest iu iso (by omega) hy (mem_sdiff.mp ha).1 hb
    apply le_trans (b := (Q \ {b}).card)
    · have := le_card_sdiff ({b} : Finset V) Q
      rw [card_singleton] at this
      omega
    apply card_le_card
    intro t ht
    obtain ⟨ht,n⟩ := mem_sdiff.mp ht
    have nt : t ≠ a := fun e => (mem_sdiff.mp ha).2 (e ▸ ht)
    exact mem_sdiff.mpr ⟨ht,by simp only [mem_insert]; tauto⟩
  have cl (a) (ha : a ∈ A) (b) (hb : b ∈ A) := off _ ha _ (mem_sdiff.mp hb).1
  have d (u) (hu : u ∈ U \ I) (ha : u ∈ A) : 2 ≤ (nb E R u).card := by
    have uu := (mem_sdiff.mp hu).1
    have sub : nb E s u ⊆ nb E R u ∪ (Y \ Q) := by
      intro t ht
      obtain ⟨ht,e⟩ := mem_nb.mp ht
      by_cases tr : t ∈ R
      · exact mem_union_left _ (mem_nb.mpr ⟨tr,e⟩)
      have ty : t ∈ Y := mem_sdiff.mpr ⟨ht,fun h =>
        (mem_union.mp h).elim (fun k => G.cl _ uu _ k e) tr⟩
      apply mem_union_right
      refine mem_sdiff.mpr ⟨ty,fun tq => off _ ha t (mem_sdiff.mpr ⟨?_,?_⟩) e⟩
      · exact mem_nb.mpr ⟨ht,(mem_nb.mp tq).2⟩
      · exact fun h => G.cl _ uu _ (iu h) e
    have t := le_trans (G.deg u (G.subU uu)) (le_trans (card_le_card sub) (card_union_le _ _))
    have qy : Q ⊆ Y := nb_sub _ _ _
    rw [card_sdiff_of_subset qy,cy,cq] at t
    omega
  have la := G.active_bound iu ci act asub cl d
  have l1 := le_card_sdiff I (nb E s y)
  have l2 := le_card_sdiff Q (nb E s y \ I)
  have deg := G.deg y (mem_sdiff.mp hy).1
  unfold A at la
  omega

#print axioms dichotomy
end Fan.N25.Link
