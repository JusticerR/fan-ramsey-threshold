import SevClique
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s X Y Z P Q I A B : Finset V} {x y z : V}
namespace Sev

def Fill (E : V → V → Prop) (Z : Finset V) (m : ℕ) : Prop :=
  ∀ D ⊆ Z, 2*m ≤ D.card → Mat (co E) D m

/-- In a 2n-set Z of small internal red degree, a point outside Z missing
a red isolate of Z must see every other point in Z in red. -/
theorem wide (hs : Sym E) {n : ℕ} (hn : 1 ≤ n) (blue : ¬ Has (co E) s n)
    (zs : Z ⊆ s) (cz : Z.card = 2*n) (fill : Fill E Z (n-1))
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
  have mat := fill _ sdiff_subset left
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

theorem close14 (hs : Sym E) (size : s.card = 29) (red : ¬ Has E s 4)
    (blue : ¬ Has (co E) s 7) (no : NoSide E s 15)
    (zs : Z ⊆ s) (cz : Z.card = 14) (fill : Fill E Z 6)
    (iz : I ⊆ Z) (ci : 5 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) : False := by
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
  have split (u) (hu : u ∈ Y) := wide hs (by decide) blue zs cz fill iz isol hu
  have cross (u) (hu : u ∈ Y) (v) (hv : v ∈ Y) :
      4 ≤ (nb E (s \ Y) u ∩ nb E (s \ Y) v).card := by
    rw [yz]
    have p := inter_est (nb_sub E Z u) (nb_sub E Z v)
    have out (w) (hw : w ∈ Y) : 5 ≤ (nb E Z w).card := by
      rcases split w hw with h|h
      · exact le_trans ci (card_le_card h)
      · omega
    have u1 := out u hu
    have v1 := out v hv
    rcases split u hu with su|su
    · rcases split v hv with sv|sv
      · exact le_trans (by decide : 4 ≤ 5) (le_trans ci (card_le_card (subset_inter su sv)))
      omega
    omega
  have lowY := many_outside red ys cross
  exact no Y ys ysize lowY

theorem double (hs : Sym E) (blue : ¬ Has (co E) s 7)
    (zs : Z ⊆ s) (cz : Z.card = 13) (fill : Fill E Z 5)
    (iz : I ⊆ Z) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) {u a b : V}
    (hu : u ∈ I) (ha : a ∈ s \ Z) (hb : b ∈ s \ Z) (ab : a ≠ b)
    (na : ¬ E a u) (nbad : ¬ E b u)
    (da : (nb E Z a).card ≤ 10) (db : (nb E Z b).card ≤ 10) : False := by
  have uz := iz hu
  obtain ⟨ha,az⟩ := mem_sdiff.mp ha
  obtain ⟨hb,bz⟩ := mem_sdiff.mp hb
  obtain ⟨p,hp,pu⟩ := exists_mem_ne
    (show 1 < (Z \ nb E Z a).card by have := le_card_sdiff (nb E Z a) Z; omega) u
  obtain ⟨q,hq,no⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,p} : Finset V).card < (Z \ nb E Z b).card by
      have f : ({u,p} : Finset V).card ≤ 2 := card_le_two
      have := le_card_sdiff (nb E Z b) Z
      omega)
  obtain ⟨hp,off⟩ := mem_sdiff.mp hp
  obtain ⟨hq,off'⟩ := mem_sdiff.mp hq
  simp only [mem_insert,mem_singleton,not_or] at no
  have ap : co E a p := ⟨by grind,fun e => off (mem_nb.mpr ⟨hp,e⟩)⟩
  have bq : co E b q := ⟨by grind,fun e => off' (mem_nb.mpr ⟨hq,e⟩)⟩
  have sub (v) (hv : v ∈ Z) (ne : v ≠ u) : v ∈ nb (co E) s u :=
    mem_nb.mpr ⟨zs hv,ne.symm,isol u hu v hv⟩
  have bu : b ∈ nb (co E) s u := mem_nb.mpr ⟨hb,by grind,fun e => nbad (hs e)⟩
  have qu := sub q hq no.1
  have m := fill (Z \ {u,p,q}) sdiff_subset (by
    have h := le_card_sdiff ({u,p,q} : Finset V) Z
    have t : ({u,p,q} : Finset V).card ≤ 3 := card_le_three
    omega)
  apply blue
  refine ⟨u,zs uz,a,mem_nb.mpr ⟨ha,by grind,fun e => na (hs e)⟩,
    p,sub p hp pu,ap.1,ap,b,?_,q,?_,bq.1,bq,mat_mono m ?_⟩
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · intro t ht
    obtain ⟨ht,nt⟩ := mem_sdiff.mp ht
    simp only [mem_insert,mem_singleton] at nt
    have := sub t ht (by grind)
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind

theorem close13 (hs : Sym E) (size : s.card = 29)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 7) (no : NoSide E s 15)
    (hd : ∀ x ∈ s, 13 ≤ (nb E s x).card)
    (zs : Z ⊆ s) (cz : Z.card = 13) (fill : Fill E Z 5)
    (iz : I ⊆ Z) (ci : 7 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) : False := by
  let Y := s \ Z
  let H := Y.filter (fun a => 4 ≤ (nb E I a).card)
  have cy : Y.card = 16 := by unfold Y; rw [card_sdiff_of_subset zs]; omega
  have hy : H ⊆ Y := filter_subset _ _
  have ys : Y ⊆ s := sdiff_subset
  have hsub := Subset.trans hy ys
  have hc : 15 ≤ H.card := by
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
    have missing (w) (hw : w ∈ Y \ H) : (nb E Z w).card ≤ 10 := by
      have q := inter_est iz (nb_sub E Z w)
      have sub : I ∩ nb E Z w ⊆ nb E I w :=
        fun _ h => mem_nb.mpr ⟨(mem_inter.mp h).1,(mem_nb.mp (mem_inter.mp h).2).2⟩
      have := le_trans (card_le_card sub) (sm w hw)
      omega
    exact double hs blue zs cz fill iz isol hu (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ab
      (fun e => off (mem_union_left _ (mem_nb.mpr ⟨hu,e⟩)))
      (fun e => off (mem_union_right _ (mem_nb.mpr ⟨hu,e⟩))) (missing a ha) (missing b hb)
  have cross (a) (ha : a ∈ H) : 9 ≤ (nb E Z a).card := by
    by_contra bad
    have da := hd a (hsub ha)
    have s1 := outside_count E s Z a
    have ya : 5 ≤ (nb E Y a).card := by unfold Y; omega
    have sep : Disjoint I Y := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp h').2 (iz h))
    have no4 : ¬ Mat E (nb E s a) 4 := fun m => red ⟨a,hsub ha,m⟩
    obtain ⟨A,ap,B,bq,off,p⟩ := absent_cross (nb_mono E (Subset.trans iz zs) a)
      (nb_mono E ys a) (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) sep) no4
    have ca := card_le_card ap
    have cb := card_le_card bq
    have occ := (mem_filter.mp ha).2
    obtain ⟨i,hii⟩ := card_pos.mp (show 0 < A.card by omega)
    have ii := (mem_nb.mp (ap hii)).1
    have di := hd i (zs (iz ii))
    have inY : nb E s i ⊆ Y := by
      intro v hv
      obtain ⟨hv,e⟩ := mem_nb.mp hv
      exact mem_sdiff.mpr ⟨hv,fun h => isol i ii v h e⟩
    have by' := Subset.trans bq (nb_sub _ _ _)
    have cap := card_le_card (union_subset by' inY)
    rw [card_union_of_disjoint (show Disjoint B (nb E s i) from
      disjoint_left.mpr (fun _ h h' => off _ hii _ h (mem_nb.mp h').2))] at cap
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < B.card by omega)
    have low (v) (hv : v ∈ B) : (nb E Z v).card ≤ 10 := by
      have az := Subset.trans (Subset.trans ap (nb_sub _ _ _)) iz
      have t := card_le_card (union_subset az (nb_sub E Z v))
      rw [card_union_of_disjoint (show Disjoint A (nb E Z v) from
        disjoint_left.mpr (fun _ h h' => off _ h _ hv (hs (mem_nb.mp h').2)))] at t
      omega
    exact double hs blue zs cz fill iz isol ii (by' hx) (by' hy) ne
      (fun e => off _ hii _ hx (hs e)) (fun e => off _ hii _ hy (hs e))
      (low x hx) (low y hy)
  have zh : Z ⊆ s \ H := fun _ h =>
    mem_sdiff.mpr ⟨zs h,fun h' => (mem_sdiff.mp (hy h')).2 h⟩
  apply no.larger hsub hc
  apply many_outside red hsub
  intro a ha b hb
  refine le_trans ?_ (card_le_card (inter_subset_inter (nb_mono E zh a) (nb_mono E zh b)))
  have l := cross a ha
  have r := cross b hb
  have t := inter_est (nb_sub E Z a) (nb_sub E Z b)
  omega

#print axioms close13
#print axioms close14
end Sev
end Fan
