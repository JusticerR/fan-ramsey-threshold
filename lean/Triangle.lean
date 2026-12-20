import Wide

/-! Exclusion of a triangle whose edges all have red codegree at most four
when the degree and order force the three-set union estimate to equality. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
variable {x y z : V}

private theorem tight_count (hsize : s.card = 33) (hmin : ∀ t ∈ s, 15 ≤ (nb E s t).card)
    (hx : x ∈ s) (hy : y ∈ wide E s x) (hz : z ∈ wide E s x) (hzy : z ∈ wide E s y) :
    (nb E s x ∩ nb E s y).card = 4 ∧ Disjoint (nb E s x ∩ nb E s y) (nb E s z) := by
  have a := hmin x hx
  have b := hmin y (wide_sub E s x hy)
  have c := hmin z (wide_sub E s x hz)
  have u := (mem_wide.mp hy).2.2
  have v := (mem_wide.mp hz).2.2
  have w := (mem_wide.mp hzy).2.2
  have eq := card_union_add_card_inter (nb E s x) (nb E s y)
  have t := inter_est (union_subset (nb_sub E s x) (nb_sub E s y)) (nb_sub E s z)
  rw [union_inter_distrib_right] at t
  have k := card_union_add_card_inter (nb E s x ∩ nb E s z) (nb E s y ∩ nb E s z)
  refine ⟨by omega,disjoint_left.mpr ?_⟩
  intro i hi hi'
  obtain ⟨hix,hiy⟩ := mem_inter.mp hi
  have pos : 0 < ((nb E s x ∩ nb E s z) ∩ (nb E s y ∩ nb E s z)).card :=
    card_pos.mpr ⟨i,mem_inter.mpr ⟨mem_inter.mpr ⟨hix,hi'⟩,mem_inter.mpr ⟨hiy,hi'⟩⟩⟩
  omega

private theorem pack_four (hi : Irr E) {a b c : V} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (da : 4 ≤ (nb E s a).card)
    (db : 4 ≤ (nb E s b).card) (dc : 5 ≤ (nb E s c).card) : Mat E s 3 := by
  obtain ⟨p,hp,np⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b,c} : Finset V).card < (nb E s a).card from
      lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨q,hq,nq⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,p,c} : Finset V).card < (nb E s b).card from
      lt_of_le_of_lt card_le_three db)
  obtain ⟨r,hr,nr⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,p,b,q} : Finset V).card < (nb E s c).card from
      lt_of_le_of_lt card_le_four dc)
  obtain ⟨hp,eap⟩ := mem_nb.mp hp
  obtain ⟨hq,ebq⟩ := mem_nb.mp hq
  obtain ⟨hr,ecr⟩ := mem_nb.mp hr
  have hap : a ≠ p := by intro e; exact hi _ (e ▸ eap)
  have hbq : b ≠ q := by intro e; exact hi _ (e ▸ ebq)
  have hcr : c ≠ r := by intro e; exact hi _ (e ▸ ecr)
  simp only [mem_insert,mem_singleton] at np nq nr
  refine ⟨a,ha,p,hp,hap,eap,b,?_,q,?_,hbq,ebq,c,?_,r,?_,hcr,ecr,True.intro⟩ <;>
    simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind

/-- Every incident edge at a vertex of a tight triangle is wide. -/
private theorem tight_wide (hs : Sym E) (hi : Irr E) (hr : ¬ Has E s 3) (hsize : s.card = 33)
    (hmin : ∀ t ∈ s, 15 ≤ (nb E s t).card) (hx : x ∈ s) (hy : y ∈ wide E s x)
    (hz : z ∈ wide E s x) (hzy : z ∈ wide E s y) :
    nb E s x ⊆ wide E s x := by
  intro v hv
  refine mem_sdiff.mpr ⟨hv,?_⟩
  intro bad
  have hy' := (mem_sdiff.mp hy).1
  have hz' := (mem_sdiff.mp hz).1
  have hyz : y ≠ z := by
    intro h
    exact hi _ (h ▸ (mem_wide.mp hzy).2.1)
  have hyv : y ≠ v := fun h => (mem_sdiff.mp hy).2 (h.symm ▸ bad)
  have hzv : z ≠ v := fun h => (mem_sdiff.mp hz).2 (h.symm ▸ bad)
  have dy : 4 ≤ (nb E (nb E s x) y).card := by
    rw [codeg]
    exact le_of_eq (tight_count hsize hmin hx hy hz hzy).1.symm
  have dz : 4 ≤ (nb E (nb E s x) z).card := by
    rw [codeg]
    exact le_of_eq (tight_count hsize hmin hx hz hy
      (wide_flip hs (wide_sub E s x hy) hzy)).1.symm
  exact hr ⟨x,hx,pack_four hi hy' hz' hv hyz hyv hzv dy dz (mem_filter.mp bad).2⟩

/-- Three points in an independent set, each of degree at least three,
can be greedily matched to three points outside the set. -/
private theorem pack_independent {A : Finset V} (sub : A ⊆ s) (size : 3 ≤ A.card)
    (deg : ∀ a ∈ A, 3 ≤ (nb E s a).card)
    (sep : ∀ a ∈ A, Disjoint A (nb E s a)) : Mat E s 3 := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp size
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (deg a ha))
  obtain ⟨q,hq,nq⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_lt_of_le (by simp : ({p} : Finset V).card < 3) (deg b hb))
  obtain ⟨r,hr,nr⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_le_two (a := p) (b := q)) (Nat.lt_of_succ_le (deg c hc)))
  have np : p ∉ A := fun v => disjoint_left.mp (sep a ha) v hp
  have nq' : q ∉ A := fun v => disjoint_left.mp (sep b hb) v hq
  have nr' : r ∉ A := fun v => disjoint_left.mp (sep c hc) v hr
  obtain ⟨hp,eap⟩ := mem_nb.mp hp
  obtain ⟨hq,ebq⟩ := mem_nb.mp hq
  obtain ⟨hr,ecr⟩ := mem_nb.mp hr
  have sa := sub ha
  have sb := sub hb
  have sc := sub hc
  simp only [mem_insert,mem_singleton] at nq nr
  refine ⟨a,sa,p,hp,?_,eap,b,?_,q,?_,?_,ebq,c,?_,r,?_,?_,ecr,True.intro⟩ <;>
    (try simp only [mem_sdiff,mem_insert,mem_singleton]) <;> grind

/-- In a hypothetical wide triangle at order 33, the common neighbours of
two vertices form an independent set of four points, all of degree four
in the red neighbourhood of either vertex. This gives a red 3-fan. -/
theorem no_tight_triangle (hs : Sym E) (hi : Irr E) (hr : ¬ Has E s 3)
    (hsize : s.card = 33) (hmin : ∀ t ∈ s, 15 ≤ (nb E s t).card)
    (hx : x ∈ s) (hy : y ∈ wide E s x) : Disjoint (wide E s x) (wide E s y) := by
  apply disjoint_left.mpr
  intro z hz hz'
  have hy' := wide_sub E s x hy
  have hx' := wide_flip hs hx hy
  have allx := tight_wide hs hi hr hsize hmin hx hy hz hz'
  have ally := tight_wide hs hi hr hsize hmin hy' hx' hz' hz
  let A := nb E s x ∩ nb E s y
  have size : 3 ≤ A.card := by
    have h : A.card = 4 := (tight_count hsize hmin hx hy hz hz').1
    omega
  have deg (a) (ha : a ∈ A) : 3 ≤ (nb E (nb E s x) a).card := by
    obtain ⟨ax,ay⟩ := mem_inter.mp ha
    rw [codeg,(tight_count hsize hmin hx (allx ax) hy (wide_flip hs hy' (ally ay))).1]
    decide
  have sep (a) (ha : a ∈ A) : Disjoint A (nb E (nb E s x) a) := by
    obtain ⟨ax,ay⟩ := mem_inter.mp ha
    exact Disjoint.mono_right (nb_mono E (nb_sub E s x) a)
      (tight_count hsize hmin hx hy (allx ax) (ally ay)).2
  exact hr ⟨x,hx,pack_independent inter_subset_left size deg sep⟩

#print axioms no_tight_triangle
end Fan
