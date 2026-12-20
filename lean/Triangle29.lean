import Wide

/-! At order 29, a putative wide triangle forces a codegree-four edge.
The four common neighbours then force a three-edge matching in a link. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
variable {x y z : V}

private theorem count29 (hsize : s.card = 29) (hmin : ∀ t ∈ s, 13 ≤ (nb E s t).card)
    (hx : x ∈ s) (hy : y ∈ wide E s x) (hz : z ∈ wide E s x) (hzy : z ∈ wide E s y) :
    10 ≤ (nb E s x ∩ nb E s y).card + (nb E s x ∩ nb E s z).card +
      (nb E s y ∩ nb E s z).card ∧
    2 ≤ ((nb E (nb E s x) z) \ nb E (nb E s x) y).card := by
  have a := hmin x hx
  have b := hmin y (wide_sub E s x hy)
  have c := hmin z (wide_sub E s x hz)
  have u := (mem_wide.mp hy).2.2
  have w := (mem_wide.mp hzy).2.2
  have eq := card_union_add_card_inter (nb E s x) (nb E s y)
  have t := inter_est (union_subset (nb_sub E s x) (nb_sub E s y)) (nb_sub E s z)
  rw [union_inter_distrib_right] at t
  have k := card_union_add_card_inter (nb E s x ∩ nb E s z) (nb E s y ∩ nb E s z)
  rw [codeg,codeg,card_sdiff]
  have rwInt : (nb E s x ∩ nb E s y) ∩ (nb E s x ∩ nb E s z) =
      (nb E s x ∩ nb E s z) ∩ (nb E s y ∩ nb E s z) := by
    ext i
    simp only [mem_inter]
    grind
  rw [rwInt]
  omega

private theorem outside29 (hsize : s.card = 29) (hmin : ∀ t ∈ s, 13 ≤ (nb E s t).card)
    (hx : x ∈ s) (hy : y ∈ wide E s x) (hz : z ∈ wide E s x) (hzy : z ∈ wide E s y) :
    ∃ p ∈ nb E (nb E s x) z, p ∉ nb E (nb E s x) y ∧ p ≠ y := by
  obtain ⟨p,hp,ne⟩ := exists_mem_ne (count29 hsize hmin hx hy hz hzy).2 y
  exact ⟨p,(mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2,ne⟩

private theorem four_local (hi : Irr E) (nom : ¬ Mat E s 3) (hy : y ∈ s)
    (card : (nb E s y).card = 4) (hz : z ∈ nb E s y) (dz : (nb E s z).card ≤ 4)
    (out : ∃ p ∈ nb E s z, p ∉ nb E s y ∧ p ≠ y) :
    ∀ a ∈ nb E s y, (nb E s a).card ≤ 4 := by
  intro a ha
  by_contra bad
  obtain ⟨p,hp,np,py⟩ := out
  have az : a ≠ z := by intro e; subst a; omega
  obtain ⟨q,hq,nq⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,z} : Finset V).card < (nb E s y).card from
      lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨r,hr,nr⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z,p,y,q} : Finset V).card < (nb E s a).card from
      lt_of_le_of_lt card_le_four (by omega))
  have ny : y ∉ nb E s y := fun h => hi _ (mem_nb.mp h).2
  have sa := (mem_nb.mp ha).1
  have sz := (mem_nb.mp hz).1
  obtain ⟨hp,ezp⟩ := mem_nb.mp hp
  have sq := (mem_nb.mp hq).1
  have eyq := (mem_nb.mp hq).2
  obtain ⟨hr,ear⟩ := mem_nb.mp hr
  have ar : a ≠ r := by intro e; exact hi _ (e ▸ ear)
  simp only [mem_insert,mem_singleton] at nq nr
  apply nom
  refine ⟨z,sz,p,hp,?_,ezp,y,?_,q,?_,?_,eyq,a,?_,r,?_,ar,ear,True.intro⟩ <;>
    (try simp only [mem_sdiff,mem_insert,mem_singleton]) <;> grind

/-- In the link of a triangle vertex, suppose all four neighbours of y
have a neighbour away from y and its neighbourhood. Each of the four
has degree at most two. An extra edge allows a matching on three pairs. -/
private theorem small_local (hi : Irr E) (nom : ¬ Mat E s 3) (hy : y ∈ s)
    (card : (nb E s y).card = 4) (hz : z ∈ nb E s y)
    (out : ∀ a ∈ nb E s y, ∃ p ∈ nb E s a, p ∉ nb E s y ∧ p ≠ y) :
    (nb E s z).card ≤ 2 := by
  by_contra bad
  obtain ⟨p,hp,np,py⟩ := out z hz
  obtain ⟨q,hq,nq⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,y} : Finset V).card < (nb E s z).card from lt_of_le_of_lt card_le_two (by omega))
  have ht : 1 < (nb E s y \ {z,q}).card := by
    have l := le_card_sdiff ({z,q} : Finset V) (nb E s y)
    have m : ({z,q} : Finset V).card ≤ 2 := card_le_two
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp ht
  obtain ⟨ha,na⟩ := mem_sdiff.mp ha
  obtain ⟨hb,nB⟩ := mem_sdiff.mp hb
  obtain ⟨t,ht,nt,ty⟩ := out a ha
  have ny : y ∉ nb E s y := fun h => hi _ (mem_nb.mp h).2
  have sa := (mem_nb.mp ha).1
  have sb := (mem_nb.mp hb).1
  have eyb := (mem_nb.mp hb).2
  have sz := (mem_nb.mp hz).1
  obtain ⟨hp,ezp⟩ := mem_nb.mp hp
  obtain ⟨hq,ezq⟩ := mem_nb.mp hq
  obtain ⟨ht,eat⟩ := mem_nb.mp ht
  have zq : z ≠ q := by intro e; exact hi _ (e ▸ ezq)
  simp only [mem_insert,mem_singleton] at nq na nB
  apply nom
  by_cases h : q = t
  · refine ⟨z,sz,p,hp,?_,ezp,a,?_,t,?_,?_,eat,y,?_,b,?_,?_,eyb,True.intro⟩ <;>
      (try simp only [mem_sdiff,mem_insert,mem_singleton]) <;> grind
  · refine ⟨z,sz,q,hq,zq,ezq,a,?_,t,?_,?_,eat,y,?_,b,?_,?_,eyb,True.intro⟩ <;>
      (try simp only [mem_sdiff,mem_insert,mem_singleton]) <;> grind

private theorem all_wide29 (hi : Irr E) (hr : ¬ Has E s 3) (hsize : s.card = 29)
    (hmin : ∀ t ∈ s, 13 ≤ (nb E s t).card) (hx : x ∈ s) (hy : y ∈ wide E s x)
    (hz : z ∈ wide E s x) (hzy : z ∈ wide E s y)
    (cxy : (nb E s x ∩ nb E s y).card = 4) :
    ∀ a ∈ nb E s x ∩ nb E s y, a ∈ wide E s x := by
  have sub := four_local hi (s := nb E s x) (fun m => hr ⟨x,hx,m⟩)
    (mem_sdiff.mp hy).1 (by rw [codeg]; exact cxy)
    (z := z) (by rw [codeg]; exact mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp hzy).1⟩)
    (by rw [codeg]; exact (mem_wide.mp hz).2.2) (outside29 hsize hmin hx hy hz hzy)
  intro a ha
  obtain ⟨ha1,ha2⟩ := mem_nb.mp (mem_inter.mp ha).1
  refine mem_wide.mpr ⟨ha1,ha2,?_⟩
  rw [← codeg]
  exact sub a (by rw [codeg]; exact ha)

private theorem small29 (hs : Sym E) (hi : Irr E) (hr : ¬ Has E s 3) (hsize : s.card = 29)
    (hmin : ∀ t ∈ s, 13 ≤ (nb E s t).card) (hx : x ∈ s) (hy : y ∈ wide E s x)
    (hz : z ∈ wide E s x) (hzy : z ∈ wide E s y)
    (cxy : (nb E s x ∩ nb E s y).card = 4) :
    (nb E s x ∩ nb E s z).card ≤ 2 := by
  have wx := all_wide29 hi hr hsize hmin hx hy hz hzy cxy
  have wy := all_wide29 hi hr hsize hmin (wide_sub E s x hy) (wide_flip hs hx hy)
    hzy hz (by rw [inter_comm]; exact cxy)
  rw [← codeg]
  apply small_local hi (fun m => hr ⟨x,hx,m⟩) (mem_sdiff.mp hy).1
  · rw [codeg]; exact cxy
  · rw [codeg]; exact mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp hzy).1⟩
  · intro a ha
    rw [codeg] at ha
    exact outside29 hsize hmin hx hy (wx a ha) (wy a (by rw [inter_comm]; exact ha))

private theorem impossible29 (hs : Sym E) (hi : Irr E) (hr : ¬ Has E s 3) (hsize : s.card = 29)
    (hmin : ∀ t ∈ s, 13 ≤ (nb E s t).card) (hx : x ∈ s) (hy : y ∈ wide E s x)
    (hz : z ∈ wide E s x) (hzy : z ∈ wide E s y)
    (cxy : (nb E s x ∩ nb E s y).card = 4) : False := by
  have u := small29 hs hi hr hsize hmin hx hy hz hzy cxy
  have v := small29 hs hi hr hsize hmin (wide_sub E s x hy) (wide_flip hs hx hy)
    hzy hz (by rw [inter_comm]; exact cxy)
  have k := (count29 hsize hmin hx hy hz hzy).1
  omega

theorem no_triangle29 (hs : Sym E) (hi : Irr E) (hr : ¬ Has E s 3)
    (hsize : s.card = 29) (hmin : ∀ t ∈ s, 13 ≤ (nb E s t).card)
    (hx : x ∈ s) (hy : y ∈ wide E s x) : Disjoint (wide E s x) (wide E s y) := by
  apply disjoint_left.mpr
  intro z hz hz'
  have hys := wide_sub E s x hy
  have k := (count29 hsize hmin hx hy hz hz').1
  have a := (mem_wide.mp hy).2.2
  have b := (mem_wide.mp hz).2.2
  have c := (mem_wide.mp hz').2.2
  by_cases h1 : (nb E s x ∩ nb E s y).card = 4
  · exact impossible29 hs hi hr hsize hmin hx hy hz hz' h1
  by_cases h2 : (nb E s x ∩ nb E s z).card = 4
  · exact impossible29 hs hi hr hsize hmin hx hz hy (wide_flip hs hys hz') h2
  exact impossible29 hs hi hr hsize hmin hys hz' (wide_flip hs hx hy)
    (wide_flip hs hx hz) (by omega)

#print axioms no_triangle29
end Fan
