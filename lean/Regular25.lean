import Wide

/-! A direct proof whenever all red degrees are at least half the other vertices.
The local triangle argument generalizes the order 29 bound to 3δ ≥ |V|+10. -/
namespace Fan
namespace StrictRegion
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
variable {x y z : V}

private theorem countStrong (hsize : 25 ≤ s.card) (hmin : ∀ t ∈ s, s.card ≤ 2*(nb E s t).card+1)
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

private theorem outsideStrong (hsize : 25 ≤ s.card) (hmin : ∀ t ∈ s, s.card ≤ 2*(nb E s t).card+1)
    (hx : x ∈ s) (hy : y ∈ wide E s x) (hz : z ∈ wide E s x) (hzy : z ∈ wide E s y) :
    ∃ p ∈ nb E (nb E s x) z, p ∉ nb E (nb E s x) y ∧ p ≠ y := by
  obtain ⟨p,hp,ne⟩ := exists_mem_ne (countStrong hsize hmin hx hy hz hzy).2 y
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

private theorem all_wideStrong (hi : Irr E) (hr : ¬ Has E s 3) (hsize : 25 ≤ s.card)
    (hmin : ∀ t ∈ s, s.card ≤ 2*(nb E s t).card+1) (hx : x ∈ s) (hy : y ∈ wide E s x)
    (hz : z ∈ wide E s x) (hzy : z ∈ wide E s y)
    (cxy : (nb E s x ∩ nb E s y).card = 4) :
    ∀ a ∈ nb E s x ∩ nb E s y, a ∈ wide E s x := by
  have sub := four_local hi (s := nb E s x) (fun m => hr ⟨x,hx,m⟩)
    (mem_sdiff.mp hy).1 (by rw [codeg]; exact cxy)
    (z := z) (by rw [codeg]; exact mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp hzy).1⟩)
    (by rw [codeg]; exact (mem_wide.mp hz).2.2) (outsideStrong hsize hmin hx hy hz hzy)
  intro a ha
  obtain ⟨ha1,ha2⟩ := mem_nb.mp (mem_inter.mp ha).1
  refine mem_wide.mpr ⟨ha1,ha2,?_⟩
  rw [← codeg]
  exact sub a (by rw [codeg]; exact ha)

private theorem smallStrong (hs : Sym E) (hi : Irr E) (hr : ¬ Has E s 3) (hsize : 25 ≤ s.card)
    (hmin : ∀ t ∈ s, s.card ≤ 2*(nb E s t).card+1) (hx : x ∈ s) (hy : y ∈ wide E s x)
    (hz : z ∈ wide E s x) (hzy : z ∈ wide E s y)
    (cxy : (nb E s x ∩ nb E s y).card = 4) :
    (nb E s x ∩ nb E s z).card ≤ 2 := by
  have wx := all_wideStrong hi hr hsize hmin hx hy hz hzy cxy
  have wy := all_wideStrong hi hr hsize hmin (wide_sub E s x hy) (wide_flip hs hx hy)
    hzy hz (by rw [inter_comm]; exact cxy)
  rw [← codeg]
  apply small_local hi (fun m => hr ⟨x,hx,m⟩) (mem_sdiff.mp hy).1
  · rw [codeg]; exact cxy
  · rw [codeg]; exact mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp hzy).1⟩
  · intro a ha
    rw [codeg] at ha
    exact outsideStrong hsize hmin hx hy (wx a ha) (wy a (by rw [inter_comm]; exact ha))

private theorem impossibleStrong (hs : Sym E) (hi : Irr E) (hr : ¬ Has E s 3) (hsize : 25 ≤ s.card)
    (hmin : ∀ t ∈ s, s.card ≤ 2*(nb E s t).card+1) (hx : x ∈ s) (hy : y ∈ wide E s x)
    (hz : z ∈ wide E s x) (hzy : z ∈ wide E s y)
    (cxy : (nb E s x ∩ nb E s y).card = 4) : False := by
  have u := smallStrong hs hi hr hsize hmin hx hy hz hzy cxy
  have v := smallStrong hs hi hr hsize hmin (wide_sub E s x hy) (wide_flip hs hx hy)
    hzy hz (by rw [inter_comm]; exact cxy)
  have k := (countStrong hsize hmin hx hy hz hzy).1
  omega

theorem no_triangleStrong (hs : Sym E) (hi : Irr E) (hr : ¬ Has E s 3)
    (hsize : 25 ≤ s.card) (hmin : ∀ t ∈ s, s.card ≤ 2*(nb E s t).card+1)
    (hx : x ∈ s) (hy : y ∈ wide E s x) : Disjoint (wide E s x) (wide E s y) := by
  apply disjoint_left.mpr
  intro z hz hz'
  have hys := wide_sub E s x hy
  have k := (countStrong hsize hmin hx hy hz hz').1
  have a := (mem_wide.mp hy).2.2
  have b := (mem_wide.mp hz).2.2
  have c := (mem_wide.mp hz').2.2
  by_cases h1 : (nb E s x ∩ nb E s y).card = 4
  · exact impossibleStrong hs hi hr hsize hmin hx hy hz hz' h1
  by_cases h2 : (nb E s x ∩ nb E s z).card = 4
  · exact impossibleStrong hs hi hr hsize hmin hx hz hy (wide_flip hs hys hz') h2
  exact impossibleStrong hs hi hr hsize hmin hys hz' (wide_flip hs hx hy)
    (wide_flip hs hx hz) (by omega)

end StrictRegion

open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
variable {x y z : V}

structure StrictRegion (E : V → V → Prop) (s : Finset V) : Prop where
  large : 25 ≤ s.card
  sym : Sym E
  irr : Irr E
  red : ¬ Has E s 3
  bound : ∀ t ∈ s, s.card ≤ 2*(nb E s t).card+1

namespace StrictRegion
variable (d : StrictRegion E s)
include d

theorem triangle (hx : x ∈ s) (hy : y ∈ wide E s x) :
    Disjoint (wide E s x) (wide E s y) :=
  no_triangleStrong d.sym d.irr d.red d.large d.bound hx hy

theorem degree (hx : x ∈ s) : s.card ≤ 2*(wide E s x).card + 5 := by
  have a := d.bound x hx
  have b := heavy_two d.sym d.irr d.red hx
  have c := wide_card E s x
  omega

theorem budget (hx : x ∈ s) : 2*s.card ≤ 5*(wide E s x).card := by
  have a := d.degree hx
  have b := d.large
  omega

theorem full (hx : x ∈ s) (eq : 5*(wide E s x).card ≤ 2*s.card) :
    2 ≤ (heavy E s x).card := by
  have a := d.bound x hx
  have b := d.large
  have c := wide_card E s x
  omega

theorem block (hx : x ∈ s) (hy : y ∈ wide E s x)
    (hd : 2 ≤ (heavy E s y).card) (hz : z ∈ heavy E s x) :
    z ∉ wide E s y := by
  intro hz'
  have h := wide_flip d.sym hx hy
  exact saturated d.sym d.irr d.red (wide_sub E s x hy) hd (mem_sdiff.mp h).1
    (mem_sdiff.mp hz').1 (mem_sdiff.mp h).2 (mem_sdiff.mp hz').2 (mem_heavy.mp hz).2.1

/-- A five-cycle in the retained graph would attain equality at all five
vertices and leave zero deficit. The heavy neighbours give positive deficit. -/
theorem pentagon {a b c f g : V} (ha : a ∈ s)
    (ab : b ∈ wide E s a) (bc : c ∈ wide E s b) (cf : f ∈ wide E s c)
    (fg : g ∈ wide E s f) (ga : a ∈ wide E s g) : False := by
  have hb := wide_sub E s a ab
  have hc := wide_sub E s b bc
  have hf := wide_sub E s c cf
  have hg := wide_sub E s f fg
  have ag := wide_flip d.sym hg ga
  have k := deficit_bound (wide_sub E s a) (wide_sub E s b) (wide_sub E s c)
    (wide_sub E s f) (wide_sub E s g) (d.triangle ha ab) (d.triangle hb bc)
    (d.triangle hc cf) (d.triangle hf fg) (d.triangle hg ga)
  have aa := d.budget ha
  have bb := d.budget hb
  have cc := d.budget hc
  have ff := d.budget hf
  have gg := d.budget hg
  have a2 := d.full ha (by omega)
  have b2 := d.full hb (by omega)
  have g2 := d.full hg (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (heavy E s a).card)
  have ni : i ∉ wide E s a := fun h => (mem_sdiff.mp h).2 hi
  have inside : i ∈ deficit s (wide E s a) (wide E s b) (wide E s c)
      (wide E s f) (wide E s g) :=
    deficit_mem (mem_heavy.mp hi).1 ni (d.block ha ab b2 hi) (d.block ha ag g2 hi)
  have h := card_pos.mpr (show (deficit s (wide E s a) (wide E s b) (wide E s c)
      (wide E s f) (wide E s g)).Nonempty from ⟨i,inside⟩)
  omega

theorem side {n : ℕ} (size : s.card = 4*n+1) :
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ y ∈ t, ∀ z ∈ t, z ∉ wide E s y := by
  have sz := d.large
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < s.card by omega)
  have du := d.degree hu
  let t := s.filter (fun y => (wide E s u ∩ wide E s y).Nonempty)
  have tb : t ⊆ s := filter_subset _ _
  by_cases k : 2*n+1 ≤ t.card
  · refine ⟨t,tb,k,?_⟩
    intro y hy z hz h
    obtain ⟨p,hp⟩ := (mem_filter.mp hy).2
    obtain ⟨q,hq⟩ := (mem_filter.mp hz).2
    obtain ⟨up,yp⟩ := mem_inter.mp hp
    obtain ⟨uq,zq⟩ := mem_inter.mp hq
    exact d.pentagon hu up (wide_flip d.sym (tb hy) yp) h zq (wide_flip d.sym hu uq)
  refine ⟨s \ t, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset tb]
    omega
  · intro y hy z hz e
    obtain ⟨hy1,hy2⟩ := mem_sdiff.mp hy
    obtain ⟨hz1,hz2⟩ := mem_sdiff.mp hz
    have dy := d.degree hy1
    have dz := d.degree hz1
    have sep : ¬ (wide E s u ∩ wide E s y).Nonempty :=
      fun q => hy2 (mem_filter.mpr ⟨hy1,q⟩)
    have b : ¬ ((wide E s u ∪ wide E s y) ∩ wide E s z).Nonempty := by
      rintro ⟨i,hi⟩
      obtain ⟨h1,h2⟩ := mem_inter.mp hi
      rcases mem_union.mp h1 with h|h
      · exact hz2 (mem_filter.mpr ⟨hz1,i,mem_inter.mpr ⟨h,h2⟩⟩)
      · exact disjoint_left.mp (d.triangle hy1 e) h h2
    have p := inter_out (union_subset (wide_sub E s u) (wide_sub E s y)) (wide_sub E s z) b
    have q := card_union_add_card_inter (wide E s u) (wide E s y)
    rw [not_nonempty_iff_eq_empty.mp sep,card_empty] at q
    omega

theorem impossible {n : ℕ} (size : s.card = 4*n+1) : Has (co E) s n := by
  obtain ⟨t,sub,large,ind⟩ := d.side size
  have dsize := d.large
  have c := card_sdiff_add_card_eq_card sub
  have out (y) (hy : y ∈ t) : s.card ≤ 2*(nb E (s \ t) y).card+5 := by
    have b : wide E s y ⊆ nb E (s \ t) y := by
      intro z hz
      obtain ⟨hz',e,_⟩ := mem_wide.mp hz
      exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨hz', fun h => ind y hy z h hz⟩,e⟩
    have f := d.degree (sub hy)
    have l := card_le_card b
    omega
  have cross (y) (hy : y ∈ t) (z) (hz : z ∈ t) :
      8 ≤ (nb E (s \ t) y ∩ nb E (s \ t) z).card := by
    have c1 := out y hy
    have c2 := out z hz
    have b := inter_est (nb_sub E (s \ t) y) (nb_sub E (s \ t) z)
    omega
  have l := three_out d.sym d.irr d.red sub
    (fun y hy z hz => le_trans (by decide : 3 ≤ 8) (cross y hy z hz))
  have i := centre d.sym d.irr d.red sub (by omega) cross l
  exact finish_blue d.sym d.irr (by omega) sub large l i

end StrictRegion

/-- Minimum red degree at least 2n suffices at order 4n+1, for all n ≥ 6. -/
theorem regular_ge_six {n : ℕ} (hn : 6 ≤ n) (hs : Sym E) (hi : Irr E)
    (size : s.card = 4*n+1) (hr : ¬ Has E s 3)
    (hd : ∀ x ∈ s, 2*n ≤ (nb E s x).card) : Has (co E) s n := by
  have reg : StrictRegion E s := ⟨by omega, hs,hi,hr,fun x hx => by
    have := hd x hx
    omega⟩
  exact reg.impossible size

theorem regular25 (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (hr : ¬ Has E s 3) (hd : ∀ x ∈ s, 12 ≤ (nb E s x).card) : Has (co E) s 6 :=
  regular_ge_six (by decide) hs hi size hr hd

#print axioms regular_ge_six
#print axioms regular25
end Fan
