import Brief
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
namespace SmallRegion
variable (d : SmallRegion E s)
include d
theorem side :
    ∃ t ⊆ s, 15 ≤ t.card ∧ ∀ y ∈ t, ∀ z ∈ t, z ∉ wide E s y := by
  have sz := d.large
  obtain ⟨u,hu,hot⟩ := parity29 d.sym d.irr sz d.bound
  have du := d.degree hu
  let t := s.filter (fun y => (wide E s u ∩ wide E s y).Nonempty)
  have tb : t ⊆ s := filter_subset _ _
  by_cases k : 15 ≤ t.card
  · refine ⟨t,tb,k,?_⟩
    intro y hy z hz h
    obtain ⟨p,hp⟩ := (mem_filter.mp hy).2
    obtain ⟨q,hq⟩ := (mem_filter.mp hz).2
    obtain ⟨up,yp⟩ := mem_inter.mp hp
    obtain ⟨uq,zq⟩ := mem_inter.mp hq
    exact d.bad_high hu up (wide_flip d.sym (tb hy) yp) h zq (wide_flip d.sym hu uq) hot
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

theorem impossible : Has (co E) s 7 := by
  obtain ⟨t,sub,large,ind⟩ := d.side
  have dsize := d.large
  have c := card_sdiff_add_card_eq_card sub
  have out (y) (hy : y ∈ t) : 11 ≤ (nb E (s \ t) y).card := by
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
  exact finish_blue d.sym d.irr (by decide) sub large l i

end SmallRegion

theorem seven_on (hs : Sym E) (hi : Irr E) (size : s.card = 29) :
    Has E s 3 ∨ Has (co E) s 7 := by
  by_cases red : Has E s 3
  · exact Or.inl red
  right
  by_contra blue
  have low := min_strong hs hi red blue (by decide) size
  have r : SmallRegion E s :=
    ⟨size,hs,hi,red,fun x hx => by have := low x hx; omega⟩
  exact blue r.impossible

theorem R_3_7 : Exact 3 7 29 :=
  exact_of_upper (n := 7) (fun _ hs hi => seven_on hs hi (card_fin _))

theorem from_seven {n : ℕ} (hn : 7 ≤ n) : Exact 3 n (4*n+1) := by
  by_cases h : n = 7
  · subst n; exact R_3_7
  exact from_eight (by omega)
#print axioms from_seven
end Fan
