import NoPentagon
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
variable {x y z : V}
namespace Region
variable (d : Region E s)
include d
theorem apart (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (h1 : (wide E s x ∩ wide E s y).Nonempty)
    (h2 : (wide E s x ∩ wide E s z).Nonempty) : z ∉ wide E s y := by
  intro h
  obtain ⟨p,hp⟩ := h1
  obtain ⟨q,hq⟩ := h2
  obtain ⟨xp,yp⟩ := mem_inter.mp hp
  obtain ⟨xq,zq⟩ := mem_inter.mp hq
  exact d.pentagon hy yp (wide_flip d.sym hx xp) xq (wide_flip d.sym hz zq)
    (wide_flip d.sym hy h)

theorem side {n : ℕ} (size : s.card = 4*n+1) :
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ y ∈ t, ∀ z ∈ t, z ∉ wide E s y := by
  have hcard := d.large
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < s.card by omega)
  have du := d.degree hu
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (wide E s u).card by omega)
  have hv' := wide_sub E s u hv
  have dv := d.degree hv'
  have sep : ¬ (wide E s u ∩ wide E s v).Nonempty := by
    rintro ⟨t, ht⟩
    exact disjoint_left.mp (d.triangle hu hv) (mem_inter.mp ht).1 (mem_inter.mp ht).2
  let t := s.filter (fun y => (wide E s u ∩ wide E s y).Nonempty)
  have tb : t ⊆ s := filter_subset _ _
  by_cases k : 2*n+1 ≤ t.card
  · refine ⟨t,tb,k,?_⟩
    intro y hy z hz
    exact d.apart hu (tb hy) (tb hz) (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have rest (y) (hy : y ∈ s \ t) : (wide E s v ∩ wide E s y).Nonempty := by
    obtain ⟨hy1,hy2⟩ := mem_sdiff.mp hy
    have dy := d.degree hy1
    have a : ¬ (wide E s u ∩ wide E s y).Nonempty :=
      fun q => hy2 (mem_filter.mpr ⟨hy1,q⟩)
    by_contra b
    have l : ¬ ((wide E s u ∪ wide E s v) ∩ wide E s y).Nonempty := by
      rintro ⟨i,hi⟩
      obtain ⟨h1,h2⟩ := mem_inter.mp hi
      rcases mem_union.mp h1 with h|h
      · exact a ⟨i,mem_inter.mpr ⟨h,h2⟩⟩
      · exact b ⟨i,mem_inter.mpr ⟨h,h2⟩⟩
    have p := inter_out (union_subset (wide_sub E s u) (wide_sub E s v)) (wide_sub E s y) l
    have q := card_union_add_card_inter (wide E s u) (wide E s v)
    rw [not_nonempty_iff_eq_empty.mp sep,card_empty] at q
    omega
  refine ⟨s \ t, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset tb]
    omega
  · intro y hy z hz
    exact d.apart hv' (mem_sdiff.mp hy).1 (mem_sdiff.mp hz).1 (rest y hy) (rest z hz)

theorem impossible {n : ℕ} (size : s.card = 4*n+1) : Has (co E) s n := by
  obtain ⟨t,sub,large,ind⟩ := d.side size
  have dsize := d.large
  have c := card_sdiff_add_card_eq_card sub
  have out (y) (hy : y ∈ t) : 2*s.card ≤ 5*(nb E (s \ t) y).card + 2 := by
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
end Region

theorem ten_on {n : ℕ} (hn : 10 ≤ n) (hs : Sym E) (hi : Irr E) (size : s.card = 4*n+1) :
    Has E s 3 ∨ Has (co E) s n := by
  by_cases red : Has E s 3
  · exact Or.inl red
  right
  by_contra blue
  have r : Region E s := by
    refine ⟨by omega, fun h => by omega, hs,hi,red,?_⟩
    intro x hx
    have := minimum_red hs hi red blue (by omega) size x hx
    omega
  exact blue (r.impossible size)

theorem from_ten {n : ℕ} (hn : 10 ≤ n) : Exact 3 n (4*n+1) :=
  exact_of_upper (fun _ hs hi => ten_on hn hs hi (card_fin _))

theorem R_3_10 : Exact 3 10 41 := from_ten (by decide)
theorem R_3_11 : Exact 3 11 45 := from_ten (by decide)
#print axioms from_ten
#print axioms R_3_10
#print axioms R_3_11
end Fan
