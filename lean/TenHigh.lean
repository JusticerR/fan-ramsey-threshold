import TenTriangle
import NoSmall18

/-! The high-minimum-degree case for the five-fan at order 41. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y : Finset V}

theorem ten_no_large (hs : Sym E) (hi : Irr E) (size : s.card = 41)
    (red : ¬ Has E s 5) (blue : ¬ Has (co E) s 10) (hd : ∀ x ∈ s, 19 ≤ (nb E s x).card)
    (ys : Y ⊆ s) (cy : 22 ≤ Y.card) (low : ∀ y ∈ Y, (nb E Y y).card < 5) : False := by
  obtain ⟨T,ty,ct⟩ := exists_subset_card_eq cy
  have ts := Subset.trans ty ys
  have small (v) (hv : v ∈ T) : (nb E T v).card < 5 :=
    lt_of_le_of_lt (card_le_card (nb_mono E ty v)) (low v (ty hv))
  have lo := Witness.degree_two (by decide : 2*5 ≤ 10) ts blue small (by omega)
  have mt := matching_from_degrees (k:=6) hs hi (by decide) small lo (by omega)
  have sep : Disjoint T (s \ T) := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
  have add := card_sdiff_add_card_eq_card ts
  have out (v) (hv : v ∈ T) : (nb (co E) (s \ T) v).card ≤ 4 := by
    have d := hd v (ts hv)
    have c := small v hv
    have part := outside_count E s T v
    have b := Witness.loss (E:=E) (disjoint_left.mp sep hv)
    omega
  have budget := Witness.basic_cost (k:=2) hs ts sdiff_subset sep red out mt
  omega

theorem ten_high (hs : Sym E) (hi : Irr E) (size : s.card = 41)
    (red : ¬ Has E s 5) (blue : ¬ Has (co E) s 10) (hd : ∀ x ∈ s, 19 ≤ (nb E s x).card) :
    ∃ Y ⊆ s, Y.card = 21 ∧ (∀ y ∈ Y, (nb E Y y).card < 5) ∧
      ∀ z ∈ s \ Y, (nb E (s \ Y) z).card < 5 := by
  obtain ⟨Y,ys,cy,out,back⟩ := plus_ten_side hs hi ⟨rfl,rfl⟩ size red
    (fun v hv => by have := hd v hv; omega) (fun hx hy =>
      ten_triangle hs hi size red blue hd hx hy)
  have cs := card_sdiff_add_card_eq_card ys
  have inner := many_outside red ys (by
    intro a ha b hb
    have l := out a ha
    have r := out b hb
    have u := inter_est (nb_sub E (s \ Y) a) (nb_sub E (s \ Y) b)
    omega)
  have eq : Y.card = 21 := by
    by_contra bad
    exact ten_no_large hs hi size red blue hd ys (by omega) inner
  refine ⟨Y,ys,eq,inner,many_outside red (show s \ Y ⊆ s from sdiff_subset) ?_⟩
  intro a ha b hb
  have rev : s \ (s \ Y) = Y := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun h => Classical.byContradiction (fun e => h.2 ⟨h.1,e⟩),
      fun h => ⟨ys h,fun v => v.2 h⟩⟩
  rw [rev]
  have u := inter_est (nb_sub E Y a) (nb_sub E Y b)
  have l := back a ha
  have r := back b hb
  omega

#print axioms ten_high
end Fan
