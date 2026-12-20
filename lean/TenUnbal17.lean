import TightBalance
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s Y Z t T : Finset V} {k b m n : ℕ}
namespace Witness

private theorem clique_cost10 (hs : Sym E)
    (pm : m=5 ∧ n=10)
    (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (ys : Y ⊆ s) (sub : t ⊆ s) (ct : t.card = 2*n-2)
    (cl : ∀ x ∈ t, ∀ y ∈ t, ¬ E x y) (sep : Disjoint Y t)
    (out : ∀ y ∈ Y, (nb (co E) t y).card ≤ 2*m-4)
    (mt : Mat E Y (m+2)) : False := by
  obtain ⟨T,ty,ct',mat⟩ := pack mt
  have ts : T ⊆ s \ t := fun _ h => mem_sdiff.mpr ⟨ys (ty h),disjoint_left.mp sep (ty h)⟩
  let w := fun y => if (nb (co E) t y).card ≤ 1 then 6 else
    if (nb (co E) t y).card ≤ 3 then 4 else 2
  have null (z) (hz : z ∈ t) : (nb E t z).card = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun i hi => cl z hz i (mem_nb.mp hi).1 (mem_nb.mp hi).2
  have cost : t.card * 10 ≤ T.card * (2*(2*m-4)) := by
    apply bill hs w
    · intro z hz
      let P := nb (co E) T z
      have ctP : 3 ≤ P.card := by
        have h := basic_need ys sub sep hz red ty mat
        unfold P
        omega
      have bas (x) : 2 ≤ w x := by unfold w; split_ifs <;> omega
      change 10 ≤ ∑ y ∈ P, w y
      by_cases good : ∀ y ∈ P, (nb E t z).card+2 ≤ (nb (co E) t y).card
      · have d := null z hz
        have h := mixed_loss (m:=1) (k:=2) blue sub
          (fun x hx => by have := null x hx; omega) ts z hz (by omega) (by omega) good ctP
        obtain ⟨U,up,cu⟩ := exists_subset_card_eq h
        have su : U ⊆ P := Subset.trans up (filter_subset _ _)
        have a := bonus (k:=2) w su bas (by
          intro x hx
          have l : (nb (co E) t x).card ≤ (nb E t z).card+2+1 := (mem_filter.mp (up hx)).2
          unfold w; split_ifs <;> omega)
        omega
      push Not at good
      obtain ⟨x,hx,low⟩ := good
      have d := null z hz
      have a := bonus (k:=4) w (singleton_subset_iff.mpr hx) bas (by
        intro u hu
        obtain rfl := mem_singleton.mp hu
        unfold w; split_ifs <;> omega)
      rw [card_singleton] at a
      omega
    intro y hy
    have b := out y (ty hy)
    unfold w
    split_ifs <;> omega
  obtain ⟨rfl,rfl⟩ := pm
  omega

end Witness
open Witness

theorem ten_unbal17 {X : Finset V} (hs : Sym E) (hi : Irr E) (size : s.card = 41)
    (red : ¬ Has E s 5) (blue : ¬ Has (co E) s 10)
    (dg : ∀ x ∈ s, 17 ≤ (nb E s x).card)
    (ys : Y ⊆ s) (big : 22 ≤ Y.card)
    (iy : ∀ y ∈ Y, (nb E Y y).card < 5)
    (xs : X ⊆ s \ Y) (cx : X.card = 18)
    (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) : False := by
  have mt := matching_from_degrees (k:=6) hs hi (by decide : 4 ≤ 5) iy
    (degree_two (by decide) ys blue iy big) (by omega)
  have sep : Disjoint Y X := disjoint_left.mpr (fun _ h j => (mem_sdiff.mp (xs j)).2 h)
  apply clique_cost10 hs ⟨rfl,rfl⟩ red blue ys (Subset.trans xs sdiff_subset) cx cl sep _ mt
  intro y hy
  have d := dg y (ys hy)
  have l := iy y hy
  have p := outside_count E s Y y
  have c := card_sdiff_add_card_eq_card ys
  have t := loss (E:=E) (show y ∉ s \ Y from fun h => (mem_sdiff.mp h).2 hy)
  have q := card_le_card (nb_mono (co E) xs y)
  omega
#print axioms ten_unbal17
end Fan
