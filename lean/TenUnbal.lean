import TightBalance
import MixedLoss

namespace Fan
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y Z T : Finset V}

private def tenFee (r : ℕ) := if r ≤ 2 then 2 else 1

private theorem ten_charge (blue : ¬ Has (co E) s 10) (zs : Z ⊆ s) (cz : Z.card = 19)
    (low : ∀ z ∈ Z, (nb E Z z).card < 5) (ts : T ⊆ s \ Z) (z) (hz : z ∈ Z)
    (ct : (nb E Z z).card + 3 ≤ (nb (co E) T z).card) :
    4 ≤ ∑ y ∈ nb (co E) T z, tenFee (nb (co E) Z y).card := by
  let P := nb (co E) T z
  let w := fun y => tenFee (nb (co E) Z y).card
  have base (y) : 1 ≤ w y := by unfold w tenFee; split_ifs <;> omega
  change (nb E Z z).card + 3 ≤ P.card at ct
  change 4 ≤ ∑ y ∈ P, w y
  by_cases many : 1 ≤ (nb E Z z).card
  · have h := bill_lower P P w (Subset.refl _) (fun y _ => base y)
    omega
  by_cases good : ∀ x ∈ P, (nb E Z z).card+2 ≤ (nb (co E) Z x).card
  · have h := mixed_loss (k:=1) blue zs low ts z hz (by decide) (by omega) good
      (show 1+1 ≤ P.card by omega)
    let D := P.filter (fun x => (nb (co E) Z x).card ≤ (nb E Z z).card+1+1)
    have c : 2 ≤ D.card := h
    have u := bill_lower (a:=2) D P w (filter_subset _ _) (by
      intro a ha
      have l : (nb (co E) Z a).card ≤ (nb E Z z).card+1+1 := (mem_filter.mp ha).2
      unfold w tenFee
      split_ifs <;> omega)
    omega
  push Not at good
  obtain ⟨x,hx,small⟩ := good
  have h := bill_lower (P.erase x) (P.erase x) w (Subset.refl _) (fun y _ => base y)
  rw [← add_sum_erase _ _ hx]
  have := card_erase_add_one hx
  have ax : 2 ≤ w x := by unfold w tenFee; split_ifs <;> omega
  omega

theorem ten_unbal (hs : Sym E) (hi : Irr E) (size : s.card = 41)
    (red : ¬ Has E s 5) (blue : ¬ Has (co E) s 10)
    (dg : ∀ x ∈ s, 18 ≤ (nb E s x).card)
    (ys : Y ⊆ s) (big : 22 ≤ Y.card)
    (iy : ∀ y ∈ Y, (nb E Y y).card < 5)
    (iz : ∀ z ∈ s \ Y, (nb E (s \ Y) z).card < 5) : False := by
  let Z := s \ Y
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint Y Z := disjoint_left.mpr (fun _ h hz => (mem_sdiff.mp hz).2 h)
  have sz : Z.card + Y.card = s.card := card_sdiff_add_card_eq_card ys
  have bound (y) (hy : y ∈ Y) : (nb (co E) Z y).card ≤ Z.card - 14 := by
    have r := outside_count E s Y y
    have g := dg y (ys hy)
    have l := iy y hy
    have v := loss (E:=E) (disjoint_left.mp sep hy)
    unfold Z at *
    omega
  by_cases large : 23 ≤ Y.card
  · have mt : Mat E Y (5+3) := by
      by_contra bad
      obtain ⟨l,hl,mat,no⟩ := LocalDegree.getMax bad
      obtain ⟨U,hu,cu,mt⟩ := LocalDegree.unused mat
      have inc := exposed_incidence_bound hs hi (by decide : 4 ≤ 5) iy hu mt no
      rw [degree_switch hs Y U] at inc
      have b : U.card * 3 ≤ (5-2)*l := by
        apply le_trans _ inc
        rw [← sum_const_nat (s := U) (m := 3) (f := fun _ => 3) (by intros; rfl)]
        apply sum_le_sum
        intro v hv
        have h := blue_loss_variable (W:=∅) (by decide : 2*5 ≤ 10) blue ys (by omega)
          iy (empty_subset _) v (hu hv)
          (by intro x hx; have := (mem_nb.mp hx).1; simp at this)
        omega
      omega
    have c := basic_cost (k:=3) hs ys zs sep red bound mt
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Y.card by omega)
    have r := outside_count E s Y v
    have g := dg v (ys hv)
    have d := iy v hv
    have t := card_le_card (nb_sub E Z v)
    unfold Z at *
    omega
  have cy : Y.card = 22 := by omega
  have cz : Z.card = 19 := by omega
  have mat := matching_from_degrees (k:=6) hs hi (by decide : 4 ≤ 5) iy
    (degree_two (by decide) ys blue iy big) (by omega)
  obtain ⟨T,ty,ct,mt⟩ := pack mat
  have ts : T ⊆ s \ Z := fun _ h => mem_sdiff.mpr ⟨ys (ty h),disjoint_left.mp sep (ty h)⟩
  have cost : Z.card * 4 ≤ T.card * 5 := by
    apply bill hs (fun y => tenFee (nb (co E) Z y).card)
    · intro z hz
      apply ten_charge blue zs cz iz ts z hz
      have a := need_adaptive ys zs sep hz red (Nat.le_of_lt (iz z hz)) (by
        intro w hw
        have p := outside_count E s Y z
        have q := outside_count E s Y w
        have u := dg z (zs hz)
        have v := dg w (zs hw)
        have l := iz z hz
        have r := iz w hw
        have c := inter_est (nb_sub E Y z) (nb_sub E Y w)
        unfold Z at *
        omega) ty mt
      omega
    intro y hy
    have a := bound y (ty hy)
    unfold tenFee
    split_ifs <;> omega
  omega

#print axioms ten_unbal
end Fan
