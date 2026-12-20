import LowOther15
import TightBalance
namespace Fan
open Finset
open scoped Classical
open Witness
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y Z T : Finset V}

def fee15 (r : ℕ) := if r ≤ 1 then 24 else if r ≤ 2 then 16 else if r ≤ 3 then 12 else 8

theorem charge15 (blue : ¬ Has (co E) s 7) (zs : Z ⊆ s) (cz : Z.card = 14)
    (low : ∀ z ∈ Z, (nb E Z z).card < 4) (ts : T ⊆ s \ Z) (z) (hz : z ∈ Z)
    (ct : (nb E Z z).card+1 ≤ (nb (co E) T z).card) :
    24 ≤ ∑ y ∈ nb (co E) T z, fee15 (nb (co E) Z y).card := by
  let P := nb (co E) T z
  let w := fun y => fee15 (nb (co E) Z y).card
  let d := (nb E Z z).card
  have base (y) : 8 ≤ w y := by unfold w fee15; split_ifs <;> omega
  change d+1 ≤ P.card at ct
  change 24 ≤ ∑ y ∈ P, w y
  by_cases many : 2 ≤ d
  · have h := bill_lower P P w (Subset.refl _) (fun y _ => base y)
    omega
  by_cases good : ∀ x ∈ P, d+2 ≤ (nb (co E) Z x).card
  · have h := mixed_loss (k:=d) blue zs low ts z hz (by omega)
      (by unfold d; omega) good ct
    let D := P.filter (fun x => (nb (co E) Z x).card ≤ (nb E Z z).card+d+1)
    have c : 2 ≤ D.card := h
    have u := bill_lower (a:=12) D P w (filter_subset _ _) (by
      intro a ha
      have l : (nb (co E) Z a).card ≤ d+d+1 := (mem_filter.mp ha).2
      unfold w fee15
      split_ifs <;> omega)
    omega
  push Not at good
  obtain ⟨x,hx,small⟩ := good
  have h := bill_lower (P.erase x) (P.erase x) w (Subset.refl _) (fun y _ => base y)
  rw [← add_sum_erase _ _ hx]
  have := card_erase_add_one hx
  have ax : 24 ≤ w x + 8*d := by unfold w fee15; split_ifs <;> omega
  omega

theorem no_small15 (hs : Sym E) (hi : Irr E) (size : s.card = 29)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 7)
    (dg : ∀ x ∈ s, 13 ≤ (nb E s x).card)
    (ys : Y ⊆ s) (cy : Y.card = 15) (low : ∀ y ∈ Y, (nb E Y y).card < 4) : False := by
  let Z := s \ Y
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint Y Z := disjoint_left.mpr (fun _ h hz => (mem_sdiff.mp hz).2 h)
  have cz : Z.card = 14 := by unfold Z; rw [card_sdiff_of_subset ys]; omega
  have dz : ∀ z ∈ Z, (nb E Z z).card < 4 := low_other15 hs hi size red blue dg ys cy low
  obtain ⟨T,ty,ct,mt⟩ := pack (NarrowFloor.exists_edges hs hi (by decide) (by decide) (by decide)
    blue ys (by omega) low)
  have ts : T ⊆ s \ Z := fun _ h => mem_sdiff.mpr ⟨ys (ty h),disjoint_left.mp sep (ty h)⟩
  have cost : Z.card * 24 ≤ T.card * 36 := by
    apply bill hs (fun y => fee15 (nb (co E) Z y).card)
    · intro z hz
      apply charge15 blue zs cz dz ts z hz
      have a := need_adaptive ys zs sep hz red (Nat.le_of_lt (dz z hz)) (by
        intro w hw
        have p := outside_count E s Y z
        have q := outside_count E s Y w
        have u := dg z (zs hz)
        have v := dg w (zs hw)
        have l := dz z hz
        have r := dz w hw
        have c := inter_est (nb_sub E Y z) (nb_sub E Y w)
        unfold Z at *
        omega) ty mt
      omega
    intro y hy
    have bound : (nb (co E) Z y).card ≤ 4 := by
      have r := outside_count E s Y y
      have g := dg y (ys (ty hy))
      have l := low y (ty hy)
      have v := loss (E:=E) (disjoint_left.mp sep (ty hy))
      unfold Z at *
      omega
    unfold fee15
    split_ifs <;> omega
  omega

#print axioms no_small15
end Fan
