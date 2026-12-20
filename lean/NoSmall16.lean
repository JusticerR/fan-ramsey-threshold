import Row16
namespace Fan
open Finset
open scoped Classical
open Witness Block16
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y Z U : Finset V}

theorem no_small16 (hs : Sym E) (hi : Irr E) (size : s.card = 29)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 7)
    (ys : Y ⊆ s) (cy : Y.card = 16) (low : ∀ y ∈ Y, (nb E Y y).card < 4) : False := by
  let Z := s \ Y
  let L := Y.filter (fun y => 3 ≤ (nb E Y y).card)
  have cz : Z.card = 13 := by unfold Z; rw [card_sdiff_of_subset ys]; omega
  have lift (y) (hy : y ∈ Y) (k : ℕ) (hk : k ≤ 2) (h : (nb E Y y).card ≤ k+1)
      (ct : k ≤ (nb (usable E Y) Z y).card) : False := by
    let P := nb (usable E Y) Z y
    let Q := nb (co E) Y y
    have ps : P ⊆ nb (co E) s y := fun _ h => mem_nb.mpr ⟨(mem_sdiff.mp
      (mem_nb.mp h).1).1,(mem_nb.mp h).2.1⟩
    have qs : Q ⊆ nb (co E) s y := nb_mono _ ys y
    have sep : Disjoint P Q := disjoint_left.mpr fun _ hp hq =>
      (mem_sdiff.mp (mem_nb.mp hp).1).2 (mem_nb.mp hq).1
    apply blue
    refine ⟨y,ys hy,?_⟩
    rw [← Nat.sub_add_cancel (show k ≤ 7 by omega)]
    apply blue_mixed_match (m:=4) ps qs sep (by omega) _ _ ct
    · intro x hx
      have c := (mem_nb.mp hx).2.2
      have f : nb (co E) Y y ∩ nb (co E) Y x ⊆ nb (co E) Q x :=
        fun _ hz => mem_nb.mpr ⟨(mem_inter.mp hz).1,(mem_nb.mp (mem_inter.mp hz).2).2⟩
      exact le_trans hk (le_trans c (card_le_card f))
    · have := colour_balance E hy
      unfold Q; omega
    · intro x hx
      exact lt_of_le_of_lt (card_le_card (nb_mono _ (nb_sub _ _ _) x)) (low x (mem_nb.mp hx).1)
  have pos (y) (hy : y ∈ Y) : 2 ≤ (nb E Y y).card := by
    by_contra h
    exact lift y hy 0 (by decide) (by omega) (by omega)
  have pay : (∑ z ∈ Z, (nb (usable E Y) Y z).card) ≤ L.card := by
    rw [degree_switch (Block16.flip hs),← sum_ind Y (fun y => 3 ≤ (nb E Y y).card)]
    apply sum_le_sum
    intro y hy
    split
    · exact Nat.le_of_not_gt fun h => lift y hy 2 (by decide) (Nat.le_of_lt_succ (low y hy)) h
    · exact Nat.le_of_not_gt fun h => lift y hy 1 (by decide) (by omega) h
  have row (z) (hz : z ∈ Z) := Block16.row hs hi red ys cy low pos z hz
  have u := bill_lower (a:=1) Z Z (fun z => (nb (usable E Y) Y z).card)
    (Subset.refl _) (fun z hz => (row z hz).1)
  have v := bill_lower (a:=2) Z Z (fun z => (nb (usable E Y) Y z).card)
    (Subset.refl _) (fun z hz => (row z hz).2.resolve_right (by change ¬ L.card ≤ 10; omega))
  have := card_le_card (show L ⊆ Y from filter_subset _ _)
  omega

#print axioms no_small16
end Fan
