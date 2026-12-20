import Transition
import SixEighteen
import BalancedSeven

/-! A two-sided result for the goodness question of Zhang, Broersma and Chen.
The elementary lower construction applies to every m ≥ 4. The upper proof
covers the full range except the explicit finite set in Remaining. -/
namespace Fan
open Finset
open Witness
variable {m n : ℕ}

theorem six_eighteen : Exact 6 18 73 := by
  apply exact_general (n:=18) (by decide)
  intro E hs hi
  by_cases red : Has E univ 6
  · exact Or.inl red
  right
  by_contra blue
  have sz := card_fin (4*18+1)
  have hd := critical_floor hs hi (by decide : 3 ≤ 6) (by decide : 2*6 ≤ 18) (by decide)
    sz red blue
  obtain ⟨Y,ys,big,out,back⟩ := balanced_six_eighteen hs hi rfl (by decide) (by decide)
    sz red blue hd
  exact sharpened_cut hs hi (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) sz red blue ys big out back

theorem seven_twenty_two : Exact 7 22 89 := by
  apply exact_general (n:=22) (by decide)
  intro E hs hi
  by_cases red : Has E univ 7
  · exact Or.inl red
  right
  by_contra blue
  have sz := card_fin (4*22+1)
  have hd := critical_floor hs hi (by decide : 3 ≤ 7) (by decide : 2*7 ≤ 22) (by decide)
    sz red blue
  obtain ⟨Y,ys,big,out,back⟩ := balanced_twenty_two hs hi rfl rfl sz red blue hd
  exact sharpened_cut hs hi (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) sz red blue ys big out back

/-- The explicitly listed pairs are outside this theorem's coverage. -/
def Remaining (m n : ℕ) : Prop :=
  (m = 4 ∧ 6 ≤ n ∧ n ≤ 9) ∨ (m = 5 ∧ 10 ≤ n ∧ n ≤ 13) ∨
  (m = 6 ∧ 15 ≤ n ∧ n ≤ 17) ∨ (m = 7 ∧ n = 21)

theorem threshold_except (hm : 4 ≤ m) (hn : m ≤ n) (ok : ¬ Remaining m n) :
    Exact m n (4*n+1) ↔ m*(m-1) ≤ 2*n := by
  refine ⟨necessary hm hn,?_⟩
  intro hq
  unfold Remaining at ok
  by_cases h4 : m = 4
  · subst m
    exact four_from_ten (by omega)
  by_cases h6 : m = 6 ∧ n = 18
  · obtain ⟨rfl,rfl⟩ := h6
    exact six_eighteen
  by_cases h7 : m = 7 ∧ n = 22
  · obtain ⟨rfl,rfl⟩ := h7
    exact seven_twenty_two
  apply sharpened (by omega) hq
  by_cases small : m ≤ 7
  · rcases (show m=5 ∨ m=6 ∨ m=7 by omega) with rfl|rfl|rfl <;> omega
  omega

/-- The exact first value of n for every m ≥ 8. -/
theorem exact_start (hm : 8 ≤ m) : Exact m (m*(m-1)/2) (4*(m*(m-1)/2)+1) := by
  by_cases h : m = 8
  · subst m
    exact (threshold_eight (by decide : 8 ≤ 8) (by decide : 8 ≤ 28)).mpr (by decide)
  exact threshold_at (by omega)

theorem precise_threshold (hm : 8 ≤ m) (hn : m ≤ n) :
    Exact m n (4*n+1) ↔ m*(m-1)/2 ≤ n := by
  have e : m*(m-1) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h|h
    · simp [h]
    · simp [show (m-1)%2 = 0 by omega]
  rw [threshold_eight hm hn]
  omega

#check threshold_except
#check precise_threshold
#check exact_start
#print Remaining
#print axioms six_eighteen
#print axioms seven_twenty_two
#print axioms threshold_except
#print axioms precise_threshold
#print axioms exact_start
end Fan
