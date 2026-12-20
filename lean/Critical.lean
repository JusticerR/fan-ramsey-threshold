import Resolution
import Six

/-! The exact triangular threshold for all m ≥ 9, and the remaining finite range. -/
namespace Fan

/-- The lower construction works throughout the range below the triangle. -/
theorem necessary {m n : ℕ} (hm : 4 ≤ m) (hn : m ≤ n)
    (h : Exact m n (4*n+1)) : m*(m-1) ≤ 2*n := by
  by_contra bad
  exact star_barrier hm hn (by omega) h.1

/-- The only pairs for which this file does not determine goodness. -/
def Pending (m n : ℕ) : Prop :=
  (m = 4 ∧ 6 ≤ n ∧ n ≤ 9) ∨ (m = 5 ∧ 10 ≤ n ∧ n ≤ 14) ∨
  (m = 6 ∧ 15 ≤ n ∧ n ≤ 19) ∨ (m = 7 ∧ 21 ≤ n ∧ n ≤ 24) ∨
  (m = 8 ∧ 28 ≤ n ∧ n ≤ 29)

theorem goodness {m n : ℕ} (hm : 4 ≤ m) (hn : m ≤ n) (ex : ¬ Pending m n) :
    Exact m n (4*n+1) ↔ m*(m-1) ≤ 2*n := by
  refine ⟨necessary hm hn,?_⟩
  intro hq
  unfold Pending at ex
  by_cases large : 9 ≤ m
  · exact (threshold_nine large hn).mpr hq
  by_cases f : m = 4
  · subst m
    exact four_from_ten (by omega)
  apply threshold_all (by omega) _ hq
  have : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> omega

theorem threshold_at {m : ℕ} (hm : 9 ≤ m) :
    Exact m (m*(m-1)/2) (4*(m*(m-1)/2)+1) := by
  have e : m*(m-1) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h|h
    · simp [h]
    · simp [show (m-1)%2 = 0 by omega]
  have h := Nat.mul_le_mul_left m (show 2 ≤ m-1 by omega)
  exact (threshold_nine hm (by omega)).mpr (by omega)

#print Exact
#print Forces
#print Has
#print co
#check has_iff
#check star_barrier
#check threshold_nine
#check threshold_all
#check goodness
#check threshold_at
#print axioms has_iff
#print axioms star_barrier
#print axioms threshold_nine
#print axioms threshold_all
#print axioms goodness
#print axioms threshold_at
#print axioms from_six
end Fan
