import SemanticBridge
import RoundFive

/-!
The final statements use ordinary graph containment, graph complement and a least order.
No auxiliary extremal hypothesis is part of these statements.
-/
namespace WindmillAudit
open Finset

theorem four_six_standard : RamseyEq 4 6 25 :=
  least_order_iff.mpr Fan.four_six

theorem textbook_statement :
    IsLeast {N : ℕ | ∀ G : SimpleGraph (Fin N),
      SimpleGraph.IsContained (windmill 6) G ∨
      SimpleGraph.IsContained (windmill 4) Gᶜ} 25 :=
  swap_parameters.mp four_six_standard

/-- The paper writes the larger fan first. -/
theorem sharp_standard (m n : ℕ) (hm : 4 ≤ m) (hn : m ≤ n) :
    RamseyEq n m (4*n+1) ↔ Nat.choose m 2 ≤ n := by
  rw [swap_parameters, least_order_iff, Nat.choose_two_right]
  exact Fan.sharp_threshold hm hn

private theorem before_threshold (m : ℕ) (hm : 4 ≤ m) :
    m < Nat.choose m 2 := by
  rw [Nat.choose_two_right]
  have := Nat.mul_le_mul_left m (show 3 ≤ m - 1 by omega)
  omega

/-- The positive direction in Remark 1.6, for m ≥ 4. -/
theorem remark_range (m n : ℕ) (hm : 4 ≤ m) (hn : Nat.choose m 2 ≤ n) :
    RamseyEq n m (4*n+1) :=
  (sharp_standard m n hm (le_trans (before_threshold m hm).le hn)).mpr hn

/-- Sharpness is checked at the predecessor, not inferred from monotonicity. -/
theorem threshold_is_least (m : ℕ) (hm : 4 ≤ m) :
    IsLeast (GoodTail m) (Nat.choose m 2) := by
  refine ⟨fun n hn => swap_parameters.mp (remark_range m n hm hn),?_⟩
  intro b hb
  by_contra! bad
  have lt := before_threshold m hm
  have h := (sharp_standard m (Nat.choose m 2 - 1) hm (by omega)).mp
    (swap_parameters.mp (hb (Nat.choose m 2 - 1) (by omega)))
  omega

theorem three_large (n : ℕ) (hn : 6 ≤ n) : RamseyEq n 3 (4*n+1) :=
  swap_parameters.mp (least_order_iff.mpr (Fan.from_six hn))

#print windmill
#print edges
#print AtOrder
#print RamseyEq
#print GoodTail
#check textbook_statement
#check sharp_standard
#check remark_range
#check threshold_is_least
#check three_large
#print axioms graph_iff
#print axioms all_graphs_iff
#print axioms least_order_iff
#print axioms swap_parameters
#print axioms textbook_statement
#print axioms four_six_standard
#print axioms sharp_standard
#print axioms remark_range
#print axioms threshold_is_least
#print axioms three_large

end WindmillAudit
