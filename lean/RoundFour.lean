import TinyFloorTip
import ThirteenReduction
import ThirteenLowMore
import ThirteenGap
import N25Outer
import N25NoRed7
import ThirteenLowFinish
import TinyFloorNine
import FiveTen

/-! The uniform threshold theorem for m ≥ 5, and the sole remaining test. -/
namespace Fan
variable {m n : ℕ}

theorem exact_start_five (hm : 5 ≤ m) :
    Exact m (m*(m-1)/2) (4*(m*(m-1)/2)+1) := by
  have b := Nat.mul_le_mul_left m (show 2 ≤ m-1 by omega)
  exact (precise_threshold_five hm (by omega : m ≤ m*(m-1)/2)).mpr le_rfl

theorem threshold_except_four_six (hm : 4 ≤ m) (hn : m ≤ n) (ok : m ≠ 4 ∨ n ≠ 6) :
    Exact m n (4*n+1) ↔ m*(m-1)/2 ≤ n := by
  by_cases h : 5 ≤ m
  · exact precise_threshold_five h hn
  obtain rfl : m = 4 := by omega
  constructor
  · intro e
    have q := necessary (by decide : 4 ≤ 4) hn e
    omega
  intro p
  exact four_from_seven (by omega)

#check five_ten
#check thirteen_reduction
#print axioms thirteen_reduction
#check precise_threshold_five
#check threshold_except_four_six
#check exact_start_five
#check last_pair
#print GoodnessConjecture
#print axioms threshold_except_four_six
#print axioms exact_start_five
#print axioms last_pair
end Fan
