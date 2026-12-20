import FiniteFrontier
import FourNine
import FirstNear
import SevenTwentyOne
import ShortBridge
import ForcedMinimum
import SevenFloor
import PentTen
import FourCritical
import EightFind
import NoSmall17
import NoSmall18
import FourEight
import SecondNear

/-! Updated statement of the finite reduction. See PendingPairs for the remaining cases. -/
namespace Fan
variable {m n : ℕ}

def PendingPairs (m n : ℕ) : Prop :=
  (m = 4 ∧ 6 ≤ n ∧ n ≤ 7) ∨
  (m = 5 ∧ 10 ≤ n ∧ n ≤ 11) ∨
  (m = 6 ∧ n = 15)

def OpenValues : Prop :=
  Exact 4 6 25 ∧
  Exact 4 7 29 ∧
  Exact 5 10 41 ∧
  Exact 5 11 45 ∧
  Exact 6 15 61

theorem round_two_reduction : GoodnessConjecture ↔ OpenValues := by
  rw [finite_reduction]
  unfold FiniteCases OpenValues
  constructor
  · rintro ⟨p4_6,p4_7,_,_,p5_10,p5_11,_,_,p6_15,_,_,_⟩
    exact ⟨p4_6,p4_7,p5_10,p5_11,p6_15⟩
  rintro ⟨p4_6,p4_7,p5_10,p5_11,p6_15⟩
  exact ⟨p4_6,p4_7,four_eight,four_nine,p5_10,p5_11,five_twelve,five_thirteen,p6_15,six_sixteen,six_seventeen,seven_twenty_one⟩

theorem threshold_round_two (hm : 4 ≤ m) (hn : m ≤ n) (ok : ¬ PendingPairs m n) :
    Exact m n (4*n+1) ↔ m*(m-1) ≤ 2*n := by
  by_cases prior : Remaining m n
  · refine ⟨necessary hm hn,fun _ => ?_⟩
    unfold Remaining at prior
    unfold PendingPairs at ok
    rcases prior with ⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,rfl⟩
    · rcases (show n=8 ∨ n=9 by omega) with rfl|rfl
      · exact four_eight
      · exact four_nine
    · rcases (show n=12 ∨ n=13 by omega) with rfl|rfl
      · exact five_twelve
      · exact five_thirteen
    · rcases (show n=16 ∨ n=17 by omega) with rfl|rfl
      · exact six_sixteen
      · exact six_seventeen
    · exact seven_twenty_one
  exact threshold_except hm hn prior

theorem precise_threshold_seven (hm : 7 ≤ m) (hn : m ≤ n) :
    Exact m n (4*n+1) ↔ m*(m-1)/2 ≤ n := by
  by_cases h : 8 ≤ m
  · exact precise_threshold h hn
  have : m = 7 := by omega
  subst m
  rw [threshold_seven (by decide) hn]
  omega

theorem exact_start_seven (hm : 7 ≤ m) :
    Exact m (m*(m-1)/2) (4*(m*(m-1)/2)+1) := by
  by_cases h : 8 ≤ m
  · exact exact_start h
  have : m = 7 := by omega
  subst m
  exact seven_twenty_one

theorem five_from_twelve (h : 12 ≤ n) : Exact 5 n (4*n+1) := by
  apply (threshold_round_two (by decide : 4 ≤ 5) (by omega : 5 ≤ n)
    (by unfold PendingPairs; omega)).mpr
  omega

theorem six_from_sixteen (h : 16 ≤ n) : Exact 6 n (4*n+1) := by
  apply (threshold_round_two (by decide : 4 ≤ 6) (by omega : 6 ≤ n)
    (by unfold PendingPairs; omega)).mpr
  omega

#check four_from_eight
#check five_from_twelve
#check six_from_sixteen
#check exact_start_seven
#check forced_minimum
#print axioms exact_start_seven
#print axioms five_from_twelve
#print axioms six_from_sixteen
#print axioms forced_minimum
#print PendingPairs
#print OpenValues
#check precise_threshold_seven
#check threshold_round_two
#check round_two_reduction
#print axioms four_nine
#print axioms five_thirteen
#print axioms six_seventeen
#print axioms seven_twenty_one
#print axioms four_eight
#print axioms six_sixteen
#print axioms five_twelve
#print axioms precise_threshold_seven
#print axioms threshold_round_two
#print axioms round_two_reduction
end Fan
