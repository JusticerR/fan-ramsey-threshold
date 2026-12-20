import N29
import TenBal17
import TenUnbal17
import TenNotHigh
import TenUnbal
import RoundTwo
import DeepEnd
import NoSmall15
import NoSmall16
import SevFill

namespace Fan
variable {m n : ℕ}

theorem precise_threshold_six (hm : 6 ≤ m) (hn : m ≤ n) :
    Exact m n (4*n+1) ↔ m*(m-1)/2 ≤ n := by
  by_cases h : 7 ≤ m
  · exact precise_threshold_seven h hn
  have : m = 6 := by omega
  subst m
  constructor
  · intro e
    have q := necessary (by decide : 4 ≤ 6) hn e
    omega
  intro a
  by_cases b : n = 15
  · subst n; exact six_fifteen
  exact six_from_sixteen (by omega)

theorem five_from_eleven (h : 11 ≤ n) : Exact 5 n (4*n+1) := by
  by_cases b : n = 11
  · subst n; exact five_eleven
  exact five_from_twelve (by omega)

def LastThree := Exact 4 6 25 ∧ Exact 4 7 29 ∧ Exact 5 10 41

theorem reduction_three : GoodnessConjecture ↔ LastThree := by
  rw [round_two_reduction]
  unfold OpenValues LastThree
  constructor
  · rintro ⟨a,b,c,_,_⟩
    exact ⟨a,b,c⟩
  rintro ⟨a,b,c⟩
  exact ⟨a,b,c,five_eleven,six_fifteen⟩
#check precise_threshold_six
#print axioms precise_threshold_six
#print axioms five_from_eleven
#print axioms reduction_three

theorem reduction_two : GoodnessConjecture ↔ (Exact 4 6 25 ∧ Exact 5 10 41) := by
  rw [reduction_three]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,four_seven,h.2⟩⟩

theorem uniform_one (hm : 4 ≤ m) (hn : m ≤ n) (gap : m*(m-1)/2 + 1 ≤ n) :
    Exact m n (4*n+1) := by
  by_cases h : 6 ≤ m
  · exact (precise_threshold_six h hn).mpr (by omega)
  rcases (show m = 4 ∨ m = 5 by omega) with rfl | rfl
  · exact four_from_seven (by omega)
  · exact five_from_eleven (by omega)
#check reduction_two
#check uniform_one
#print axioms reduction_two
#print axioms uniform_one
#print axioms four_seven
end Fan
