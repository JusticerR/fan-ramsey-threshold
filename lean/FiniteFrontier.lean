import FanThreshold
import NineCeiling
import SevenTriangle

/-! A finite reduction of the full goodness statement for m ≥ 4. -/
namespace Fan

def GoodnessConjecture : Prop :=
  ∀ m n : ℕ, 4 ≤ m → m ≤ n → (Exact m n (4*n+1) ↔ m*(m-1) ≤ 2*n)

def FiniteCases : Prop :=
  Exact 4 6 25 ∧
  Exact 4 7 29 ∧
  Exact 4 8 33 ∧
  Exact 4 9 37 ∧
  Exact 5 10 41 ∧
  Exact 5 11 45 ∧
  Exact 5 12 49 ∧
  Exact 5 13 53 ∧
  Exact 6 15 61 ∧
  Exact 6 16 65 ∧
  Exact 6 17 69 ∧
  Exact 7 21 85

theorem finite_reduction : GoodnessConjecture ↔ FiniteCases := by
  constructor
  · intro h
    exact ⟨(h 4 6 (by decide) (by decide)).mpr (by decide),
      (h 4 7 (by decide) (by decide)).mpr (by decide),
      (h 4 8 (by decide) (by decide)).mpr (by decide),
      (h 4 9 (by decide) (by decide)).mpr (by decide),
      (h 5 10 (by decide) (by decide)).mpr (by decide),
      (h 5 11 (by decide) (by decide)).mpr (by decide),
      (h 5 12 (by decide) (by decide)).mpr (by decide),
      (h 5 13 (by decide) (by decide)).mpr (by decide),
      (h 6 15 (by decide) (by decide)).mpr (by decide),
      (h 6 16 (by decide) (by decide)).mpr (by decide),
      (h 6 17 (by decide) (by decide)).mpr (by decide),
      (h 7 21 (by decide) (by decide)).mpr (by decide)⟩
  intro h m n hm hn
  by_cases rest : Remaining m n
  · refine ⟨necessary hm hn,fun _ => ?_⟩
    obtain ⟨p4_6,p4_7,p4_8,p4_9,p5_10,p5_11,p5_12,p5_13,p6_15,p6_16,p6_17,p7_21⟩ := h
    unfold Remaining at rest
    rcases rest with ⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,rfl⟩
    · rcases (show n=6 ∨ n=7 ∨ n=8 ∨ n=9 by omega) with rfl|rfl|rfl|rfl
      · exact p4_6
      · exact p4_7
      · exact p4_8
      · exact p4_9
    · rcases (show n=10 ∨ n=11 ∨ n=12 ∨ n=13 by omega) with rfl|rfl|rfl|rfl
      · exact p5_10
      · exact p5_11
      · exact p5_12
      · exact p5_13
    · rcases (show n=15 ∨ n=16 ∨ n=17 by omega) with rfl|rfl|rfl
      · exact p6_15
      · exact p6_16
      · exact p6_17
    · exact p7_21
  exact threshold_except hm hn rest

#print GoodnessConjecture
#print FiniteCases
#print axioms finite_reduction
end Fan
