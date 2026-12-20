import NineFind
import NineSide

/-! The exact fan Ramsey numbers for F₄ and Fₙ for every n ≥ 9. -/
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}

theorem four_nine_on (hs : Sym E) (hi : Irr E) (size : s.card = 37) :
    Has E s 4 ∨ Has (co E) s 9 := by
  by_cases red : Has E s 4
  · exact Or.inl red
  right
  by_contra blue
  obtain ⟨Y,ys,big,low⟩ := find_small19 hs hi size red blue
  exact no_small19 hs hi size red blue ys big low

theorem four_nine : Exact 4 9 37 :=
  exact_general (n := 9) (by decide) (fun _ hs hi => four_nine_on hs hi (card_fin _))

theorem four_from_nine {n : ℕ} (hn : 9 ≤ n) : Exact 4 n (4*n+1) := by
  by_cases k : n = 9
  · subst n; exact four_nine
  exact four_from_ten (by omega)

#print axioms four_nine
#print axioms four_from_nine
end Fan
