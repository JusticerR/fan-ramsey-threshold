import EightFive

/-! Exact fan Ramsey numbers for F₄ versus Fₙ, for n ≥ 8. -/
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}

theorem four_eight_on (hs : Sym E) (hi : Irr E) (size : s.card = 33) :
    Has E s 4 ∨ Has (co E) s 8 := by
  by_cases red : Has E s 4
  · exact Or.inl red
  right
  by_contra blue
  have hd := EightFloor.eight_floor hs hi size red blue
  have five := EightFive.no_five hs hi size red blue
  obtain ⟨Y,ys,big,low⟩ := EightFind.find_small17 hs hi size red blue five
  obtain ⟨T,ty,ct⟩ := exists_subset_card_eq big
  exact no_small17 hs hi size red blue hd (Subset.trans ty ys) ct
    (fun u hu => lt_of_le_of_lt (card_le_card (nb_mono _ ty u)) (low u (ty hu)))

theorem four_eight : Exact 4 8 33 :=
  exact_general (n := 8) (by decide) (fun _ hs hi => four_eight_on hs hi (card_fin _))

theorem four_from_eight {n : ℕ} (hn : 8 ≤ n) : Exact 4 n (4*n+1) := by
  by_cases k : n = 8
  · subst n; exact four_eight
  exact four_from_nine (by omega)

#print axioms four_eight
#print axioms four_from_eight
end Fan
