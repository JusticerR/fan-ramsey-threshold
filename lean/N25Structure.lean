import N25Eleven
import TinyFiveClique

/-! Every hypothetical counterexample has blue clique number eight. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}

theorem four_six_structure (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6) :
    (∀ v ∈ s, 11 ≤ (nb E s v).card ∧ (nb E s v).card ≤ 12) ∧
    Sev.NoSide E s 13 ∧
    (∀ W ⊆ s, (∀ a ∈ W, ∀ b ∈ W, ¬ E a b) → W.card ≤ 8) ∧
    ∃ X ⊆ s, X.card = 8 ∧ ∀ a ∈ X, ∀ b ∈ X, ¬ E a b := by
  have dg := six_floor11 hs hi size red blue
  have no := n25_no_side hs hi size red blue
  have up := n25_ceiling hs hi size red blue dg no
  obtain ⟨W,ws,cw,cl⟩ := n25_wide hs hi size red blue
  have lim (U) (us : U ⊆ s) (c : ∀ a ∈ U, ∀ b ∈ U, ¬ E a b) : U.card ≤ 8 :=
    Nat.le_of_not_gt fun h => no_clique9 hs hi size red blue dg no us h c
  exact ⟨fun v hv => ⟨dg v hv,up v hv⟩,no,lim,W,ws,le_antisymm (lim W ws cl) cw,cl⟩

#print axioms four_six_structure
end Fan
