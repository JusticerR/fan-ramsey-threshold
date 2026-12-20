import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic

namespace Fan
open Finset
variable {V : Type} [DecidableEq V]
noncomputable def nb (E : V → V → Prop) (s : Finset V) (x : V) : Finset V := by
  classical
  exact s.filter (E x)

omit [DecidableEq V] in
@[simp] theorem mem_nb {E : V → V → Prop} {s : Finset V} {x y : V} :
    y ∈ nb E s x ↔ y ∈ s ∧ E x y := by
  classical
  simp [nb]

def Mat (E : V → V → Prop) (s : Finset V) : ℕ → Prop
  | 0 => True
  | k+1 => ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ E a b ∧ Mat E (s \ {a,b}) k

def Has (E : V → V → Prop) (s : Finset V) (k : ℕ) : Prop :=
  ∃ x ∈ s, Mat E (nb E s x) k

def co (E : V → V → Prop) (x y : V) : Prop := x ≠ y ∧ ¬ E x y

abbrev Sym (E : V → V → Prop) : Prop := ∀ ⦃x y⦄, E x y → E y x
abbrev Irr (E : V → V → Prop) : Prop := ∀ x, ¬ E x x

end Fan
