import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Nat.Choose.Basic

/-!
A graph-theoretic specification that imports no code from the Ramsey proof.
There is one centre, and one disjoint pair for each i : Fin k.
The only edges are the spokes and the k pair edges.
-/

namespace WindmillAudit

abbrev Vertex (k : ℕ) := Option (Fin k × Bool)

def edges {k : ℕ} : Vertex k → Vertex k → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some (i,a), some (j,b) => i = j ∧ a ≠ b

def windmill (k : ℕ) : SimpleGraph (Vertex k) where
  Adj := edges
  symm := ⟨by
    intro u v
    cases u with
    | none => cases v <;> simp [edges]
    | some p =>
      rcases p with ⟨i,b⟩
      cases v with
      | none => simp [edges]
      | some q =>
        rcases q with ⟨j,c⟩
        rintro ⟨h,n⟩
        exact ⟨h.symm,n.symm⟩⟩
  loopless := ⟨by
    intro u
    cases u with
    | none => exact id
    | some p => exact fun h => h.2 rfl⟩

/-- Ordinary containment, with no nonedge-preservation requirement. -/
def AtOrder (m n N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N),
    SimpleGraph.IsContained (windmill m) G ∨
    SimpleGraph.IsContained (windmill n) Gᶜ

/-- The least order forcing a copy, using the standard order on naturals. -/
def RamseyEq (m n N : ℕ) : Prop := IsLeast {v : ℕ | AtOrder m n v} N

/-- Indices n starting at which the equality holds at every subsequent index. -/
def GoodTail (m : ℕ) : Set ℕ := {b | ∀ n, b ≤ n → RamseyEq m n (4*n+1)}

end WindmillAudit
