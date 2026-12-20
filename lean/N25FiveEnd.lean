import N25Five
import TinyEightFew

namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s X L : Finset V}

/-- In the eight-point case, a putative counterexample cannot have five
or more vertices with at most three neighbours in the independent set,
provided that the remaining vertices meet the displayed bounds. -/
theorem five_low8 (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (no : Sev.NoSide E s 13)
    (xs : X ⊆ s) (xc : X.card = 8) (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b)
    (ls : L ⊆ s \ X) (lc : 5 ≤ L.card) (nt : ∀ u ∈ L, (nb E X u).card ≤ 3)
    (high : ∀ h ∈ s \ (X ∪ L), 5 ≤ (nb E X h).card)
    (lowH : ∀ h ∈ s \ (X ∪ L), (nb E (s \ (X ∪ L)) h).card < 5) : False := by
  have b : N25Five.Board E s X L := ⟨hs,hi,size,red,blue,dg,no,xs,xc,cl,ls,lc,nt,
    fun _ hx => eight_few hs hi size red blue dg no xs xc cl ls nt hx⟩
  exact b.finish high lowH

#print axioms five_low8
end Fan
