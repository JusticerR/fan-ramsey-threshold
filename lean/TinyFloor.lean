import TinyFloorCore
import TinyNear
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X : Finset V}

theorem tiny_no_near (hs : Sym E) (hi : Irr E)
    (size : s.card = 25) (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6) :
    Tiny.NoNear E s := by
  intro Z zs cz I iz ci isol low cut
  exact tiny_near hs hi size red blue
    (NarrowFloor.four_floor hs hi (by decide) size red blue) zs cz iz ci isol low cut

theorem six_floor11 (hs : Sym E) (hi : Irr E)
    (size : s.card = 25) (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6) :
    ∀ x ∈ s, 11 ≤ (nb E s x).card :=
  six_floor11_aux hs hi size red blue (tiny_no_near hs hi size red blue)

theorem six_no_clique10 (hs : Sym E) (hi : Irr E)
    (size : s.card = 25) (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (xs : X ⊆ s) (xc : 10 ≤ X.card) (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) : False :=
  six_no_ten hs hi size red blue (tiny_no_near hs hi size red blue) xs xc cl

#print axioms six_floor11
#print axioms six_no_clique10
end Fan
