import FanReview
import OddException

/-!
The same least order over all finite simple graphs, with arbitrary vertex labels.
-/
namespace WindmillAudit

def ForEveryGraph (m n N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V], Fintype.card V = N → ∀ G : SimpleGraph V,
    SimpleGraph.IsContained (windmill m) G ∨
    SimpleGraph.IsContained (windmill n) Gᶜ

theorem relabel_iff {m n N : ℕ} : ForEveryGraph m n N ↔ AtOrder m n N := by
  constructor
  · intro h
    exact h (Fin N) (Fintype.card_fin N)
  intro h V inst size G
  let e := (Fintype.equivFinOfCardEq size).symm
  have r : SimpleGraph.IsContained (G.comap e) G :=
    ⟨⟨⟨e,fun h => h⟩,e.injective⟩⟩
  have b : SimpleGraph.IsContained (G.comap e)ᶜ Gᶜ :=
    ⟨⟨⟨e,fun h => ⟨e.injective.ne h.1,h.2⟩⟩,e.injective⟩⟩
  exact (h (G.comap e)).imp (fun g => g.trans r) (fun g => g.trans b)

theorem all_types_iff {m n N : ℕ} :
    IsLeast {v : ℕ | ForEveryGraph m n v} N ↔ RamseyEq m n N := by
  have h : {v : ℕ | ForEveryGraph m n v} = {v : ℕ | AtOrder m n v} :=
    Set.ext fun _ => relabel_iff
  rw [h]
  rfl

theorem four_six_all :
    IsLeast {N : ℕ | ∀ (V : Type) [Fintype V], Fintype.card V = N →
      ∀ G : SimpleGraph V,
      SimpleGraph.IsContained (windmill 4) G ∨
      SimpleGraph.IsContained (windmill 6) Gᶜ} 25 :=
  all_types_iff.mpr four_six_standard

theorem main (m n : ℕ) (hm : 4 ≤ m) (hn : m ≤ n) :
    IsLeast {N : ℕ | ∀ (V : Type) [Fintype V], Fintype.card V = N →
      ∀ G : SimpleGraph V,
      SimpleGraph.IsContained (windmill n) G ∨
      SimpleGraph.IsContained (windmill m) Gᶜ} (4*n+1) ↔ Nat.choose m 2 ≤ n :=
  all_types_iff.trans (sharp_standard m n hm hn)

#check four_six_all
#check main
#check Exception.full_extension_false
#print axioms relabel_iff
#print axioms four_six_all
#print axioms main
#print axioms Exception.not_forced
#print axioms Exception.full_extension_false
end WindmillAudit

