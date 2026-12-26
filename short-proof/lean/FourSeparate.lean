import FourPair
import FanMutual

/-! Retained neighbours for the four-blade case. Here t = 2n and the graph has order 2t+1. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}


namespace Data
variable (h : Data E n)
include h

theorem loss_two (g : GoodPart E 3 x S) : (R E x \ S).card ≤ 2 := by
  obtain ⟨k,lim,e⟩ := g.profile
  have sz := card_sdiff_add_card_eq_card g.sub
  have := h.raise_degree x
  have := h.large
  change (R E x \ S).card+k ≤ 3 at lim
  change (R E x \ S).card+S.card=(R E x).card at sz
  obtain ⟨I,is',c,m⟩ := LocalDegree.unused
    (maximum e (card_pos.mp (show 0 < S.card by omega)))
  have := h.clique I (free_missing h.irr m is' e.top)
  omega

theorem no_loss (nl : NoLoose E n) (g : GoodPart E 3 x S)
    (nil : (R E x \ S).card=0) : Low E S 2 := by
  have eq : S = R E x := eq_of_subset_of_card_le g.sub (by
    have sz : (R E x \ S).card+S.card=(R E x).card := card_sdiff_add_card_eq_card g.sub
    omega)
  subst S
  obtain ⟨j,lim,e⟩ := g.profile
  exact h.undeleted nl e (by omega)

theorem inside_five (nl : NoLoose E n) {S : V → Finset V}
    (g : ∀ x, GoodPart E 3 x (S x)) (hy : y ∈ S x) (hz : z ∈ S x) (e : E y z) :
    5 ≤ common E y z := by
  have fp : footprint E x y z ≤ 6 := by
    by_cases nil : (R E x \ S x).card=0
    · have lo := h.no_loss nl (g x) nil
      have sub : ng E x ∩ (ng E y ∪ ng E z) ⊆
          (R E x \ S x) ∪ (nb E (S x) y ∪ nb E (S x) z) := by
        intro u hu
        simp only [ng,R,mem_inter,mem_union,mem_sdiff,mem_nb,mem_univ,true_and] at *
        tauto
      have := (card_le_card sub).trans (card_union_le _ _)
      have := card_union_le (nb E (S x) y) (nb E (S x) z)
      have := lo y hy
      have := lo z hz
      unfold footprint
      omega
    have a := footprint_cap h.sym h.irr g hy hz e
    have nz : loss E S x ≠ 0 := nil
    omega
  have a := card_union_add_card_inter (ng E x) (ng E y ∪ ng E z)
  have b := card_union_add_card_inter (ng E y) (ng E z)
  have u := card_le_univ (ng E x ∪ (ng E y ∪ ng E z))
  rw [h.order] at u
  have : 2*n ≤ (ng E x).card := h.raise_degree x
  have : 2*n ≤ (ng E y).card := h.raise_degree y
  have : 2*n ≤ (ng E z).card := h.raise_degree z
  have := h.large
  unfold footprint at fp
  unfold common
  omega

theorem separated (nl : NoLoose E n) {S : V → Finset V}
    (g : ∀ x, GoodPart E 3 x (S x)) (hy : y ∈ S x) (hz : z ∈ S x) (e : E y z) :
    z ∉ S y := by
  have lb : InternalBound E 3 S := fun _ _ _ a b f => by
    have := h.inside_five nl g a b f
    omega
  have := h.order
  have := h.large
  have deg (v : V) : 2*n ≤ (ng E v).card := h.raise_degree v
  exact fun a => no_heavy h.sym h.irr g deg (by decide) lb (by omega)
    (x:=y) (y:=z) ⟨a,lb _ _ _ hy hz e⟩

end Data
end
end FanShort.Switch
