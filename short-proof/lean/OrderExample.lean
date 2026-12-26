import FiniteFan

/-! The order hypothesis in the partition theorem is sharp, even if both
degree inequalities hold. On K_{2m}, the two-step relation is equality. -/
namespace FanShort
open Finset Fan FanRevision WindmillAudit
open scoped Classical
noncomputable section

theorem order_sharp (m : ℕ) (hm : 4 ≤ m) :
    ∃ G : SimpleGraph (Fin (2*m)),
      (∀ x, (ng G.Adj x).card = 2*m-1) ∧
      2*m + 4*(m-1) ≤ 3*(2*m-1) ∧ 2*(2*m) + 3*(m-1) < 5*(2*m-1) ∧
      ¬ SimpleGraph.IsContained (windmill m) G ∧
      (∀ x y, Related G.Adj m x y ↔ x=y) ∧ ¬ TwoStepPartition G.Adj m := by
  let G : SimpleGraph (Fin (2*m)) := ⊤
  have ng_eq (x : Fin (2*m)) : ng G.Adj x = univ.erase x := by
    ext v
    simp [G,ng,ne_comm]
  have size (x : Fin (2*m)) : (ng G.Adj x).card = 2*m-1 := by
    have a := card_erase_add_one (mem_univ x)
    rw [card_univ,Fintype.card_fin] at a
    rw [ng_eq]
    omega
  have thin (x z : Fin (2*m)) (many : 2*m-1 ≤ common G.Adj x z) : x=z := by
    have h := eq_of_subset_of_card_le
      (show ng G.Adj x ∩ ng G.Adj z ⊆ ng G.Adj x from inter_subset_left)
      ((size x).trans_le many)
    by_contra ne
    have a : z ∈ ng G.Adj x := by rw [ng_eq];exact mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩
    have b : z ∈ ng G.Adj x ∩ ng G.Adj z := by rw [h];exact a
    have e := (mem_inter.mp b).2
    rw [ng_eq] at e
    exact (mem_erase.mp e).1 rfl
  have iff' (x y : Fin (2*m)) : Related G.Adj m x y ↔ x=y := by
    constructor
    · rintro ⟨z,xz,yz⟩
      exact (thin x z xz).trans (thin y z yz).symm
    rintro rfl
    have eq : 2*m-1 ≤ common G.Adj x x := by unfold common;rw [inter_self,size]
    exact ⟨x,eq,eq⟩
  refine ⟨G,size,by omega,by omega,?_,iff',?_⟩
  · intro h
    obtain ⟨x,_,mat⟩ := (graph_iff G).mp h
    obtain ⟨_,_,c,_⟩ := LocalDegree.unused mat
    change _ + 2*m = (ng G.Adj x).card at c
    rw [size] at c
    omega
  rintro ⟨f,_,test,_⟩
  have inj : Function.Injective f := fun {x y} h => (iff' x y).mp ((test x y).mp h)
  have c := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_bool] at c
  omega
end
end FanShort

