import Cut
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-! Five cyclically disjoint sets. Each point occurs at most twice, with
    a full unit of slack whenever it fails to occur twice. -/
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {s A B C D F : Finset V}

noncomputable def deficit (s A B C D F : Finset V) : Finset V :=
  s \ ((A ∩ C) ∪ (A ∩ D) ∪ (B ∩ D) ∪ (B ∩ F) ∪ (C ∩ F))

private theorem cardIndicator (h : A ⊆ s) :
    (∑ x ∈ s, if x ∈ A then 1 else 0 : ℕ) = A.card := by
  have sub : s.filter (fun x => x ∈ A) = A := by
    ext x
    exact ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨h hx, hx⟩⟩
  rw [← sum_filter, sub, sum_const_nat (m := 1) (by intros; rfl), Nat.mul_one]

theorem deficit_bound (a : A ⊆ s) (b : B ⊆ s) (c : C ⊆ s) (d : D ⊆ s) (f : F ⊆ s)
    (ab : Disjoint A B) (bc : Disjoint B C) (cd : Disjoint C D) (df : Disjoint D F)
    (fa : Disjoint F A) :
    A.card + B.card + C.card + D.card + F.card + (deficit s A B C D F).card ≤ 2*s.card := by
  have ds : deficit s A B C D F ⊆ s := sdiff_subset
  rw [← cardIndicator a, ← cardIndicator b, ← cardIndicator c, ← cardIndicator d,
    ← cardIndicator f, ← cardIndicator ds, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine le_trans (b := ∑ _x ∈ s, (2 : ℕ)) (sum_le_sum ?_) ?_
  · intro x hx
    have pab : x ∈ A → x ∉ B := fun h => disjoint_left.mp ab h
    have pbc : x ∈ B → x ∉ C := fun h => disjoint_left.mp bc h
    have pcd : x ∈ C → x ∉ D := fun h => disjoint_left.mp cd h
    have pdf : x ∈ D → x ∉ F := fun h => disjoint_left.mp df h
    have pfa : x ∈ F → x ∉ A := fun h => disjoint_left.mp fa h
    simp only [deficit, mem_sdiff, mem_union, mem_inter, hx, true_and]
    grind
  · rw [sum_const_nat (by intros; rfl), Nat.mul_comm]

#print axioms deficit_bound
end Fan
