import Five
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s A B C D F : Finset V}

private theorem handshake (hs : Sym E) (hi : Irr E) (s : Finset V) :
    ∃ k : ℕ, (∑ x ∈ s, (nb E s x).card) = 2*k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k, hk⟩ := ih
    have self : nb E (insert a s) a = nb E s a := by
      ext x
      simp only [mem_nb, mem_insert]
      have := hi a
      grind
    have step (x : V) : (nb E (insert a s) x).card =
        (nb E s x).card + (if E a x then 1 else 0) := by
      by_cases h : E a x
      · have h' := hs h
        have pos : nb E (insert a s) x = insert a (nb E s x) := by
          ext z
          simp only [mem_nb, mem_insert]
          grind
        have na : a ∉ nb E s x := fun m => ha (mem_nb.mp m).1
        rw [pos, card_insert_of_notMem na, ite_eq_left h]
      · have h' : ¬ E x a := fun hxa => h (hs hxa)
        have neg : nb E (insert a s) x = nb E s x := by
          ext z
          simp only [mem_nb, mem_insert]
          grind
        rw [neg, ite_eq_right h, add_zero]
    have inc : (∑ x ∈ s, if E a x then 1 else 0 : ℕ) = (nb E s a).card := by
      rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), Nat.mul_one]
      rfl
    refine ⟨k + (nb E s a).card, ?_⟩
    rw [sum_insert ha, self, sum_congr rfl (fun x _ => step x), sum_add_distrib, hk, inc]
    omega

theorem parity29 (hs : Sym E) (hi : Irr E) (size : s.card = 29)
    (dg : ∀ x ∈ s, 13 ≤ (nb E s x).card) : ∃ x ∈ s, 14 ≤ (nb E s x).card := by
  by_contra bad
  have reg (x : V) (hx : x ∈ s) : (nb E s x).card = 13 := by
    have u : ¬ 14 ≤ (nb E s x).card := fun h => bad ⟨x, hx, h⟩
    have l := dg x hx
    omega
  obtain ⟨k, hk⟩ := handshake hs hi s
  rw [sum_const_nat reg, size] at hk
  omega

theorem deficit_more (a : A ⊆ s) (b : B ⊆ s) (c : C ⊆ s) (d : D ⊆ s) (f : F ⊆ s)
    (ab : Disjoint A B) (bc : Disjoint B C) (cd : Disjoint C D) (df : Disjoint D F)
    (fa : Disjoint F A) {x : V} (hx : x ∈ s)
    (miss : x ∉ A ∧ x ∉ B ∧ x ∉ C ∧ x ∉ D ∧ x ∉ F) :
    A.card + B.card + C.card + D.card + F.card + (deficit s A B C D F).card + 1 ≤ 2*s.card := by
  have sub (t : Finset V) (h : t ⊆ s) (h' : x ∉ t) : t ⊆ s.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨by grind, h hy⟩
  obtain ⟨na, nb', nc, nd, nf⟩ := miss
  have k := deficit_bound (sub A a na) (sub B b nb') (sub C c nc) (sub D d nd)
    (sub F f nf) ab bc cd df fa
  have xd : x ∈ deficit s A B C D F := by simp [deficit, hx, na, nb', nc, nd, nf]
  have er : deficit (s.erase x) A B C D F = (deficit s A B C D F).erase x := by
    ext y
    simp only [deficit,mem_erase,mem_sdiff,and_assoc]
  rw [er] at k
  have h₁ := card_erase_add_one hx
  have h₂ := card_erase_add_one xd
  omega

#print axioms parity29
#print axioms deficit_more
end Fan
