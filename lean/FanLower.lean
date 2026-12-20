import Across
import ActiveBound
import BigClique

/-! A lower construction for every positive fan order. The same counting
criterion rules out blue cliques of order 2n in the stated range. -/
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}

/-- Colour across the two parts red and within them blue. Neither part has
    more than 2n vertices. This works also for every smaller order. -/
theorem lower_general {v m n : ℕ} (pos : 1 ≤ m) (h : v ≤ 4*n) :
    ∃ E : Fin v → Fin v → Prop, Sym E ∧ Irr E ∧
      ¬ Has E Finset.univ m ∧ ¬ Has (co E) Finset.univ n := by
  let R : Fin v → Fin v → Prop := fun x y =>
    (x.val < 2*n ∧ 2*n ≤ y.val) ∨ (y.val < 2*n ∧ 2*n ≤ x.val)
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    unfold R at *
    omega
  · intro x hxx
    unfold R at *
    omega
  · rintro ⟨x, _, h3⟩
    obtain _|m := m
    · omega
    rw [Mat] at h3
    obtain ⟨a, ha, b, hb, _, e, _⟩ := h3
    have hxa := (mem_nb.mp ha).2
    have hxb := (mem_nb.mp hb).2
    unfold R at hxa hxb e
    omega
  · rintro ⟨x, _, hm⟩
    let S := nb (co R) Finset.univ x
    have hne : x ∉ S := fun hx => (mem_nb.mp hx).2.1 rfl
    let f := fun y : Fin v => if x.val < 2*n then y.val else y.val - 2*n
    have part : ∀ y ∈ insert x S, ¬ R x y := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hys
      · unfold R; omega
      · exact (mem_nb.mp hys).2.2
    have hle : (insert x S).card ≤ (range (2*n)).card := by
      apply card_le_card_of_injOn f
      · intro y hy
        have hxy := part y hy
        unfold R at hxy
        apply mem_range.mpr
        unfold f
        split <;> omega
      · intro y hy z hz he
        have hxy := part y hy
        have hxz := part z hz
        unfold R at hxy hxz
        unfold f at he
        split at he <;> omega
    rw [card_insert_of_notMem hne, card_range] at hle
    obtain ⟨_,_,eq,_⟩ := LocalDegree.unused hm
    have hge : 2*n ≤ S.card := by unfold S; omega
    omega

theorem exact_general {m n : ℕ} (hm : 1 ≤ m)
    (hu : Forces (4*n+1) m n) : Exact m n (4*n+1) := by
  refine ⟨hu,?_⟩
  intro w hw h
  obtain ⟨R,hs,hi,hr,hb⟩ := lower_general hm (show w ≤ 4*n by omega)
  exact (h R hs hi).elim hr hb

theorem no_blue_big {m n : ℕ} (hs : Sym E) (hi : Irr E) (hm : 2 ≤ m) (hn : 2*m ≤ n)
    (hq : m*(m-1)+2 ≤ 2*n) (size : s.card = 4*n+1)
    (red : ¬ Has E s m) (blue : ¬ Has (co E) s n) (sub : t ⊆ s) (hc : 2*n ≤ t.card)
    (cl : ∀ a ∈ t, ∀ b ∈ t, ¬ E a b) : False := by
  obtain ⟨u,ut,cu⟩ := exists_subset_card_eq hc
  have us : u ⊆ s := Subset.trans ut sub
  have uq (a) (ha : a ∈ u) (b) (hb : b ∈ u) : ¬ E a b := cl a (ut ha) b (ut hb)
  have cross (x) (hx : x ∈ s \ u) : 2*n ≤ (nb E u x).card + 1 := by
    have miss := clique_miss hs hi (by omega) blue us (le_of_eq cu.symm) uq hx
    have add := card_sdiff_add_card_eq_card (nb_sub E u x)
    omega
  have us' : s \ (s \ u) = u := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => by by_contra no; exact h.2 ⟨h.1,no⟩, fun h => ⟨us h,fun h' => h'.2 h⟩⟩
  have out (x) (hx : x ∈ s \ u) (y) (hy : y ∈ s \ u) :
      m*(m-1) ≤ (nb E (s \ (s \ u)) x ∩ nb E (s \ (s \ u)) y).card := by
    rw [us']
    have a := cross x hx
    have b := cross y hy
    have c := inter_est (nb_sub E u x) (nb_sub E u y)
    omega
  have cardY := card_sdiff_add_card_eq_card us
  have ys : s \ u ⊆ s := sdiff_subset
  have mm : m ≤ m*(m-1) := by
    have prod := Nat.mul_le_mul_left m (show 1 ≤ m-1 by omega)
    simpa using prod
  have low := many_outside red ys
    (fun x hx y hy => le_trans mm (out x hx y hy))
  have isol := centre_general hs hi hm red ys (by rw [us']; omega) out low
  exact blue (finish_blue_general hs hi hm hn ys (by omega) low isol)

#print axioms lower_general
#print axioms exact_general
#print axioms no_blue_big
end Fan
