import ShortThreeEnd
import StarBarrier

/-! The bipartite lower bound, extracted from FanLower, and the complete
four-blade theorem for the short route. -/
namespace FanShort
open Fan Finset WindmillAudit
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


theorem four_exact {n : ℕ} (hn : 6 ≤ n) : RamseyEq 4 n (4*n+1) := by
  apply least_order_iff.mpr
  apply exact_general (by decide)
  apply all_graphs_iff.mp
  intro G
  exact Switch.four_upper G hn (Fintype.card_fin _)

theorem four_six : RamseyEq 4 6 25 := four_exact (by decide)

end FanShort
