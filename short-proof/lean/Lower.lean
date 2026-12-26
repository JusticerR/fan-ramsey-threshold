import Base

/-! The lower bound and the vertex-map interpretation of a fan. -/
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {n : ℕ}

private theorem requiredVertices (h : Mat E s n) : 2*n ≤ s.card := by
  induction n generalizing s with
  | zero => omega
  | succ k ih =>
    rw [Mat] at h
    obtain ⟨a, ha, b, hb, d, _, m⟩ := h
    have hs : ({a,b} : Finset V) ⊆ s := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      grind
    have hc := Finset.card_sdiff_of_subset hs
    have hc' := Finset.card_le_card hs
    have hc'' : ({a,b} : Finset V).card = 2 := by simp [d]
    have := ih m
    omega

/-- Colour across the two parts red and within them blue. Neither part has
    more than 2n vertices. This works also for every smaller order. -/
theorem lower {v n : ℕ} (h : v ≤ 4*n) :
    ∃ E : Fin v → Fin v → Prop, Sym E ∧ Irr E ∧
      ¬ Has E Finset.univ 3 ∧ ¬ Has (co E) Finset.univ n := by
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
    have hge : 2*n ≤ S.card := requiredVertices hm
    omega

private theorem indexed :
    Mat E s n ↔ ∃ f : Fin n → Bool → V,
      (∀ i a j b, f i a = f j b → i = j ∧ a = b) ∧
      (∀ i a, f i a ∈ s) ∧ ∀ i, E (f i false) (f i true) := by
  induction n generalizing s with
  | zero =>
    constructor
    · intro _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i⟩
    · intro _
      simp [Mat]
  | succ k ih =>
    rw [Mat]
    constructor
    · rintro ⟨x, hx, y, hy, hd, e, hm⟩
      obtain ⟨f, hinj, hf, he⟩ := ih.mp hm
      let g : Fin (k+1) → Bool → V := Fin.cases (fun p => if p then y else x) f
      have g0 : ∀ a, g 0 a = if a then y else x := by intro a; simp [g]
      have g1 : ∀ i a, g (Fin.succ i) a = f i a := by intro i a; simp [g]
      have diff : ∀ i a b, g 0 b ≠ g (Fin.succ i) a := by
        intro i a b
        have hnot := (mem_sdiff.mp (hf i a)).2
        simp only [mem_insert, mem_singleton] at hnot
        rw [g0, g1]
        split <;> grind
      refine ⟨g, ?_, ?_, ?_⟩
      · intro i a j b eq
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero =>
            rw [g0, g0] at eq
            cases a <;> cases b <;> simp_all
          | succ j => exact (diff j b a eq).elim
        | succ i =>
          cases j using Fin.cases with
          | zero => exact (diff i a b eq.symm).elim
          | succ j =>
            rw [g1, g1] at eq
            obtain ⟨hij, hab⟩ := hinj i a j b eq
            exact ⟨congrArg Fin.succ hij, hab⟩
      · intro i a
        cases i using Fin.cases with
        | zero => rw [g0]; split <;> assumption
        | succ i => rw [g1]; exact (mem_sdiff.mp (hf i a)).1
      · intro i
        cases i using Fin.cases with
        | zero => simpa [g] using e
        | succ i => simpa [g] using he i
    · rintro ⟨g, hinj, hg, he⟩
      have d : g 0 false ≠ g 0 true := fun eq => Bool.false_ne_true (hinj 0 false 0 true eq).2
      refine ⟨g 0 false, hg _ _, g 0 true, hg _ _, d, he 0, ih.mpr ?_⟩
      refine ⟨fun i => g i.succ, ?_, ?_, fun i => he i.succ⟩
      · intro i a j b eq
        obtain ⟨hij, hab⟩ := hinj i.succ a j.succ b eq
        exact ⟨Fin.succ_injective _ hij, hab⟩
      · intro i a
        refine mem_sdiff.mpr ⟨hg i.succ a, ?_⟩
        simp only [mem_insert, mem_singleton]
        rintro (h|h)
        · exact Fin.succ_ne_zero i (hinj i.succ a 0 false h).1
        · exact Fin.succ_ne_zero i (hinj i.succ a 0 true h).1

/-- A k-fan consists of a centre together with k disjoint pairs of distinct
    vertices different from the centre. Each pair and the centre span a triangle.
    Edges between pairs are unrestricted. -/
theorem has_iff {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {n : ℕ}
    (hi : Irr E) :
    Has E s n ↔ ∃ x ∈ s, ∃ f : Fin n → Bool → V, Function.Injective (Function.uncurry f) ∧
      (∀ i b, f i b ∈ s ∧ f i b ≠ x ∧ E x (f i b)) ∧ (∀ i, E (f i false) (f i true)) := by
  constructor
  · rintro ⟨x, hx, hm⟩
    obtain ⟨f, hf, hn, he⟩ := indexed.mp hm
    refine ⟨x, hx, f, ?_, ?_, he⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩ eq
      obtain ⟨hij, hab⟩ := hf i a j b eq
      rw [hij, hab]
    · intro i b
      obtain ⟨hmem, e⟩ := mem_nb.mp (hn i b)
      exact ⟨hmem, fun eq => hi x (eq ▸ e), e⟩
  · rintro ⟨x, hx, f, hf, hn, he⟩
    refine ⟨x, hx, indexed.mpr ⟨f, ?_, ?_, he⟩⟩
    · intro i a j b eq
      have heq : (i, a) = (j, b) := hf eq
      exact Prod.mk.inj heq
    · intro i b
      exact mem_nb.mpr ⟨(hn i b).1, (hn i b).2.2⟩

#print axioms lower
#print axioms has_iff
end Fan
