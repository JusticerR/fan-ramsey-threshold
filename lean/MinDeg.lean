import Base

/-! A direct matching argument for the degree estimate needed for fans. -/
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t u : Finset V} {n : ℕ}

namespace LocalDegree

theorem shrink (h : Mat E s n) (ht : s ⊆ t) : Mat E t n := by
  induction n generalizing s t with
  | zero => simp [Mat]
  | succ n ih =>
    rw [Mat] at h ⊢
    obtain ⟨a, ha, b, hb, d, e, m⟩ := h
    refine ⟨a, ht ha, b, ht hb, d, e, ih m ?_⟩
    intro x hx
    obtain ⟨hs, hne⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨ht hs, hne⟩

theorem getMax (h : ¬ Mat E s n) :
    ∃ k < n, Mat E s k ∧ ¬ Mat E s (k+1) := by
  induction n with
  | zero => exact (h (by simp [Mat])).elim
  | succ k ih =>
    by_cases hk : Mat E s k
    · exact ⟨k, by omega, hk, h⟩
    obtain ⟨m, hm, h1, h2⟩ := ih hk
    exact ⟨m, by omega, h1, h2⟩

theorem unused (h : Mat E s n) :
    ∃ u ⊆ s, u.card + 2*n = s.card ∧ Mat E (s \ u) n := by
  induction n generalizing s with
  | zero =>
    exact ⟨s, by simp, by simp, by simp [Mat]⟩
  | succ k ih =>
    rw [Mat] at h
    obtain ⟨a, ha, b, hb, d, e, m⟩ := h
    obtain ⟨u, hup, huc, hum⟩ := ih m
    have hs : ({a,b} : Finset V) ⊆ s := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      grind
    have hc := Finset.card_sdiff_of_subset hs
    have hc' := Finset.card_le_card hs
    have hc'' : ({a,b} : Finset V).card = 2 := by simp [d]
    have hna : a ∉ u := fun h => (mem_sdiff.mp (hup h)).2 (by simp)
    have hnb : b ∉ u := fun h => (mem_sdiff.mp (hup h)).2 (by simp)
    refine ⟨u, fun _ h => (mem_sdiff.mp (hup h)).1, by omega, ?_⟩
    rw [Mat]
    refine ⟨a, mem_sdiff.mpr ⟨ha, hna⟩, b, mem_sdiff.mpr ⟨hb, hnb⟩, d, e, ?_⟩
    apply shrink hum
    intro x hx
    simp only [mem_sdiff] at *
    exact ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩

theorem red (hu : u ⊆ s) (h : Mat (co E) (s \ u) n)
    (hn : ¬ Mat (co E) s (n+1)) {x y : V} (hx : x ∈ u) (hy : y ∈ u) (hne : x ≠ y) : E x y := by
  by_contra hb
  apply hn
  rw [Mat]
  refine ⟨x, hu hx, y, hu hy, hne, ⟨hne, hb⟩, shrink h ?_⟩
  intro z hz
  simp only [mem_sdiff, mem_insert, mem_singleton] at hz ⊢
  grind

/- If an endpoint a of a matched blue edge misses a red edge az to the
   uncovered set, the other endpoint b is red to that set except perhaps z.
   Indeed replacing ab by az and by would enlarge the blue matching. -/
theorem pickRich (hu : u ⊆ s) (h : Mat (co E) (s \ u) (n+1))
    (hn : ¬ Mat (co E) s (n+2)) :
    ∃ p ∈ s \ u, ∃ z, (∀ y ∈ u, y ≠ z → E p y) ∧
        ∃ t ⊆ s, p ∉ t ∧ u ⊆ t ∧ Mat (co E) (t \ u) n ∧ ¬ Mat (co E) t (n+1) := by
  rw [Mat] at h
  obtain ⟨a, ha, b, hb, dne, e, m⟩ := h
  obtain ⟨has, hna⟩ := mem_sdiff.mp ha
  obtain ⟨hbs, hnb⟩ := mem_sdiff.mp hb
  have hp : ∃ p, (p = a ∨ p = b) ∧ ∃ z, ∀ y ∈ u, y ≠ z → E p y := by
    by_cases he : ∃ z ∈ u, ¬ E a z
    · obtain ⟨z, hz, haz⟩ := he
      refine ⟨b, .inr rfl, z, fun y hy dy => ?_⟩
      by_contra hby
      apply hn
      have hys := hu hy
      have hzs := hu hz
      rw [Mat]
      refine ⟨a, has, z, hzs, by grind, ⟨by grind, haz⟩, ?_⟩
      rw [Mat]
      refine ⟨b, ?_, y, ?_, by grind, ⟨by grind, hby⟩, shrink m ?_⟩
      · simp only [mem_sdiff, mem_insert, mem_singleton]; grind
      · simp only [mem_sdiff, mem_insert, mem_singleton]; grind
      · intro x hx
        simp only [mem_sdiff, mem_insert, mem_singleton] at hx ⊢
        grind
    · exact ⟨a, .inl rfl, a, fun y hy _ => Classical.byContradiction fun h' => he ⟨y, hy, h'⟩⟩
  obtain ⟨p, hp, z, hz⟩ := hp
  refine ⟨p, by grind, z, hz, s \ {a,b}, sdiff_subset, ?_, ?_, shrink m ?_, ?_⟩
  · simp only [mem_sdiff, mem_insert, mem_singleton]; grind
  · intro x hx
    have hxs := hu hx
    simp only [mem_sdiff, mem_insert, mem_singleton]
    grind
  · intro x hx
    simp only [mem_sdiff] at hx ⊢
    grind
  · intro mex
    apply hn
    rw [Mat]
    exact ⟨a, has, b, hbs, dne, e, mex⟩

theorem fromRich (hs : Sym E) (hu : u ⊆ s) (hc : 5 ≤ u.card)
    (cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b)
    {p q z w : V} (hp : p ∈ s \ u) (hq : q ∈ s \ u) (d : p ≠ q)
    (rp : ∀ a ∈ u, a ≠ z → E p a) (rq : ∀ a ∈ u, a ≠ w → E q a) : Has E s 3 := by
  obtain ⟨c, he, hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := {z,w}) (t := u) (lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨a, ha, hna⟩ := exists_mem_notMem_of_card_lt_card
    (s := {c,z}) (t := u) (lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨b, hb, hnb⟩ := exists_mem_notMem_of_card_lt_card
    (s := {c,a,w}) (t := u) (lt_of_le_of_lt card_le_three (by omega))
  obtain ⟨x, hx, hnx⟩ := exists_mem_notMem_of_card_lt_card
    (s := {c,a,b}) (t := u) (lt_of_le_of_lt card_le_three (by omega))
  obtain ⟨y, hy, hny⟩ := exists_mem_notMem_of_card_lt_card
    (s := {c,a,b,x}) (t := u) (lt_of_le_of_lt card_le_four (by omega))
  simp only [mem_sdiff, mem_insert, mem_singleton] at hp hq hn hna hnb hnx hny
  have np : p ∈ nb E s c := mem_nb.mpr ⟨hp.1, hs (rp c he (by grind))⟩
  have nq : q ∈ nb E s c := mem_nb.mpr ⟨hq.1, hs (rq c he (by grind))⟩
  have other : ∀ v ∈ u, v ≠ c → v ∈ nb E s c := fun v hv dv =>
    mem_nb.mpr ⟨hu hv, cl c he v hv dv.symm⟩
  have na := other a ha (by grind)
  have nb' := other b hb (by grind)
  have nx := other x hx (by grind)
  have ny := other y hy (by grind)
  refine ⟨c, hu he, ?_⟩
  rw [Mat]
  refine ⟨p, np, a, na, by grind, rp a ha (by grind), ?_⟩
  rw [Mat]
  refine ⟨q, ?_, b, ?_, by grind, rq b hb (by grind), ?_⟩
  · simp only [mem_sdiff, mem_insert, mem_singleton]; grind
  · simp only [mem_sdiff, mem_insert, mem_singleton]; grind
  rw [Mat]
  refine ⟨x, ?_, y, ?_, by grind, cl x hx y hy (by grind), by simp [Mat]⟩
  · simp only [mem_sdiff, mem_insert, mem_singleton]; grind
  · simp only [mem_sdiff, mem_insert, mem_singleton]; grind

theorem fromClique (hs : Sym E) (hu : u ⊆ s) (hc : 7 ≤ u.card)
    (cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b) : Has E s 3 := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < u.card by omega)
  obtain ⟨q, hq, hd⟩ := exists_mem_ne (by omega : 1 < u.card) p
  have hsub : ({p,q} : Finset V) ⊆ u := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    grind
  have hcard := card_sdiff_of_subset hsub
  have hpq : ({p,q} : Finset V).card ≤ 2 := card_le_two
  refine fromRich (u := u \ {p,q}) (p := p) (q := q) (z := p) (w := q) hs
    (fun _ h => hu (mem_sdiff.mp h).1) (by omega)
    (fun a ha b hb => cl a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
    (mem_sdiff.mpr ⟨hu hp, by simp⟩) (mem_sdiff.mpr ⟨hu hq, by simp⟩) hd.symm ?_ ?_
  · exact fun a ha d => cl p hp a (mem_sdiff.mp ha).1 d.symm
  · exact fun a ha d => cl q hq a (mem_sdiff.mp ha).1 d.symm

end LocalDegree
open LocalDegree

/-- At least 2n+3 vertices force a red 3-fan or a blue matching of size n. -/
theorem force_red (hs : Sym E) (_hi : Irr E) (hn : 4 ≤ n)
    (hc : 2*n+3 ≤ s.card) (h : ¬ Mat (co E) s n) : Has E s 3 := by
  obtain ⟨k, hk, hm, hmax⟩ := getMax h
  obtain ⟨u, hu, huc, hum⟩ := unused hm
  have cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b := fun _ ha _ hb => red hu hum hmax ha hb
  by_cases hsmall : k ≤ 1
  · exact fromClique hs hu (by omega) cl
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨p, hp, z, rp, t, ht, hpt, hut, m, hnm⟩ := pickRich hu hum hmax
  obtain ⟨q, hq, w, rq, _⟩ := pickRich hut m hnm
  obtain ⟨hqt, hqu⟩ := mem_sdiff.mp hq
  exact fromRich hs hu (by omega) cl hp (mem_sdiff.mpr ⟨ht hqt, hqu⟩)
    (by grind) rp rq

#print axioms force_red
end Fan
