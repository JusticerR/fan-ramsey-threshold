import Heavy
import MinDeg

/-! A large independent set forced by a blue matching obstruction. -/
namespace Fan
open Finset LocalDegree
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s u t : Finset V} {n : ℕ}

private def RichAt (E : V → V → Prop) (u : Finset V) (p z : V) : Prop :=
    ∀ y ∈ u, y ≠ z → E p y

private theorem richSet (hu : u ⊆ s) (hne : u.Nonempty)
    (h : Mat (co E) (s \ u) n) (hm : ¬ Mat (co E) s (n+1)) :
    ∃ v ⊆ s \ u, n ≤ v.card ∧ ∀ p ∈ v, ∃ z ∈ u, RichAt E u p z := by
  induction n generalizing s with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp, z, rp, t, ht, hpt, hut, m, hnm⟩ := pickRich hu h hm
    obtain ⟨v, hv, hc, r⟩ := ih hut m hnm
    have np : p ∉ v := fun h' => hpt (mem_sdiff.mp (hv h')).1
    refine ⟨insert p v, ?_, by rw [card_insert_of_notMem np]; omega, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | xv
      · exact hp
      obtain ⟨xt, nx⟩ := mem_sdiff.mp (hv xv)
      exact mem_sdiff.mpr ⟨ht xt, nx⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | xv
      · by_cases hz : z ∈ u
        · exact ⟨z, hz, rp⟩
        obtain ⟨a, ha⟩ := hne
        exact ⟨a, ha, fun y hy _ => rp y hy (by grind)⟩
      · exact r x xv

/- Two outside vertices red to the same three vertices of the uncovered
   4-clique force every other rich vertex to have the same exception. -/
private theorem sameThird (hs : Sym E) (hr : ¬ Has E s 3)
    (hu : u ⊆ s) (hc : u.card = 4)
    (cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b)
    {p q r z w : V} (hp : p ∈ s \ u) (hq : q ∈ s \ u) (ht : r ∈ s \ u)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (hz : z ∈ u)
    (rp : RichAt E u p z) (rq : RichAt E u q z) (rr : RichAt E u r w) : w = z := by
  by_contra hdiff
  obtain ⟨c, hmc, hnc⟩ := exists_mem_notMem_of_card_lt_card
    (s := {z,w}) (t := u) (lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨a, ha, hna⟩ := exists_mem_notMem_of_card_lt_card
    (s := {c,z}) (t := u) (lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨b, hb, hnb⟩ := exists_mem_notMem_of_card_lt_card
    (s := {c,a,z}) (t := u) (lt_of_le_of_lt card_le_three (by omega))
  simp only [mem_sdiff, mem_insert, mem_singleton] at hp hq ht hnc hna hnb
  have np : p ∈ nb E s c := mem_nb.mpr ⟨hp.1, hs (rp c hmc (by grind))⟩
  have nq : q ∈ nb E s c := mem_nb.mpr ⟨hq.1, hs (rq c hmc (by grind))⟩
  have nr : r ∈ nb E s c := mem_nb.mpr ⟨ht.1, hs (rr c hmc (by grind))⟩
  have other : ∀ v ∈ u, v ≠ c → v ∈ nb E s c := fun v hv dv =>
    mem_nb.mpr ⟨hu hv, cl c hmc v hv dv.symm⟩
  have na := other a ha (by grind)
  have nb' := other b hb (by grind)
  have nz := other z hz (by grind)
  apply hr
  refine ⟨c, hu hmc, p, np, a, na, by grind, rp a ha (by grind), q, ?_, b, ?_,
    by grind, rq b hb (by grind), r, ?_, z, ?_, by grind, rr z hz (Ne.symm hdiff), True.intro⟩ <;>
    simp only [mem_sdiff, mem_insert, mem_singleton] <;> grind

private theorem sameRich (hs : Sym E) (hr : ¬ Has E s 3)
    (hu : u ⊆ s) (hc : u.card = 4) (hn : 5 ≤ n)
    (h : Mat (co E) (s \ u) n) (hm : ¬ Mat (co E) s (n+1)) :
    ∃ z ∈ u, ∀ p ∈ s \ u, ∀ w, RichAt E u p w → w = z := by
  classical
  have cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b := fun _ ha _ hb => red hu h hm ha hb
  obtain ⟨v, hv, hvn, rich⟩ := richSet hu (card_pos.mp (by omega)) h hm
  let f := fun x => if hx : x ∈ v then Classical.choose (rich x hx) else x
  have ff : ∀ x ∈ v, f x ∈ u ∧ RichAt E u x (f x) := by
    intro x hx
    simp only [f, dite_eq_left hx]
    exact Classical.choose_spec (rich x hx)
  obtain ⟨p, hp, q, hq, pq, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := v) (t := u) (f := f) (by omega) (fun x hx => (ff x hx).1)
  obtain ⟨t, ht, hnt⟩ := exists_mem_notMem_of_card_lt_card
    (s := {p,q}) (t := v) (lt_of_le_of_lt card_le_two (by omega))
  simp only [mem_insert,mem_singleton] at hnt
  obtain ⟨hz, rp⟩ := ff p hp
  have rq : RichAt E u q (f p) := heq.symm ▸ (ff q hq).2
  have eqt := sameThird hs hr hu hc cl (hv hp) (hv hq) (hv ht) pq (by grind)
    (by grind) hz rp rq (ff t ht).2
  have rt : RichAt E u t (f p) := eqt ▸ (ff t ht).2
  refine ⟨f p, hz, ?_⟩
  intro x hx w rx
  by_cases hxp : x = p
  · exact sameThird hs hr hu hc cl (hv ht) (hv hq) hx (by grind) (by grind) (by grind) hz rt rq rx
  by_cases hxq : x = q
  · exact sameThird hs hr hu hc cl (hv hp) (hv ht) hx (by grind) (by grind) (by grind) hz rp rt rx
  exact sameThird hs hr hu hc cl (hv hp) (hv hq) hx pq (Ne.symm hxp) (Ne.symm hxq) hz rp rq rx

private theorem mateRich {z : V} (hu : u ⊆ s) (hm : ¬ Mat (co E) s (n+2))
    (all : ∀ p ∈ s \ u, ∀ w, RichAt E u p w → w = z)
    {a b : V} (ha : a ∈ s \ u) (hb : b ∈ s \ u) (dne : a ≠ b)
    (m : Mat (co E) ((s \ u) \ {a,b}) n) : RichAt E u a z := by
  obtain ⟨has, hna⟩ := mem_sdiff.mp ha
  obtain ⟨hbs, hnb⟩ := mem_sdiff.mp hb
  intro x hx dx
  by_contra hax
  apply dx
  apply all b hb
  intro y hy dy
  by_contra hby
  apply hm
  have hys := hu hy
  have hxs := hu hx
  refine ⟨a, has, x, hxs, by grind, ⟨by grind, hax⟩,
          b, ?_, y, ?_, by grind, ⟨by grind, hby⟩, shrink m ?_⟩
  · simp only [mem_sdiff, mem_insert, mem_singleton]; grind
  · simp only [mem_sdiff, mem_insert, mem_singleton]; grind
  · intro w hw
    simp only [mem_sdiff, mem_insert, mem_singleton] at hw ⊢
    grind

private theorem allRich {z : V} (hu : u ⊆ s) (hc : s.card = 2*n + u.card)
    (h : Mat (co E) (s \ u) n) (hm : ¬ Mat (co E) s (n+1))
    (all : ∀ p ∈ s \ u, ∀ w, RichAt E u p w → w = z) :
    ∀ p ∈ s \ u, RichAt E u p z := by
  induction n generalizing s with
  | zero =>
    intro p hp
    have hp' := card_pos.mpr (show (s \ u).Nonempty from ⟨p, hp⟩)
    rw [card_sdiff_of_subset hu] at hp'
    omega
  | succ k ih =>
    rw [Mat] at h
    obtain ⟨a, ha, b, hb, dne, e, m⟩ := h
    intro p hp
    by_cases hpa : p = a
    · rw [hpa]; exact mateRich hu hm all ha hb dne m
    by_cases hpb : p = b
    · rw [hpb]
      apply mateRich hu hm all hb ha dne.symm
      rw [pair_comm b a]
      exact m
    obtain ⟨has, hna⟩ := mem_sdiff.mp ha
    obtain ⟨hbs, hnb⟩ := mem_sdiff.mp hb
    have hs : ({a,b} : Finset V) ⊆ s := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      grind
    apply ih (s := s \ {a,b}) _ _ _ _ _ p
    · simp only [mem_sdiff, mem_insert, mem_singleton] at hp ⊢; grind
    · intro x hx
      have hxs := hu hx
      simp only [mem_sdiff, mem_insert, mem_singleton]; grind
    · rw [card_sdiff_of_subset hs]
      have hpq : ({a,b} : Finset V).card = 2 := by simp [dne]
      omega
    · apply shrink m
      intro x hx
      simp only [mem_sdiff] at hx ⊢; grind
    · exact fun mex => hm ⟨a, has, b, hbs, dne, e, mex⟩
    · intro q hq
      apply all
      simp only [mem_sdiff] at hq ⊢; grind

private theorem noEdge (hi : Irr E) (hr : ¬ Has E s 3) (hu : u ⊆ s)
    (hc : u.card = 3) (hg : 4 ≤ (s \ u).card)
    (h : ∀ a ∈ u, ∀ x ∈ s, x ≠ a → E a x) :
    ∀ p ∈ s \ u, ∀ q ∈ s \ u, ¬ E p q := by
  intro p hp q hq epq
  have pq : p ≠ q := fun e => hi _ (e ▸ epq)
  obtain ⟨a,ha,b,hb,c,hc',ab,ac,bc⟩ := two_lt_card.mp (show 2 < u.card by omega)
  obtain ⟨x, hx, hnx⟩ := exists_mem_notMem_of_card_lt_card
    (s := {p,q}) (t := s \ u) (lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨y, hy, hny⟩ := exists_mem_notMem_of_card_lt_card
    (s := {p,q,x}) (t := s \ u) (lt_of_le_of_lt card_le_three (by omega))
  simp only [mem_sdiff, mem_insert, mem_singleton] at hp hq hx hy hnx hny
  have nh : ∀ i ∈ s, i ≠ a → i ∈ nb E s a :=
    fun i his d => mem_nb.mpr ⟨his, h a ha i his d⟩
  have np := nh p hp.1 (by grind)
  have nq := nh q hq.1 (by grind)
  have nb' := nh b (hu hb) ab.symm
  have nc := nh c (hu hc') ac.symm
  have nx := nh x hx.1 (by grind)
  have ny := nh y hy.1 (by grind)
  apply hr
  refine ⟨a, hu ha, p, np, q, nq, pq, epq, b, ?_, x, ?_, by grind,
    h b hb x hx.1 (by grind), c, ?_, y, ?_, by grind,
    h c hc' y hy.1 (by grind), True.intro⟩ <;>
    simp only [mem_sdiff, mem_insert, mem_singleton] <;> grind

/-- If a set of 2n+2 vertices admits no blue n-matching and no red 3-fan,
    then the complement of three vertices is a blue clique. -/
theorem clique_obstruction (hs : Sym E) (hi : Irr E) (hn : 6 ≤ n)
    (hc : s.card = 2*n+2) (h : ¬ Mat (co E) s n) (hr : ¬ Has E s 3) :
    ∃ t ⊆ s, 2*n-1 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  have hm : Mat (co E) s k := by
    by_contra no
    exact hr (force_red hs hi (by omega) (by omega) no)
  obtain ⟨u, hu, cu, mu⟩ := unused hm
  have c4 : u.card = 4 := by omega
  obtain ⟨z, hz, hsame⟩ := sameRich hs hr hu c4 (by omega) mu h
  have har := allRich hu (by omega) mu h hsame
  have hsub : u.erase z ⊆ s := fun _ h' => hu (mem_erase.mp h').2
  have h3 : (u.erase z).card = 3 := by rw [card_erase_of_mem hz, c4]
  have cb := card_sdiff_of_subset hsub
  refine ⟨s \ u.erase z, sdiff_subset, by omega, noEdge hi hr hsub h3 (by omega) ?_⟩
  intro a ha x hx d
  obtain ⟨az, au⟩ := mem_erase.mp ha
  by_cases xu : x ∈ u
  · exact red hu mu h au xu d.symm
  · exact hs (har x (mem_sdiff.mpr ⟨hx,xu⟩) a au az)

#print axioms clique_obstruction
end Fan
