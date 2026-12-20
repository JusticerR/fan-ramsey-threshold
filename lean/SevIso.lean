import SevSparse
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {U R Y : Finset V} {g : V → V} {a b : V}

namespace Sev
open NineCeiling

theorem pair_one (C : NineFind.Core E Y U R g)
    (ha : a ∈ R)
    (da : (nb E U a).card ≤ 1) (db : (nb E U (g a)).card ≤ 1) :
    (nb E U a ∪ nb E U (g a)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have p := card_le_one.mp da
  have q := card_le_one.mp db
  have ij (i) (hi : i ∈ nb E U a) (j) (hj : j ∈ nb E U (g a)) : i = j := by
    by_contra bad
    exact C.partner ha (mem_nb.mp hi).1 (mem_nb.mp hj).1
      bad (mem_nb.mp hi).2 (mem_nb.mp hj).2
  rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with k|k
  · exact p i h j k
  · exact ij i h j k
  · exact (ij j k i h).symm
  · exact q i h j k

theorem few_seen (C : NineFind.Core E Y U R g)
    (low : ∀ b ∈ R, (nb E U b).card ≤ 1) :
    (R.biUnion (nb E U)).card ≤ 3 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < R.card by rw [C.nt]; decide)
  obtain ⟨v,hv,sub⟩ : ∃ v ∈ R, nb E U v ⊆ nb E U (g v) := by
    by_cases n : nb E U a = ∅
    · exact ⟨a,ha,by simp [n]⟩
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp n
    have sm := pair_one C ha (low a ha) (low _ (C.mate ha))
    refine ⟨g a,C.mate ha,?_⟩
    rw [C.invol ha]
    intro u hu
    have eq := card_le_one.mp sm _ (mem_union_right _ hu) _ (mem_union_left _ hi)
    exact eq.symm ▸ hi
  refine le_trans (card_le_card ?_) (EightFind.seen C hv
    (fun b hb => low b (mem_erase.mp hb).2))
  intro u hu
  obtain ⟨b,hb,e⟩ := mem_biUnion.mp hu
  by_cases h : b = v
  · subst b
    exact mem_biUnion.mpr ⟨g v,mem_erase.mpr ⟨(C.diff hv).symm,C.mate hv⟩,sub e⟩
  exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨h,hb⟩,e⟩

theorem mate_none (C : NineFind.Core E Y U R g) (ha : a ∈ R)
    (da : 1 < (nb E U a).card) :
    ∀ i ∈ U, ¬ E (g a) i := by
  intro i hi
  obtain ⟨j,hj,ne⟩ := exists_mem_ne da i
  exact C.partner ha (mem_nb.mp hj).1 hi ne (mem_nb.mp hj).2

theorem isolate (C : NineFind.Core E Y U R g) (cu : U.card = 8)
    (no : ∀ W ⊆ Y, 10 ≤ W.card → (∀ x ∈ W, ∀ y ∈ W, ¬ E x y) → False)
    (ha : a ∈ R) (da : 1 < (nb E U a).card)
    (low : ∀ b ∈ R.erase a, (nb E U b).card ≤ 1) :
    ∃ I ⊆ U ∪ R.erase a, 7 ≤ I.card ∧ ∀ i ∈ I, ∀ j ∈ U ∪ R.erase a, ¬ E i j := by
  let D := R \ {a,g a}
  have dd : D.card = 4 := by
    have := del2 ha (C.mate ha) (C.diff ha)
    have h := C.nt
    unfold D; omega
  have sub : D ⊆ R.erase a := by
    intro b hb
    simp only [D,mem_sdiff,mem_insert,mem_singleton,mem_erase] at hb ⊢
    grind
  have dr : D ⊆ R := sdiff_subset
  have fg : Paired E D g := delete_pair C.pairing ha
  have mate := mate_none C ha da
  have clean (b) (hb : b ∈ D) (pos : ∃ i ∈ U, E b i) : ¬ E (g a) (g b) := by
    obtain ⟨i,hi,e⟩ := pos
    obtain ⟨j,hj,ne⟩ := exists_mem_ne da i
    exact C.cross ha (dr hb) (mem_nb.mp hj).1 hi (mem_erase.mp (sub hb)).1.symm ne
      (mem_nb.mp hj).2 e
  have boost (b) (hb : b ∈ D) (pos : ∃ i ∈ U, E b i) :
      ∃ i ∈ U, E (g b) i := by
    by_contra bad
    have ne := C.clean ha (dr hb) (mem_erase.mp (sub hb)).1.symm
    have na := disjoint_right.mp C.dis (C.mate ha)
    have nb' := disjoint_right.mp C.dis (C.mate (dr hb))
    apply no (insert (g a) (insert (g b) U))
      (insert_subset (C.ts (C.mate ha)) (insert_subset (C.ts (C.mate (dr hb))) C.us))
      (by simp [ne,na,nb',cu])
    intro x hx y hy
    have off := clean b hb pos
    have sym := C.sym
    have irr := C.irr
    have tri := C.tri
    have none (i) (hi : i ∈ U) : ¬ E (g b) i := fun h => bad ⟨i,hi,h⟩
    unfold Sym at sym
    unfold Irr at irr
    simp only [mem_insert] at hx hy
    grind
  have near (b) (hb : b ∈ D) (pos : ∃ i ∈ U, E b i) :
      ¬ E (g a) b := by
    have r := clean (g b) (fg b hb).1 (boost b hb pos)
    rwa [C.invol (dr hb)] at r
  let I := U \ D.biUnion (nb E U)
  have iz : I ⊆ U ∪ R.erase a := Subset.trans sdiff_subset subset_union_left
  have other (b) (hb : b ∈ R.erase a) : b = g a ∨ b ∈ D := by
    simp only [D,mem_sdiff,mem_insert,mem_singleton,mem_erase] at hb ⊢
    grind
  have iso (i) (hi : i ∈ I) (j) (hj : j ∈ U ∪ R.erase a) : ¬ E i j := by
    obtain ⟨iu,inone⟩ := mem_sdiff.mp hi
    rcases mem_union.mp hj with h|h
    · exact C.tri _ iu _ h
    rcases other _ h with rfl|h'
    · exact fun e => mate _ iu (C.sym e)
    exact fun e => inone (mem_biUnion.mpr ⟨j,h',mem_nb.mpr ⟨iu,C.sym e⟩⟩)
  by_cases big : 7 ≤ I.card
  · exact ⟨I,iz,big,iso⟩
  have count (b) (hb : b ∈ D) :
      (D.biUnion (nb E U)).card ≤ (nb E U b ∪ nb E U (g b)).card + 1 := by
    have gb := (fg b hb).1
    let J := D \ {b,g b}
    have jj : J.card = 2 := by
      have := del2 hb gb (fg _ hb).2.2.1
      unfold J; omega
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < J.card by omega)
    have gc : g c ∈ J := (delete_pair fg hb c hc).1
    have full : J ⊆ {c,g c} := by
      have t := del2 hc gc (C.diff (dr (mem_sdiff.mp hc).1))
      intro v hv
      by_contra bad'
      have := card_pos.mpr (show (J \ {c,g c}).Nonempty from ⟨v,mem_sdiff.mpr ⟨hv,bad'⟩⟩)
      omega
    have cover : D.biUnion (nb E U) ⊆
        (nb E U b ∪ nb E U (g b)) ∪ (nb E U c ∪ nb E U (g c)) := by
      intro i hi
      obtain ⟨v,hv,h⟩ := mem_biUnion.mp hi
      have list : (v = b ∨ v = g b) ∨ (v = c ∨ v = g c) := by
        by_cases h' : v ∈ J
        · exact Or.inr (by simpa using full h')
        simp only [J,mem_sdiff,mem_insert,mem_singleton] at h'
        grind
      simp only [mem_union]
      grind
    have uc := pair_one C (dr (mem_sdiff.mp hc).1) (low _ (sub (mem_sdiff.mp hc).1))
      (low _ (sub (mem_sdiff.mp gc).1))
    have t := le_trans (card_le_card cover) (card_union_le _ _)
    omega
  have both (b) (hb : b ∈ D) : ∃ i ∈ U, E b i := by
    have upper := count b hb
    have sub' := le_card_sdiff (D.biUnion (nb E U)) U
    unfold I at big
    obtain ⟨i,hi⟩ := card_pos.mp
      (show 0 < (nb E U b ∪ nb E U (g b)).card by omega)
    rcases mem_union.mp hi with h|h
    · exact ⟨i,(mem_nb.mp h).1,(mem_nb.mp h).2⟩
    have f := boost _ (fg b hb).1 ⟨i,(mem_nb.mp h).1,(mem_nb.mp h).2⟩
    rwa [C.invol (dr hb)] at f
  have cap : 6 ≤ I.card := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < D.card by omega)
    have ub := pair_one C (dr hb) (low _ (sub hb)) (low _ (sub (fg b hb).1))
    have t := count b hb
    have sub' := le_card_sdiff (D.biUnion (nb E U)) U
    unfold I; omega
  have ga : g a ∈ R.erase a := mem_erase.mpr ⟨(C.diff ha).symm,C.mate ha⟩
  have notin : g a ∉ I := fun h => disjoint_left.mp C.dis (mem_sdiff.mp h).1 (C.mate ha)
  refine ⟨insert (g a) I, insert_subset (mem_union_right _ ga) iz,
    by rw [card_insert_of_notMem notin]; omega,?_⟩
  intro i hi j hj
  rcases mem_insert.mp hi with eq|h
  · subst i
    rcases mem_union.mp hj with hu|hr
    · exact mate j hu
    rcases other _ hr with eq|h
    · subst j; exact C.irr _
    exact near j h (both j h)
  exact iso _ h _ hj

#print axioms isolate
end Sev
end Fan
