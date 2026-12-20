import Base
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
variable {x y z : V}

theorem nb_sub (E : V → V → Prop) (s : Finset V) (x : V) : nb E s x ⊆ s :=
  fun _ h => (mem_nb.mp h).1

theorem nb_mono (E : V → V → Prop) {s t : Finset V} (h : s ⊆ t) (x : V) :
    nb E s x ⊆ nb E t x :=
  fun _ h' => mem_nb.mpr ⟨h (mem_nb.mp h').1, (mem_nb.mp h').2⟩

theorem inter_est {a b t : Finset V} (ha : a ⊆ t) (hb : b ⊆ t) :
    a.card + b.card ≤ t.card + (a ∩ b).card := by
  have h := card_le_card (union_subset ha hb)
  have h' := card_union_add_card_inter a b
  omega

theorem inter_out {a b t : Finset V} (ha : a ⊆ t) (hb : b ⊆ t)
    (hd : ¬ (a ∩ b).Nonempty) : a.card + b.card ≤ t.card := by
  have := inter_est ha hb
  rw [not_nonempty_iff_eq_empty.mp hd, card_empty] at this
  omega

theorem codeg (E : V → V → Prop) (s : Finset V) (x y : V) :
    nb E (nb E s x) y = nb E s x ∩ nb E s y := by
  ext z
  simp only [mem_nb, mem_inter]
  exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

noncomputable def light (E : V → V → Prop) (s : Finset V) (x : V) : Finset V :=
  (nb E s x).filter (fun y => (nb E (nb E s x) y).card ≤ 2)

theorem lit {E : V → V → Prop} : y ∈ light E s x ↔
    y ∈ s ∧ E x y ∧ (nb E s x ∩ nb E s y).card ≤ 2 := by
  simp [light, codeg, and_assoc]

theorem lit_sub (E : V → V → Prop) (s : Finset V) (x : V) : light E s x ⊆ s :=
  fun _ h => (lit.mp h).1

theorem lit_flip (hs : Sym E) (hx : x ∈ s) (h : y ∈ light E s x) :
    x ∈ light E s y := by
  obtain ⟨_, e, c⟩ := lit.mp h
  rw [inter_comm] at c
  exact lit.mpr ⟨hx, hs e, c⟩

structure Dense (E : V → V → Prop) (s : Finset V) : Prop where
  size : s.card = 49
  sym : Sym E
  red : ∀ x ∈ s, 22 ≤ (nb E s x).card
  deg : ∀ x ∈ s, 17 ≤ (light E s x).card

namespace Dense
variable (d : Dense E s)
include d

theorem close (_hx : x ∈ s) (hz : z ∈ s) (h : (light E s x ∩ light E s z).Nonempty) :
    (nb E s x).card ≤ (nb E s x ∩ nb E s z).card + 9 := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨hy1,hy2⟩ := mem_inter.mp hy
  have h1 := (lit.mp hy1).2.2
  have h2 := (lit.mp hy2).2.2
  have h3 := d.red y (lit.mp hy1).1
  have h4 := d.red z hz
  have h5 := d.size
  have b := inter_est (union_subset (nb_sub E s x) (nb_sub E s z)) (nb_sub E s y)
  have e : ((nb E s x ∪ nb E s z) ∩ nb E s y).card ≤
      (nb E s x ∩ nb E s y).card + (nb E s z ∩ nb E s y).card := by
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  have c := card_union_add_card_inter (nb E s x) (nb E s z)
  omega

theorem apart (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (h1 : (light E s x ∩ light E s y).Nonempty)
    (h2 : (light E s x ∩ light E s z).Nonempty) : z ∉ light E s y := by
  intro h
  have a := d.close hx hy h1
  have b := d.close hx hz h2
  have c := d.red x hx
  have e := (lit.mp h).2.2
  have f := inter_est (inter_subset_left (s₁ := nb E s x) (s₂ := nb E s y))
    (inter_subset_left (s₁ := nb E s x) (s₂ := nb E s z))
  have g : ((nb E s x ∩ nb E s y) ∩ (nb E s x ∩ nb E s z)).card ≤
      (nb E s y ∩ nb E s z).card := by
    apply card_le_card
    intro i hi
    simp only [mem_inter] at hi ⊢
    exact ⟨hi.1.2, hi.2.2⟩
  omega

theorem side :
    ∃ t ⊆ s, 25 ≤ t.card ∧ ∀ y ∈ t, ∀ z ∈ t, z ∉ light E s y := by
  have hcard := d.size
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < s.card by omega)
  have du := d.deg u hu
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (light E s u).card by omega)
  have hv' := lit_sub E s u hv
  have dv := d.deg v hv'
  have sep : ¬ (light E s u ∩ light E s v).Nonempty := by
    intro q
    have f := d.close hu hv' q
    have g := d.red u hu
    have k := (lit.mp hv).2.2
    omega
  let t := s.filter (fun y => (light E s u ∩ light E s y).Nonempty)
  have tb : t ⊆ s := filter_subset _ _
  by_cases k : 25 ≤ t.card
  · refine ⟨t,tb,k,?_⟩
    intro y hy z hz
    exact d.apart hu (tb hy) (tb hz) (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have rest (y) (hy : y ∈ s \ t) : (light E s v ∩ light E s y).Nonempty := by
    obtain ⟨hy1,hy2⟩ := mem_sdiff.mp hy
    have dy := d.deg y hy1
    have a : ¬ (light E s u ∩ light E s y).Nonempty :=
      fun q => hy2 (mem_filter.mpr ⟨hy1,q⟩)
    by_contra b
    have l : ¬ ((light E s u ∪ light E s v) ∩ light E s y).Nonempty := by
      rintro ⟨i,hi⟩
      obtain ⟨h1,h2⟩ := mem_inter.mp hi
      rcases mem_union.mp h1 with h|h
      · exact a ⟨i,mem_inter.mpr ⟨h,h2⟩⟩
      · exact b ⟨i,mem_inter.mpr ⟨h,h2⟩⟩
    have p := inter_out (union_subset (lit_sub E s u) (lit_sub E s v)) (lit_sub E s y) l
    have q := card_union_add_card_inter (light E s u) (light E s v)
    rw [not_nonempty_iff_eq_empty.mp sep,card_empty] at q
    omega
  refine ⟨s \ t, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset tb]
    omega
  · intro y hy z hz
    exact d.apart hv' (mem_sdiff.mp hy).1 (mem_sdiff.mp hz).1 (rest y hy) (rest z hz)
end Dense
end Fan
