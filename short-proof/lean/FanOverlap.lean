import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
The intersection argument in the revised manuscript by Jieming Xing.
No graph structure is required here. Unordered partitions are represented
by their same-side equivalence relation, so exchanging the two colours
does not change the asserted partition.
-/
namespace FanRevision
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

theorem union_third (A B C : Finset V) (ha : Disjoint A C) (hb : Disjoint B C) :
    A.card + B.card + C.card ≤ Fintype.card V + (A ∩ B).card := by
  have h := card_le_univ ((A ∪ B) ∪ C)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ha,hb⟩)] at h
  have := card_union_add_card_inter A B
  omega

theorem sameBool {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- The exceptional-set version of the intersection lemma. -/
theorem two_classes (S : V → Finset V) (E : Finset V) (r : ℕ)
    (pos : 0 < Fintype.card V)
    (large : ∀ x, r ≤ (S x).card)
    (avoid : ∀ x y, y ∈ S x → Disjoint (S x) (S y))
    (few : Fintype.card V + E.card < 3*r)
    (majority : ∀ x y, x ∉ E → y ∉ E → (S x ∩ S y).Nonempty →
      (S x).card < 2*(S x ∩ S y).card) :
    ∃ f : V → Bool, (∀ x y, y ∈ S x → f x ≠ f y) ∧
      (∀ x y, f x = f y ↔ (S x ∩ S y).Nonempty) ∧
      (∀ x y, f x = f y → 3*r ≤ Fintype.card V + (S x ∩ S y).card) ∧
      (∃ x y, f x ≠ f y) := by
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp pos
  have hr : 0 < r := by omega
  have almost (x y z : V) (h : Disjoint (S x) (S z)) (k : Disjoint (S y) (S z)) :
      3*r ≤ Fintype.card V + (S x ∩ S y).card := by
    have := union_third _ _ _ h k
    have := large x
    have := large y
    have := large z
    omega
  have first (x y : V) (h : (S x ∩ S y).Nonempty) :
      3*r ≤ Fintype.card V + (S x ∩ S y).card := by
    obtain ⟨z,hz⟩ := h
    obtain ⟨hz₁,hz₂⟩ := mem_inter.mp hz
    exact almost x y z (avoid x z hz₁) (avoid y z hz₂)
  have sel (x : V) : ∃ y ∈ S x, y ∉ E := by
    have h := first x x (by rw [inter_self]; exact card_pos.mp (hr.trans_le (large x)))
    rw [inter_self] at h
    exact exists_mem_notMem_of_card_lt_card (by omega)
  choose b hb good using sel
  let p := b x₀
  have gp : p ∉ E := good _
  let g (x : V) := decide (S x ∩ S p).Nonempty
  have step (x y z : V) (gx : x ∉ E) (gy : y ∉ E) (gz : z ∉ E)
      (h : (S x ∩ S y).Nonempty) (k : (S y ∩ S z).Nonempty) :
      (S x ∩ S z).Nonempty := by
    rw [inter_comm] at h
    have a := majority _ _ gy gx h
    have c := majority _ _ gy gz k
    have e := card_union_add_card_inter (S y ∩ S x) (S y ∩ S z)
    have d := card_le_card (show (S y ∩ S x) ∪ (S y ∩ S z) ⊆ S y from
      union_subset inter_subset_left inter_subset_left)
    obtain ⟨u,hu⟩ := card_pos.mp
      (show 0 < ((S y ∩ S x) ∩ (S y ∩ S z)).card by omega)
    simp only [mem_inter] at hu
    exact ⟨u,mem_inter.mpr ⟨hu.1.2,hu.2.2⟩⟩
  have rel (x y : V) (gx : x ∉ E) (gy : y ∉ E) :
      g x = g y ↔ (S x ∩ S y).Nonempty := by
    have s (u : V) : g u = true ↔ (S u ∩ S p).Nonempty := by simp [g]
    constructor
    · intro h
      by_cases h1 : g x = true
      · have h2 : (S p ∩ S y).Nonempty := by rw [inter_comm]; exact (s y).mp (h ▸ h1)
        exact step _ _ _ gx gp gy ((s x).mp h1) h2
      · have h2 : g y ≠ true := fun w => h1 (h.trans w)
        have ax : Disjoint (S x) (S p) :=
          disjoint_left.mpr (fun _ hu hv => h1 ((s x).mpr ⟨_,mem_inter.mpr ⟨hu,hv⟩⟩))
        have ay : Disjoint (S y) (S p) :=
          disjoint_left.mpr (fun _ hu hv => h2 ((s y).mpr ⟨_,mem_inter.mpr ⟨hu,hv⟩⟩))
        have := almost x y p ax ay
        exact card_pos.mp (by omega)
    · intro h
      apply Bool.eq_iff_iff.mpr
      rw [s,s]
      constructor
      · exact step _ _ _ gy gx gp (by rw [inter_comm]; exact h)
      · exact step _ _ _ gx gy gp h
  let f (x : V) := g (b x)
  have across (x y : V) (hy : y ∈ S x) : f x ≠ f y := by
    have z := almost y (b x) x (avoid x y hy).symm (avoid x _ (hb x)).symm
    obtain ⟨w,hw,gw⟩ := exists_mem_notMem_of_card_lt_card
      (show E.card < (S y ∩ S (b x)).card by omega)
    obtain ⟨w1,w2⟩ := mem_inter.mp hw
    have t := almost (b y) w y (avoid y _ (hb y)).symm (avoid y w w1).symm
    have h : g (b y) = g w := (rel _ _ (good y) gw).mpr (card_pos.mp (by omega))
    intro e
    obtain ⟨u,hu⟩ := (rel _ _ (good x) gw).mp (e.trans h)
    exact disjoint_left.mp (avoid _ w w2) (mem_inter.mp hu).1 (mem_inter.mp hu).2
  have iffMeet (x y : V) : f x = f y ↔ (S x ∩ S y).Nonempty := by
    constructor
    · intro h
      by_contra bad
      have dj := disjoint_left.mpr (show ∀ ⦃u⦄, u ∈ S x → u ∈ S y → False from
        fun _ hu hv => bad ⟨_,mem_inter.mpr ⟨hu,hv⟩⟩)
      have := almost y (b x) x dj.symm (avoid x _ (hb x)).symm
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (S y ∩ S (b x)).card by omega)
      have h₁ := across y w (mem_inter.mp hw).1
      have h₂ := across (b x) w (mem_inter.mp hw).2
      exact across x (b x) (hb x) (h.trans (sameBool h₁ h₂))
    · rintro ⟨w,hw⟩
      exact sameBool (across _ _ (mem_inter.mp hw).1) (across _ _ (mem_inter.mp hw).2)
  exact ⟨f,across,iffMeet,fun x y h => first x y ((iffMeet x y).mp h),
    x₀,b x₀,across x₀ _ (hb x₀)⟩

#print axioms two_classes
end FanRevision
