import Heavy
import Five
import Twelve
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {x y z : V}

noncomputable def wide (E : V → V → Prop) (s : Finset V) (x : V) : Finset V :=
  nb E s x \ heavy E s x

theorem mem_heavy : y ∈ heavy E s x ↔ y ∈ s ∧ E x y ∧ 5 ≤ (nb E s x ∩ nb E s y).card := by
  simp [heavy,codeg,and_assoc]

theorem mem_wide : y ∈ wide E s x ↔ y ∈ s ∧ E x y ∧ (nb E s x ∩ nb E s y).card ≤ 4 := by
  simp only [wide,mem_sdiff,mem_nb,mem_heavy]
  grind

theorem wide_sub (E : V → V → Prop) (s : Finset V) (x : V) : wide E s x ⊆ s :=
  fun _ h => (mem_wide.mp h).1

theorem heavy_flip (hs : Sym E) (hx : x ∈ s) (h : y ∈ heavy E s x) :
    x ∈ heavy E s y := by
  obtain ⟨_, e, c⟩ := mem_heavy.mp h
  rw [inter_comm] at c
  exact mem_heavy.mpr ⟨hx, hs e, c⟩

theorem wide_flip (hs : Sym E) (hx : x ∈ s) (h : y ∈ wide E s x) :
    x ∈ wide E s y := by
  obtain ⟨_, e, c⟩ := mem_wide.mp h
  rw [inter_comm] at c
  exact mem_wide.mpr ⟨hx, hs e, c⟩

theorem wide_card (E : V → V → Prop) (s : Finset V) (x : V) :
    (wide E s x).card + (heavy E s x).card = (nb E s x).card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

structure Region (E : V → V → Prop) (s : Finset V) : Prop where
  large : 33 ≤ s.card
  small : s.card < 37 → ∀ x ∈ s, ∀ y ∈ wide E s x, Disjoint (wide E s x) (wide E s y)
  sym : Sym E
  irr : Irr E
  red : ¬ Has E s 3
  bound : ∀ x ∈ s, 2*s.card+8 ≤ 5*(nb E s x).card

namespace Region
variable (d : Region E s)
include d
theorem budget (hx : x ∈ s) : 2*s.card+8 ≤ 5*((wide E s x).card + (heavy E s x).card) := by
  rw [wide_card]
  exact d.bound x hx

theorem heavy_le (hx : x ∈ s) : (heavy E s x).card ≤ 2 := heavy_two d.sym d.irr d.red hx

theorem degree (hx : x ∈ s) : 2*s.card ≤ 5*(wide E s x).card + 2 := by
  have a := d.budget hx
  have b := d.heavy_le hx
  omega

theorem loose (hx : x ∈ s) (hd : 2 ≤ (heavy E s x).card)
    (hy : y ∈ wide E s x) (hz : z ∈ wide E s x) : ¬ E y z :=
  saturated d.sym d.irr d.red hx hd (mem_sdiff.mp hy).1 (mem_sdiff.mp hz).1
    (mem_sdiff.mp hy).2 (mem_sdiff.mp hz).2

theorem triangle (hx : x ∈ s) (h : y ∈ wide E s x) : Disjoint (wide E s x) (wide E s y) := by
  by_cases big : s.card < 37
  · exact d.small (by omega) x hx y h
  apply disjoint_left.mpr
  intro z hz hz'
  have hy := wide_sub E s x h
  have a := d.bound x hx
  have b := d.bound y hy
  have c := d.bound z (wide_sub E s x hz)
  have e := d.large
  have u := (mem_wide.mp h).2.2
  have v := (mem_wide.mp hz).2.2
  have w := (mem_wide.mp hz').2.2
  have eq := card_union_add_card_inter (nb E s x) (nb E s y)
  have t := inter_est (union_subset (nb_sub E s x) (nb_sub E s y)) (nb_sub E s z)
  rw [union_inter_distrib_right] at t
  have k := card_union_le (nb E s x ∩ nb E s z) (nb E s y ∩ nb E s z)
  omega

theorem block (hx : x ∈ s) (hy : y ∈ wide E s x)
    (hd : 2 ≤ (heavy E s y).card) (hz : z ∈ heavy E s x) :
    z ∉ wide E s y := by
  intro hz'
  exact d.loose (wide_sub E s x hy) hd (wide_flip d.sym hx hy) hz' (mem_heavy.mp hz).2.1

theorem distinct (_hx : x ∈ s) (h : y ∈ wide E s x) : x ≠ y := by
  intro e
  subst y
  exact d.irr x (mem_wide.mp h).2.1

end Region

theorem deficit_mem {A B C D F : Finset V}
    (hx : x ∈ s) (ha : x ∉ A) (hb : x ∉ B) (hf : x ∉ F) :
    x ∈ deficit s A B C D F := by
  simp [deficit, hx,ha,hb,hf]

theorem deficit_rot (s A B C D F : Finset V) : deficit s A B C D F = deficit s B C D F A := by
  ext i
  simp only [deficit,mem_sdiff,mem_union,mem_inter]
  grind

namespace Region
variable (d : Region E s)
include d
theorem in_shortage {B C : Finset V} (hx : x ∈ s) (hy : y ∈ wide E s x)
    (hz : z ∈ wide E s x) (dy : 2 ≤ (heavy E s y).card) (dz : 2 ≤ (heavy E s z).card) :
    heavy E s x ⊆ deficit s (wide E s x) (wide E s y) B C (wide E s z) := by
  intro i hi
  have ni : i ∉ wide E s x := fun h => (mem_sdiff.mp h).2 hi
  exact deficit_mem (mem_heavy.mp hi).1 ni (d.block hx hy dy hi) (d.block hx hz dz hi)

end Region
end Fan
