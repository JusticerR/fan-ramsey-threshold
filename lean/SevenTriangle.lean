import BalancedBlue
import Witness
import Parity

/-! Restrictions on retained triangles at order 85. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}
variable {x y z a b c d e : V} {m n : ℕ}
namespace FanSide
namespace Seven

private theorem lossSeven (E : V → V → Prop) (s : Finset V) (x y z : V) :
    (nb E s z).card ≤ (nb E (s \ {x,y}) z).card + 2 := by
  have eq : nb E (s \ {x,y}) z = nb E s z \ {x,y} := by
    ext a
    simp only [mem_nb,mem_sdiff]
    grind
  rw [eq]
  have p := le_card_sdiff ({x,y} : Finset V) (nb E s z)
  have b : ({x,y} : Finset V).card ≤ 2 := card_le_two
  omega

/-- First match those points with many neighbours outside the marked set.
The remaining high-degree points can be matched greedily. -/
private theorem flexibleSeven (hi : Irr E) {k : ℕ} (st : t ⊆ s) (ct : t.card = k)
    (hd : ∀ a ∈ t, 2*k ≤ (nb E s a).card+1 ∨ k ≤ (nb E s a \ t).card) : Mat E s k := by
  induction k generalizing s t with
  | zero => simp [Mat]
  | succ k ih =>
    by_cases done : ∀ a ∈ t, 2*(k+1) ≤ (nb E s a).card+1
    · exact marked hi st ct done
    obtain ⟨a,ha,low⟩ : ∃ a ∈ t, ¬ 2*(k+1) ≤ (nb E s a).card+1 := by
      by_contra nope
      exact done (fun v hv => Classical.byContradiction (fun e => nope ⟨v,hv,e⟩))
    have da := (hd a ha).resolve_left low
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (nb E s a \ t).card by omega)
    obtain ⟨hb,nt⟩ := mem_sdiff.mp hb
    obtain ⟨hb,e⟩ := mem_nb.mp hb
    have ne : a ≠ b := by intro he; exact hi _ (he ▸ e)
    have ca := card_erase_add_one ha
    refine ⟨a,st ha,b,hb,ne,e,ih (t := t.erase a) ?_ (by omega) ?_⟩
    · intro v hv
      obtain ⟨na,ht⟩ := mem_erase.mp hv
      refine mem_sdiff.mpr ⟨st ht,?_⟩
      simp only [mem_insert,mem_singleton]
      grind
    · intro v hv
      rcases hd v (mem_erase.mp hv).2 with l|r
      · left
        have := lossSeven E s a b v
        omega
      right
      have sub' : (nb E s v \ t) \ {b} ⊆ nb E (s \ {a,b}) v \ t.erase a := by
        intro w hw
        simp only [mem_sdiff,mem_nb,mem_insert,mem_singleton,mem_erase] at hw ⊢
        grind
      have t1 := card_le_card sub'
      have t2 := le_card_sdiff ({b} : Finset V) (nb E s v \ t)
      rw [card_singleton] at t2
      omega

structure Dense (E : V → V → Prop) (s : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 85
  red : ¬ Has E s 7
  bound : ∀ x ∈ s, 38 ≤ (nb E s x).card

namespace Dense
variable (g : Dense E s)
include g

theorem triangle_bound (hx : x ∈ s) (hy : y ∈ keep 7 E s x) (low : (nb E s x ∩ nb E s y).card ≤ 10)
    (hz : z ∈ keep 7 E s x) (hz' : z ∈ keep 7 E s y) :
    29 ≤ (nb E s x ∩ nb E s y).card + (nb E s x ∩ nb E s z).card +
      (nb E s y ∩ nb E s z).card ∧
    7 ≤ ((nb E s x ∩ nb E s z) \ (nb E s x ∩ nb E s y)).card := by
  have a := g.bound x hx
  have b := g.bound y (sub 7 E s x hy)
  have c := g.bound z (sub 7 E s x hz)
  have u := (kept.mp hy).2.2
  have w := (kept.mp hz').2.2
  have eq := card_union_add_card_inter (nb E s x) (nb E s y)
  have r := inter_est (union_subset (nb_sub E s x) (nb_sub E s y)) (nb_sub E s z)
  rw [union_inter_distrib_right] at r
  have k := card_union_add_card_inter (nb E s x ∩ nb E s z) (nb E s y ∩ nb E s z)
  have sz := g.size
  rw [card_sdiff]
  have rwInt : (nb E s x ∩ nb E s y) ∩ (nb E s x ∩ nb E s z) =
      (nb E s x ∩ nb E s z) ∩ (nb E s y ∩ nb E s z) := by
    ext i
    simp only [mem_inter]
    grind
  rw [rwInt]
  omega

theorem short_edge (hx : x ∈ s) (hy : y ∈ keep 7 E s x) (low : (nb E s x ∩ nb E s y).card ≤ 10) :
    ((nb E s x ∩ nb E s y) \ hubs 7 E s y).card < 7 := by
  by_contra bad
  obtain ⟨t,ht,tc⟩ := exists_subset_card_eq (Nat.le_of_not_lt bad)
  have ts : t ⊆ nb E s x := fun _ h => (mem_inter.mp (mem_sdiff.mp (ht h)).1).1
  apply g.red
  refine ⟨x,hx,flexibleSeven g.irr ts tc ?_⟩
  intro a ha
  obtain ⟨hA,nH⟩ := mem_sdiff.mp (ht ha)
  obtain ⟨ax,ay⟩ := mem_inter.mp hA
  by_cases h : 2*7 ≤ (nb E (nb E s x) a).card+1
  · exact Or.inl h
  right
  have xw : a ∈ keep 7 E s x := mem_sdiff.mpr ⟨ax, fun hh => h (mem_filter.mp hh).2⟩
  have yw : a ∈ keep 7 E s y := mem_sdiff.mpr ⟨ay,nH⟩
  rw [codeg]
  refine le_trans (g.triangle_bound hx hy low xw yw).2 (card_le_card ?_)
  intro p hp
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨h1, fun hh => h2 (mem_sdiff.mp (ht hh)).1⟩

theorem triangle (hx : x ∈ s) (hy : y ∈ keep 7 E s x) (low : (nb E s x ∩ nb E s y).card ≤ 10) :
    ∀ z ∈ keep 7 E s x, z ∈ keep 7 E s y → 12 ≤ (nb E s x ∩ nb E s z).card ∧ (hubs 7 E s y).card = 5 ∨ 11 ≤ (nb E s y ∩ nb E s z).card := by

  intro z hz hz'
  have hy' := sub 7 E s x hy
  have hz0 := sub 7 E s x hz
  have first := g.short_edge hx hy low
  by_cases l : (nb E s z ∩ nb E s y).card ≤ 10
  case neg =>
    right
    rw [inter_comm]
    omega
  have next := g.short_edge hz0 (flip g.sym hy' hz') l
  have cap := limit g.irr g.red hy'
  have cover : nb E s y ∩ (nb E s x ∪ nb E s z) ⊆
      ((nb E s x ∩ nb E s y) \ hubs 7 E s y) ∪
      ((nb E s z ∩ nb E s y) \ hubs 7 E s y) ∪ hubs 7 E s y := by
    intro i hi
    simp only [mem_inter,mem_union,mem_sdiff] at hi ⊢
    grind
  have up := le_trans (card_le_card cover) (card_union_le _ _)
  have add := card_union_le ((nb E s x ∩ nb E s y) \ hubs 7 E s y)
    ((nb E s z ∩ nb E s y) \ hubs 7 E s y)
  have inter := inter_est (nb_sub E s y) (union_subset (nb_sub E s x) (nb_sub E s z))
  have un := card_union_add_card_inter (nb E s x) (nb E s z)
  have tx := g.bound x hx
  have ty := g.bound y hy'
  have tz := g.bound z hz0
  have f := (kept.mp hz).2.2
  have sz := g.size
  have more : (hubs 7 E s y).card < 6 := by
    by_contra bad
    exact covered g.irr g.red (by omega) hy' (by omega) (flip g.sym hx hy) hz' (kept.mp hz).2.1
  omega


end Dense
end Seven
end FanSide
open FanSide
theorem seven_triangle_reduction (hs : Sym E) (hi : Irr E) (size : s.card = 85)
    (red : ¬ Has E s 7) (hd : ∀ x ∈ s, 38 ≤ (nb E s x).card)
    (hx : x ∈ s) (hy : y ∈ keep 7 E s x)
    (hz : z ∈ keep 7 E s x) (hz' : z ∈ keep 7 E s y) :
    11 ≤ (nb E s x ∩ nb E s y).card ∨ 11 ≤ (nb E s y ∩ nb E s z).card ∨
    (nb E s x ∩ nb E s z).card = 12 ∧ (hubs 7 E s y).card = 5 := by
  have g : Seven.Dense E s := ⟨hs,hi,size,red,hd⟩
  by_cases low : (nb E s x ∩ nb E s y).card ≤ 10
  · have b := g.triangle hx hy low z hz hz'
    have h := (kept.mp hz).2.2
    omega
  omega
end Fan
