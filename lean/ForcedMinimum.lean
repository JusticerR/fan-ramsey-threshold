import PlusCore
namespace Fan
open Finset
open scoped Classical
open Witness
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s Y : Finset V} {m n : ℕ}

/-- A counterexample at either of the two indicated orders must have the
specified minimum degree. -/
theorem forced_minimum (hs : Sym E) (hi : Irr E) (pm : (m=5 ∧ n=11) ∨ (m=6 ∧ n=15))
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n) :
    (∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m) ∧
    ∃ x ∈ s, (nb E s x).card + m = 2*n+3 := by
  have hq : m*(m-1) ≤ 2*n := by rcases pm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have dg := critical_floor hs hi (by omega) (by omega) hq size red blue
  have fd := tight_floor hs hi pm size red blue dg
  refine ⟨fd,?_⟩
  by_contra none
  have high (x) (hx : x ∈ s) : 2*n+4 ≤ (nb E s x).card + m := by
    have d := fd x hx
    have ne : (nb E s x).card + m ≠ 2*n+3 := fun h => none ⟨x,hx,h⟩
    omega
  obtain ⟨Y,ys,big,out,back⟩ := plus_side hs hi pm size red high (by
    intro x y hx hy
    rcases pm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact five_strong_triangle hs hi size red (fun z hz => by have := high z hz; omega) hx hy
    · exact six_strong_triangle hs hi size red (fun z hz => by have := high z hz; omega) hx hy)
  let Z := s \ Y
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint Y Z := disjoint_left.mpr (fun _ h hz => (mem_sdiff.mp hz).2 h)
  have sz : Z.card+Y.card = s.card := card_sdiff_add_card_eq_card ys
  have yz : s \ Z = Y := by
    ext x
    simp only [Z,mem_sdiff]
    grind
  have iy := many_outside red ys (by
    intro x hx y hy
    have a := out x hx
    have b := out y hy
    have c := inter_est (nb_sub E Z x) (nb_sub E Z y)
    change 2*n+5 ≤ (nb E Z x).card + 2*m at a
    change 2*n+5 ≤ (nb E Z y).card + 2*m at b
    change m ≤ (nb E Z x ∩ nb E Z y).card
    omega)

  by_cases bal : 2*n ≤ Z.card
  case neg =>
    exact exclude_tight hs hi (by omega) (by omega) hq (by omega) size red blue ys zs sep
      (by omega) (by omega) iy (fun y hy => by have := out y hy; unfold Z; omega)
  have iz := many_outside red zs (by
    intro x hx y hy
    rw [yz]
    have a := back x hx
    have b := back y hy
    have c := inter_est (nb_sub E Y x) (nb_sub E Y y)
    omega)
  exact near_balanced hs hi pm size red blue dg ys (by omega) iy iz

#check forced_minimum
#print axioms forced_minimum
end Fan
