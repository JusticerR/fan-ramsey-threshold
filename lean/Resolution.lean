import Pricing
import BalancedBlue
import StarBarrier
/-! From a dense red cut to the exact Ramsey number at the triangular threshold. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s Y Z : Finset V} {m n : ℕ}
namespace Witness

theorem budget (hm : 4 ≤ m) (hn : 15*m < 8*n) (hq : m*(m-1) ≤ 2*n) :
    2*m * max 15 (2*(2*m-3)) < 2*n*8 := by
  rcases le_total 15 (2*(2*m-3)) with h|h
  · rw [max_eq_right h,← Nat.mul_assoc,show 2*m*2=4*m by omega,
      Nat.mul_sub,Nat.mul_left_comm (4*m) 2 m, Nat.mul_assoc 4 m m]
    rw [Nat.mul_sub,Nat.mul_one] at hq
    omega
  rw [max_eq_left h]
  omega

theorem numeric (hm : 5 ≤ m) (hn : 5*m ≤ n+10) (hq : m*(m-1) ≤ 2*n) :
    (m+2)*(m+4) < 4*n+4 ∧ 2*(m+5)*(2*m-4) < (2*n-1)*6 := by
  rw [Nat.mul_sub,Nat.mul_one] at hq
  constructor
  · rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm m 4]
    by_cases big : 9 ≤ m
    · omega
    have lim := Nat.mul_le_mul_right m (show m ≤ 8 by omega)
    by_cases a : 8 ≤ m
    · omega
    have lim' := Nat.mul_le_mul_right m (show m ≤ 7 by omega)
    by_cases b : 7 ≤ m
    · omega
    have lim'' := Nat.mul_le_mul_right m (show m ≤ 6 by omega)
    by_cases c : 6 ≤ m
    · omega
    obtain rfl : m = 5 := by omega
    omega
  · rw [Nat.mul_assoc,Nat.mul_sub,Nat.mul_left_comm,Nat.add_mul,Nat.mul_comm 5 m,
      Nat.sub_mul]
    omega

theorem from_cut (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m)
    (hn : 2*m ≤ n) (hq : m*(m-1) ≤ 2*n) (hc : 7*m ≤ 2*n+8)
    (limit : 15*m < 8*n)
    (hk : (m+2)*(m+4) < 4*n+4) (ht : 2*(m+5)*(2*m-4) < (2*n-1)*6)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (ys : Y ⊆ s) (big : 2*n+1 ≤ Y.card)
    (out : ∀ y ∈ Y, 2*n+3 ≤ (nb E (s \ Y) y).card + 2*m)
    (back : ∀ z ∈ s \ Y, 2*n+3 ≤ (nb E Y z).card + 2*m) : False := by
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
    change 2*n+3 ≤ (nb E Z x).card + 2*m at a
    change 2*n+3 ≤ (nb E Z y).card + 2*m at b
    change m ≤ (nb E Z x ∩ nb E Z y).card
    omega)
  have bounded : Y.card ≤ 2*n + m - 1 := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Y.card by omega)
    have f := blue_loss_variable (W:=∅) hn blue ys (by omega) iy (empty_subset _) v hv
      (by intro x hx; have := (mem_nb.mp hx).1; simp at this)
    have h := iy v hv
    omega
  have many (z) (hz : z ∈ Z) (w) (hw : w ∈ Z) :
      2*m ≤ (nb E Y z ∩ nb E Y w).card + 1 := by
    have c := inter_est (nb_sub E Y z) (nb_sub E Y w)
    have a := back z hz
    have b := back w hw
    omega
  have iz := many_outside red zs (by
    intro x hx y hy
    rw [yz]
    have := many x hx y hy
    omega)
  by_cases bal : 2*n ≤ Z.card
  · have mt := exists_match hs hi (by omega) hn hq blue ys big iy
    have loss_bound (y) (hy : y ∈ Y) : (nb (co E) Z y).card ≤ 2*m-3 := by
      have a : 2*n+3 ≤ (nb E Z y).card + 2*m := out y hy
      have v := loss (E:=E) (disjoint_left.mp sep hy)
      omega
    have c := balanced_cost hs hn ys zs sep red blue bal many iz loss_bound mt
    have p := budget hm limit hq
    omega
  exact exclude_excess hs hi hm hn hk ht size red blue ys zs sep (by omega) (by omega)
    iy iz many out

theorem partition_wins (hs : Sym E) (hi : Irr E) (hm : 5 ≤ m)
    (hn : 5*m ≤ n+10) (hq : m*(m-1) ≤ 2*n)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (ys : Y ⊆ s) (big : 2*n+1 ≤ Y.card)
    (out : ∀ y ∈ Y, 2*n+3 ≤ (nb E (s \ Y) y).card + 2*m)
    (back : ∀ z ∈ s \ Y, 2*n+3 ≤ (nb E Y z).card + 2*m) : False :=
  from_cut hs hi (by omega) (by omega) hq (by omega) (by omega)
    (numeric hm hn hq).1 (numeric hm hn hq).2 size red blue ys big out back

end Witness
open Witness

theorem threshold_all {m n : ℕ} (hm : 5 ≤ m) (hn : 5*m ≤ n+10)
    (hq : m*(m-1) ≤ 2*n) : Exact m n (4*n+1) := by
  apply exact_general (by omega)
  intro E hs hi
  by_cases red : Has E univ m
  · exact Or.inl red
  right
  by_contra blue
  have size := card_fin (4*n+1)
  have floor := critical_floor hs hi (by omega) (by omega) hq size red blue
  obtain ⟨Y,ys,big,out,back⟩ := balanced_blue hs hi (by omega) hn size red blue floor
  exact partition_wins hs hi hm (by omega) hq size red blue ys big out back

theorem threshold_nine {m n : ℕ} (hm : 9 ≤ m) (hn : m ≤ n) :
    Exact m n (4*n+1) ↔ m*(m-1) ≤ 2*n := by
  constructor
  · intro ex
    by_contra no
    exact star_barrier (by omega) hn (by omega) ex.1
  intro hq
  have l := Nat.mul_le_mul_right (m-1) hm
  by_cases h : m = 9
  · subst m
    exact threshold_all (by omega) (by omega) hq
  have r := Nat.mul_le_mul_right (m-1) (show 10 ≤ m by omega)
  exact threshold_all (by omega) (by omega) hq

#print axioms threshold_all
#print axioms threshold_nine
end Fan
