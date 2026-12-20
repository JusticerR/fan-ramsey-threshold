import Balanced11
import Critical
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s Y : Finset V} {m n : ℕ}
namespace Witness
theorem sharpened_cut (hs : Sym E) (hi : Irr E) (hm : 5 ≤ m)
    (hn : 2*m ≤ n) (hq : m*(m-1) ≤ 2*n) (hc : 7*m ≤ 2*n+8)
    (limit : 15*m < 8*n)
    (small : (m=5 → 12 ≤ n) ∧ (m=6 → 16 ≤ n))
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
    have p := budget (by omega : 4 ≤ m) limit hq
    omega
  exact exclude_excess_sharp hs hi hm hq small size red blue ys zs sep (by omega) (by omega)
    iy iz many out


end Witness
open Witness

theorem sharpened (hm : 5 ≤ m) (hq : m*(m-1) ≤ 2*n)
    (small : (m=5 → 14 ≤ n) ∧ (m=6 → 19 ≤ n) ∧ (m=7 → 23 ≤ n)) :
    Exact m n (4*n+1) := by
  by_cases large : 9 ≤ m
  · have low := Nat.mul_le_mul_left m (show 2 ≤ m-1 by omega)
    exact (threshold_nine large (by omega)).mpr hq
  apply exact_general (by omega)
  intro E hs hi
  by_cases red : Has E univ m
  · exact Or.inl red
  right
  by_contra blue
  have sz := card_fin (4*n+1)
  have cases : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  have hn : 2*m ≤ n ∧ 7*m ≤ 2*n+8 ∧ 15*m < 8*n ∧
      (m ≤ 6 → 5*m ≤ n+11) ∧ (7 ≤ m → 5*m ≤ n+12) := by
    rcases cases with rfl|rfl|rfl|rfl <;> omega
  have hd := critical_floor hs hi (by omega) hn.1 hq sz red blue
  by_cases high : 7 ≤ m
  · obtain ⟨Y,ys,big,out,back⟩ := balanced_twelve hs hi high (hn.2.2.2.2 high) sz red blue hd
    exact sharpened_cut hs hi hm hn.1 hq hn.2.1 hn.2.2.1 (by omega) sz red blue ys big out back
  obtain ⟨Y,ys,big,out,back⟩ := balanced_eleven hs hi hm (hn.2.2.2.1 (by omega)) sz red blue hd
  exact sharpened_cut hs hi hm hn.1 hq hn.2.1 hn.2.2.1 (by omega) sz red blue ys big out back

theorem threshold_eight (hm : 8 ≤ m) (hn : m ≤ n) :
    Exact m n (4*n+1) ↔ m*(m-1) ≤ 2*n :=
  ⟨necessary (by omega) hn, fun h => sharpened (by omega) h (by omega)⟩

#print axioms sharpened
#print axioms threshold_eight
end Fan
