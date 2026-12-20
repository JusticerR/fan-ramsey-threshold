import Ceiling
import Unbalanced
import BlueLoss
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s Y Z T : Finset V} {m n a b k : ℕ}

namespace Witness

/-- Weighted incidence count between endpoints and the opposite part. -/
theorem bill (hs : Sym E) (w : V → ℕ)
    (row : ∀ z ∈ Z, a ≤ ∑ y ∈ nb (co E) T z, w y)
    (col : ∀ y ∈ T, (nb (co E) Z y).card * w y ≤ b) :
    Z.card * a ≤ T.card * b := by
  calc
    Z.card * a = ∑ _z ∈ Z, a := (sum_const_nat (by intros; rfl)).symm
    _ ≤ ∑ z ∈ Z, ∑ y ∈ T, if co E z y then w y else 0 := by
      apply sum_le_sum
      intro z hz
      rw [← sum_filter]
      exact row z hz
    _ = ∑ y ∈ T, ∑ z ∈ Z, if co E z y then w y else 0 := sum_comm
    _ ≤ ∑ _y ∈ T, b := by
      apply sum_le_sum
      intro y hy
      rw [← sum_filter]
      have eq : Z.filter (fun z => co E z y) = nb (co E) Z y := by
        ext z
        rw [mem_filter,mem_nb]
        exact ⟨fun h => ⟨h.1,h.2.1.symm,fun e => h.2.2 (hs e)⟩,
          fun h => ⟨h.1,h.2.1.symm,fun e => h.2.2 (hs e)⟩⟩
      rw [eq,sum_const_nat (m:=w y) (by intros; rfl)]
      exact col y hy
    _ = T.card * b := sum_const_nat (by intros; rfl)

omit [DecidableEq V] in
theorem bill_lower (r t : Finset V) (w : V → ℕ) (sub : r ⊆ t) (hw : ∀ y ∈ r, a ≤ w y) :
    r.card * a ≤ ∑ y ∈ t, w y := by
  calc
    r.card * a = ∑ _y ∈ r, a := (sum_const_nat (by intros; rfl)).symm
    _ ≤ ∑ y ∈ r, w y := sum_le_sum hw
    _ ≤ ∑ y ∈ t, w y := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)

/-- Cross-degree shadows bound the number of extra edges in an internal matching. -/
theorem extra_cost (hs : Sym E) (ys : Y ⊆ s) (zs : Z ⊆ s)
    (sep : Disjoint Y Z) (red : ¬ Has E s m)
    (many : ∀ z ∈ Z, ∀ w ∈ Z, 2*m ≤ (nb E Y z ∩ nb E Y w).card + 1)
    (dz : ∀ z ∈ Z, (nb E Z z).card < m)
    (out : ∀ y ∈ Y, (nb (co E) Z y).card ≤ b)
    (mat : Mat E Y (m+k)) :
    Z.card * (k+1) ≤ 2*(m+k)*b := by
  obtain ⟨T,ty,ct,mt⟩ := pack mat
  rw [← ct]
  apply cost hs _ (fun y hy => out y (ty hy))
  intro z hz
  have := need ys zs sep hz red (Nat.le_of_lt (dz z hz)) (many z hz) ty mt
  omega

theorem degree_two (hn : 2*m ≤ n) (ys : Y ⊆ s)
    (blue : ¬ Has (co E) s n) (hd : ∀ y ∈ Y, (nb E Y y).card < m)
    (big : 2*n+2 ≤ Y.card) (y : V) (hy : y ∈ Y) :
    2 ≤ (nb E Y y).card := by
  have h := blue_loss_variable (W:=∅) hn blue ys (by omega) hd (empty_subset _) y hy
    (by intro x hx; have := (mem_nb.mp hx).1; simp at this)
  omega

theorem exclude_excess (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m) (hn : 2*m ≤ n)
    (hk : (m+2)*(m+4) < 4*n+4) (hc : 2*(m+5)*(2*m-4) < (2*n-1)*6)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z)
    (sz : Y.card + Z.card = s.card) (big : 2*n+2 ≤ Y.card)
    (hy : ∀ y ∈ Y, (nb E Y y).card < m) (hz : ∀ z ∈ Z, (nb E Z z).card < m)
    (many : ∀ z ∈ Z, ∀ w ∈ Z, 2*m ≤ (nb E Y z ∩ nb E Y w).card + 1)
    (out : ∀ y ∈ Y, 2*n+3 ≤ (nb E Z y).card + 2*m) : False := by
  have mt := matching_from_degrees (k:=m+4) hs hi hm hy (degree_two hn ys blue hy big) (by omega)
  let b := Z.card+2*m-(2*n+3)
  have bound (y) (h : y ∈ Y) : (nb (co E) Z y).card ≤ b := by
    have e := loss (E:=E) (disjoint_left.mp sep h)
    have a := out y h
    unfold b
    omega
  have bad := extra_cost (k:=5) hs ys zs sep red many hz bound mt
  have opp : b + (2*n-1-Z.card) ≤ 2*m-4 := by
    obtain ⟨y,hy'⟩ := card_pos.mp (show 0 < Y.card by omega)
    have l := out y hy'
    have u := card_le_card (nb_sub E Z y)
    unfold b
    omega
  have top := Nat.mul_le_mul_left (2*(m+5)) opp
  rw [Nat.mul_add] at top
  have low := Nat.mul_le_mul_right (2*n-1-Z.card) (show 6 ≤ 2*(m+5) by omega)
  omega

#print axioms exclude_excess
#print axioms bill
end Witness
end Fan
