import NoSmall18
import NearSide
import FiveClosed
import Transition
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z : Finset V} {m n : ℕ}
namespace Witness
theorem exclude_basic (hs : Sym E) (hi : Irr E) (hm : 5 ≤ m) (top : m ≤ 6)
    (hq : m*(m-1) ≤ 2*n) (small : (m=5 → 12 ≤ n) ∧ (m=6 → 16 ≤ n))
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z)
    (sz : Y.card + Z.card = s.card) (big : 2*n+2 ≤ Y.card)
    (hy : ∀ y ∈ Y, (nb E Y y).card < m)
    (out : ∀ y ∈ Y, 2*n+3 ≤ (nb E Z y).card + 2*m) : False := by
  have hn : 2*m ≤ n := by
    have t := Nat.mul_le_mul_right m (show 4 ≤ m-1 by omega)
    rw [Nat.mul_comm (m-1)] at t
    omega
  let b := Z.card + 2*m - (2*n+3)
  have bound (y) (yh : y ∈ Y) : (nb (co E) Z y).card ≤ b := by
    have e := loss (E:=E) (disjoint_left.mp sep yh)
    have a := out y yh
    unfold b; omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Y.card by omega)
  have valid := le_trans (out v hv) (Nat.add_le_add_right (card_le_card (nb_sub E Z v)) _)
  have lim : Z.card+2*m = b+(2*n+3) := by unfold b; omega
  have cheap {l : ℕ} (mt : Mat E Y (m+l)) :
      Z.card * (l+1) ≤ 2*(m+l)*b :=
    basic_cost hs ys zs sep red bound mt
  have maxed {a : ℕ} (no : ¬ Mat E Y a) :
      ∃ k < a, ∃ U ⊆ Y, U.card+2*k = Y.card ∧ Mat E (Y \ U) k ∧
        ¬ Mat E Y (k+1) ∧ 2*Y.card ≤ (m+2)*k := by
    obtain ⟨k,hk,mt,nm⟩ := LocalDegree.getMax no
    obtain ⟨U,us,cu,mu⟩ := LocalDegree.unused mt
    exact ⟨k,hk,U,us,cu,mu,nm,Nat.le_of_not_lt (fun e => nm
      (matching_from_degrees hs hi (by omega) hy (degree_two hn ys blue hy big) e))⟩
  have useq {k : ℕ} {U : Finset V}
      (us : U ⊆ Y) (mt : Mat E (Y \ U) k) (nu : ¬ Mat E Y (k+1))
      (l : ℕ) (lk : l ≤ k) (lc : l*(m-1) + (m-2)*k < 3*U.card + (m-1))
      (cb : (m+2)*(m-1)+(m+1)*3 < 4*n+4) :
      Z.card * (k+1-m) ≤ (2*k-l) * b :=
    basic_protected hs hi (by omega) hn cb red blue ys zs sep big hy bound us mt nu lk lc
  rcases (show m = 5 ∨ m = 6 by omega) with rfl|rfl
  · have n5 := small.1 rfl
    by_cases mt : Mat E Y (5+4)
    · have a := cheap (l := 4) mt
      omega
    obtain ⟨k,hk,U,us,cu,mu,nu,lo⟩ := maxed mt
    obtain rfl : k = 8 := by omega
    have a := useq us mu nu 1 (by omega) (by omega) (by omega)
    omega
  · have n6 := small.2 rfl
    by_cases mt : Mat E Y (6+5)
    · have a := cheap (l := 5) mt
      omega
    obtain ⟨k,hk,U,us,cu,mu,nu,lo⟩ := maxed mt
    rcases (show k = 9 ∨ k = 10 by omega) with rfl|rfl
    · have a := useq us mu nu 3 (by omega) (by omega) (by omega)
      omega
    · have a := useq us mu nu 1 (by omega) (by omega) (by omega)
      omega


theorem basic_cut (hs : Sym E) (hi : Irr E) (hm : 5 ≤ m) (top : m ≤ 6)
    (hn : 2*m ≤ n) (hq : m*(m-1) ≤ 2*n) (hc : 6*m ≤ 2*n+6)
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
  by_cases bal : 2*n ≤ Z.card
  case neg =>
    exact exclude_basic hs hi hm top hq small size red blue ys zs sep (by omega) (by omega) iy out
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
  have mt := exists_match hs hi (by omega) hn hq blue ys big iy
  have loss_bound (y) (hy : y ∈ Y) : (nb (co E) Z y).card ≤ 2*m-3 := by
    have a : 2*n+3 ≤ (nb E Z y).card + 2*m := out y hy
    have v := loss (E:=E) (disjoint_left.mp sep hy)
    omega
  have c := balanced_cost hs hn ys zs sep red blue bal many iz loss_bound mt
  have p := budget (by omega : 4 ≤ m) limit hq
  omega


end Witness
open Witness

theorem first_near (pm : (m=5 ∧ n=13) ∨ (m=6 ∧ n=17)) : Exact m n (4*n+1) := by
  have hq : m*(m-1) ≤ 2*n := by rcases pm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  apply exact_general (by omega)
  intro E hs hi
  by_cases red : Has E univ m
  · exact Or.inl red
  right
  by_contra blue
  have sz := card_fin (4*n+1)
  have hd := critical_floor hs hi (by omega) (by omega) hq sz red blue
  obtain ⟨Y,ys,big,out,back⟩ := balanced_near hs hi pm sz red blue hd (by
    intro db x y hx hy
    exact boundary_five_general hs hi (by omega) (by omega) sz red db hx hy)
  exact basic_cut hs hi (by omega) (by omega) (by omega) hq (by omega) (by omega)
    (by omega) sz red blue ys big out back

theorem five_thirteen : Exact 5 13 53 :=
  first_near (.inl ⟨rfl,rfl⟩)
theorem six_seventeen : Exact 6 17 69 :=
  first_near (.inr ⟨rfl,rfl⟩)

#print axioms basic_cut
#print axioms five_thirteen
#print axioms six_seventeen
end Fan
