import SevenClosed
import BalancedSeven
import Transition

/-! Exact Ramsey number at the first admissible order for the seven-fan. -/
namespace Fan
open Finset
open Witness
variable {m n : ℕ}

theorem seven_boundary (hn : 21 ≤ n) (top : n ≤ 22) : Exact 7 n (4*n+1) := by
  apply exact_general (by decide)
  intro E hs hi
  by_cases red : Has E univ 7
  · exact Or.inl red
  right
  by_contra blue
  have sz := card_fin (4*n+1)
  have hd := critical_floor hs hi (by decide : 3 ≤ 7) (by omega : 2*7 ≤ n) (by omega)
    sz red blue
  obtain ⟨Y,ys,big,out,back⟩ := balanced_seven_aux hs hi rfl hn top sz red blue hd
    (fun _ high _ _ hx hy => boundary_triangle_general hs hi (by decide)
      (by omega) sz red high hx hy)
  exact sharpened_cut hs hi (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) sz red blue ys big out back

theorem seven_twenty_one : Exact 7 21 85 := seven_boundary (n := 21) (by decide) (by decide)

theorem threshold_seven (hm : 7 ≤ m) (hn : m ≤ n) :
    Exact m n (4*n+1) ↔ m*(m-1) ≤ 2*n := by
  by_cases h : 8 ≤ m
  · exact threshold_eight h hn
  have eq : m = 7 := by omega
  subst m
  refine ⟨necessary (by decide) hn,?_⟩
  intro q
  by_cases b : n ≤ 22
  · exact seven_boundary (by omega) b
  exact sharpened (by decide) q (by omega)

#print axioms seven_twenty_one
#print axioms threshold_seven
end Fan
