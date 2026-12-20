import ExplicitFan
import EightObstruction
import TinyEightFive
import RoundFour

/-! The last exact value and the sharp fan threshold. -/
namespace Fan
open Finset
open scoped Classical

theorem four_six_lower (v : ℕ) (h : v < 25) : ¬ Forces v 4 6 := by
  obtain ⟨E,hs,hi,hr,hb⟩ := lower_general (m:=4) (n:=6) (by decide) (v:=v) (by omega)
  exact fun f => (f E hs hi).elim hr hb

/-- Upper bound, on an arbitrary set of twenty-five vertices. -/
theorem four_six_on {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
    (hs : Sym E) (hi : Irr E) (size : s.card = 25) :
    Has E s 4 ∨ Has (co E) s 6 := by
  by_cases red : Has E s 4
  · exact .inl red
  right
  by_contra blue
  obtain ⟨X,xs,cx,cl,L,ls,_,high,z,hz,dz,p,q⟩ := forced_eight_obstruction hs hi size red blue
  have dg := six_floor11 hs hi size red blue
  have no := n25_no_side hs hi size red blue
  have g := eight_board hs hi size red blue dg no xs cx cl
  have ht : s \ (X ∪ L) ⊆ s \ X :=
    fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun t => (mem_sdiff.mp h).2 (mem_union_left _ t)⟩
  exact (Nat.not_lt_of_le dz) (g.five (ht hz) p q ht high)

theorem four_six_upper : Forces 25 4 6 := by
  intro E hs hi
  exact four_six_on hs hi (card_fin _)

/-- The two bounds, with no unproved graph-theoretic hypotheses. -/
theorem four_six : Exact 4 6 25 :=
  ⟨four_six_upper, four_six_lower⟩

/-- The statement with the triangles written out using 2*k distinct endpoints. -/
theorem four_six_explicit (E : Fin 25 → Fin 25 → Prop) (hs : Sym E) (hi : Irr E) :
    FanCopy E univ 4 ∨ FanCopy (co E) univ 6 := by
  have hc : Irr (co E) := fun x h => h.1 rfl
  exact (four_six_upper E hs hi).imp (has_iff_copy hi).mp (has_iff_copy hc).mp

theorem fan_goodness : GoodnessConjecture := last_pair.mpr four_six

theorem sharp_threshold {m n : ℕ} (hm : 4 ≤ m) (hn : m ≤ n) :
    Exact m n (4*n+1) ↔ m*(m-1)/2 ≤ n := by
  by_cases ok : m ≠ 4 ∨ n ≠ 6
  · exact threshold_except_four_six hm hn ok
  obtain rfl : m = 4 := by omega
  obtain rfl : n = 6 := by omega
  exact iff_of_true four_six (by decide)

theorem exact_start_four {m : ℕ} (hm : 4 ≤ m) :
    Exact m (m*(m-1)/2) (4*(m*(m-1)/2)+1) := by
  have b := Nat.mul_le_mul_left m (show 2 ≤ m-1 by omega)
  exact (sharp_threshold hm (by omega : m ≤ m*(m-1)/2)).mpr le_rfl

#print FanCopy
#print Has
#print Forces
#print Exact
#print GoodnessConjecture
#check four_six_explicit
#print axioms four_six_explicit
#check four_six_lower
#check four_six_on
#check four_six_upper
#check four_six
#check fan_goodness
#check sharp_threshold
#check exact_start_four
#print axioms four_six_lower
#print axioms four_six_on
#print axioms four_six_upper
#print axioms four_six
#print axioms fan_goodness
#print axioms sharp_threshold
#print axioms exact_start_four
end Fan
