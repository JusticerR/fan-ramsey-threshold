import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A weighted consequence of Hall's marriage theorem. Each centre chooses
its own forbidden targets and its own required matching size.
The two parts of the bipartite graph may have unrelated vertex types.
-/
namespace FanRevision.Weights
open Finset
open scoped Classical
noncomputable section

/-- Cost of a deficient subset of size s. -/
def cost (C h d s : ℕ) : ℚ :=
  (s : ℚ) / (min C (s+d) : ℕ) + ((h-s : ℕ) : ℚ) / C

def bound (C h d : ℕ) : ℚ :=
  if pos : 0 < h then
    ((range h).image (fun j => cost C h d (j+1))).min'
      (image_nonempty.mpr ⟨0,mem_range.mpr pos⟩)
  else 0

theorem bound_le {C h d s : ℕ} (lo : 1 ≤ s) (hi : s ≤ h) :
    bound C h d ≤ cost C h d s := by
  rw [bound,dite_eq_left (show 0 < h by omega)]
  exact min'_le _ _ (mem_image.mpr ⟨s-1,mem_range.mpr (by omega),by
    rw [Nat.sub_add_cancel lo]⟩)

theorem minimiser (C h d : ℕ) (hp : 0 < h) :
    ∃ s, 1 ≤ s ∧ s ≤ h ∧ bound C h d = cost C h d s := by
  rw [bound,dite_eq_left hp]
  obtain ⟨j,hj,e⟩ := mem_image.mp (min'_mem
    ((range h).image (fun i => cost C h d (i+1))) (image_nonempty.mpr ⟨0,mem_range.mpr hp⟩))
  exact ⟨j+1,by omega,mem_range.mp hj,e.symm⟩

variable {U V : Type} [DecidableEq U] [DecidableEq V]
variable {T : Finset U} {Z : Finset V} {H : U → Finset V} {x : V}
variable {C h d : ℕ} {D : Finset V}

def incident (T : Finset U) (H : U → Finset V) (x : V) : Finset U :=
  T.filter (fun u => x ∈ H u)

def pay (H : U → Finset V) (x : V) (u : U) : ℚ :=
  if x ∈ H u then 1/(H u).card else 0

/-- Existence of h incident left vertices matched to distinct permitted targets. -/
def CanMatch (T : Finset U) (H : U → Finset V) (x : V) (h : ℕ) (D : Finset V) : Prop :=
  ∃ A ⊆ incident T H x, A.card = h ∧
    ∃ f : A → V, Function.Injective f ∧ ∀ u, f u ∈ H u.val \ insert x D

omit [DecidableEq U] in
private theorem pay_nonneg (H : U → Finset V) (x : V) (u : U) : 0 ≤ pay H x u := by
  unfold pay
  split
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

omit [DecidableEq U] in
private theorem pay_le_one (H : U → Finset V) (u : U)
    (su : H u ⊆ Z) : ∑ x ∈ Z, pay H x u ≤ 1 := by
  have eq : Z.filter (fun x => x ∈ H u) = H u := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨su h,h⟩⟩
  unfold pay
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  by_cases ne : ((H u).card : ℚ) = 0
  · rw [ne,zero_div]
    exact zero_le_one
  · rw [div_self ne]

omit [DecidableEq U] in
theorem total (H : U → Finset V) (T : Finset U) (Z : Finset V)
    (inZ : ∀ u ∈ T, H u ⊆ Z) : (∑ x ∈ Z, ∑ u ∈ T, pay H x u) ≤ (T.card : ℚ) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _u ∈ T, (1 : ℚ) := sum_le_sum (fun u hu => pay_le_one H u (inZ _ hu))
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]

omit [DecidableEq U] in
private theorem pay_many (P : Finset U) (k : ℕ)
    (inc : ∀ u ∈ P, x ∈ H u) (cap : ∀ u ∈ P, (H u).card ≤ k) :
    (P.card : ℚ)/k ≤ ∑ u ∈ P, pay H x u := by
  calc
    _ = ∑ _u ∈ P, (1 : ℚ)/k := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro u hu
      rw [pay,ite_eq_left (inc u hu)]
      exact div_le_div_of_nonneg_left zero_le_one
        (Nat.cast_pos.mpr (card_pos.mpr ⟨x,inc u hu⟩)) (Nat.cast_le.mpr (cap u hu))

/-- A genuine Hall obstruction. Its size will be optimised over later. -/
private theorem obstruction {A : Finset U}
    (inA : A ⊆ incident T H x) (sz : A.card = h) (miss : ¬ CanMatch T H x h D)
    (dl : D.card ≤ d) :
    ∃ B ⊆ A, 1 ≤ B.card ∧ ∀ u ∈ B, (H u).card ≤ B.card + d := by
  let t (u : A) := H u.val \ insert x D
  have no : ¬ ∀ S : Finset A, S.card ≤ (S.biUnion t).card := by
    intro all
    exact miss ⟨A,inA,sz,(all_card_le_biUnion_card_iff_existsInjective' t).mp all⟩
  obtain ⟨S,bad⟩ := not_forall.mp no
  let B := S.image (fun u : A => u.val)
  have size : B.card = S.card := card_image_of_injective S Subtype.val_injective
  refine ⟨B,?_,by omega,?_⟩
  · intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact v.property
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    have sub : H v.val ⊆ S.biUnion t ∪ insert x D := by
      intro y hy
      by_cases e : y ∈ insert x D
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_biUnion.mpr ⟨v,hv,mem_sdiff.mpr ⟨hy,e⟩⟩)
    have k := (card_le_card sub).trans (card_union_le _ _)
    have := card_insert_le x D
    omega

theorem local_bound (cap : ∀ u ∈ T, (H u).card ≤ C)
    (many : h ≤ (incident T H x).card)
    (dl : D.card ≤ d) (miss : ¬ CanMatch T H x h D) :
    bound C h d ≤ ∑ u ∈ T, pay H x u := by
  obtain ⟨A,inA,sz⟩ := exists_subset_card_eq many
  obtain ⟨B,inB,lo,small⟩ := obstruction inA sz miss dl
  have sub : A ⊆ T := fun _ hu => (mem_filter.mp (inA hu)).1
  have adj : ∀ u ∈ A, x ∈ H u := fun _ hu => (mem_filter.mp (inA hu)).2
  have p := pay_many (H := H) (x := x) B (min C (B.card+d))
    (fun u hu => adj u (inB hu)) (fun u hu => le_min (cap u (sub (inB hu))) (small u hu))
  have q := pay_many (H := H) (x := x) (A \ B) C
    (fun u hu => adj u (mem_sdiff.mp hu).1)
    (fun u hu => cap u (sub (mem_sdiff.mp hu).1))
  rw [card_sdiff_of_subset inB,sz] at q
  calc
    _ ≤ cost C h d B.card := bound_le lo (sz ▸ card_le_card inB)
    _ ≤ ∑ u ∈ B, pay H x u + ∑ u ∈ A \ B, pay H x u := add_le_add p q
    _ = ∑ u ∈ A, pay H x u := by rw [add_comm,sum_sdiff inB]
    _ ≤ ∑ u ∈ T, pay H x u := sum_le_sum_of_subset_of_nonneg sub
      (fun u _ _ => pay_nonneg H x u)

/-- Weighted matching obstruction with centre-dependent parameters. -/
theorem weighted_hall (T : Finset U) (Z : Finset V) (H : U → Finset V)
    (C : ℕ) (h d : V → ℕ) (D : V → Finset V)
    (inZ : ∀ u ∈ T, H u ⊆ Z) (cap : ∀ u ∈ T, (H u).card ≤ C)
    (many : ∀ x ∈ Z, h x ≤ (incident T H x).card)
    (dl : ∀ x ∈ Z, (D x).card ≤ d x)
    (miss : ∀ x ∈ Z, ¬ CanMatch T H x (h x) (D x)) :
    (∑ x ∈ Z, bound C (h x) (d x)) ≤ (T.card : ℚ) :=
  (sum_le_sum (fun x hx => local_bound cap (many x hx) (dl x hx) (miss x hx))).trans
    (total H T Z inZ)

#print axioms local_bound
#print axioms weighted_hall
end
end FanRevision.Weights
