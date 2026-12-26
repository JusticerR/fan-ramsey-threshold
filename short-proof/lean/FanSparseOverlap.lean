import FanOverlap
import Unbalanced

/-!
For a symmetric relation arcs A S S is the sum of the internal degrees of S.
When the relation is also irreflexive this is twice its induced edge count.
-/
namespace FanRevision
open Finset Fan
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {A : V → V → Prop}

def arcs (A : V → V → Prop) (X Y : Finset V) : ℕ :=
  ∑ x ∈ X, (nb A Y x).card

private theorem internal_aux (hs : Sym A) {I S : Finset V} (sub : I ⊆ S) :
    2*arcs A I S ≤ arcs A S S + arcs A I I := by
  have flip := degree_switch hs S I
  have le : ∑ x ∈ S \ I, (nb A I x).card ≤ ∑ x ∈ S \ I, (nb A S x).card :=
    sum_le_sum (fun x _ => card_le_card (nb_mono A sub x))
  have d1 := sum_sdiff (f := fun x => (nb A I x).card) sub
  have d2 := sum_sdiff (f := fun x => (nb A S x).card) sub
  unfold arcs
  omega

theorem overlap_edges (hs : Sym A) (X Y : Finset V) :
    2 * arcs A (X ∩ Y) (X ∪ Y) ≤ arcs A X X + arcs A Y Y := by
  let I := X ∩ Y
  have hx := internal_aux hs (show I ⊆ X from inter_subset_left)
  have hy := internal_aux hs (show I ⊆ Y from inter_subset_right)
  have e : arcs A I (X ∪ Y) + arcs A I I = arcs A I X + arcs A I Y := by
    unfold arcs
    rw [degree_switch hs I (X ∪ Y),degree_switch hs I X,degree_switch hs I Y]
    exact sum_union_inter
  change 2 * arcs A I (X ∪ Y) ≤ _
  omega

/-- In subtraction-free form, the second inequality is
w*(beta+d-w) <= c*d. -/
theorem overlap_algebra {w beta d c : ℕ} (cw : 3 ≤ c) (wp : 0 < w)
    (rough : c+d ≤ w+1) (size : 2*c ≤ beta+2)
    (budget : w*(beta+d) ≤ w*w+c*d) :
    2*beta+d ≤ 2*w := by
  have bw : beta ≤ w := by
    by_cases zero : d = 0
    · subst d
      simp only [Nat.add_zero,Nat.mul_zero] at budget
      exact Nat.le_of_mul_le_mul_left budget wp
    have le : c ≤ w := by omega
    have h : w*beta ≤ w*w := by nlinarith [Nat.mul_le_mul_right d le]
    exact Nat.le_of_mul_le_mul_left h wp
  by_cases big : 2*c ≤ w
  · have h : w*(2*beta+d) ≤ w*(2*w) := by
      nlinarith [Nat.mul_le_mul_right d big]
    exact Nat.le_of_mul_le_mul_left h wp
  by_cases eq : w = beta
  · subst beta
    have prod : w*d ≤ c*d := by nlinarith
    by_cases hd : 0 < d
    · have := Nat.le_of_mul_le_mul_right prod hd
      omega
    omega
  have h1 : w+1 = 2*c := by omega
  have h2 : beta+1 = w := by omega
  by_contra bad
  have h3 : 3 ≤ d := by omega
  have h4 : c ≤ w := by omega
  nlinarith [Nat.mul_le_mul h4 h3]

variable [Fintype V]

/-- Exact lower bound on an intersecting pair. -/
theorem sparse_overlap (hs : Sym A) (S : V → Finset V) (D rho c beta : ℕ) (d : V → ℕ)
    (deg : ∀ x, D ≤ (nb A univ x).card)
    (hc : 3 ≤ c) (ha : Fintype.card V + c ≤ 3*rho+1)
    (hb : beta + Fintype.card V = 2*rho+D) (bc : 2*c ≤ beta+2)
    (sizes : ∀ x, (S x).card = rho + d x)
    (sparse : ∀ x, arcs A (S x) (S x) ≤ 2*(c*d x))
    (avoid : ∀ x y, y ∈ S x → Disjoint (S x) (S y))
    (x y : V) (meet : (S x ∩ S y).Nonempty) :
    2*beta + (d x + d y) ≤ 2*(S x ∩ S y).card := by
  let I := S x ∩ S y
  let U := S x ∪ S y
  have sx := sizes x
  have sy := sizes y
  have w : 0 < I.card := card_pos.mpr meet
  apply overlap_algebra hc w _ bc
  · have cv : U.card + I.card = (S x).card + (S y).card := card_union_add_card_inter _ _
    have step (v : V) (_ : v ∈ I) : beta+(d x+d y) ≤ I.card+(nb A U v).card := by
      have v1 := deg v
      have k := card_union_add_card_inter U (nb A univ v)
      have l := card_le_univ (U ∪ nb A univ v)
      have e : U ∩ nb A univ v = nb A U v := by ext i; simp
      rw [e] at k
      omega
    have s : I.card*(beta+(d x+d y)) ≤ I.card*I.card + arcs A I U := by
      have p := sum_le_sum step
      rw [sum_const_nat (m := beta+(d x+d y)) (f := fun _ => beta+(d x+d y)) (by intros; rfl),
        sum_add_distrib,
        sum_const_nat (m := I.card) (f := fun _ => I.card) (by intros; rfl)] at p
      exact p
    have lim : 2*arcs A I U ≤ 2*(c*d x)+2*(c*d y) :=
      (overlap_edges hs _ _).trans (Nat.add_le_add (sparse x) (sparse y))
    rw [Nat.mul_add c]
    omega
  · obtain ⟨u,hu⟩ := meet
    obtain ⟨ux,uy⟩ := mem_inter.mp hu
    have := union_third _ _ _ (avoid x u ux) (avoid y u uy)
    have := sizes u
    unfold I
    omega

/-- Sparse subsets of neighbourhoods yield a bipartition. -/
theorem sparse_partition (hs : Sym A) (S : V → Finset V) (D rho c beta : ℕ) (d : V → ℕ)
    (pos : 0 < Fintype.card V) (deg : ∀ x, D ≤ (nb A univ x).card)
    (hc : 3 ≤ c) (ha : Fintype.card V + c ≤ 3*rho+1)
    (hb : beta + Fintype.card V = 2*rho+D) (bc : 2*c ≤ beta+2)
    (strict : rho < 2*beta)
    (sizes : ∀ x, (S x).card = rho + d x)
    (sparse : ∀ x, arcs A (S x) (S x) ≤ 2*(c*d x))
    (avoid : ∀ x y, y ∈ S x → Disjoint (S x) (S y)) :
    ∃ f : V → Bool, (∀ x y, y ∈ S x → f x ≠ f y) ∧
      (∀ x y, f x = f y ↔ (S x ∩ S y).Nonempty) ∧
      (∀ x y, f x = f y → 2*beta + (d x + d y) ≤ 2*(S x ∩ S y).card) ∧
      (∃ x y, f x ≠ f y) := by
  have lo := sparse_overlap hs S D rho c beta d deg hc ha hb bc sizes sparse avoid
  have mj (x y : V) (_ : x ∉ (∅ : Finset V)) (_ : y ∉ (∅ : Finset V))
      (h : (S x ∩ S y).Nonempty) : (S x).card < 2*(S x ∩ S y).card := by
    have := lo x y h
    rw [sizes x]
    omega
  obtain ⟨f,a,b,_,z⟩ := two_classes S ∅ rho pos
    (fun x => by rw [sizes]; omega) avoid (by rw [card_empty]; omega) mj
  exact ⟨f,a,b,fun x y h => lo x y ((b x y).mp h),z⟩

#print axioms sparse_partition
end
end FanRevision
