import Bill
import MixedLoss
/-! Counting the missing endpoints of a fixed matching against both fan obstructions. -/
namespace Fan.Witness
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s Y Z T P U : Finset V} {m n a b k : ℕ}

/-- A missing endpoint with very few blue edges to Z must be counted more heavily. -/
def fee (r : ℕ) : ℕ :=
  if r ≤ 1 then 8 else if r ≤ 2 then 6 else if r ≤ 3 then 4 else if r ≤ 5 then 3 else 2

theorem cheap (r : ℕ) : 2 ≤ fee r := by unfold fee; split_ifs <;> omega

theorem limit_fee (r : ℕ) (hr : r ≤ b) : r * fee r ≤ max 15 (2*b) := by
  unfold fee
  split_ifs <;> omega

omit [DecidableEq V] in
theorem bonus (w : V → ℕ) (sub : U ⊆ P)
    (base : ∀ x, 2 ≤ w x) (more : ∀ x ∈ U, 2+k ≤ w x) :
    2*P.card+U.card*k ≤ ∑ y ∈ P, w y := by
  have p := bill_lower (P \ U) (P \ U) w (Subset.refl _) (fun x _ => base x)
  have q := bill_lower U U w (Subset.refl _) more
  have c := card_sdiff_add_card_eq_card sub
  rw [Nat.mul_add] at q
  rw [← sum_sdiff sub]
  omega

theorem charge (hn : 2*m ≤ n) (blue : ¬ Has (co E) s n)
    (zs : Z ⊆ s) (big : 2*n ≤ Z.card)
    (hd : ∀ z ∈ Z, (nb E Z z).card < m) (ts : T ⊆ s \ Z) (z : V) (hz : z ∈ Z)
    (ct : (nb E Z z).card+1 ≤ (nb (co E) T z).card) :
    8 ≤ ∑ y ∈ nb (co E) T z, fee (nb (co E) Z y).card := by
  let P := nb (co E) T z
  let w := fun y => fee (nb (co E) Z y).card
  let d := (nb E Z z).card
  have base (y) : 2 ≤ w y := cheap _
  change d+1 ≤ P.card at ct
  change 8 ≤ ∑ y ∈ P, w y
  by_cases many : 3 ≤ d
  · have h := bill_lower P P w (Subset.refl _) (fun y _ => base y)
    omega
  by_cases good : ∀ x ∈ P, d+2 ≤ (nb (co E) Z x).card
  · have h := mixed_even hn blue zs big hd ts z hz good ct
    obtain ⟨U,up,cu⟩ := exists_subset_card_eq h
    have su : U ⊆ P := Subset.trans up (filter_subset _ _)
    have a := bonus (k:=3-d) w su base (by
      intro y hy
      have l : (nb (co E) Z y).card ≤ 2*d+1 := (mem_filter.mp (up hy)).2
      unfold w fee
      split_ifs <;> omega)
    rw [cu] at a
    omega
  push Not at good
  obtain ⟨x,hx,small⟩ := good
  have ax := bonus (k:=6-2*d) w (singleton_subset_iff.mpr hx) base (by
    intro y hy
    obtain rfl := mem_singleton.mp hy
    unfold w fee
    split_ifs <;> omega)
  rw [card_singleton] at ax
  omega

theorem balanced_cost (hs : Sym E) (hn : 2*m ≤ n)
    (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z)
    (red : ¬ Has E s m) (blue : ¬ Has (co E) s n) (big : 2*n ≤ Z.card)
    (many : ∀ z ∈ Z, ∀ w ∈ Z, 2*m ≤ (nb E Y z ∩ nb E Y w).card + 1)
    (dz : ∀ z ∈ Z, (nb E Z z).card < m)
    (out : ∀ y ∈ Y, (nb (co E) Z y).card ≤ b)
    (mat : Mat E Y m) : Z.card * 8 ≤ 2*m * max 15 (2*b) := by
  obtain ⟨T,ty,ct,mt⟩ := pack mat
  have ts : T ⊆ s \ Z := fun _ h => mem_sdiff.mpr ⟨ys (ty h),disjoint_left.mp sep (ty h)⟩
  rw [← ct]
  apply bill (T:=T) (Z:=Z) hs (fun y => fee (nb (co E) Z y).card)
  · intro z hz
    apply charge hn blue zs big dz ts z hz
    have nk := need ys zs sep hz red (Nat.le_of_lt (dz z hz)) (many z hz) ty mt
    omega
  · exact fun y hy => limit_fee _ (out y (ty hy))

#print axioms charge
#print axioms balanced_cost
end Fan.Witness
