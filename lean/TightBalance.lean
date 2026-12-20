import ShortBridge
import PlusPent
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s Y Z A B T : Finset V} {j k b m n : ℕ}
namespace Witness
theorem lift_adaptive {z : V} (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z)
    (hz : z ∈ Z) (d : (nb E Z z).card ≤ m)
    (many : ∀ w ∈ Z, 2*m ≤ (nb E Y z ∩ nb E Y w).card + (nb E Z z).card)
    (mt : Mat E (nb E Y z) (m-(nb E Z z).card)) : Has E s m := by
  let P := nb E Z z
  let Q := nb E Y z
  obtain ⟨T,tq,ct,mt'⟩ := pack mt
  have ps : P ⊆ nb E s z := nb_mono E zs z
  have qs : Q ⊆ nb E s z := nb_mono E ys z
  have pq : Disjoint P Q := Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) sep.symm
  have rest : Mat E (P ∪ (Q \ T)) P.card := by
    apply across (P:=P) (Q:=Q \ T) subset_union_left subset_union_right
      (Disjoint.mono_right sdiff_subset pq) (le_refl _)
    intro w hw
    have a := many w (mem_nb.mp hw).1
    have b := margin (E:=E) (s:=Q) (x:=w) T
    unfold Q at *
    rw [codeg] at b
    unfold P at *
    have p := card_pos.mpr (show (nb E Z z).Nonempty from ⟨w,hw⟩)
    omega
  refine ⟨z,zs hz,?_⟩
  have sep' : Disjoint (P ∪ (Q \ T)) T := by
    intro U h1 h2 w hw
    have a := h2 hw
    rcases mem_union.mp (h1 hw) with x|x
    · exact False.elim (disjoint_left.mp pq x (tq a))
    · exact False.elim ((mem_sdiff.mp x).2 a)
  have ans := join rest mt' (union_subset ps (Subset.trans sdiff_subset qs))
    (Subset.trans tq qs) sep'
  unfold P at ans
  rwa [Nat.sub_add_cancel d] at ans

theorem need_adaptive {z : V} (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z)
    (hz : z ∈ Z) (red : ¬ Has E s m) (d : (nb E Z z).card ≤ m)
    (many : ∀ w ∈ Z, 2*m ≤ (nb E Y z ∩ nb E Y w).card + (nb E Z z).card)
    (ty : T ⊆ Y) (mt : Mat E T k) :
    k + (nb E Z z).card + 1 ≤ m + (nb (co E) T z).card := by
  by_contra bad
  have sub : T \ nb E Y z ⊆ nb (co E) T z := by
    intro x hx
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
    refine mem_nb.mpr ⟨ht,?_,fun e => hn (mem_nb.mpr ⟨ty ht,e⟩)⟩
    intro h
    exact disjoint_left.mp sep (ty ht) (h ▸ hz)
  have c := card_le_card sub
  exact red (lift_adaptive ys zs sep hz d many (shrink mt (by omega)))

theorem cost_adaptive (hs : Sym E) (hn : 2*m ≤ n)
    (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z)
    (red : ¬ Has E s m) (blue : ¬ Has (co E) s n) (big : 2*n ≤ Z.card)
    (many : ∀ z ∈ Z, ∀ w ∈ Z, 2*m ≤ (nb E Y z ∩ nb E Y w).card + (nb E Z z).card)
    (dz : ∀ z ∈ Z, (nb E Z z).card < m)
    (out : ∀ y ∈ Y, (nb (co E) Z y).card ≤ b)
    (mat : Mat E Y m) : Z.card * 8 ≤ 2*m * max 15 (2*b) := by
  obtain ⟨T,ty,ct,mt⟩ := pack mat
  have ts : T ⊆ s \ Z := fun _ h => mem_sdiff.mpr ⟨ys (ty h),disjoint_left.mp sep (ty h)⟩
  rw [← ct]
  apply bill (T:=T) (Z:=Z) hs (fun y => fee (nb (co E) Z y).card)
  · intro z hz
    apply charge hn blue zs big dz ts z hz
    have nk := need_adaptive ys zs sep hz red (Nat.le_of_lt (dz z hz)) (many z hz) ty mt
    omega
  · exact fun y hy => limit_fee _ (out y (ty hy))


theorem near_balanced (hs : Sym E) (hi : Irr E)
    (pm : (m=5 ∧ n=11) ∨ (m=6 ∧ n=15))
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (dg : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m)
    (ys : Y ⊆ s) (cy : Y.card = 2*n+1)
    (iy : ∀ y ∈ Y, (nb E Y y).card < m)
    (iz : ∀ z ∈ s \ Y, (nb E (s \ Y) z).card < m) : False := by
  let Z := s \ Y
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint Y Z := disjoint_left.mpr (fun _ h hz => (mem_sdiff.mp hz).2 h)
  have sz : Z.card+Y.card = s.card := card_sdiff_add_card_eq_card ys
  have hn : 2*m ≤ n := by omega
  have hq : m*(m-1) ≤ 2*n := by rcases pm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have many (z) (hz : z ∈ Z) (w) (hw : w ∈ Z) :
      2*m ≤ (nb E Y z ∩ nb E Y w).card + (nb E Z z).card := by
    have c := inter_est (nb_sub E Y z) (nb_sub E Y w)
    have a := dg z (zs hz)
    have b := dg w (zs hw)
    have l := iz w hw
    have p := outside_count E s Y z
    have q := outside_count E s Y w
    unfold Z at *
    omega
  have mt := exists_match hs hi (by omega) hn hq blue ys (by omega) iy
  have loss_bound (y) (hy : y ∈ Y) : (nb (co E) Z y).card ≤ 2*m-3 := by
    have a := dg y (ys hy)
    have q := outside_count E s Y y
    have l := iy y hy
    have v := loss (E:=E) (disjoint_left.mp sep hy)
    unfold Z at *
    omega
  have c := cost_adaptive hs hn ys zs sep red blue (by omega) many iz loss_bound mt
  have p := budget (by omega : 4 ≤ m) (by omega : 15*m < 8*n) hq
  omega

theorem exclude_tight (hs : Sym E) (hi : Irr E) (hm : 5 ≤ m) (top : m ≤ 6)
    (hq : m*(m-1) ≤ 2*n) (small : (m=5 → 11 ≤ n) ∧ (m=6 → 15 ≤ n))
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z)
    (sz : Y.card + Z.card = s.card) (big : 2*n+2 ≤ Y.card)
    (hy : ∀ y ∈ Y, (nb E Y y).card < m)
    (out : ∀ y ∈ Y, 2*n+4 ≤ (nb E Z y).card + 2*m) : False := by
  have hn : 2*m ≤ n := by
    have t := Nat.mul_le_mul_right m (show 4 ≤ m-1 by omega)
    rw [Nat.mul_comm (m-1)] at t
    omega
  let b := Z.card + 2*m - (2*n+4)
  have bound (y) (yh : y ∈ Y) : (nb (co E) Z y).card ≤ b := by
    have e := loss (E:=E) (disjoint_left.mp sep yh)
    have a := out y yh
    unfold b; omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Y.card by omega)
  have valid := le_trans (out v hv) (Nat.add_le_add_right (card_le_card (nb_sub E Z v)) _)
  have lim : Z.card+2*m = b+(2*n+4) := by unfold b; omega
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
    by_cases mt : Mat E Y (5+3)
    · have a := cheap (l := 3) mt
      omega
    obtain ⟨k,hk,U,us,cu,mu,nu,lo⟩ := maxed mt
    obtain rfl : k = 7 := by omega
    have a := useq us mu nu 2 (by omega) (by omega) (by omega)
    omega
  · have n6 := small.2 rfl
    by_cases mt : Mat E Y (6+4)
    · have a := cheap (l := 4) mt
      omega
    obtain ⟨k,hk,U,us,cu,mu,nu,lo⟩ := maxed mt
    rcases (show k = 8 ∨ k = 9 by omega) with rfl|rfl
    · have a := useq us mu nu 4 (by omega) (by omega) (by omega)
      omega
    · have a := useq us mu nu 2 (by omega) (by omega) (by omega)
      omega

#print axioms near_balanced
#print axioms exclude_tight
end Witness
end Fan
