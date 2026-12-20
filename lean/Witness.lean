import UniformFan
/-! Matching witnesses that survive deletions, and their cost in a fan-free colouring. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s Y Z A B T : Finset V} {j k m n : ℕ}

namespace Witness

theorem join (a : Mat E A k) (b : Mat E B j) (sa : A ⊆ s) (sb : B ⊆ s)
    (sep : Disjoint A B) : Mat E s (j+k) := by
  induction k generalizing A s with
  | zero => exact mat_mono b sb
  | succ k ih =>
    obtain ⟨x,hx,y,hy,ne,e,rest⟩ := a
    refine ⟨x,sa hx,y,sa hy,ne,e,ih rest ?_ ?_ (Disjoint.mono_left sdiff_subset sep)⟩
    · intro z hz
      exact mem_sdiff.mpr ⟨sa (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
    · intro z hz
      have za := disjoint_right.mp sep hz
      refine mem_sdiff.mpr ⟨sb hz,?_⟩
      simp only [mem_insert,mem_singleton]
      grind

theorem pack (a : Mat E Y k) : ∃ T ⊆ Y, T.card = 2*k ∧ Mat E T k := by
  obtain ⟨u,hu,cu,mt⟩ := LocalDegree.unused a
  exact ⟨Y \ u,sdiff_subset,by rw [card_sdiff_of_subset hu]; omega,mt⟩

theorem shrink (a : Mat E A k) (c : j+(A \ B).card ≤ k) : Mat E B j := by
  induction k generalizing A B j with
  | zero =>
    obtain rfl : j = 0 := by omega
    trivial
  | succ k ih =>
    obtain ⟨x,hx,y,hy,ne,e,rest⟩ := a
    by_cases h : x ∈ B ∧ y ∈ B
    · cases j with
      | zero => trivial
      | succ j =>
        refine ⟨x,h.1,y,h.2,ne,e,ih rest ?_⟩
        have b : (A \ {x,y}) \ (B \ {x,y}) ⊆ A \ B := by
          intro z hz
          simp only [mem_sdiff] at hz ⊢
          grind
        have := card_le_card b
        omega
    · apply ih rest
      have b : (A \ {x,y}) \ B ⊂ A \ B := by
        refine ⟨sdiff_subset_sdiff sdiff_subset (Subset.refl _),?_⟩
        intro sub
        apply h
        constructor
        · by_contra xn
          have q := sub (show x ∈ A \ B from mem_sdiff.mpr ⟨hx,xn⟩)
          simp at q
        · by_contra yn
          have q := sub (show y ∈ A \ B from mem_sdiff.mpr ⟨hy,yn⟩)
          simp at q
      have := card_lt_card b
      omega

theorem lift_red {z : V} (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z)
    (hz : z ∈ Z) (d : (nb E Z z).card ≤ m)
    (many : ∀ w ∈ Z, 2*m ≤ (nb E Y z ∩ nb E Y w).card + 1)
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

theorem need {z : V} (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z)
    (hz : z ∈ Z) (red : ¬ Has E s m) (d : (nb E Z z).card ≤ m)
    (many : ∀ w ∈ Z, 2*m ≤ (nb E Y z ∩ nb E Y w).card + 1)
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
  exact red (lift_red ys zs sep hz d many (shrink mt (by omega)))

theorem exists_match (hs : Sym E) (hi : Irr E) (hm : 2 ≤ m) (hn : 2*m ≤ n)
    (hq : m*(m-1) ≤ 2*n) (blue : ¬ Has (co E) s n) (ys : Y ⊆ s)
    (big : 2*n+1 ≤ Y.card) (hd : ∀ y ∈ Y, (nb E Y y).card < m) :
    Mat E Y m := by
  by_contra bad
  have h : ¬ Mat E Y (m-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have b := active_bound (d:=m-1) hs hi h (fun y hy => by have := hd y hy; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at b
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
    (show (active E Y).card < Y.card by omega)
  have e : (nb E Y y).card = 0 :=
    Nat.eq_zero_of_not_pos (fun p => ny (mem_active.mpr ⟨hy,p⟩))
  exact blue (finish_blue_general hs hi hm hn ys big hd ⟨y,hy,e⟩)

#print axioms need
#print axioms exists_match
end Witness
end Fan
