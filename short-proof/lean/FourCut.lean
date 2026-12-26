import FourSeparate

/-! The enlarged side of the partition cannot have internal maximum degree two. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}


omit [Fintype V] in
theorem survive (m : Mat E P k) (lim : j + (P \ Q).card ≤ k) : Mat E Q j := by
  induction k generalizing P Q j with
  | zero =>
    have eq : j=0 := by omega
    rw [eq]
    trivial
  | succ k ih =>
    obtain ⟨a,ha,b,hb,d,e,rest⟩ := m
    by_cases ab : a ∈ Q ∧ b ∈ Q
    · cases j with
      | zero => trivial
      | succ j =>
        have sub : (P \ {a,b}) \ (Q \ {a,b}) ⊆ P \ Q := by
          intro v hv
          obtain ⟨hv,g⟩ := mem_sdiff.mp hv
          exact mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,fun h => g (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hv).2⟩)⟩
        have := card_le_card sub
        exact ⟨a,ab.1,b,ab.2,d,e,ih rest (by omega)⟩
    have sub : ((P \ {a,b}) \ Q) ⊂ (P \ Q) := by
      constructor
      · intro v hv
        obtain ⟨v,g⟩ := mem_sdiff.mp hv
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp v).1,g⟩
      intro back
      apply ab
      constructor
      · by_contra bad
        exact (mem_sdiff.mp (mem_sdiff.mp (back (mem_sdiff.mpr ⟨ha,bad⟩))).1).2 (by simp)
      · by_contra bad
        exact (mem_sdiff.mp (mem_sdiff.mp (back (mem_sdiff.mpr ⟨hb,bad⟩))).1).2 (by simp)
    have := card_lt_card sub
    exact ih rest (by omega)

omit [Fintype V] in
theorem sum_colours (E : V → V → Prop) (S : Finset V) (x : V) :
    (nb E S x).card + (nb (co E) S x).card ≤ S.card := by
  have d : Disjoint (nb E S x) (nb (co E) S x) :=
    disjoint_left.mpr fun _ a b => (mem_nb.mp b).2.2 (mem_nb.mp a).2
  rw [← card_union_of_disjoint d]
  exact card_le_card (union_subset (nb_sub _ _ _) (nb_sub _ _ _))

theorem cross_misses {m : ℕ} (red : ¬ Has E univ m) (p : Mat E P k) (out : x ∉ P) :
    k+1 ≤ m+(nb (co E) P x).card := by
  have sub : P \ R E x ⊆ nb (co E) P x := by
    intro v hv
    obtain ⟨vp,no⟩ := mem_sdiff.mp hv
    exact mem_nb.mpr ⟨vp,fun h => out (h.symm ▸ vp),fun e => no (mem_R.mpr e)⟩
  have := card_le_card sub
  by_contra bad
  exact red ⟨x,mem_univ _,survive p (by unfold R at *; omega)⟩

theorem across_bound {m b c : ℕ} (hs : Sym E) (red : ¬ Has E univ m)
    (mt : Mat E P k) (d : Disjoint P Q)
    (cap : ∀ y ∈ P, (nb (co E) Q y).card ≤ c) (lo : b+m ≤ k+1) :
    Q.card*b ≤ P.card*c := by
  calc
    _ = ∑ _ ∈ Q, b := by simp
    _ ≤ ∑ x ∈ Q, (nb (co E) P x).card := by
      apply sum_le_sum
      intro x hx
      have := cross_misses red mt (disjoint_left.mp d.symm hx)
      omega
    _ = ∑ y ∈ P, (nb (co E) Q y).card := degree_switch (symblue hs) Q P
    _ ≤ ∑ _ ∈ P, c := sum_le_sum cap
    _ = _ := by simp

omit [DecidableEq V] in
theorem colour_class (f : V → Bool) (n : ℕ) (sz : Fintype.card V = 4*n+1) :
    ∃ Y : Finset V, 2*n+1 ≤ Y.card ∧ ∀ u ∈ Y, ∀ v ∈ Y, f u = f v := by
  let T := (univ : Finset V).filter (fun x => f x = true)
  by_cases a : 2*n+1 ≤ T.card
  · exact ⟨T,a,fun u hu v hv => (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩
  let Y := (univ : Finset V).filter (fun x => f x = false)
  have d : Disjoint T Y := disjoint_left.mpr fun v hv hv' => by
    have := (mem_filter.mp hv).2
    have := (mem_filter.mp hv').2
    grind
  have e : T ∪ Y = univ := by
    ext v
    simp [T,Y]
  have := card_union_of_disjoint d
  rw [e,card_univ,sz] at this
  exact ⟨Y,by omega,fun u hu v hv => (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩

namespace Data
variable (h : Data E n)
include h

theorem no_cut (f : V → Bool) (cap : ∀ x, (inside E f x).card ≤ 2) : False := by
  obtain ⟨Y,big,same⟩ := colour_class f n h.order
  have low : Low E Y 2 := by
    intro x hx
    have sub : nb E Y x ⊆ inside E f x := fun v hv =>
      mem_filter.mpr ⟨nb_mono E (subset_univ Y) x hv,same v (mem_nb.mp hv).1 x hx⟩
    exact (card_le_card sub).trans (cap x)
  have n6 := h.large
  have bnd (y) (hy : y ∈ Y) : (nb (co E) Y y).card < 2*n := by
    by_contra bad
    apply h.blue
    refine ⟨y,mem_univ _,mat_mono ?_ (nb_mono _ (subset_univ Y) y)⟩
    apply blue_match_general (m:=3) (by omega) (by omega)
    intro u hu
    have := (card_le_card (nb_mono E (nb_sub (co E) Y y) u)).trans (low u (mem_nb.mp hu).1)
    omega
  have all : active E Y = Y := by
    apply Subset.antisymm (filter_subset _ _)
    intro y hy
    have := colour_sum h.irr hy
    have := bnd y hy
    exact mem_active.mpr ⟨hy,by omega⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Y.card by omega)
  have cY : Y.card ≤ 2*n+2 := by
    have := colour_sum h.irr hz
    have := bnd z hz
    have := low z hz
    omega
  have mat : Mat E Y 5 := by
    by_contra bad
    have v := active_bound (m:=4) h.sym h.irr bad low
    rw [all] at v
    omega
  obtain ⟨P,py,cp,m⟩ := Exchange.Witness.pack mat
  let Z := univ \ Y
  have cz : Z.card + Y.card = 4*n+1 := by
    have u := card_sdiff_add_card_eq_card (subset_univ Y)
    rwa [card_univ,h.order] at u
  have d : Disjoint P Z := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (py a)
  have lim (v) (vp : v ∈ P) : (nb (co E) Z v).card ≤ 2 := by
    have a := h.raise_degree v
    have b := outside_count E univ Y v
    have c := sum_colours E Z v
    have := low v (py vp)
    change (R E v).card ≤ (nb E Z v).card + _ at b
    omega
  have := across_bound (b:=2) h.sym h.red m d lim (by decide)
  omega

end Data
end
end FanShort.Switch

