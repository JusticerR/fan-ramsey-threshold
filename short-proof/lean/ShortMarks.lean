import ShortIsolates

/-! A quadratic edge count forces two marks for each outside vertex of a sparse set. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


omit [Fintype V] in
theorem sum_diff (sub : D ⊆ Y) (f : V → ℕ) :
    (∑ v ∈ Y, f v) = (∑ v ∈ Y \ D, f v) + ∑ v ∈ D, f v :=
  (sum_sdiff sub).symm

omit [Fintype V] in
theorem dis_degrees (E : V → V → Prop) (u : V) (p : P ⊆ Y) (q : Q ⊆ Y)
    (d : Disjoint P Q) :
    (nb E P u).card+(nb E Q u).card ≤ (nb E Y u).card := by
  rw [← card_union_of_disjoint (Disjoint.mono (nb_sub E P u) (nb_sub E Q u) d)]
  exact card_le_card (union_subset (nb_mono _ p u) (nb_mono _ q u))

omit [Fintype V] in
theorem exposed_cut (hs : Sym E) (hi : Irr E) (lo : Low E Y 3)
    (dy : D ⊆ Y) (min : ∀ y ∈ Y, 2 ≤ (nb E Y y).card)
    (m : Mat E (Y \ D) k) (no : ¬ Mat E (Y \ D) (k+1)) :
    2*Y.card + D.card*D.card ≤
      6*k + 6*D.card + ∑ v ∈ D, (nb (co E) D v).card := by
  obtain ⟨U,us,cu,mt⟩ := LocalDegree.unused m
  have uy := Subset.trans us (show Y \ D ⊆ Y from sdiff_subset)
  have dis : Disjoint U D := disjoint_left.mpr fun _ h => (mem_sdiff.mp (us h)).2
  let f (v : V) := (nb E U v).card
  let b (v : V) := (nb (co E) D v).card
  have t : U.card*2 ≤ (∑ v ∈ Y \ D, f v) + ∑ v ∈ D, f v := by
    rw [← sum_diff dy,show U.card*2 = ∑ _ ∈ U, 2 by simp]
    unfold f
    rw [degree_switch hs]
    exact sum_le_sum fun _ h => min _ (uy h)
  have t1 : (∑ v ∈ Y \ D, f v) ≤ 2*k :=
    exposed_incidence_bound hs hi (by decide : 4 ≤ 4)
      (fun v hv => Nat.lt_succ_of_le ((lo.mono sdiff_subset) v hv)) us mt no
  have t2 : (∑ v ∈ D, f v) + D.card*D.card ≤ D.card*4 + ∑ v ∈ D, b v := by
    have h (v : V) (hv : v ∈ D) : f v + D.card ≤ 4+b v := by
      have := (dis_degrees E v uy dy dis).trans (lo _ (dy hv))
      have := colour_sum hi hv
      unfold f b
      omega
    have u := sum_le_sum h
    simpa only [sum_add_distrib,sum_const,smul_eq_mul] using u
  have := card_sdiff_add_card_eq_card dy
  change 2*Y.card + D.card*D.card ≤ 6*k + 6*D.card + ∑ v ∈ D, b v
  omega

def Mark (E : V → V → Prop) (Y : Finset V) (z y : V) :=
  let D := nb (co E) Y z
  y ∈ D ∧ (2 ≤ (nb (co E) D y).card ∨
    (Mat E (Y \ D) 3 ∧ 1 ≤ (nb (co E) D y).card))

theorem square_nat (u v : ℕ) : 2*u*v ≤ v*v+u*u := by
  have h : 2*(u:ℤ)*v ≤ (v:ℤ)*v+(u:ℤ)*u := by
    nlinarith only [sq_nonneg ((v:ℤ) - u)]
  exact_mod_cast h

namespace Frame
variable (g : Frame E 4 n)
include g

theorem two_marks (c : Y.card=2*n+2) (lo : Low E Y 3) (zn : z ∉ Y) :
    2 ≤ (Y.filter (Mark E Y z)).card := by
  let D := nb (co E) Y z
  let M := Y.filter (Mark E Y z)
  have dy : D ⊆ Y := nb_sub _ _ _
  have sub : Y \ D ⊆ R E z := by
    apply toR
    intro v hv
    obtain ⟨vy,vd⟩ := mem_sdiff.mp hv
    exact Classical.byContradiction fun h => vd
      (mem_nb.mpr ⟨vy,fun q => zn (q.symm ▸ vy),h⟩)
  have no : ¬ Mat E (Y \ D) 4 := fun m => g.noR z (mat_mono m sub)
  obtain ⟨k,lk,m,nm⟩ := LocalDegree.getMax no
  have hn := g.large
  have min (y : V) (hy : y ∈ Y) : 2 ≤ (nb E Y y).card := by
    have := g.sparse_min lo hy
    omega
  have t := exposed_cut g.sym g.irr lo dy min m nm
  have md : M ⊆ D := fun _ h => (mem_filter.mp h).2.1
  by_contra bad
  have cm : M.card ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge bad)
  by_cases k3 : k=3
  · subst k
    have z0 : (∑ v ∈ D, (nb (co E) D v).card) = 0 := by
      apply sum_eq_zero
      intro v hv
      by_contra pos
      obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
      obtain ⟨wd,e⟩ := mem_nb.mp hw
      have vm : v ∈ M := mem_filter.mpr ⟨dy hv,hv,Or.inr ⟨m,card_pos.mpr ⟨w,hw⟩⟩⟩
      have wm : w ∈ M := mem_filter.mpr ⟨dy wd,wd,Or.inr ⟨m,
        card_pos.mpr ⟨v,mem_nb.mpr ⟨hv,symblue g.sym e⟩⟩⟩⟩
      exact (not_lt_of_ge cm) (one_lt_card.mpr ⟨v,vm,w,wm,e.1⟩)
    have z1 : 6*D.card ≤ D.card*D.card+9 := square_nat 3 _
    omega
  let b (v : V) := (nb (co E) D v).card
  have r : (∑ v ∈ D \ M, b v) ≤ (D \ M).card*1 := by
    rw [show (D \ M).card*1 = ∑ _ ∈ D \ M, 1 by simp]
    apply sum_le_sum
    intro v hv
    obtain ⟨vd,vm⟩ := mem_sdiff.mp hv
    by_contra h
    exact vm (mem_filter.mpr ⟨dy vd,vd,Or.inl (Nat.lt_of_not_ge h)⟩)
  have s : (∑ v ∈ M, b v) ≤ D.card-1 := by
    apply le_trans (b:=M.card*(D.card-1))
    · rw [show M.card*(D.card-1) = ∑ _ ∈ M, (D.card-1) by simp]
      apply sum_le_sum
      intro v hv
      have := colour_sum g.irr (md hv)
      unfold b
      omega
    exact (Nat.mul_le_mul_right _ cm).trans_eq (one_mul _)
  have w := sum_diff md b
  have j := card_sdiff_add_card_eq_card md
  have z1 : 8*D.card ≤ D.card*D.card+16 := square_nat 4 _
  change 2*Y.card + D.card*D.card ≤ 6*k + 6*D.card + ∑ v ∈ D, b v at t
  omega
end Frame
end
end FanShort.Switch

