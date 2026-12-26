import ShortMarks

/-! A shared mark would complete a fan. This proves Lemma 4. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


omit [Fintype V] in
theorem disjoint_add (e : E x y) (ne : x ≠ y) (xs : x ∈ S) (ys : y ∈ S)
    (p : Mat E P k) (ps : P ⊆ S) (xp : x ∉ P) (yp : y ∉ P) : Mat E S (k+1) := by
  refine ⟨x,xs,y,ys,ne,e,mat_mono p ?_⟩
  intro v hv
  exact mem_sdiff.mpr ⟨ps hv,by simp [show v ≠ x from fun a => xp (a ▸ hv),
    show v ≠ y from fun a => yp (a ▸ hv)]⟩

omit [Fintype V] in
theorem outside_sup (E : V → V → Prop) (zy : z ∉ Y) :
    Y \ nb (co E) Y z ⊆ nb E Y z := by
  intro v hv
  obtain ⟨vy,n⟩ := mem_sdiff.mp hv
  exact mem_nb.mpr ⟨vy,Classical.byContradiction fun h =>
    n (mem_nb.mpr ⟨vy,fun q => zy (q.symm ▸ vy),h⟩)⟩

namespace Frame
variable (g : Frame E 4 n)
include g

theorem rigid (c : Y.card=2*n+2) (lo : Low E Y 3) (hy : y ∈ Y)
    (zy : z ∉ Y) (wy : w ∉ Y) (zw : z ≠ w) (mz : Mark E Y z y)
    (mw : Mark E Y w y) :
    Mat E (nb E Y z) 3 ∧ (nb E Y z ∩ nb E Y w).card ≥ 7 ∧ E z w := by
  let U := nb (co E) Y y
  have uy : U ⊆ Y := nb_sub _ _ _
  have ub : U ⊆ B E y := nb_B E Y y
  have hl := g.large
  have dy := lo y hy
  have cu : 2*n ≤ U.card+2 := by
    have := colour_sum g.irr hy
    unfold U
    omega
  have zb := mem_B.mpr (symblue g.sym (mem_nb.mp mz.1).2)
  have wb := mem_B.mpr (symblue g.sym (mem_nb.mp mw.1).2)
  have red : E z w := by
    by_contra bad
    exact exclude_two (g.noB y) (by omega) zb wb ⟨zw,bad⟩
      (spare lo uy (by omega) (by omega)) ub (fun h => zy (uy h)) (fun h => wy (uy h))
  have pick (r : V) (q : Mark E Y r y) : ∃ b ∈ U, co E r b := by
    have pos : 1 ≤ (nb (co E) (nb (co E) Y r) y).card := by
      rcases q.2 with h|h
      · omega
      exact h.2
    obtain ⟨v,vt⟩ := card_pos.mp pos
    obtain ⟨vr,yv⟩ := mem_nb.mp vt
    exact ⟨v,mem_nb.mpr ⟨(mem_nb.mp vr).1,yv⟩,(mem_nb.mp vr).2⟩
  have equal (u : V) (hu : u ∈ U) (a : co E z u)
      (v : V) (hv : v ∈ U) (b : co E w v) : u = v := by
    by_contra ne
    let P := U \ {u,v}
    have ps : P ⊆ U := sdiff_subset
    have cp := two_out hu hv ne
    have s := Subset.trans ps uy
    have p : Mat (co E) P (n-2) := spare lo s (by unfold P; omega) (by omega)
    have wb' : w ∈ B E y \ {z,u} :=
      mem_sdiff.mpr ⟨wb,by simp [zw.symm,show w ≠ u from fun h => wy (h.symm ▸ uy hu)]⟩
    have vb' : v ∈ B E y \ {z,u} :=
      mem_sdiff.mpr ⟨ub hv,by simp [Ne.symm ne,show v ≠ z from fun h => zy (h ▸ uy hv)]⟩
    have m : Mat (co E) (B E y \ {z,u}) (n-2+1) := by
      apply disjoint_add b b.1 wb' vb' p _ (fun h => wy (s h)) (by simp [P])
      intro i h
      have iz : i ≠ z := fun q => zy (q ▸ s h)
      have iu : i ≠ u := fun q => (mem_sdiff.mp h).2 (by simp [q])
      exact mem_sdiff.mpr ⟨ub (ps h),by simp [iz,iu]⟩
    have e : n-2+1+1=n := by omega
    exact g.noB y (e ▸ (show Mat (co E) (B E y) (n-2+1+1) from ⟨z,zb,u,ub hu,a.1,a,m⟩))
  obtain ⟨u,hu,zu⟩ := pick z mz
  obtain ⟨v,hv,wv⟩ := pick w mw
  have sub : nb (co E) (nb (co E) Y z) y ⊆ {v} := by
    intro a ha
    obtain ⟨az,ya⟩ := mem_nb.mp ha
    exact mem_singleton.mpr (equal _ (mem_nb.mpr ⟨(mem_nb.mp az).1,ya⟩)
      (mem_nb.mp az).2 _ hv wv)
  have ct := card_le_card sub
  rw [card_singleton] at ct
  have m := (mz.2.resolve_left (by omega)).1
  refine ⟨mat_mono m (outside_sup E zy),?_,red⟩
  have eq := equal _ hu zu _ hv wv
  have inc : U.erase v ⊆ nb E Y z ∩ nb E Y w := by
    intro a ha
    obtain ⟨av,au⟩ := mem_erase.mp ha
    have ay := uy au
    exact mem_inter.mpr ⟨mem_nb.mpr ⟨ay,Classical.byContradiction fun h => av
      (equal a au ⟨fun q => zy (q.symm ▸ ay),h⟩ v hv wv)⟩,
      mem_nb.mpr ⟨ay,Classical.byContradiction fun h => av
        ((equal u hu zu a au ⟨fun q => wy (q.symm ▸ ay),h⟩).symm.trans eq)⟩⟩
  exact le_trans (by have := card_erase_add_one hv; omega) (card_le_card inc)

theorem no_large_sparse (lo : Low E Y 3) : Y.card ≤ 2*n+1 := by
  by_contra bad
  obtain ⟨S,sy,c⟩ := exists_subset_card_eq (show 2*n+2 ≤ Y.card by omega)
  let T := univ \ S
  have p : Parts S T := halves S
  have l := lo.mono sy
  have ub (v : V) (hv : v ∈ S) : (T.filter (fun z => Mark E S z v)).card ≤ 1 := by
    by_contra h
    obtain ⟨z,hz,w,hw,d⟩ := one_lt_card.mp (lt_of_not_ge h)
    obtain ⟨zt,mz⟩ := mem_filter.mp hz
    obtain ⟨wt,mw⟩ := mem_filter.mp hw
    obtain ⟨m,b,e⟩ := g.rigid c l hv (p.flip.other zt) (p.flip.other wt) d mz mw
    apply g.noR z
    apply extend_by (j:=1) m (P:={w}) (singleton_subset_iff.mpr (mem_R.mpr e)) (nb_R E S z)
      (disjoint_singleton_left.mpr (fun u => p.flip.other wt (nb_sub E S z u))) (by simp)
    intro u hu
    rw [mem_singleton.mp hu]
    apply le_trans b
    exact card_le_card fun i hi => mem_nb.mpr
      ⟨(mem_inter.mp hi).1,(mem_nb.mp (mem_inter.mp hi).2).2⟩
  have := count_pairs_bound T S (Mark E S) (fun z hz =>
    g.two_marks c l (p.flip.other hz)) ub
  have := p.count
  have := g.order
  have := g.large
  omega
end Frame
end
end FanShort.Switch

