import SwitchCount

/-! Lemma 7. Switch the two centres. No separate case for a graph of order 25. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}


namespace Data
variable (h : Data E n)
include h

theorem reverse_rows (q : Row E n x W U k) (cx : (R E x).card+1=2*n)
    (zw : z ∈ W) :
    ∃ W' U', Row E n z W' U' k ∧ x ∈ W' := by
  obtain ⟨cz,s,_⟩ := h.signature q cx zw
  obtain ⟨W',U',j,q'⟩ := h.classify cz
  have xb := mem_B.mpr (symblue h.sym (mem_B.mp (q.wb zw)))
  rw [common_flip] at s
  have xx := h.recognize q' xb (by omega)
  have := (h.signature q' cz xx).2.1
  have eq : j = k := by omega
  subst j
  exact ⟨W',U',q',xx⟩

theorem impossible (q : Row E n x W U k) (cx : (R E x).card+1=2*n) : False := by
  obtain ⟨z,zw⟩ := card_pos.mp (show 0 < W.card by have := q.width; omega)
  obtain ⟨W',U',rev,xw⟩ := h.reverse_rows q cx zw
  have ux : U' ⊆ R E x := fun v hv => mem_R.mpr (rev.cross x xw v hv)
  have dd : Disjoint U U' := disjoint_left.mpr fun u hu hu' =>
    (mem_B.mp (q.ub hu)).2 (mem_R.mp (ux hu'))
  have large := h.large
  have s1 := q.size
  have s2 := rev.size
  rcases q.type with ⟨rfl,cw⟩|⟨rfl,_⟩
  · have d : Disjoint U' W := disjoint_left.mpr fun _ a b =>
      (mem_B.mp (q.wb b)).2 (mem_R.mp (ux a))
    have sep : Sep E U' W := fun u hu v hv e => h.first_row q cx v hv u (ux hu) (h.sym e)
    have few := support_le h.sym h.irr rev.cost
    exact h.forbid d sep (by omega) (by omega) (support_low h.irr (by omega) h.sym) (by omega)
  · have one := (h.signature q cx zw).2.2
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (nb E (R E x) z).card by omega)
    obtain ⟨lx,zl⟩ := mem_nb.mp hl
    have p := h.miss_side q zw zl lx
    have p' := h.miss_side rev xw (mem_R.mp lx) (mem_R.mpr zl)
    have d : Disjoint (R E l) (U ∪ U') := by
      apply disjoint_left.mpr
      intro v vl vu
      rcases mem_union.mp vu with a|a
      · exact p v a (mem_R.mp vl)
      exact p' v a (mem_R.mp vl)
    have nl : l ∉ R E l ∪ (U ∪ U') := by
      intro ll
      rcases mem_union.mp ll with a|a
      · exact h.irr l (mem_R.mp a)
      rcases mem_union.mp a with b|b
      · exact (mem_B.mp (q.ub b)).2 (mem_R.mp lx)
      exact (mem_B.mp (rev.ub b)).2 zl
    have bound := card_le_univ (insert l (R E l ∪ (U ∪ U')))
    rw [card_insert_of_notMem nl,card_union_of_disjoint d,card_union_of_disjoint dd,h.order] at bound
    have := h.floor l
    omega

theorem raise_degree (x : V) : 2*n ≤ (R E x).card := by
  by_contra bad
  have := h.floor x
  have cx : (R E x).card+1=2*n := by omega
  obtain ⟨W,U,k,row⟩ := h.classify cx
  exact h.impossible row cx
end Data

/-- This implication is for all n ≥ 6 including n = 6. The degree floor
and the clique bound are the conclusions of Lemma 6. The isolated-set
hypothesis is the maximum-degree-four consequence of Lemma 5. -/
theorem two_centres (G : SimpleGraph V) (large : 6 ≤ n)
    (size : Fintype.card V = 4*n+1)
    (red : ¬ SimpleGraph.IsContained (WindmillAudit.windmill 4) G)
    (blue : ¬ SimpleGraph.IsContained (WindmillAudit.windmill n) Gᶜ)
    (minimum : ∀ v, 2*n ≤ (nb G.Adj univ v).card+1)
    (clique : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card+4 ≤ 2*n)
    (isolates : ∀ Y : Finset V, Y.card = 2*n → (∀ u ∈ Y, (nb G.Adj Y u).card ≤ 4) →
      (active G.Adj Y).card + 4 ≤ 2*n → False) :
    ∀ x, 2*n ≤ (nb G.Adj univ x).card := by
  have h : Data G.Adj n :=
    ⟨fun {_ _} e => e.symm,fun v => G.loopless.irrefl v,large,size,
      fun m => red ((WindmillAudit.graph_iff G).mpr m),
      fun m => blue ((WindmillAudit.graph_iff Gᶜ).mpr m),minimum,clique,isolates⟩
  exact h.raise_degree

end
end FanShort.Switch

