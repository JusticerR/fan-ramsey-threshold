import FourCut

/-! One overlap calculation. The parameters are rho = 2n-3, c = 3, beta = 2n-7, including n = 6. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}


namespace Data
variable (h : Data E n)
include h

theorem partition (nl : NoLoose E n) : ∃ f : V → Bool, ∀ x, (inside E f x).card ≤ 2 := by
  have supply (x : V) : ∃ T, GoodPart E 3 x T := by
    obtain ⟨T,sub,g⟩ := peel_all (a:=3) (h.nomat x)
    exact ⟨T,sub,g⟩
  choose S g using supply
  let r := 2*n-3
  let b := 2*n-7
  let d (x : V) := (S x).card-r
  have n6 := h.large
  have size := h.order
  have deg (x : V) : 2*n ≤ (ng E x).card := h.raise_degree x
  have cap (x : V) : (ng E x \ S x).card ≤ 2 := h.loss_two (g x)
  have sz (x : V) : (S x).card = r + d x := by
    unfold d r
    have := deg x
    have := cap x
    have := card_sdiff_add_card_eq_card (g x).sub
    omega
  have avoid (x y : V) (hy : y ∈ S x) : Disjoint (S x) (S y) := by
    apply disjoint_left.mpr
    intro z hz zy
    exact h.separated nl g hy hz (mem_R.mp ((g y).sub zy)) zy
  have sparse (x : V) : arcs E (S x) (S x) ≤ 2*(3*d x) := by
    obtain ⟨j,price,ex⟩ := (g x).profile
    have jd : j ≤ d x := by
      have := deg x
      have := sz x
      have := card_sdiff_add_card_eq_card (g x).sub
      unfold r at *
      omega
    apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 3 jd))
    apply exposed_edges (a:=2) h.sym h.irr ex
    intro y hy
    have sub : nb E (S x) y ⊆ ng E y \ S y := by
      intro z hz
      obtain ⟨hz,e⟩ := mem_nb.mp hz
      exact mem_sdiff.mpr ⟨mem_R.mpr e,h.separated nl g hy hz e⟩
    exact (card_le_card sub).trans (cap y)
  obtain ⟨f,across,_,_,_⟩ := sparse_partition h.sym S (2*n) r 3 b d
    (by omega) deg (by decide) (by unfold r; omega) (by unfold b r; omega)
    (by unfold b; omega) (by unfold b r; omega) sz sparse avoid
  refine ⟨f,?_⟩
  intro x
  have sub : inside E f x ⊆ ng E x \ S x := by
    intro y hy
    obtain ⟨m,e⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨m,fun t => across x y t e.symm⟩
  exact (card_le_card sub).trans (cap x)

theorem finish (nl : NoLoose E n) : False := by
  obtain ⟨f,a⟩ := h.partition nl
  exact h.no_cut f a

end Data

/-- Lemmas 7–10 and the cut count, starting from the two large-set
restrictions. The input on perfect matchings is a consequence of Lemma 5. -/
theorem finish_four (G : SimpleGraph V) (large : 6 ≤ n)
    (size : Fintype.card V = 4*n+1)
    (minimum : ∀ v, 2*n ≤ (nb G.Adj univ v).card+1)
    (clique : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card+4 ≤ 2*n)
    (isolates : NoLoose G.Adj n) :
    SimpleGraph.IsContained (WindmillAudit.windmill 4) G ∨
      SimpleGraph.IsContained (WindmillAudit.windmill n) Gᶜ := by
  by_contra bad
  have h : Data G.Adj n :=
    ⟨fun {_ _} e => e.symm,fun v => G.loopless.irrefl v,large,size,
      fun m => bad (Or.inl ((WindmillAudit.graph_iff G).mpr m)),
      fun m => bad (Or.inr ((WindmillAudit.graph_iff Gᶜ).mpr m)),
      minimum,clique,fun _ sz low => loose_low isolates large sz low⟩
  exact h.finish isolates

end
end FanShort.Switch

