import TwoStep
import DegreeGap

/-! The partition theorem and the parameters used in the Ramsey argument. -/
namespace FanShort
open Finset Fan FanRevision
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : V → V → Prop}
variable {k D : ℕ}

/-- The bound on the sum of the two set sizes used in via_middle
is the subtraction-free form of the majority overlap inequality. -/
theorem split_relation (hs : Sym A) (hi : Irr A)
    (hk : 3 ≤ k) (free : ¬ Has A univ (k+1))
    (order : 2*k+3 ≤ Fintype.card V) (deg : ∀ x, D ≤ (ng A x).card)
    (t1 : Fintype.card V + 4*k ≤ 3*D)
    (t2 : 2*Fintype.card V + 3*k < 5*D) :
    TwoStepPartition A (k+1) := by
  have extra := degree_gap hs hi hk free order deg t1
  have supply (x : V) : ∃ T, GoodPart A k x T := by
    have none : ¬ Mat A (ng A x) (k+1) := fun mt => free ⟨x,mem_univ _,mt⟩
    obtain ⟨T,sub,h⟩ := peel_all none
    exact ⟨T,sub,h⟩
  choose S p using supply
  let r := D-k
  let b := 2*r+D-Fintype.card V
  let d (x : V) := (S x).card-r
  have rd : r+k = D := by unfold r;omega
  have bn : b + Fintype.card V = 2*r+D := by unfold b;omega
  have sz (x : V) : (S x).card = r + d x := by
    unfold d
    obtain ⟨j,pr,_⟩ := (p x).profile
    have := card_sdiff_add_card_eq_card (p x).sub
    have := deg x
    omega
  have lb : InternalBound A k S := fun _ _ _ a b e => by
    have := internal hs hi p deg t1 a b e
    omega
  have opp (x y z : V) (hy : y ∈ S x) (hz : z ∈ S x) (e : A y z) :
      z ∉ S y := by
    intro zy
    exact no_heavy hs hi p deg hk lb (by omega) (x := y) (y := z) ⟨zy,lb x y z hy hz e⟩
  have avoid (x y : V) (hy : y ∈ S x) : Disjoint (S x) (S y) := by
    apply disjoint_left.mpr
    intro z hz h
    exact opp x y z hy hz (mem_nb.mp ((p y).sub h)).2 h
  have sparse (x : V) : arcs A (S x) (S x) ≤ 2*((k+1)*d x) := by
    obtain ⟨j,price,ex⟩ := (p x).profile
    have jd : j ≤ d x := by
      have := deg x
      have := sz x
      have := card_sdiff_add_card_eq_card (p x).sub
      omega
    apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (k+1) jd))
    apply exposed_edges hs hi ex
    intro y hy
    have sub : nb A (S x) y ⊆ ng A y \ S y := by
      intro z hz
      obtain ⟨hz,e⟩ := mem_nb.mp hz
      exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨mem_univ _,e⟩,opp x y z hy hz e⟩
    exact (card_le_card sub).trans (loss_bound p y)
  obtain ⟨f,across,same,twice,split⟩ :=
    sparse_partition hs S D r (k+1) b d (by omega) deg
      (by omega) (by omega) bn (by omega) (by omega) sz sparse avoid
  apply FanShort.unique f
  · refine ⟨split,?_⟩
    intro x
    have sub : inside A f x ⊆ ng A x \ S x := by
      intro y hy
      obtain ⟨mem,e⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨mem,fun h => across _ _ h e.symm⟩
    exact Nat.lt_succ_of_le ((card_le_card sub).trans (loss_bound p x))
  · intro x y h
    apply via_middle hs hi p deg extra f across same h _ t1
    have := twice _ _ h
    have := sz x
    have := sz y
    omega

/-- An uncoloured graph theorem.  No condition on the complement is used. -/
theorem two_step_fan {m D : ℕ} (G : SimpleGraph V) (hm : 4 ≤ m)
    (order : 2*m+1 ≤ Fintype.card V) (degree : ∀ x, D ≤ (ng G.Adj x).card)
    (t1 : Fintype.card V + 4*(m-1) ≤ 3*D)
    (t2 : 2*Fintype.card V + 3*(m-1) < 5*D)
    (free : ¬ SimpleGraph.IsContained (WindmillAudit.windmill m) G) :
    TwoStepPartition G.Adj m := by
  cases m with
  | zero => omega
  | succ k =>
    exact split_relation (fun {_ _} h => G.symm.symm _ _ h) (fun x => G.loopless.irrefl x)
      (by omega) (fun h => free ((WindmillAudit.graph_iff G).mpr h))
      (by omega) degree (by omega) (by omega)

/-- A single partition argument covers every m ≥ 5 in the high degree
case, including m=5, n=10. -/
theorem ramsey_split {m n : ℕ} (G : SimpleGraph V) (hm : 5 ≤ m)
    (hn : m*(m-1) ≤ 2*n)
    (order : Fintype.card V = 4*n+1)
    (degree : ∀ x, 2*n+4-m ≤ (ng G.Adj x).card)
    (free : ¬ SimpleGraph.IsContained (WindmillAudit.windmill m) G) :
    TwoStepPartition G.Adj m := by
  have lin : 8*m ≤ 2*n+20 := by
    have h : m-1+1 = m := by omega
    have t := congrArg (fun i : ℕ => m*i) h
    have sq : 10*m ≤ m*m+25 := by
      have p : 5 + (m-5) = m := by omega
      nlinarith [Nat.zero_le ((m-5)*(m-5))]
    nlinarith
  exact two_step_fan G (by omega) (by omega) degree (by omega)
    (by omega) free

end
end FanShort
