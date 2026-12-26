import ShortThree

/-! Blue completion for the case of three light vertices. This proves Lemma 6. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


namespace Tight
variable (g : Tight E n 3 X T L H)
include g

theorem leaf_pairs (cl : L.card=3) (yh : y ∈ H) (leaf : (nb E H y).card ≤ 1) :
    Mat E (nb (co E) H y) 3 := by
  have := (g.three_size cl).1
  have := g.sparse_min g.sparseH.2 yh
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (nb E H y).card by omega)
  obtain ⟨vh,yv⟩ := mem_nb.mp hv
  apply mat_mono (active_mat g.sym (drop_one (k:=3) (g.four_pairs cl) v) Subset.rfl)
  intro u hu
  obtain ⟨uh,n⟩ := mem_sdiff.mp (discard_pair vh yv leaf hu)
  exact mem_nb.mpr ⟨uh,fun q => n (by simp [q]),
    sole_edge vh yv leaf uh (fun q => n (by simp [q]))⟩

theorem four_misses (cl : L.card=3) (hx : x ∈ X) (cap : (nb E L x).card ≤ 1)
    (m : Mat E ((X ∪ L).erase x) 3) (yh : y ∈ H) (miss : co E x y) :
    4 ≤ (nb (co E) (X ∪ L) y).card := by
  by_contra bad
  let Z := X ∪ L
  let U := nb (co E) H y
  let W := nb (co E) Z y
  have lo := g.sparseH.2
  have hn := g.large
  have uh : U ⊆ H := nb_sub _ _ _
  have ub : U ⊆ B E y := nb_B _ _ _
  have wz : W ⊆ Z := nb_sub _ _ _
  have wb : W ⊆ B E y := nb_B _ _ _
  have d : Disjoint W U := Disjoint.mono wz uh g.cut.apart
  have xw : x ∈ W := mem_nb.mpr ⟨mem_union_left _ hx,symblue g.sym miss⟩
  have deg : (nb E H y).card+1 ≤ W.card := g.many_misses cl hx m yh miss
  have wc : W.card < 4 := Nat.lt_of_not_ge bad
  have cu : (nb E H y).card+U.card+1=H.card := by
    unfold U
    have := colour_sum g.irr yh
    omega
  have := (g.three_size cl).1
  have := g.sparse_min lo yh
  have to_x : W.erase x ⊆ nb E Z x := by
    intro w hw
    obtain ⟨wx,ww⟩ := mem_erase.mp hw
    refine mem_nb.mpr ⟨wz ww,?_⟩
    by_contra b
    exact exclude_two (g.noB y) (by omega) (wb xw) (wb ww) ⟨wx.symm,b⟩
      (spare lo uh (by omega) (by omega)) ub (disjoint_left.mp d xw) (disjoint_left.mp d ww)
  have edge : (nb E Z x).card ≤ 1 := (g.zdeg hx).trans_le cap
  have t := card_le_card to_x
  have cx := card_erase_add_one xw
  have leaf : (nb E H y).card ≤ 1 := by omega
  have join : Joined E W U := by
    intro w hw u hu
    by_contra b
    have ne : w ≠ u := fun q => disjoint_left.mp d (q ▸ hw) hu
    have := card_erase_add_one hu
    have sub := erase_subset u U
    exact exclude_two (g.noB y) (by omega) (wb hw) (ub hu) ⟨ne,b⟩
      (spare lo (Subset.trans sub uh) (by omega) (by omega)) (Subset.trans sub ub)
      (fun a => disjoint_left.mp d hw (sub a)) (notMem_erase _ _)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (W.erase x).card by omega)
  have ww := (mem_erase.mp hw).2
  have xw' := (mem_nb.mp (to_x hw)).2
  exact g.noR x (join_match (j:=1) (k:=3) g.irr (singleton_subset_iff.mpr (mem_R.mpr xw'))
    (toR (join x xw)) (join.weaken (singleton_subset_iff.mpr ww) Subset.rfl)
    (by simp) (by omega) (g.leaf_pairs cl yh leaf))

theorem no_three : L.card ≠ 3 := by
  intro cl
  obtain ⟨x,hx,leaf,m⟩ := g.witness cl
  have hn := g.large
  let Z := X ∪ L
  let k := (nb E L x).card+1
  let P := nb (co E) H x
  let Q := nb (co E) Z x
  have ph : P ⊆ H := nb_sub _ _ _
  have qz : Q ⊆ Z := nb_sub _ _ _
  have d : Disjoint P Q := Disjoint.mono ph qz g.cut.apart.symm
  have xz : x ∈ Z := mem_union_left _ hx
  have cq : Q.card+k=2*n := by
    have c := colour_sum g.irr xz
    have e := (g.three_size cl).2
    have a : (nb E Z x).card+1=k := congrArg (·+1) (g.zdeg hx)
    change Z.card = 2*n at e
    unfold Q
    omega
  have cz : Z.card = 2*n := (g.three_size cl).2
  have ck : k ≤ 2 := by unfold k; omega
  have p : Cross (co E) P Q k := by
    apply greedy d (g.endpoints_in_H cl hx leaf)
    intro y hy
    have a : 4 ≤ (nb (co E) Z y).card :=
      g.four_misses cl hx leaf m (ph hy) (mem_nb.mp hy).2
    have := degree_drop qz (co E) y
    omega
  have a : Mat (co E) (B E x) (n-k+k) := by
    apply cross_join d p (nb_B _ _ _) (nb_B _ _ _)
    intro W wq cw
    have hl : L ∩ W ⊆ nb (co E) L x := fun v hv =>
      mem_nb.mpr ⟨(mem_inter.mp hv).1,(mem_nb.mp (wq (mem_inter.mp hv).2)).2⟩
    have r := card_le_card hl
    have t := outside_sum E (disjoint_left.mp g.xL hx)
    have u : (nb E L x).card+1=k := rfl
    exact clique_budget g.ind g.xL (Subset.trans wq qz) (by omega)
      (fun _ h => g.light_degree h) (by omega) (by omega)
  rw [Nat.sub_add_cancel (show k ≤ n by omega)] at a
  exact g.noB x a
end Tight

namespace Four
variable (g : Four E n)
include g

theorem clique' (ind : Sep E X X) : X.card+4 ≤ 2*n := by
  by_contra bad
  have := g.first ind
  have := g.large
  obtain ⟨T,L,H,h⟩ := g.near (s:=3) ind (by omega) (by omega) (by omega)
  have t : Tight E n 3 X T L H := ⟨h,by decide,le_rfl,fun v => by have := g.floor' v; omega⟩
  exact t.rangeL.elim t.no_three t.no_last

theorem close : False := by
  have d : Data E n := ⟨g.sym,g.irr,g.large,g.order,g.red,g.blue,g.floor',
    fun _ h => g.clique' h,fun _ c lo => loose_low g.no_loose g.large c lo⟩
  exact d.finish g.no_loose
end Four

/-- Unconditional four-blade upper bound, with ordinary graph containment. -/
theorem four_upper (G : SimpleGraph V) (large : 6 ≤ n) (size : Fintype.card V = 4*n+1) :
    SimpleGraph.IsContained (WindmillAudit.windmill 4) G ∨
      SimpleGraph.IsContained (WindmillAudit.windmill n) Gᶜ := by
  by_contra bad
  have h : Frame G.Adj 4 n := ⟨fun {_ _} e => e.symm,fun v => G.loopless.irrefl v,large,size,
    fun m => bad (Or.inl ((WindmillAudit.graph_iff G).mpr m)),
    fun m => bad (Or.inr ((WindmillAudit.graph_iff Gᶜ).mpr m))⟩
  exact h.four.close
end
end FanShort.Switch

