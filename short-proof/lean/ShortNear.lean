import ShortBarrier

/-! Near-maximum blue cliques and the two opposite Hall rectangles. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


omit [DecidableEq V] [Fintype V] in
theorem Sep.blue (s : Sep E P Q) (d : Disjoint P Q) : Joined (co E) P Q :=
  fun _ xp _ yq => ⟨fun h => disjoint_left.mp d (h ▸ xp) yq,s _ xp _ yq⟩

omit [DecidableEq V] [Fintype V] in
theorem Joined.red (s : Sep (co E) P Q) (d : Disjoint P Q) : Joined E P Q :=
  fun _ xp _ yq => Classical.byContradiction fun h =>
    s _ xp _ yq ⟨fun q => disjoint_left.mp d (q ▸ xp) yq,h⟩

omit [Fintype V] in
theorem erase_side (e : Sep E X X) (hx : x ∈ X) :
    ∀ y ∈ X.erase x, co E x y :=
  fun _ h => ⟨(mem_erase.mp h).1.symm,e _ hx _ (mem_erase.mp h).2⟩

omit [Fintype V] in
theorem fill_clique (ind : Sep E X X) (d : Disjoint X W)
    (sub : P ⊆ X ∪ W) (c : P.card=2*k)
    (choices : ∀ w ∈ W ∩ P, (W ∩ P).card ≤ (nb (co E) (X ∩ P) w).card)
    (enough : (W ∩ P).card < k) : Mat (co E) P k := by
  have cp : (X ∩ P).card+(W ∩ P).card=P.card := by
    rw [← card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_left d),
      ← union_inter_distrib_right,inter_eq_right.mpr sub]
  have q := Disjoint.mono (show W ∩ P ⊆ W from inter_subset_left)
    (show X ∩ P ⊆ X from inter_subset_left) d.symm
  exact complete (ind_low ind) inter_subset_left (by omega) q
    (greedy q le_rfl choices) inter_subset_right inter_subset_right (by omega)

omit [Fintype V] in
theorem clique_budget (ind : Sep E X X) (d : Disjoint X W)
    (sub : P ⊆ X ∪ W) (c : P.card=2*k)
    (cap : ∀ w ∈ W, (nb E X w).card ≤ a)
    (room : 2*(W ∩ P).card+a ≤ P.card) (enough : (W ∩ P).card < k) :
    Mat (co E) P k := by
  apply fill_clique ind d sub c _ enough
  have cp : (X ∩ P).card+(W ∩ P).card=P.card := by
    rw [← card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_left d),
      ← union_inter_distrib_right,inter_eq_right.mpr sub]
  intro w hw
  have h := (mem_inter.mp hw).1
  have wx : w ∉ X ∩ P := fun u => disjoint_left.mp d (mem_inter.mp u).1 h
  have := outside_sum E wx
  have := (card_le_card (nb_mono E (show X ∩ P ⊆ X from inter_subset_left) w)).trans (cap w h)
  omega

structure Near (E : V → V → Prop) (m n s : ℕ) (X T L H : Finset V)
    extends Frame E m n where
  part : Parts X T
  size : X.card+s = 2*n
  ind : Sep E X X
  fit : s+2 ≤ n
  room : m+2*s+1 ≤ 2*n
  lt : L ⊆ T
  ht : H ⊆ T
  split : L ∪ H = T
  dis : Disjoint L H
  light : ∀ v ∈ L, (nb E X v).card < m
  heavy : ∀ v ∈ H, m ≤ (nb E X v).card

theorem Frame.near (h : Frame E m n) (ind : Sep E X X) (c : X.card+s=2*n)
    (a : s+2 ≤ n) (r : m+2*s+1 ≤ 2*n) :
    ∃ T L H, Near E m n s X T L H := by
  let T := univ \ X
  let L := T.filter fun v => (nb E X v).card < m
  let H := T \ L
  refine ⟨T,L,H,h,halves X,c,ind,a,r,filter_subset _ _,sdiff_subset,?_,?_,
    fun _ hv => (mem_filter.mp hv).2,?_⟩
  · exact union_sdiff_of_subset (filter_subset _ _)
  · exact disjoint_left.mpr fun _ h v => (mem_sdiff.mp v).2 h
  intro v hv
  exact Nat.le_of_not_gt fun b => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,b⟩)

namespace Near
variable (g : Near E m n s X T L H)
include g

theorem xL : Disjoint X L := Disjoint.mono Subset.rfl g.lt g.part.apart
theorem xH : Disjoint X H := Disjoint.mono Subset.rfl g.ht g.part.apart
theorem sides : L.card+H.card=T.card := by rw [← card_union_of_disjoint g.dis,g.split]
theorem ct : T.card=2*n+s+1 := by
  have := g.size
  have := g.part.count
  have := g.order
  omega

theorem cut : Parts (X ∪ L) H := by
  refine ⟨disjoint_union_left.mpr ⟨g.xH,g.dis⟩,?_⟩
  rw [union_assoc,g.split,g.part.cover]

theorem forbid_cross (hx : x ∈ X) (dt : D ⊆ T) (blue : D ⊆ B E x) :
    ¬ Cross (co E) D (X.erase x) (s+1) := by
  intro p
  have := g.size
  have := g.fit
  have := card_erase_add_one hx
  exact g.noB x (complete (ind_low g.ind) (erase_subset x X) (by omega)
    (Disjoint.mono dt (erase_subset _ _) g.part.apart.symm) p blue
    (toB (erase_side g.ind hx)) (by omega))

theorem missL (hx : x ∈ X) : (nb (co E) L x).card ≤ s := by
  by_contra bad
  have lt := Subset.trans (nb_sub (co E) L x) g.lt
  apply g.forbid_cross hx lt (nb_B _ _ _)
  apply greedy (Disjoint.mono lt (erase_subset _ _) g.part.apart.symm) (by omega)
  intro w hw
  have := g.light w (nb_sub (co E) L x hw)
  have := outside_sum E (g.part.flip.other (lt hw))
  have := nb_erase (co E) X w x
  have := g.size
  have := g.room
  omega

theorem limit : L.card*(X.card+1-m) ≤ X.card*s := by
  apply double_count (symblue g.sym) _ (fun _ hx => g.missL hx)
  intro y hy
  have := g.light y hy
  have := outside_sum E (g.part.flip.other (g.lt hy))
  omega

theorem reverse_rectangle (ax : A ⊆ X) (dt : D ⊆ T) (blue : Sep E A D)
    (xa : x ∈ A) (cd : s+1 ≤ D.card) :
    ∃ U ⊆ D, ∃ W ⊆ X, Joined E U W ∧
      A.card+D.card ≤ U.card+s+1 ∧ X.card ≤ W.card+s+1 := by
  have sep := blue.blue (Disjoint.mono ax dt g.part.apart)
  have hx := ax xa
  have dis := Disjoint.mono dt (erase_subset x X) g.part.apart.symm
  obtain ⟨U,ud,W,wx,e,c⟩ := rectangle dis cd
    (g.forbid_cross hx dt (toB (sep x xa)))
  have uc := card_le_card ud
  have wc := card_le_card wx
  have := card_erase_add_one hx
  have red := Joined.red e (Disjoint.mono ud wx dis)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  have sub := Subset.trans wx (erase_subset x X)
  have d : Disjoint A W := disjoint_left.mpr fun v hv vt =>
    blue v hv u (ud hu) (g.sym (red u hu v vt))
  have j := card_le_card (union_subset ax sub)
  rw [card_union_of_disjoint d] at j
  exact ⟨U,ud,W,sub,red,by omega,by omega⟩
end Near
end
end FanShort.Switch

