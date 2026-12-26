import SwitchRow

/-! The blue common-neighbour count recognizes the small side without choosing a minimal deletion. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}


omit [Fintype V] in
theorem colour_sum (hi : Irr E) (zs : z ∈ S) :
    (nb E S z).card + (nb (co E) S z).card + 1 = S.card := by
  have eq : nb E S z ∪ nb (co E) S z = S.erase z := by
    ext u
    simp only [mem_union,mem_nb,co,mem_erase]
    have := hi z
    grind
  have d : Disjoint (nb E S z) (nb (co E) S z) := disjoint_left.mpr
    fun _ a b => (mem_nb.mp b).2.2 (mem_nb.mp a).2
  rw [← card_union_of_disjoint d,eq,card_erase_add_one zs]

theorem comm_nb (E : V → V → Prop) (x z : V) :
    common E x z = (nb E (R E x) z).card := by
  have eq : ng E x ∩ ng E z = nb E (R E x) z := by
    ext u
    simp [R,ng]
  exact congrArg card eq

omit [Fintype V] in
theorem insert_indep (c : Sep E U U) (hs : Sym E) (hi : Irr E)
    (m : ∀ u ∈ U, ¬ E l u) : Sep E (insert l U) (insert l U) := by
  intro u hu0 v hv0
  rcases mem_insert.mp hu0 with rfl|hu <;> rcases mem_insert.mp hv0 with rfl|hv
  · exact hi _
  · exact m _ hv
  · exact fun e => m _ hu (hs e)
  exact c _ hu _ hv

namespace Data
variable (h : Data E n)
include h

theorem uniq_last (q : Row E n x W U 0) (zw : z ∈ W) :
    (nb E (R E x) z).card ≤ 1 := by
  by_contra bad
  obtain ⟨l,hl,v,hv,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge bad)
  obtain ⟨lx,zl⟩ := mem_nb.mp hl
  obtain ⟨vx,zv⟩ := mem_nb.mp hv
  have lno : l ∉ B E x := fun g => (mem_B.mp g).2 (mem_R.mp lx)
  have vno : v ∉ B E x := fun g => (mem_B.mp g).2 (mem_R.mp vx)
  have lm := h.miss_side q zw zl lx
  have vm := h.miss_side q zw zv vx
  have lv : ¬ E l v := by
    intro e
    have sm (u : V) (ub : u ∈ B E x) : u ∉ ({l,v} : Finset V) := by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun g => lno (g ▸ ub),fun g => vno (g ▸ ub)⟩
    have a : nb E W z ⊆ R E z \ {l,v} :=
      fun u hu => mem_sdiff.mpr ⟨mem_R.mpr (mem_nb.mp hu).2,sm u (q.wb (mem_nb.mp hu).1)⟩
    have b : U ⊆ R E z \ {l,v} := fun u hu => mem_sdiff.mpr
      ⟨mem_R.mpr (q.cross z zw u hu),sm u (q.ub hu)⟩
    have := q.deg z zw
    have := q.big h
    exact h.nomat z ⟨l,mem_R.mpr zl,v,mem_R.mpr zv,ne,e,join_only (j:=3) h.irr a b
      (fun u hu => q.cross u (mem_nb.mp hu).1) (by omega) (by omega)⟩
  have ii : Sep E U U := fun a ha b hb e =>
    q.cost.top ⟨a,ha,b,hb,fun d => h.irr b (d ▸ e),e,True.intro⟩
  have j := insert_indep ii h.sym h.irr vm
  have iv : Sep E (insert l (insert v U)) (insert l (insert v U)) := by
    apply insert_indep j h.sym h.irr
    intro u hu
    rcases mem_insert.mp hu with rfl|u'
    · exact lv
    exact lm u u'
  have c := h.clique _ iv
  have lu : l ∉ U := fun e => lno (q.ub e)
  have vu : v ∉ U := fun e => vno (q.ub e)
  rw [card_insert_of_notMem (by simp [ne,lu]),card_insert_of_notMem vu] at c
  have := q.size
  omega

theorem internal (q : Row E n x W U k) (zw : z ∈ W) :
    (nb E (B E x) z).card+2 = 2*n+k := by
  have eq : nb E (B E x) z = nb E W z ∪ U := by
    ext u
    constructor
    · intro a
      obtain ⟨ub,e⟩ := mem_nb.mp a
      by_cases uw : u ∈ W
      · exact mem_union_left _ (mem_nb.mpr ⟨uw,e⟩)
      exact mem_union_right _ (Classical.byContradiction (fun g => h.not_deleted q zw e uw g ub))
    intro a
    rcases mem_union.mp a with uw|uu
    · exact nb_mono E q.wb z uw
    exact mem_nb.mpr ⟨q.ub uu,q.cross z zw u uu⟩
  have d : Disjoint (nb E W z) U :=
    disjoint_left.mpr fun _ a => disjoint_left.mp (q.dis h.irr) (mem_nb.mp a).1
  rw [eq,card_union_of_disjoint d]
  have := q.size
  have := q.deg z zw
  omega

theorem sum_red (xz : co E x z) :
    (nb E (R E x) z).card + (nb E (B E x) z).card = (R E z).card := by
  have d : Disjoint (nb E (R E x) z) (nb E (B E x) z) := disjoint_left.mpr fun _ h1 h2 =>
    (mem_B.mp (mem_nb.mp h2).1).2 (mem_R.mp (mem_nb.mp h1).1)
  have eq : nb E (R E x) z ∪ nb E (B E x) z = R E z := by
    ext v
    simp only [mem_union,mem_nb,mem_univ,co,true_and]
    have nx : ¬E z x := fun e => xz.2 (h.sym e)
    grind
  rw [← card_union_of_disjoint d,eq]

theorem signature (q : Row E n x W U k) (cx : (R E x).card+1=2*n) (zw : z ∈ W) :
    (R E z).card+1 = 2*n ∧ common (co E) x z+k = 2 ∧ (nb E (R E x) z).card+k = 1 := by
  have r := h.internal q zw
  have := h.degree x
  have := h.sum_red (mem_B.mp (q.wb zw))
  have := h.floor z
  have := colour_sum h.irr (q.wb zw)
  rw [comm_nb]
  change _ ∧ (nb (co E) (B E x) z).card+k = 2 ∧ _
  rcases q.type with ⟨rfl,_⟩|⟨rfl,_⟩
  · have a : nb E (R E x) z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨vx,e⟩ := mem_nb.mp hv
      exact h.first_row q cx z zw v vx e
    have := card_eq_zero.mpr a
    omega
  have := h.uniq_last q zw
  omega

theorem recognize (q : Row E n x W U k) (zb : z ∈ B E x)
    (small : common (co E) x z ≤ 2) : z ∈ W := by
  rw [comm_nb] at small
  change (nb (co E) (B E x) z).card ≤ 2 at small
  by_contra zw
  by_cases zu : z ∈ U
  · have := colour_sum h.irr zu
    have := exposed_deg h.irr q.cost zu
    have := card_le_card (nb_mono (co E) q.ub z)
    have := q.size
    have := h.large
    omega
  have sub : W ⊆ nb (co E) (B E x) z := by
    intro u uw
    refine mem_nb.mpr ⟨q.wb uw,fun e => zw (e.symm ▸ uw),?_⟩
    exact fun e => h.not_deleted q uw (h.sym e) zw zu zb
  have := card_le_card sub
  have := q.width
  omega

end Data
end
end FanShort.Switch

