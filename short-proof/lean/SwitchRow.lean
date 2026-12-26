import SwitchTrim

/-! Neighbourhoods of the vertices in the small blue components. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}


namespace Row
variable (q : Row E n x W U k)
include q

theorem width : 3 ≤ W.card := by have := q.type; omega
theorem limit : k ≤ 1 := by have := q.type; omega
theorem big (h : Data E n) : 7 ≤ U.card := by have := h.large; have := q.size; omega
theorem dis (hi : Irr E) : Disjoint W U := q.cross.apart hi

theorem full (h : Data E n) : ∃ I ⊆ U, Sep E I I ∧ I.card+5=2*n := by
  obtain ⟨I,iu,c,r⟩ := LocalDegree.unused
    (maximum q.cost (card_pos.mp (show 0 < U.card by have := q.big h; omega)))
  have := q.size
  exact ⟨I,iu,free_missing h.irr r iu q.cost.top,by omega⟩
end Row

namespace Data
variable (h : Data E n)
include h

/-- A set P complete to U already accounts for three disjoint pairs
in the centre's neighbourhood, even if a prescribed u in U is reserved. -/
theorem blocked (pz : P ⊆ R E z) (uz : U ⊆ R E z) (j : Joined E P U)
    (e : Exposable E U k) (cost : P.card+k=3) (sz : 7 ≤ U.card)
    (zl : E z l) (lp : l ∉ P) (lu : l ∉ U) : ∀ u ∈ U, ¬ E l u := by
  intro u hu el
  have a : P ⊆ R E z \ {l,u} := by
    intro y hy
    have yu : y ≠ u := fun t => disjoint_left.mp (j.apart h.irr) hy (t.symm ▸ hu)
    have yl : y ≠ l := fun t => lp (t ▸ hy)
    exact mem_sdiff.mpr ⟨pz hy,by simp [yu,yl]⟩
  have b : U.erase u ⊆ R E z \ {l,u} := by
    intro y hy
    obtain ⟨yu,hy⟩ := mem_erase.mp hy
    have yl : y ≠ l := fun t => lu (t ▸ hy)
    exact mem_sdiff.mpr ⟨uz hy,by simp [yu,yl]⟩
  have ab : Joined E P (U.erase u) := fun y y' v v' => j y y' v (mem_erase.mp v').2
  have := card_erase_add_one hu
  have m := join_match (j:=P.card) h.irr a b ab le_rfl (by omega) (e.avoid u hu)
  rw [show k+P.card = 3 by omega] at m
  exact h.nomat z ⟨l,mem_R.mpr zl,u,uz hu,fun eq => lu (eq.symm ▸ hu),el,m⟩

theorem extra_miss (q : Row E n x W U k) (zw : z ∈ W) (zl : E z l)
    (lw : l ∉ W) (lu : l ∉ U) : ∀ u ∈ U, ¬ E l u :=
  h.blocked (nb_mono E (subset_univ W) z)
    (show U ⊆ R E z from fun u hu => mem_R.mpr (q.cross z zw u hu))
    (fun v hv => q.cross v (mem_nb.mp hv).1) q.cost (q.deg z zw) (q.big h)
    zl (fun e => lw (mem_nb.mp e).1) lu

theorem not_deleted (q : Row E n x W U k) (zw : z ∈ W) (zl : E z l)
    (lw : l ∉ W) (lu : l ∉ U) : l ∉ B E x := by
  intro lb
  obtain ⟨I,iu,c,ci⟩ := q.full h
  have sep := h.extra_miss q zw zl lw lu
  have i : Sep E (insert l I) (insert l I) := by
    intro u hu0 v hv0
    rcases mem_insert.mp hu0 with rfl|hu <;> rcases mem_insert.mp hv0 with rfl|hv
    · exact h.irr _
    · exact sep _ (iu hv)
    · exact fun e => sep _ (iu hu) (h.sym e)
    exact c _ hu _ hv
  have sub := insert_subset lb (Subset.trans iu q.ub)
  have b := h.inside_bound (x:=x) (U:=B E x) Subset.rfl sub i
  rw [card_insert_of_notMem (show l ∉ I from fun e => lu (iu e))] at b
  omega

theorem miss_side (q : Row E n x W U k) (zw : z ∈ W) (zl : E z l)
    (lx : l ∈ R E x) : ∀ u ∈ U, ¬ E l u := by
  have lb : l ∉ B E x := fun a => (mem_B.mp a).2 (mem_R.mp lx)
  exact h.extra_miss q zw zl (fun a => lb (q.wb a)) (fun a => lb (q.ub a))

theorem unique_first (q : Row E n x W U 1) (lx : l ∈ R E x) (vx : v ∈ R E x)
    (lm : ∀ u ∈ U, ¬ E l u) (vm : ∀ u ∈ U, ¬ E v u) : l=v := by
  by_contra ne
  have xn (u) (hu : u ∈ U) : co E x u := mem_B.mp (q.ub hu)
  have lv : x ≠ l := fun eq => h.irr _ (eq ▸ mem_R.mp lx)
  have xv : x ≠ v := fun eq => h.irr _ (eq ▸ mem_R.mp vx)
  have dis : Disjoint U {x,l,v} := by
    apply disjoint_left.mpr
    intro u hu h'
    have xu := xn u hu
    simp only [mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl|rfl
    · exact xu.1 rfl
    · exact xu.2 (mem_R.mp lx)
    exact xu.2 (mem_R.mp vx)
  have sep : Sep E {x,l,v} U := by
    intro a ha u hu
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact (xn u hu).2
    · exact lm u hu
    exact vm u hu
  have c : ({x,l,v} : Finset V).card=3 := by simp [lv,xv,ne]
  have := q.size
  have := support_le h.sym h.irr q.cost
  have := h.large
  exact h.forbid dis (sep.flip h.sym) (by omega) (by omega)
    (support_low h.irr (by omega) h.sym) (by omega)

theorem first_row (q : Row E n x W U 1) (cx : (R E x).card+1=2*n) :
    Sep E W (R E x) := by
  intro z zw l lx zl
  have miss := h.miss_side q zw zl lx
  let T := (R E x).erase l
  have ts : T ⊆ R E x := erase_subset _ _
  have ct : T.card+2=2*n := by
    have a : T.card+1=(R E x).card := card_erase_add_one lx
    omega
  have sep : Sep E W T := by
    intro a aw v vt av
    have vm := h.miss_side q aw av (ts vt)
    exact (mem_erase.mp vt).1 (h.unique_first q (ts vt) lx vm miss)
  have dis : Disjoint W T := disjoint_left.mpr fun _ aw at' =>
    (mem_B.mp (q.wb aw)).2 (mem_R.mp (ts at'))
  have tb : T ⊆ B E z := fun u ut =>
    mem_B.mpr ⟨fun e => disjoint_left.mp dis zw (e.symm ▸ ut),sep z zw u ut⟩
  have sub : R E l ⊆ insert x ((B E x \ U) ∪ nb E T l) := by
    intro v vl
    have lv := mem_R.mp vl
    by_cases vx : v = x
    · exact mem_insert.mpr (Or.inl vx)
    apply mem_insert_of_mem
    by_cases xv : E x v
    · have d : v ≠ l := fun e => h.irr _ (e ▸ lv)
      exact mem_union_right _ (mem_nb.mpr ⟨mem_erase.mpr ⟨d,mem_R.mpr xv⟩,lv⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_B.mpr ⟨Ne.symm vx,xv⟩,fun u => miss v u lv⟩)
  have b := h.degree x
  have := q.size
  have := card_sdiff_add_card_eq_card q.ub
  have rich := h.many_left sub (by omega)
  obtain ⟨P,pt,pz,pc⟩ := h.trim ct tb ts lx (notMem_erase _ _) rich
  have := h.large
  have := q.type
  have pd : Disjoint P W := disjoint_left.mpr fun _ a w => disjoint_left.mp dis w (pt a)
  have pa : Sep E P W := fun u hu v hv e => sep v hv u (pt hu) (h.sym e)
  exact h.forbid pd pa (by omega) (by omega) (support_low h.irr pc h.sym) (by omega)

end Data
end
end FanShort.Switch

