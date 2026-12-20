import SevFloor
import NearSix
import CorePeel
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s X L Y Z P Q I : Finset V} {x y z : V}
namespace SevenLeaf
open Witness

theorem cover_match {k : ℕ} (hs : Sym E) (sep : Disjoint P Q)
    (ps : P ⊆ s) (qs : Q ⊆ s) (cp : 3*k ≤ P.card+2)
    (deg : ∀ y ∈ Q, (nb E P y).card ≤ 3)
    (cover : ∀ x ∈ P, ∃ y ∈ Q, E x y) : Mat E s k := by
  induction k generalizing s P Q with
  | zero => trivial
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨y,hy,e⟩ := cover _ hx
    have ne : x ≠ y := by intro h; exact disjoint_left.mp sep hx (h.symm ▸ hy)
    refine ⟨x,ps hx,y,qs hy,ne,e,?_⟩
    apply ih (P:=P \ nb E P y) (Q:=Q.erase y)
      (Disjoint.mono sdiff_subset (erase_subset _ _) sep)
    · intro u hu
      obtain ⟨hu,off⟩ := mem_sdiff.mp hu
      have ux : u ≠ x := by intro h; subst u; exact off (mem_nb.mpr ⟨hu,hs e⟩)
      have uy : u ≠ y := by intro h; subst u; exact disjoint_left.mp sep hu hy
      exact mem_sdiff.mpr ⟨ps hu,by simp [ux,uy]⟩
    · intro v hv
      obtain ⟨vy,hv⟩ := mem_erase.mp hv
      have vx : v ≠ x := by intro h; subst v; exact disjoint_left.mp sep hx hv
      exact mem_sdiff.mpr ⟨qs hv,by simp [vx,vy]⟩
    · have t := le_card_sdiff (nb E P y) P
      have := deg _ hy
      omega
    · exact fun b hb => le_trans (card_le_card (nb_mono E sdiff_subset b))
        (deg _ (mem_erase.mp hb).2)
    · intro u hu
      obtain ⟨hu,off⟩ := mem_sdiff.mp hu
      obtain ⟨v,hv,f⟩ := cover _ hu
      exact ⟨v,mem_erase.mpr ⟨by intro h; subst v; exact off (mem_nb.mpr ⟨hu,hs f⟩),hv⟩,f⟩

structure Board (E : V → V → Prop) (s X L : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 29
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 7
  deg : ∀ u ∈ s, 13 ≤ (nb E s u).card
  xs : X ⊆ s
  xc : X.card = 10
  cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b
  ls : L ⊆ s \ X
  lc : L.card = 5
  nt : ∀ a ∈ L, (nb E X a).card ≤ 3

namespace Board
variable (g : Board E s X L)
include g

theorem sep : Disjoint X L :=
  disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (g.ls h')).2 h)

theorem cover (hx : x ∈ X) : ∃ a ∈ L, E x a := by
  by_contra bad
  have sub : L ⊆ nb (co E) s x := by
    intro v hv
    obtain ⟨vs,nx⟩ := mem_sdiff.mp (g.ls hv)
    exact mem_nb.mpr ⟨vs,fun e => nx (e ▸ hx),fun e => bad ⟨v,hv,e⟩⟩
  have sq : X.erase x ⊆ nb (co E) s x := by
    intro u hu
    obtain ⟨ne,hu⟩ := mem_erase.mp hu
    exact mem_nb.mpr ⟨g.xs hu,ne.symm,g.cl x hx u hu⟩
  apply g.blue
  refine ⟨x,g.xs hx,blue_mixed_match (m:=1) (r:=2) (k:=5) sub sq
    (Disjoint.mono_right (erase_subset _ _) g.sep.symm) (by decide)
    (by rw [card_erase_of_mem hx,g.xc]) ?_ g.lc.ge ?_⟩
  · intro v hv
    have nil : nb E (X.erase x) v = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      exact g.cl v (mem_erase.mp hv).2 w (mem_erase.mp (mem_nb.mp hw).1).2 (mem_nb.mp hw).2
    simp [nil]
  · intro v hv
    have c := loss (E:=E) (show v ∉ X.erase x from fun h =>
      (mem_sdiff.mp (g.ls hv)).2 (mem_erase.mp h).2)
    rw [card_erase_of_mem hx,g.xc] at c
    have d := le_trans (card_le_card (nb_mono E (erase_subset x X) v)) (g.nt v hv)
    omega

theorem leaves : 5 ≤ (X.filter (fun x => (nb E L x).card = 1)).card := by
  have t : (∑ a ∈ L, (nb E X a).card) ≤ L.card * 3 := by
    rw [← sum_const_nat (s:=L) (m:=3) (f:=fun _ => 3) (by intros; rfl)]
    exact sum_le_sum g.nt
  rw [degree_switch g.sym,g.lc] at t
  have w : X.card * 2 ≤ ∑ u ∈ X,
      ((nb E L u).card + if (nb E L u).card = 1 then 1 else 0) := by
    rw [← sum_const_nat (s:=X) (f:=fun _ => 2) (m:=2) (by intros; rfl)]
    apply sum_le_sum
    intro u hu
    obtain ⟨a,ha,e⟩ := g.cover hu
    have := card_pos.mpr (show (nb E L u).Nonempty from ⟨a,mem_nb.mpr ⟨ha,e⟩⟩)
    split <;> omega
  rw [sum_add_distrib,sum_ind X (fun u => (nb E L u).card=1),g.xc] at w
  omega

theorem miss {w : V} (hx : x ∈ X) (hw : w ∈ L) (unique : nb E L x = {w})
    (hz : z ∈ s \ (X ∪ L)) (bad : ¬ E x z) :
    X.erase x ∪ L.erase w ⊆ nb E s z := by
  let D := X.erase x ∪ L.erase w
  have lc := g.lc
  have sep := Disjoint.mono (erase_subset x X) (erase_subset w L) g.sep
  have dc : D.card = 13 := by
    unfold D
    rw [card_union_of_disjoint sep,card_erase_of_mem hx,card_erase_of_mem hw,g.xc,lc]
  have ds : D ⊆ X ∪ L := union_subset_union (erase_subset _ _) (erase_subset _ _)
  have ws : X ∪ L ⊆ s := union_subset g.xs (Subset.trans g.ls sdiff_subset)
  have off (u) (hu : u ∈ D) : z ≠ u := fun e => (mem_sdiff.mp hz).2 (e.symm ▸ ds hu)
  have xb : D ⊆ nb (co E) s x := by
    intro u hu
    refine mem_nb.mpr ⟨ws (ds hu),?_⟩
    rcases mem_union.mp hu with h|h
    · exact ⟨(mem_erase.mp h).1.symm,g.cl x hx u (mem_erase.mp h).2⟩
    obtain ⟨ne,h⟩ := mem_erase.mp h
    refine ⟨fun e => disjoint_left.mp g.sep hx (e.symm ▸ h),?_⟩
    intro e
    have f := mem_nb.mpr (show u ∈ L ∧ E x u from ⟨h,e⟩)
    rw [unique,mem_singleton] at f
    exact ne f
  intro b hb
  refine mem_nb.mpr ⟨ws (ds hb),?_⟩
  by_contra no
  have xz : co E x z := ⟨fun e => (mem_sdiff.mp hz).2 (e ▸ mem_union_left L hx),bad⟩
  apply g.blue
  refine ⟨x,g.xs hx,z,mem_nb.mpr ⟨(mem_sdiff.mp hz).1,xz⟩,b,xb hb,off b hb,⟨off b hb,no⟩,
    ?_⟩
  let A := (L.erase w).erase b
  let B := (X.erase x).erase b
  have da : A ⊆ D := Subset.trans (erase_subset _ _) subset_union_right
  have db : B ⊆ D := Subset.trans (erase_subset _ _) subset_union_left
  have left : A.card ≤ 4 := by
    have v := card_le_card (erase_subset b (L.erase w))
    rw [card_erase_of_mem hw] at v
    unfold A
    omega
  have eq : D.erase b = B ∪ A := by
    ext i
    simp only [D,B,A,mem_erase,mem_union]
    grind
  have sum : B.card + A.card = 12 := by
    rw [← card_union_of_disjoint (Disjoint.mono (erase_subset _ _) (erase_subset _ _) sep),
      ← eq,card_erase_of_mem hb,dc]
  have al : A ⊆ L := Subset.trans (erase_subset _ _) (erase_subset _ _)
  have bx : B ⊆ X := Subset.trans (erase_subset _ _) (erase_subset _ _)
  have rest : D.erase b ⊆ nb (co E) s x \ {z,b} := by
    intro v hv
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    exact mem_sdiff.mpr ⟨xb hv,by simp [ne,(off v hv).symm]⟩
  have inc : B ∪ A ⊆ nb (co E) s x \ {z,b} := eq ▸ rest
  have sb : B ⊆ nb (co E) s x \ {z,b} := Subset.trans subset_union_left inc
  have sa : A ⊆ nb (co E) s x \ {z,b} := Subset.trans subset_union_right inc
  change Mat (co E) (nb (co E) s x \ {z,b}) 6
  rw [← Nat.sub_add_cancel (show A.card ≤ 6 by omega)]
  refine blue_mixed_match (m:=1) (r:=6-A.card) (k:=A.card) sa sb
    (Disjoint.mono al bx g.sep.symm) (by omega) (by omega) ?_ (le_refl _) ?_
  · intro v hv
    have nil : nb E B v = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      exact g.cl v (bx hv) u (bx (mem_nb.mp hu).1) (mem_nb.mp hu).2
    simp [nil]
  · intro v hv
    have l := loss (E:=E) (show v ∉ B from fun h => disjoint_left.mp g.sep (bx h) (al hv))
    have d := le_trans (card_le_card (nb_mono E bx v)) (g.nt _ (al hv))
    omega

noncomputable def tips (E : V → V → Prop) (X L : Finset V) :=
  X.filter (fun x => (nb E L x).card = 1)

theorem close (hz : z ∈ s \ (X ∪ L)) : (nb (co E) (tips E X L) z).card ≤ 1 := by
  let J := tips E X L
  have jx : J ⊆ X := filter_subset _ _
  apply card_le_one.mpr
  intro a ha b hb
  by_contra ne
  obtain ⟨ha,_,na⟩ := mem_nb.mp ha
  obtain ⟨hb,_,nb'⟩ := mem_nb.mp hb
  obtain ⟨w,eq⟩ := card_eq_one.mp (mem_filter.mp ha).2
  have hw := (mem_nb.mp (show w ∈ nb E L a by simp [eq])).1
  have f := g.miss (jx ha) hw eq hz (fun e => na (g.sym e))
  exact nb' (mem_nb.mp (f (mem_union_left _ (mem_erase.mpr ⟨Ne.symm ne,jx hb⟩)))).2

/-- A point missing a leaf must also miss its parent if the parent
    has a second neighbour in X. -/
theorem miss_parent {w : V} (hx : x ∈ X) (hw : w ∈ L) (unique : nb E L x = {w})
    (hz : z ∈ s \ (X ∪ L)) (bad : ¬ E x z) (many : 2 ≤ (nb E X w).card) :
    ¬ E w z := by
  intro e
  obtain ⟨b,hb,bx⟩ := exists_mem_ne many x
  have hbx := (mem_nb.mp hb).1
  have sub := g.miss hx hw unique hz bad
  let A := X \ nb E X w
  have ax : A ⊆ X := sdiff_subset
  have n : 7 ≤ A.card := by
    have p := g.nt w hw
    have r := le_card_sdiff (nb E X w) X
    have xc := g.xc
    unfold A; omega
  have xw : x ∈ nb E X w :=
    mem_nb.mpr ⟨hx,g.sym (mem_nb.mp (show w ∈ nb E L x by simp [unique])).2⟩
  have zb := sub (mem_union_left _ (mem_erase.mpr ⟨bx,hbx⟩))
  have wz : w ∈ nb E s z :=
    mem_nb.mpr ⟨(mem_sdiff.mp (g.ls hw)).1,g.sym e⟩
  have wb : w ≠ b := fun h => disjoint_left.mp g.sep hbx (h ▸ hw)
  apply g.red
  refine ⟨z,(mem_sdiff.mp hz).1,w,wz,b,zb,wb,(mem_nb.mp hb).2,?_⟩
  apply cover_match (k:=3) g.sym (Disjoint.mono ax (erase_subset w L) g.sep)
  · intro u hu
    have up : u ∈ X.erase x := mem_erase.mpr ⟨by intro h; subst u; exact (mem_sdiff.mp hu).2 xw,ax hu⟩
    have uw : u ≠ w := fun h => disjoint_left.mp g.sep (ax hu) (h.symm ▸ hw)
    have ub : u ≠ b := by intro h; subst u; exact (mem_sdiff.mp hu).2 hb
    exact mem_sdiff.mpr ⟨sub (mem_union_left _ up),by simp [uw,ub]⟩
  · intro v hv
    have vb : v ≠ b := fun h => disjoint_left.mp g.sep hbx (h ▸ (mem_erase.mp hv).2)
    exact mem_sdiff.mpr ⟨sub (mem_union_right _ hv),by simp [(mem_erase.mp hv).1,vb]⟩
  · omega
  · intro u hu
    exact le_trans (card_le_card (nb_mono _ ax u)) (g.nt u (mem_erase.mp hu).2)
  · intro u hu
    obtain ⟨v,hv,f⟩ := g.cover (ax hu)
    refine ⟨v,mem_erase.mpr ⟨?_,hv⟩,f⟩
    intro ve
    subst v
    exact (mem_sdiff.mp hu).2 (mem_nb.mpr ⟨ax hu,g.sym f⟩)

/-- At least seven X vertices have a red neighbour other than w.
    If the bound is tight, the three others are all leaves with parent w. -/
theorem extra {w v : V} (_hx : x ∈ X) (hw : w ∈ L) (unique : nb E L x = {w})
    (hv : v ∈ s \ (X ∪ L)) :
    ∃ u ∈ X.erase x, E v u ∧ Mat E ((X.erase x ∪ L.erase w).erase u) 3 := by
  let P := X.filter (fun a => ∃ b ∈ L.erase w, E a b)
  have px : P ⊆ X := filter_subset _ _
  have xp : x ∉ P := by
    intro h
    obtain ⟨b,hb,e⟩ := (mem_filter.mp h).2
    have ub : b ∈ nb E L x := mem_nb.mpr ⟨(mem_erase.mp hb).2,e⟩
    rw [unique,mem_singleton] at ub
    exact (mem_erase.mp hb).1 ub
  have rest : X \ P ⊆ nb E X w := by
    intro a ha
    obtain ⟨ha,np⟩ := mem_sdiff.mp ha
    obtain ⟨b,hb,e⟩ := g.cover ha
    by_cases eq : b = w
    · subst b
      exact mem_nb.mpr ⟨ha,g.sym e⟩
    exact False.elim (np (mem_filter.mpr ⟨ha,b,mem_erase.mpr ⟨eq,hb⟩,e⟩))
  have uncovered : X \ P ⊆ tips E X L := by
    intro a ha
    have nbx := rest ha
    obtain ⟨ha,np⟩ := mem_sdiff.mp ha
    have eq : nb E L a = {w} := by
      apply Subset.antisymm
      · intro b hb
        obtain ⟨hb,e⟩ := mem_nb.mp hb
        apply mem_singleton.mpr
        by_contra bw
        exact np (mem_filter.mpr ⟨ha,b,mem_erase.mpr ⟨bw,hb⟩,e⟩)
      exact singleton_subset_iff.mpr (mem_nb.mpr ⟨hw,g.sym (mem_nb.mp nbx).2⟩)
    exact mem_filter.mpr ⟨ha,by rw [eq,card_singleton]⟩
  have c := le_trans (card_le_card rest) (g.nt w hw)
  have q := card_sdiff_add_card_eq_card px
  have sz := g.xc
  have near (Q : Finset V) (qj : Q ⊆ tips E X L) (cq : 3 ≤ Q.card) :
      ∃ u ∈ Q, u ≠ x ∧ E v u := by
    obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert x (nb (co E) (tips E X L) v)).card < Q.card by
        have t := card_insert_le x (nb (co E) (tips E X L) v)
        have := g.close hv
        omega)
    refine ⟨a,ha,fun e => na (mem_insert.mpr (.inl e)),?_⟩
    have ax := (mem_filter.mp (qj ha)).1
    have va : v ≠ a := fun e => (mem_sdiff.mp hv).2 (e.symm ▸ mem_union_left L ax)
    by_contra no
    exact na (mem_insert_of_mem (mem_nb.mpr ⟨qj ha,va,no⟩))
  obtain ⟨u,hu,e,cp⟩ : ∃ u ∈ X.erase x, E v u ∧ 7 ≤ (P.erase u).card := by
    by_cases large : 8 ≤ P.card
    · obtain ⟨u,hu,ux,vu⟩ := near (tips E X L) (Subset.refl _) (le_trans (by decide) g.leaves)
      exact ⟨u,mem_erase.mpr ⟨ux,(mem_filter.mp hu).1⟩,vu,
        by by_cases k : u ∈ P
           · rw [card_erase_of_mem k]; omega
           rw [erase_eq_of_notMem k]; omega⟩
    obtain ⟨u,hu,ux,vu⟩ := near (X \ P) uncovered (by omega)
    exact ⟨u,mem_erase.mpr ⟨ux,(mem_sdiff.mp hu).1⟩,vu,by rw [erase_eq_of_notMem (mem_sdiff.mp hu).2]; omega⟩
  have sx := Subset.trans (erase_subset u P) px
  refine ⟨u,hu,e,cover_match g.sym (Disjoint.mono sx (erase_subset w L) g.sep) ?_ ?_ (by omega) ?_ ?_⟩
  · intro a ha
    have ne : a ≠ x := by intro h; subst a; exact xp (mem_erase.mp ha).2
    exact mem_erase.mpr ⟨(mem_erase.mp ha).1,mem_union_left _ (mem_erase.mpr ⟨ne,sx ha⟩)⟩
  · intro b hb
    have bu : b ≠ u := fun h => disjoint_left.mp g.sep (mem_erase.mp hu).2 (h ▸ (mem_erase.mp hb).2)
    exact mem_erase.mpr ⟨bu,mem_union_right _ hb⟩
  · intro a ha
    exact le_trans (card_le_card (nb_mono _ sx a)) (g.nt a (mem_erase.mp ha).2)
  · exact fun _ h => (mem_filter.mp (mem_erase.mp h).2).2

theorem see_active (hx : x ∈ tips E X L) (hz : z ∈ active E (s \ (X ∪ L))) : E x z := by
  by_contra bad
  obtain ⟨hx,ux⟩ := mem_filter.mp hx
  obtain ⟨w,eq⟩ := card_eq_one.mp ux
  have hw := (mem_nb.mp (show w ∈ nb E L x by simp [eq])).1
  obtain ⟨hz,a⟩ := mem_active.mp hz
  obtain ⟨v,hv⟩ := card_pos.mp a
  obtain ⟨hv,e⟩ := mem_nb.mp hv
  have d := g.miss hx hw eq hz bad
  obtain ⟨u,hu,f,m⟩ := g.extra hx hw eq hv
  have vu : v ≠ u := fun h => (mem_sdiff.mp hv).2 (h.symm ▸ mem_union_left L (mem_erase.mp hu).2)
  apply g.red
  refine ⟨z,(mem_sdiff.mp hz).1,v,mem_nb.mpr ⟨(mem_sdiff.mp hv).1,e⟩,
    u,d (mem_union_left _ hu),vu,f,mat_mono m ?_⟩
  intro t ht
  obtain ⟨tu,ht⟩ := mem_erase.mp ht
  have tw : t ∈ X ∪ L := union_subset_union (erase_subset _ _) (erase_subset _ _) ht
  have tv : t ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ tw)
  exact mem_sdiff.mpr ⟨d ht,by simp [tu,tv]⟩

theorem low (hz : z ∈ s \ (X ∪ L)) : (nb E (s \ (X ∪ L)) z).card < 4 := by
  let W := X ∪ L
  let Z := s \ W
  let J := tips E X L
  have jx : J ⊆ X := filter_subset _ _
  have jw : J ⊆ W := Subset.trans jx subset_union_left
  have js := Subset.trans jx g.xs
  by_contra bad
  have big : 4 ≤ (nb E Z z).card := Nat.le_of_not_lt bad
  have za : z ∈ active E Z := mem_active.mpr ⟨hz,by omega⟩
  have jn : J ⊆ nb E s z := fun _ h => mem_nb.mpr ⟨js h,g.sym (g.see_active h za)⟩
  have sep : Disjoint (nb E Z z) J := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (mem_nb.mp h).1).2 (jw h')
  apply g.red
  refine ⟨z,(mem_sdiff.mp hz).1,across (nb_mono E (show Z ⊆ s from sdiff_subset) z) jn sep big ?_⟩
  intro v hv
  obtain ⟨vz,e⟩ := mem_nb.mp hv
  have va : v ∈ active E Z := mem_active.mpr
    ⟨vz,card_pos.mpr ⟨z,mem_nb.mpr ⟨hz,g.sym e⟩⟩⟩
  have sub : J ⊆ nb E J v := fun _ h => mem_nb.mpr ⟨h,g.sym (g.see_active h va)⟩
  exact le_trans (le_trans (by decide : 4 ≤ 5) g.leaves) (card_le_card sub)

theorem many (hx : x ∈ X) {w : V} (hw : w ∈ L) (eq : nb E L x = {w}) :
    6 ≤ (nb E (s \ (X ∪ L)) x ∩ nb E (s \ (X ∪ L)) w).card := by
  let W := X ∪ L
  let Z := s \ W
  have ws : W ⊆ s := union_subset g.xs (Subset.trans g.ls sdiff_subset)
  have cw : W.card = 15 := by unfold W; rw [card_union_of_disjoint g.sep,g.xc,g.lc]
  have cz : Z.card = 14 := by unfold Z; rw [card_sdiff_of_subset ws,g.size,cw]
  have sub : nb E W w ⊆ nb E X w ∪ L.erase w := by
    intro a ha
    obtain ⟨ha,f⟩ := mem_nb.mp ha
    rcases mem_union.mp ha with h|h
    · exact mem_union_left _ (mem_nb.mpr ⟨h,f⟩)
    exact mem_union_right _ (mem_erase.mpr ⟨by intro p; subst a; exact g.irr w f,h⟩)
  have t := le_trans (card_le_card sub) (card_union_le _ _)
  rw [card_erase_of_mem hw,g.lc] at t
  have d := g.nt w hw
  have p := outside_count E s W w
  have q := g.deg w (mem_sdiff.mp (g.ls hw)).1
  change (nb E s w).card ≤ (nb E Z w).card + (nb E W w).card at p
  change 6 ≤ (nb E Z x ∩ nb E Z w).card
  by_cases large : 2 ≤ (nb E X w).card
  · have incl : nb E Z w ⊆ nb E Z x ∩ nb E Z w := by
      intro v hv
      obtain ⟨vz,e⟩ := mem_nb.mp hv
      refine mem_inter.mpr ⟨mem_nb.mpr ⟨vz,?_⟩,mem_nb.mpr ⟨vz,e⟩⟩
      by_contra bad
      exact g.miss_parent hx hw eq vz bad large e
    exact le_trans (by omega : 6 ≤ (nb E Z w).card) (card_le_card incl)
  have few : nb E W x ⊆ nb E L x := by
    intro b hb
    obtain ⟨hb,e⟩ := mem_nb.mp hb
    exact mem_nb.mpr ⟨(mem_union.mp hb).resolve_left (fun h => g.cl x hx b h e),e⟩
  have c := card_le_card few
  rw [eq,card_singleton] at c
  have h := g.deg x (g.xs hx)
  have o : (nb E s x).card ≤ (nb E Z x).card + (nb E W x).card := outside_count E s W x
  have est := inter_est (nb_sub E Z x) (nb_sub E Z w)
  omega

theorem support (hx : x ∈ tips E X L) {w : V} (hw : w ∈ L) (eq : nb E L x = {w})
    {T : Finset V} (tz : T ⊆ s \ (X ∪ L)) (ct : T.card = 6) (mt : Mat E T 3) :
    nb E (s \ (X ∪ L)) x ∩ nb E (s \ (X ∪ L)) w = T := by
  have xX := (mem_filter.mp hx).1
  apply eq_of_subset_of_card_le _ (le_trans (by omega : T.card ≤ 6) (g.many xX hw eq))
  intro v hv
  by_contra vt
  obtain ⟨vx,vw⟩ := mem_inter.mp hv
  have vs := (mem_sdiff.mp (mem_nb.mp vx).1).1
  have wv : w ≠ v := fun h =>
    (mem_sdiff.mp (mem_nb.mp vx).1).2 (h ▸ mem_union_right X hw)
  have xw := (mem_nb.mp (show w ∈ nb E L x by simp [eq])).2
  apply g.red
  refine ⟨x,g.xs xX,w,mem_nb.mpr ⟨(mem_sdiff.mp (g.ls hw)).1,xw⟩,
    v,mem_nb.mpr ⟨vs,(mem_nb.mp vx).2⟩,wv,(mem_nb.mp vw).2,mat_mono mt ?_⟩
  intro u hu
  obtain ⟨a,ha,_,ua,_⟩ := Core.peel (k:=2) g.sym ct mt hu
  have av : u ∈ active E (s \ (X ∪ L)) := mem_active.mpr
    ⟨tz hu,card_pos.mpr ⟨a,mem_nb.mpr ⟨tz ha,ua⟩⟩⟩
  have uw : u ≠ w := fun e => (mem_sdiff.mp (tz hu)).2 (e.symm ▸ mem_union_right X hw)
  have uv : u ≠ v := fun e => vt (e ▸ hu)
  exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨(mem_sdiff.mp (tz hu)).1,g.see_active hx av⟩,by simp [uw,uv]⟩

theorem finish (no : Sev.NoSide E s 15) : False := by
  let W := X ∪ L
  let Z := s \ W
  have ws : W ⊆ s := union_subset g.xs (Subset.trans g.ls sdiff_subset)
  have zs : Z ⊆ s := sdiff_subset
  have cw : W.card = 15 := by unfold W; rw [card_union_of_disjoint g.sep,g.xc,g.lc]
  have cz : Z.card = 14 := by unfold Z; rw [card_sdiff_of_subset ws,g.size,cw]
  have dz (v) (hv : v ∈ Z) : (nb E Z v).card ≤ 3 := Nat.le_of_lt_succ (g.low hv)
  have cap : (active E Z).card ≤ 8 := by
    by_cases m : Mat E Z 3
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (tips E X L).card from
        lt_of_lt_of_le (by decide : 0 < 5) g.leaves)
      obtain ⟨w,eq⟩ := card_eq_one.mp (mem_filter.mp hx).2
      have hw := (mem_nb.mp (show w ∈ nb E L x by simp [eq])).1
      obtain ⟨T,tz,ct,mt⟩ := pack m
      have sub : active E Z ⊆ T := by
        intro y hy
        obtain ⟨yz,pos⟩ := mem_active.mp hy
        obtain ⟨v,hv⟩ := card_pos.mp pos
        obtain ⟨vz,e⟩ := mem_nb.mp hv
        have yv : y ≠ v := fun h => g.irr _ (h ▸ e)
        have pair : ({y,v} : Finset V) ⊆ Z := insert_subset yz (singleton_subset_iff.mpr vz)
        have pm : Mat E {y,v} 1 := ⟨y,by simp,v,by simp,yv,e,trivial⟩
        have m2 : Mat E Z 2 := Witness.shrink m (by simp)
        obtain ⟨A,az,pa,ca,ma⟩ := Core.extend_match (k:=1) g.sym pair (by simp [yv]) pm m2
        obtain ⟨B,bz,ab,cb,mb⟩ := Core.extend_match (k:=2) g.sym az ca ma m
        have eq' := (g.support hx hw eq tz ct mt).symm.trans (g.support hx hw eq bz cb mb)
        rw [eq']
        exact ab (pa (mem_insert_self _ _))
      have := card_le_card sub
      omega
    exact active_bound (m:=2) (d:=3) g.sym g.irr m dz
  have count := le_card_sdiff (active E Z) Z
  apply Sev.noNear g.sym g.size g.red g.blue no Z zs cz (fun v hv => by have := dz v hv; omega)
    (Z \ active E Z) sdiff_subset (by omega)
  intro a ha b hb e
  exact (mem_sdiff.mp ha).2 (mem_active.mpr ⟨(mem_sdiff.mp ha).1,card_pos.mpr ⟨b,mem_nb.mpr ⟨hb,e⟩⟩⟩)
end Board
end SevenLeaf

theorem sev_five (hs : Sym E) (hi : Irr E) (size : s.card = 29) (red : ¬ Has E s 4)
    (blue : ¬ Has (co E) s 7) (dg : ∀ x ∈ s, 13 ≤ (nb E s x).card)
    (no : Sev.NoSide E s 15) (xs : X ⊆ s) (xc : X.card = 10)
    (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) (ls : L ⊆ s \ X)
    (lc : L.card = 5) (nt : ∀ a ∈ L, (nb E X a).card ≤ 3) : False := by
  have b : SevenLeaf.Board E s X L := ⟨hs,hi,size,red,blue,dg,xs,xc,cl,ls,lc,nt⟩
  exact b.finish no

#print axioms sev_five
end Fan
