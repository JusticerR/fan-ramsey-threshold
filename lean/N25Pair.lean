import N29

/-! A restriction on a red neighbourhood of size twelve in a potential
counterexample to R(F₄,F₆). -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s U R Y Z I D : Finset V} {x y z : V} {g : V → V}

namespace N25
open NineCeiling
def NoSeven (E : V → V → Prop) (s : Finset V) : Prop :=
  ∀ K ⊆ s, K.card = 7 → (∀ a ∈ K, ∀ b ∈ K, a ≠ b → E a b) → False

structure Link (E : V → V → Prop) (s : Finset V) (x : V) (U R : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 6
  size : s.card = 25
  deg : ∀ u ∈ s, 11 ≤ (nb E s u).card
  seven : NoSeven E s
  hx : x ∈ s
  sub : U ∪ R ⊆ nb E s x
  sep : Disjoint U R
  cl : ∀ a ∈ U, ∀ b ∈ U, ¬ E a b
  cu : U.card = 6
  cr : R.card = 6
  low : ∀ a ∈ R, (nb E U a).card ≤ 1
  mat : Mat E R 3

namespace Link
variable (G : Link E s x U R)
include G

theorem subR : R ⊆ s := Subset.trans (Subset.trans subset_union_right G.sub) (nb_sub _ _ _)
theorem subU : U ⊆ s := Subset.trans (Subset.trans subset_union_left G.sub) (nb_sub _ _ _)

theorem fill (u) (hu : u ∈ U) (r) (hr : r ∈ R) :
    Mat (co E) (U.erase u ∪ R.erase r) 5 := by
  let A := U.erase u
  let B := R.erase r
  have au : A ⊆ U := erase_subset _ _
  have br : B ⊆ R := erase_subset _ _
  have ca : A.card = 5 := by unfold A; rw [card_erase_of_mem hu,G.cu]
  have cb : B.card = 5 := by unfold B; rw [card_erase_of_mem hr,G.cr]
  have dis := Disjoint.mono au br G.sep
  by_contra bad
  obtain ⟨P,pa,Q,qb,off,p⟩ := absent_cross (P:=A) (Q:=B)
    subset_union_left subset_union_right dis bad
  have cp := card_le_card pa
  have cq := card_le_card qb
  have red (a) (ha : a ∈ P) (b) (hb : b ∈ Q) : E a b := by
    by_contra e
    exact off a ha b hb ⟨fun d => disjoint_left.mp dis (pa ha) (d.symm ▸ qb hb),e⟩
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Q.card by omega)
  have cost := le_trans (card_le_card (show P ⊆ nb E U b from
    fun v hv => mem_nb.mpr ⟨au (pa hv),G.sym (red v hv b hb)⟩)) (G.low b (br (qb hb)))
  have eq := eq_of_subset_of_card_le qb (by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < P.card by omega)
  have za := pa hz
  have zu := au za
  have vn (a) (ha : a ∈ U ∪ R) : x ≠ a := by
    intro e
    exact G.irr x (e.symm ▸ (mem_nb.mp (G.sub ha)).2)
  have pair : ∃ a ∈ B, ∃ c ∈ B, co E a c := by
    by_contra no
    have ku : insert z B ⊆ U ∪ R := insert_subset (mem_union_left _ zu)
      (Subset.trans br subset_union_right)
    have kx := Subset.trans (Subset.trans ku G.sub) (nb_sub _ _ _)
    apply G.seven _ (insert_subset G.hx kx)
    · rw [card_insert_of_notMem (fun h => vn _ (ku h) rfl),
        card_insert_of_notMem (disjoint_left.mp dis za),cb]
    intro a ha w hw ne
    rcases mem_insert.mp ha with rfl|h
    · exact (mem_nb.mp (G.sub (ku ((mem_insert.mp hw).resolve_left ne.symm)))).2
    rcases mem_insert.mp hw with rfl|k
    · exact G.sym (mem_nb.mp (G.sub (ku h))).2
    rcases mem_insert.mp h with rfl|q <;> rcases mem_insert.mp k with rfl|v
    · exact False.elim (ne rfl)
    · exact red _ hz _ (eq.symm ▸ v)
    · exact G.sym (red _ hz _ (eq.symm ▸ q))
    exact Classical.byContradiction (fun e => no ⟨a,q,w,v,ne,e⟩)
  obtain ⟨a,ha,c,hc,ac⟩ := pair
  apply bad
  refine ⟨a,mem_union_right _ ha,c,mem_union_right _ hc,ac.1,ac,?_⟩
  have ar : A ⊆ (A ∪ B) \ {a,c} := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_union_left _ hv,fun h => disjoint_left.mp dis hv
      (insert_subset ha (singleton_subset_iff.mpr hc) h)⟩
  apply blue_mixed_match (k:=3) (r:=1) (m:=1)
    (sdiff_subset_sdiff (show B ⊆ A ∪ B from subset_union_right) (Subset.refl _)) ar
    (Disjoint.mono_left sdiff_subset dis.symm) (by decide) (by omega)
  · intro v hv
    have nil : nb E A v = ∅ := eq_empty_of_forall_notMem (fun w hw =>
      G.cl v (au hv) w (au (mem_nb.mp hw).1) (mem_nb.mp hw).2)
    simp [nil]
  · have := le_card_sdiff ({a,c} : Finset V) B
    have : ({a,c} : Finset V).card ≤ 2 := card_le_two
    omega
  intro v hv
  have vr := (mem_sdiff.mp hv).1
  have t := Witness.loss (E:=E) (disjoint_right.mp dis vr)
  have := le_trans (card_le_card (nb_mono E au v)) (G.low v (br vr))
  omega

theorem cover (iu : I ⊆ U) (iso : ∀ i ∈ I, ∀ r ∈ R, ¬ E i r)
    (hy : y ∈ s \ (U ∪ R)) (i) (hi : i ∈ I) (miss : ¬ E y i) : R ⊆ nb E s y := by
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  have off (a) (ha : a ∈ U ∪ R) : y ≠ a := fun h => yn (h.symm ▸ ha)
  intro r hr
  refine mem_nb.mpr ⟨G.subR hr,?_⟩
  by_contra bad
  have ir : i ≠ r := fun e => disjoint_left.mp G.sep (iu hi) (e.symm ▸ hr)
  have ym : co E i y := ⟨(off i (mem_union_left _ (iu hi))).symm,fun e => miss (G.sym e)⟩
  have yr : co E y r := ⟨off r (mem_union_right _ hr),bad⟩
  apply G.blue
  refine ⟨i,G.subU (iu hi),y,mem_nb.mpr ⟨ys,ym⟩,
    r,mem_nb.mpr ⟨G.subR hr,ir,iso i hi r hr⟩,yr.1,yr,mat_mono (G.fill i (iu hi) r hr) ?_⟩
  intro v hv
  have ys' := off v ((union_subset_union (erase_subset _ _) (erase_subset _ _)) hv)
  rcases mem_union.mp hv with h|h
  · obtain ⟨ne,h⟩ := mem_erase.mp h
    have vr : v ≠ r := fun e => disjoint_left.mp G.sep h (e.symm ▸ hr)
    exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨G.subU h,ne.symm,G.cl _ (iu hi) _ h⟩,by simp [ys'.symm,vr]⟩
  obtain ⟨ne,h⟩ := mem_erase.mp h
  have iv : i ≠ v := fun e => disjoint_left.mp G.sep (iu hi) (e.symm ▸ h)
  exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨G.subR h,iv,iso i hi _ h⟩,by simp [ys'.symm,ne]⟩
theorem no_six {A : Finset V} (sub : A ⊆ U ∪ R) (ca : A.card = 6)
    (cl : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → E u v) : False := by
  have inx := Subset.trans sub G.sub
  have xn : x ∉ A := fun h => G.irr x (mem_nb.mp (inx h)).2
  apply G.seven _ (insert_subset G.hx (Subset.trans inx (nb_sub _ _ _)))
    (by rw [card_insert_of_notMem xn,ca])
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl|hu
  · exact (mem_nb.mp (inx ((mem_insert.mp hv).resolve_left ne.symm))).2
  rcases mem_insert.mp hv with h|hv
  · subst v; exact G.sym (mem_nb.mp (inx hu)).2
  exact cl u hu v hv ne

theorem four_vs_four {A B : Finset V}
    (au : A ⊆ U) (br : B ⊆ R) (ca : A.card = 4) (cb : B.card = 4)
    (bad : ¬ Mat (co E) (A ∪ B) 4) :
    (∃ z ∈ A, ∀ b ∈ B, E b z) ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → E a b := by
  have sep := Disjoint.mono au br G.sep
  obtain ⟨P,pa,Q,qb,off,p⟩ := absent_cross (P:=A) (Q:=B)
    subset_union_left subset_union_right sep bad
  have cp := card_le_card pa
  have cq := card_le_card qb
  have red (a) (ha : a ∈ P) (b) (hb : b ∈ Q) : E a b := by
    by_contra e
    exact off a ha b hb ⟨fun d => disjoint_left.mp sep (pa ha) (d.symm ▸ qb hb),e⟩
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Q.card by omega)
  have cost := le_trans (card_le_card (show P ⊆ nb E U b from
    fun v hv => mem_nb.mpr ⟨au (pa hv),G.sym (red v hv b hb)⟩)) (G.low b (br (qb hb)))
  have eq := eq_of_subset_of_card_le qb (by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < P.card by omega)
  refine ⟨⟨z,pa hz,fun t ht => G.sym (red _ hz _ (eq.symm ▸ ht))⟩,?_⟩
  intro a ha c hc ne
  by_contra n
  apply bad
  refine ⟨a,mem_union_right _ ha,c,mem_union_right _ hc,ne,⟨ne,n⟩,?_⟩
  have ar : A ⊆ (A ∪ B) \ {a,c} := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_union_left _ hv,fun h => disjoint_left.mp sep hv
      (insert_subset ha (singleton_subset_iff.mpr hc) h)⟩
  apply blue_mixed_match (k:=2) (r:=1) (m:=1)
    (sdiff_subset_sdiff (show B ⊆ A ∪ B from subset_union_right) (Subset.refl _)) ar
    (Disjoint.mono_left sdiff_subset sep.symm) (by decide) (by omega)
  · intro v hv
    have nil : nb E A v = ∅ := eq_empty_of_forall_notMem (fun w hw =>
      G.cl v (au hv) w (au (mem_nb.mp hw).1) (mem_nb.mp hw).2)
    simp [nil]
  · have := le_card_sdiff ({a,c} : Finset V) B
    have : ({a,c} : Finset V).card ≤ 2 := card_le_two
    omega
  intro v hv
  have vr := (mem_sdiff.mp hv).1
  have t := Witness.loss (E:=E) (disjoint_right.mp sep vr)
  have := le_trans (card_le_card (nb_mono E au v)) (G.low v (br vr))
  omega

theorem shield (iu : I ⊆ U) (iso : ∀ i ∈ I, ∀ r ∈ R, ¬ E i r)
    (hy : y ∈ s \ (U ∪ R)) {i j : V}
    (hi : i ∈ I) (miss : ¬ E y i) (hj : j ∈ U) (ne : i ≠ j) (nj : ¬ E y j)
    {a b : V} (ha : a ∈ R) (hb : b ∈ R) (ab : co E a b) :
    (∃ z ∈ U \ {i,j}, ∀ r ∈ R \ {a,b}, E r z) ∧
    ∀ p ∈ R \ {a,b}, ∀ q ∈ R \ {a,b}, p ≠ q → E p q := by
  have ii := iu hi
  have c1 := NineCeiling.del2 ii hj ne
  have c2 := NineCeiling.del2 ha hb ab.1
  apply G.four_vs_four sdiff_subset sdiff_subset
    (by have := G.cu; omega) (by have := G.cr; omega)
  intro mat
  obtain ⟨ys,off⟩ := mem_sdiff.mp hy
  have yu : y ∉ U := fun h => off (mem_union_left _ h)
  have yr : y ∉ R := fun h => off (mem_union_right _ h)
  have sep (p) (hp : p ∈ U) (q) (hq : q ∈ R) : p ≠ q :=
    fun e => disjoint_left.mp G.sep hp (e.symm ▸ hq)
  have ia := sep i ii a ha
  have ib := sep i ii b hb
  have ja := sep j hj a ha
  have jb := sep j hj b hb
  have iy : co E i y := ⟨by grind,fun e => miss (G.sym e)⟩
  have yj : co E y j := ⟨by grind,nj⟩
  have ac : a ∈ nb (co E) s i := mem_nb.mpr ⟨G.subR ha,ia,iso i hi a ha⟩
  have bc : b ∈ nb (co E) s i := mem_nb.mpr ⟨G.subR hb,ib,iso i hi b hb⟩
  apply G.blue
  refine ⟨i,G.subU ii,y,mem_nb.mpr ⟨ys,iy⟩,
    j,mem_nb.mpr ⟨G.subU hj,ne,G.cl _ ii _ hj⟩,yj.1,yj,
    a,?_,b,?_,ab.1,ab,mat_mono mat ?_⟩
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨vu,no⟩ := mem_sdiff.mp h
      simp only [mem_insert,mem_singleton] at no
      have vc : v ∈ nb (co E) s i := mem_nb.mpr ⟨G.subU vu,by grind,G.cl i ii v vu⟩
      have := sep v vu a ha
      have := sep v vu b hb
      simp only [mem_sdiff,mem_insert,mem_singleton]
      grind
    obtain ⟨vr,no⟩ := mem_sdiff.mp h
    have vc : v ∈ nb (co E) s i := mem_nb.mpr ⟨G.subR vr,sep i ii v vr,iso i hi v vr⟩
    have := sep j hj v vr
    simp only [mem_sdiff,mem_insert,mem_singleton] at no ⊢
    grind
theorem no_double (iu : I ⊆ U) (iso : ∀ i ∈ I, ∀ r ∈ R, ¬ E i r)
    (hy : y ∈ s \ (U ∪ R)) {i j : V}
    (hi : i ∈ I) (miss : ¬ E y i) (hj : j ∈ U) (ne : i ≠ j) : E y j := by
  by_contra nj
  have shield := fun {a b : V} (ha : a ∈ R) (hb : b ∈ R) (e : co E a b) =>
    G.shield iu iso hy hi miss hj ne nj ha hb e
  obtain ⟨a,ha,b,hb,ab⟩ : ∃ a ∈ R, ∃ b ∈ R, co E a b := by
    by_contra bad
    apply G.no_six subset_union_right G.cr
    intro a ha b hb ne
    exact Classical.byContradiction fun e => bad ⟨a,ha,b,hb,ne,e⟩
  let C := R \ {a,b}
  have cr : C ⊆ R := sdiff_subset
  have cc : C.card = 4 := by
    have t := del2 ha hb ab.1
    have := G.cr
    unfold C; omega
  have away (u) (hu : u ∈ C) : u ≠ a ∧ u ≠ b := by
    simpa only [mem_insert,mem_singleton,not_or] using (mem_sdiff.mp hu).2
  obtain ⟨⟨z,hz,full⟩,cl⟩ := shield ha hb ab
  have zu := (mem_sdiff.mp hz).1
  have zc (v) (hv : v ∈ C) : E v z := full v hv
  have common (v w) (hv : v ∈ R) (hw : w ∈ R) (vw : v ≠ w)
      (out : ∀ u ∈ C, u ≠ v ∧ u ≠ w) (t) (ht : t ∈ C) (no : ¬ E v t) :
      ¬ E w t ∧ ∀ u ∈ C, u ≠ t → E w u := by
    obtain ⟨⟨p,hp,cover⟩,q⟩ := shield hv (cr ht) ⟨(out t ht).1.symm,no⟩
    have wp : w ∈ R \ {v,t} :=
      mem_sdiff.mpr ⟨hw,by simp [vw.symm,(out t ht).2.symm]⟩
    have us (u) (hu : u ∈ C) (ne : u ≠ t) : u ∈ R \ {v,t} :=
      mem_sdiff.mpr ⟨cr hu,by simp [(out u hu).1,ne]⟩
    have all (u) (hu : u ∈ C) (ne : u ≠ t) : E w u :=
      q _ wp _ (us u hu ne) (out u hu).2.symm
    refine ⟨?_,all⟩
    intro wt
    obtain ⟨u,hu,ut⟩ := exists_mem_ne (show 1 < C.card by omega) t
    have pu := (mem_sdiff.mp hp).1
    have eq : p = z := card_le_one.mp (G.low u (cr hu))
      p (mem_nb.mpr ⟨pu,cover _ (us u hu ut)⟩) z (mem_nb.mpr ⟨zu,zc _ hu⟩)
    subst p
    have wc : w ∉ C := fun h => (out w h).2 rfl
    have ku := insert_subset (mem_union_left R zu)
      (Subset.trans (insert_subset hw cr) (show R ⊆ U ∪ R from subset_union_right))
    have zR : z ∉ R := disjoint_left.mp G.sep zu
    have wZ : w ≠ z := by grind
    apply G.no_six ku
    · rw [card_insert_of_notMem (by intro h; exact zR (insert_subset hw cr h)),
        card_insert_of_notMem wc,cc]
    have we (i) (hi : i ∈ C) : E w i := by
      by_cases n : i = t
      · exact n.symm ▸ wt
      exact all i hi n
    have ccl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → E i j := cl
    have wz := cover w wp
    have sym := G.sym
    unfold Sym at sym
    intro p h1 l h2 pl
    simp only [mem_insert] at h1 h2
    grind
  have rich : ∃ t ∈ C, ∀ u ∈ C, u ≠ t → E a u ∧ E b u := by
    by_cases h : ∃ t ∈ C, ¬ E a t ∨ ¬ E b t
    · obtain ⟨t,ht,n⟩ := h
      have rev (u) (hu : u ∈ C) := And.symm (away u hu)
      have na : ¬ E a t := n.elim id (fun h' => (common b a hb ha ab.1.symm rev t ht h').1)
      have e := common a b ha hb ab.1 away t ht na
      have e' := common b a hb ha ab.1.symm rev t ht e.1
      exact ⟨t,ht,fun u hu ut => ⟨e'.2 _ hu ut,e.2 _ hu ut⟩⟩
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < C.card by omega)
    exact ⟨t,ht,fun u hu _ => by by_contra bad; exact h ⟨u,hu,by grind⟩⟩
  obtain ⟨t,ht,r⟩ := rich
  obtain ⟨c,hc,p,hp,q,hq,cp,cq,pq⟩ := two_lt_card.mp
    (show 2 < (C.erase t).card by rw [card_erase_of_mem ht]; omega)
  obtain ⟨ct,hc⟩ := mem_erase.mp hc
  obtain ⟨pt,hp⟩ := mem_erase.mp hp
  obtain ⟨qt,hq⟩ := mem_erase.mp hq
  have yr := G.cover iu iso hy i hi miss
  have xt (u) (hu : u ∈ R) := mem_nb.mp (G.sub (mem_union_right _ hu))
  have xc := xt c (cr hc)
  have xx : x ∉ R := fun h => G.irr x (xt x h).2
  have xu : x ∉ U := fun h => G.irr x (mem_nb.mp (G.sub (mem_union_left _ h))).2
  have xz := (mem_nb.mp (G.sub (mem_union_left _ zu))).2
  have xy : x ≠ y := by
    intro e
    exact miss (e ▸ (mem_nb.mp (G.sub (mem_union_left _ (iu hi)))).2)
  have zn : z ∉ R := disjoint_left.mp G.sep zu
  have yn : y ∉ R := fun h => (mem_sdiff.mp hy).2 (mem_union_right _ h)
  have zy : z ≠ y := fun e => (mem_sdiff.mp hy).2 (e ▸ mem_union_left _ zu)
  have tc := cr ht
  have pc := cr hp
  have qc := cr hq
  have ot := away _ ht
  have op := away _ hp
  have oq := away _ hq
  have ab' := ab.1
  have redc (w) (hw : w ∈ C) (ne : c ≠ w) : w ∈ nb E s c :=
    mem_nb.mpr ⟨G.subR (cr hw),cl _ hc _ hw ne⟩
  have tc' := redc t ht ct
  have pc' := redc p hp cp
  have qc' := redc q hq cq
  have yc : y ∈ nb E s c := mem_nb.mpr ⟨(mem_sdiff.mp hy).1,G.sym (mem_nb.mp (yr (cr hc))).2⟩
  have ac : a ∈ nb E s c := mem_nb.mpr ⟨G.subR ha,G.sym (r _ hc ct).1⟩
  have bc : b ∈ nb E s c := mem_nb.mpr ⟨G.subR hb,G.sym (r _ hc ct).2⟩
  apply G.red
  refine ⟨c,G.subR (cr hc),x,mem_nb.mpr ⟨G.hx,G.sym xc.2⟩,
    z,mem_nb.mpr ⟨G.subU zu,zc _ hc⟩,by grind,xz,y,?_,t,?_,by grind,
    (mem_nb.mp (yr tc)).2,a,?_,p,?_,op.1.symm,(r _ hp pt).1,
    b,?_,q,?_,oq.2.symm,(r _ hq qt).2,True.intro⟩ <;>
      simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
