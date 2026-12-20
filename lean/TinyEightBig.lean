import TinyEightGap
namespace Fan.TinyEight.Board
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s X H L A B P Q : Finset V} {x y z w : V}

variable (g : Board E s X)
include g

theorem double (ax : A ⊆ X) (bt : B ⊆ s \ X)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    (ca : 2 ≤ A.card) (cb : 4 ≤ B.card) (either : 4 ≤ A.card ∨ 5 ≤ B.card) :
    Mat E B 2 := by
  rcases either with big|big
  · exact Uniform.clique_matching cb (g.four ax bt off big cb)
  have no : ¬ Mat (co E) B 2 := fun m =>
    g.blue (rectangle_fan (r:=3) (l:=1) g.sym g.sub g.cl ax bt off m
      (by decide) (by rw [g.card]) ca big)
  obtain ⟨k,hk,mk,nu⟩ := LocalDegree.getMax no
  obtain ⟨U,ub,cu,mu⟩ := LocalDegree.unused mk
  have cl (u) (hu : u ∈ U) (v) (hv : v ∈ U) (ne : u ≠ v) : E u v :=
    LocalDegree.red ub mu nu hu hv ne
  by_cases large : 4 ≤ U.card
  · exact mat_mono (Uniform.clique_matching large cl) ub
  obtain ⟨W,wu,cw,f⟩ := Uniform.selected ub (card_pos.mp (by omega)) mu nu
  obtain ⟨i,iw⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨j,hj,see⟩ := f i iw
  obtain ⟨v,hv,ne⟩ := exists_mem_ne (show 1 < U.card by omega) j
  obtain ⟨ib,ni⟩ := mem_sdiff.mp (wu iw)
  refine ⟨i,ib,v,ub hv,fun e => ni (e.symm ▸ hv),see v hv ne,?_⟩
  have sub : U.erase v ⊆ B \ {i,v} := by
    intro t h
    obtain ⟨n,h⟩ := mem_erase.mp h
    exact mem_sdiff.mpr ⟨ub h,by simp only [mem_insert,mem_singleton]; grind⟩
  exact mat_mono (Uniform.clique_matching (m:=1) (by rw [card_erase_of_mem hv]; omega)
    (fun _ h _ j => cl _ (mem_erase.mp h).2 _ (mem_erase.mp j).2)) sub

theorem no_six (zt : z ∈ s \ X) (ax : A ⊆ X) (bt : B ⊆ nb E (s \ X) z)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    (ca : 4 ≤ A.card) (cb : 6 ≤ B.card) : False := by
  have cl := g.four ax (Subset.trans bt (nb_sub _ _ _)) off ca (by omega)
  obtain ⟨K,kb,kc⟩ := exists_subset_card_eq cb
  have ks := Subset.trans kb (Subset.trans bt (Subset.trans (nb_sub _ _ _) sdiff_subset))
  have zn : z ∉ K := fun h => g.irr z (mem_nb.mp (bt (kb h))).2
  apply n25_no_red7 g.sym g.irr g.size g.red g.deg
    (insert_subset (mem_sdiff.mp zt).1 ks) (by rw [card_insert_of_notMem zn,kc])
  intro u hu v hv d
  rcases mem_insert.mp hu with rfl|h <;> rcases mem_insert.mp hv with rfl|j
  · contradiction
  · exact (mem_nb.mp (bt (kb j))).2
  · exact g.sym (mem_nb.mp (bt (kb h))).2
  exact cl _ (kb h) _ (kb j) d

theorem good_pair (zt : z ∈ s \ X) (ap : A ⊆ nb E X z)
    (bq : B ⊆ nb E (s \ X) z)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    (ca : 2 ≤ A.card) (cb : 4 ≤ B.card) (either : 4 ≤ A.card ∨ 5 ≤ B.card)
    (p : 4 ≤ (nb E X z).card) (q : 7 ≤ (nb E (s \ X) z).card) : False := by
  let T := s \ X
  let P := nb E X z
  let Q := nb E T z
  let W := Q.filter (fun v => ∀ a ∈ A, ¬ E a v)
  let U := Q \ W
  have ts : T ⊆ s := sdiff_subset
  have tc : T.card = 17 := by unfold T; rw [card_sdiff_of_subset g.sub,g.size,g.card]
  have wq : W ⊆ Q := filter_subset _ _
  have bw : B ⊆ W := fun v h => mem_filter.mpr ⟨bq h,fun a ha => off a ha v h⟩
  have ax := Subset.trans ap (nb_sub E X z)
  have qt : Q ⊆ T := nb_sub _ _ _
  have sep : Disjoint X Q := disjoint_left.mpr fun _ h j => (mem_sdiff.mp (qt j)).2 h
  have ay : A ⊆ nb E s z := Subset.trans ap (nb_mono E g.sub z)
  have qy : Q ⊆ nb E s z := nb_mono E ts z
  have wy := Subset.trans wq qy
  have row (u) (hu : u ∈ A) : ∃ v ∈ U, E u v := by
    have ns : nb E s u ⊆ T :=
      fun _ h => mem_sdiff.mpr ⟨(mem_nb.mp h).1,fun i => g.cl u (ax hu) _ i (mem_nb.mp h).2⟩
    have d := g.deg u (g.sub (ax hu))
    have c := inter_est ns qt
    change 7 ≤ Q.card at q
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (nb E s u ∩ Q).card by omega)
    obtain ⟨h,j⟩ := mem_inter.mp hv
    have e := (mem_nb.mp h).2
    exact ⟨v,mem_sdiff.mpr ⟨j,fun b => (mem_filter.mp b).2 u hu e⟩,e⟩
  by_cases small : 2 ≤ U.card
  · have m2 : Mat E (A ∪ U) 2 := by
      apply cross_match (P:=A) (Q:=U) subset_union_left subset_union_right
        (Disjoint.mono ax sdiff_subset sep)
      intro C cc D dd nil
      have c := card_le_card cc
      have d := card_le_card dd
      change C.card + D.card + 2 ≤ A.card + U.card
      by_contra bad
      by_cases f : C = A
      · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < D.card by omega)
        have r := dd hv
        exact (mem_sdiff.mp r).2 (mem_filter.mpr ⟨(mem_sdiff.mp r).1,
          fun i h => nil i (f.symm ▸ h) v hv⟩)
      have lim := card_lt_card (show C ⊂ A from ⟨cc,fun h => f (Subset.antisymm cc h)⟩)
      have eq : D = U := eq_of_subset_of_card_le dd (by omega)
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < C.card by omega)
      obtain ⟨v,hv,e⟩ := row u (cc hu)
      exact nil u hu v (eq.symm ▸ hv) e
    have mw := g.double ax (Subset.trans wq qt)
      (fun a h _ j => (mem_filter.mp j).2 a h) ca (le_trans cb (card_le_card bw))
      (either.imp_right (fun h => le_trans h (card_le_card bw)))
    have cut : Disjoint (A ∪ U) W := by
      apply disjoint_left.mpr
      intro i h j
      rcases mem_union.mp h with h|h
      · exact disjoint_left.mp sep (ax h) (wq j)
      exact (mem_sdiff.mp h).2 j
    exact g.red ⟨z,ts zt,Witness.join m2 mw (union_subset ay (Subset.trans sdiff_subset qy)) wy cut⟩
  have wc : 6 ≤ W.card := by
    have e : U.card + W.card = Q.card := card_sdiff_add_card_eq_card wq
    change 7 ≤ Q.card at q
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨v,hv,e⟩ := row a ha
  obtain ⟨d,h,dw,ew,de⟩ : ∃ d ∈ P, ∃ w ∈ W, E d w := by
    by_contra bad
    exact g.no_six zt (nb_sub E X z) wq (fun d hd w hw t => bad ⟨d,hd,w,hw,t⟩) p wc
  have da : d ≠ a := by intro t; subst d; exact (mem_filter.mp ew).2 _ ha de
  have dv := disjoint_left.mp sep (mem_nb.mp h).1
  have av := disjoint_left.mp sep (ax ha)
  have vq := (mem_sdiff.mp hv).1
  have vn := (mem_sdiff.mp hv).2
  have vw : v ≠ dw := fun t => vn (t.symm ▸ ew)
  have ah := ay ha
  have vh := qy vq
  have wh := wy ew
  have dh := nb_mono E g.sub z h
  have mw := g.double ax (Subset.trans (erase_subset dw W) (Subset.trans wq qt))
    (fun i j _ k => (mem_filter.mp (mem_erase.mp k).2).2 i j) ca
    (by rw [card_erase_of_mem ew]; omega) (.inr (by rw [card_erase_of_mem ew]; omega))
  apply g.red
  have dX := (mem_nb.mp h).1
  have aX := ax ha
  have dwQ := wq ew
  have vs : a ≠ v := fun t => av (t.symm ▸ vq)
  have ds : d ≠ dw := fun t => dv (t.symm ▸ dwQ)
  refine ⟨z,ts zt,a,ah,v,vh,vs,e,d,?_,dw,?_,ds,de,mat_mono mw ?_⟩
  · have dV : d ≠ v := fun t => dv (t.symm ▸ vq)
    exact mem_sdiff.mpr ⟨dh,by simp [da,dV]⟩
  · have dA : dw ≠ a := fun t => av (t ▸ dwQ)
    exact mem_sdiff.mpr ⟨wh,by simp [dA,vw.symm]⟩
  intro i h
  obtain ⟨ne,h⟩ := mem_erase.mp h
  have k := wy h
  have iq := wq h
  simp only [mem_sdiff,mem_insert,mem_singleton]
  grind
theorem miss_limit (ax : A ⊆ X) (bt : B ⊆ s \ X)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) (ca : 1 ≤ A.card) : B.card ≤ 6 := by
  obtain ⟨u,hu⟩ := card_pos.mp ca
  have d := g.deg u (g.sub (ax hu))
  have sub : nb E s u ⊆ (s \ X) \ B := by
    intro v hv
    obtain ⟨h,e⟩ := mem_nb.mp hv
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h,fun r => g.cl _ (ax hu) v r e⟩,
      fun r => off u hu v r e⟩
  have q := card_le_card sub
  rw [card_sdiff_of_subset bt,card_sdiff_of_subset g.sub,g.size,g.card] at q
  omega


theorem minimum (zt : z ∈ s \ X) (high : 4 ≤ (nb E X z).card)
    (q : 7 ≤ (nb E (s \ X) z).card) :
    False := by
  have u := outside_count E s X z
  have v := g.deg z (mem_sdiff.mp zt).1
  have ht := Subset.refl (s \ X)
  have sep : Disjoint (nb E X z) (nb E (s \ X) z) :=
    disjoint_left.mpr fun _ h j => (mem_sdiff.mp (ht (mem_nb.mp j).1)).2 (mem_nb.mp h).1
  obtain ⟨A,ap,B,bq,off,sz⟩ := absent_cross (nb_mono E g.sub z)
      (nb_mono E (Subset.trans ht sdiff_subset) z) sep (m:=4)
      (fun m => g.red ⟨z,(mem_sdiff.mp zt).1,m⟩)
  have ax := Subset.trans ap (nb_sub E X z)
  have bt := Subset.trans bq (Subset.trans (nb_sub _ _ _) ht)
  have ac := card_le_card ap
  have bc := card_le_card bq
  have cap := g.miss_limit ax bt off (by omega)
  exact g.good_pair zt ap bq off (by omega) (by omega) (by omega) high q


theorem floor (zt : z ∈ s \ X) (high : 4 ≤ (nb E X z).card) :
    5 ≤ (nb E X z).card ∧
      ((nb E X z).card = 5 → (nb E (s \ X) z).card = 6) := by
  have u := outside_count E s X z
  have v := g.deg z (mem_sdiff.mp zt).1
  have h : ¬ 7 ≤ (nb E (s \ X) z).card := g.minimum zt high
  omega

#print axioms floor
end Fan.TinyEight.Board
