import SevFloor
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z I A B : Finset V}
  {x y z : V}
namespace TinyNine

structure Board (E : V → V → Prop) (s X : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 25
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 6
  deg : ∀ v ∈ s, 11 ≤ (nb E s v).card
  sub : X ⊆ s
  card : X.card = 9
  cl : ∀ v ∈ X, ∀ w ∈ X, ¬ E v w
  no : Sev.NoSide E s 13

namespace Board
variable (g : Board E s X)
include g

theorem pack_extra {D Q : Finset V} {k : ℕ}
    (ds : Q ⊆ D) (qx : Q ⊆ X) (c : 4+k ≤ Q.card)
    (mt : Mat (fun v w => v ∉ X ∧ co E v w) D k) : Mat (co E) D (2+k) := by
  induction k generalizing D Q with
  | zero =>
    exact mat_mono (Uniform.clique_matching (m:=2) c
      (fun a ha b hb ne => ⟨ne,g.cl a (qx ha) b (qx hb)⟩)) ds
  | succ k ih =>
    obtain ⟨a,ha,b,hb,ne,⟨ax,e⟩,m⟩ := mt
    have sub : Q.erase b ⊆ D \ {a,b} := by
      intro v hv
      obtain ⟨ne,hv⟩ := mem_erase.mp hv
      have va : v ≠ a := fun h => ax (h ▸ qx hv)
      exact mem_sdiff.mpr ⟨ds hv,by simp [va,ne]⟩
    have f := card_le_card (show Q ⊆ insert b (Q.erase b) by
      intro v hv; by_cases h : v = b <;> simp [h,hv])
    have := card_insert_le b (Q.erase b)
    exact ⟨a,ha,b,hb,ne,e,ih sub (Subset.trans (erase_subset _ _) qx) (by omega) m⟩

theorem few (ax : A ⊆ X) (bt : B ⊆ s \ X)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) (ca : 3 ≤ A.card) (cb : 4 ≤ B.card) :
    A.card + (B.filter (fun b => (nb E X b).card ≤ 4)).card ≤ 4 := by
  let L := B.filter (fun b => (nb E X b).card ≤ 4)
  by_cases large : 5 ≤ A.card
  · exact False.elim (g.blue (rectangle_fan (r:=2) (l:=4) (k:=0) g.sym g.sub g.cl ax bt off
      True.intro (by decide) (by rw [g.card]) large (by omega)))
  by_contra bad
  change ¬ A.card + L.card ≤ 4 at bad
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  let Q := X.erase x
  have qc : Q.card = 8 := by unfold Q; rw [card_erase_of_mem (ax hx),g.card]
  have bs : B ⊆ nb (co E) s x := by
    intro v hv
    obtain ⟨h,n⟩ := mem_sdiff.mp (bt hv)
    exact mem_nb.mpr ⟨h,fun e => n (e ▸ ax hx),off x hx v hv⟩
  have qs : Q ⊆ nb (co E) s x := by
    intro v hv
    obtain ⟨ne,h⟩ := mem_erase.mp hv
    exact mem_nb.mpr ⟨g.sub h,ne.symm,g.cl x (ax hx) v h⟩
  have sep : Disjoint B Q := disjoint_left.mpr fun _ h j =>
    (mem_sdiff.mp (bt h)).2 (mem_erase.mp j).2
  have q1 (b) (hb : b ∈ B) : A.card ≤ (nb (co E) Q b).card + 1 := by
    have sub : A.erase x ⊆ nb (co E) Q b := by
      intro a ha
      obtain ⟨ne,ha⟩ := mem_erase.mp ha
      exact mem_nb.mpr ⟨mem_erase.mpr ⟨ne,ax ha⟩,
        fun e => (mem_sdiff.mp (bt hb)).2 (e.symm ▸ ax ha),fun e => off a ha b hb (g.sym e)⟩
    have := card_erase_add_one hx
    have := card_le_card sub
    omega
  have m : Mat (fun v w => v ∉ X ∧ co E v w) (B ∪ Q) 4 := by
    apply cross_match subset_union_left subset_union_right sep
    intro C cc D dd nil
    have c := card_le_card cc
    have d := card_le_card dd
    by_contra fail
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < C.card by omega)
    have misses (v) (hv : v ∈ C) : D.card + (nb (co E) Q v).card ≤ Q.card := by
      have t := card_le_card (union_subset dd (nb_sub (co E) Q v))
      rw [card_union_of_disjoint (disjoint_left.mpr
        (fun i h j => nil v hv _ h ⟨(mem_sdiff.mp (bt (cc hv))).2,(mem_nb.mp j).2⟩))] at t
      exact t
    have sub : L ⊆ B \ C := by
      intro v hv
      obtain ⟨vh,lo⟩ := mem_filter.mp hv
      refine mem_sdiff.mpr ⟨vh,fun h => ?_⟩
      have f := Witness.loss (E:=E) (disjoint_left.mp sep vh)
      have bnd := card_le_card (nb_mono E (show Q ⊆ X from erase_subset _ _) v)
      have := misses v h
      omega
    have maxL := card_le_card sub
    rw [card_sdiff_of_subset cc] at maxL
    have u := q1 b (cc hb)
    have w := misses b hb
    omega
  have m6 := g.pack_extra (show Q ⊆ B ∪ Q from subset_union_right)
    (erase_subset _ _) (by omega) m
  exact g.blue ⟨x,g.sub (ax hx),mat_mono m6 (union_subset bs qs)⟩

theorem locked (ax : A ⊆ X) (bt : B ⊆ s \ X)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) (ca : 5 ≤ A.card) (cb : 3 ≤ B.card) :
    False := by
  obtain ⟨L,lb,lc⟩ := exists_subset_card_eq cb
  let T := s \ X
  let H := T \ L
  have lt : L ⊆ T := Subset.trans lb bt
  have ts : T ⊆ s := sdiff_subset
  have hs : H ⊆ s := Subset.trans sdiff_subset ts
  have hc : H.card = 13 := by
    unfold H
    rw [card_sdiff_of_subset lt,lc]
    unfold T
    rw [card_sdiff_of_subset g.sub,g.size,g.card]
  have full (v) (hv : v ∈ H) : A ⊆ nb E X v ∨ 8 ≤ (nb E X v).card := by
    by_cases sub : A ⊆ nb E X v
    · exact Or.inl sub
    right
    obtain ⟨x,hx,ne⟩ := not_subset.mp sub
    have vt := (mem_sdiff.mp hv).1
    by_contra bad
    have cnt := Witness.loss (E:=E) (mem_sdiff.mp vt).2
    obtain ⟨w,hw,wx⟩ := exists_mem_ne (show 1 < (nb (co E) X v).card by
      have := g.card; omega) x
    obtain ⟨wX,ew⟩ := mem_nb.mp hw
    let F := X \ {x,w}
    have fc : F.card = 7 := by
      have := NineCeiling.del2 (ax hx) wX wx.symm
      have := g.card
      unfold F; omega
    have vn := (mem_sdiff.mp vt).2
    have ve : co E x v := ⟨fun e => vn (e ▸ ax hx),fun e => ne (mem_nb.mpr ⟨ax hx,g.sym e⟩)⟩
    have su : L ⊆ nb (co E) s x \ {v,w} := by
      intro i hi
      obtain ⟨si,nx⟩ := mem_sdiff.mp (lt hi)
      have iv : i ≠ v := fun e => (mem_sdiff.mp hv).2 (e ▸ hi)
      have iw : i ≠ w := fun e => nx (e.symm ▸ wX)
      exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨si,fun e => nx (e ▸ ax hx),off x hx i (lb hi)⟩,
        by simp [iv,iw]⟩
    have sq : F ⊆ nb (co E) s x \ {v,w} := by
      intro i hi
      obtain ⟨hi,no⟩ := mem_sdiff.mp hi
      simp only [mem_insert,mem_singleton] at no
      exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨g.sub hi,by grind,g.cl _ (ax hx) _ hi⟩,
        by simp only [mem_insert,mem_singleton]; grind⟩
    apply g.blue
    refine ⟨x,g.sub (ax hx),v,mem_nb.mpr ⟨ts vt,ve⟩,
      w,mem_nb.mpr ⟨g.sub wX,wx.symm,g.cl _ (ax hx) _ wX⟩,ew.1,ew,
      blue_mixed_match (m:=1) (r:=2) (k:=3) su sq ?_ (by decide) (by omega) ?_ lc.ge ?_⟩
    · exact disjoint_left.mpr (fun _ h j => (mem_sdiff.mp (lt h)).2 (mem_sdiff.mp j).1)
    · intro i hi
      have nil : nb E F i = ∅ := eq_empty_of_forall_notMem
        (fun _ h => g.cl i (mem_sdiff.mp hi).1 _ (mem_sdiff.mp (mem_nb.mp h).1).1 (mem_nb.mp h).2)
      simp [nil]
    intro u hu
    have sub : A \ {x,w} ⊆ nb (co E) F u := by
      intro a ha
      obtain ⟨h,n⟩ := mem_sdiff.mp ha
      exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨ax h,n⟩,
        fun e => (mem_sdiff.mp (lt hu)).2 (e.symm ▸ ax h),fun e => off _ h _ (lb hu) (g.sym e)⟩
    have := le_card_sdiff ({x,w} : Finset V) A
    have q : ({x,w} : Finset V).card ≤ 2 := card_le_two
    exact le_trans (by omega) (card_le_card sub)
  apply g.no H hs hc
  apply many_outside g.red hs
  have xh : X ⊆ s \ H := fun _ h => mem_sdiff.mpr ⟨g.sub h,
    fun a => (mem_sdiff.mp (mem_sdiff.mp a).1).2 h⟩
  intro u hu v hv
  refine le_trans ?_ (card_le_card (inter_subset_inter (nb_mono E xh u) (nb_mono E xh v)))
  have d (y) (hy : y ∈ H) : 5 ≤ (nb E X y).card := by
    rcases full y hy with h|h
    · exact le_trans ca (card_le_card h)
    omega
  have p := d u hu
  have q := d v hv
  have c := inter_est (nb_sub E X u) (nb_sub E X v)
  have xc := g.card
  rcases full u hu with h|h
  · rcases full v hv with j|j
    · exact le_trans (by omega) (card_le_card (subset_inter h j))
    omega
  omega

theorem obstruct (zt : z ∈ s \ X) (high : 4 ≤ (nb E X z).card)
    (ax : A ⊆ X) (bt : B ⊆ s \ X) (bz : B ⊆ nb E (s \ X) z)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    (ca : 3 ≤ A.card) (cb : 3 ≤ B.card)
    (sum : 8 ≤ A.card + B.card ∨ (4 ≤ B.card ∧ ∀ b ∈ B, 6 ≤ (nb E X b).card)) : False := by
  by_cases big : 5 ≤ A.card
  · exact g.locked ax bt off big cb
  have b4 : 4 ≤ B.card := by omega
  have cl (v) (hv : v ∈ B) (w) (hw : w ∈ B) (ne : v ≠ w) : E v w := by
    by_contra bad
    have m1 : Mat (co E) B 1 := ⟨v,hv,w,hw,ne,⟨ne,bad⟩,trivial⟩
    exact g.blue (rectangle_fan (r:=3) (l:=2) g.sym g.sub g.cl ax bt off m1
      (by decide) (by rw [g.card]) ca (by omega))
  let L := B.filter (fun b => (nb E X b).card ≤ 4)
  let G := B \ L
  have bl : A.card + L.card ≤ 4 := g.few ax bt off ca b4
  have bg : G.card + L.card = B.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have gb : G ⊆ B := sdiff_subset
  have gc : 4 ≤ G.card := by
    rcases sum with h|h
    · omega
    have nl : L = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨vh,lo⟩ := mem_filter.mp hv
      have := h.2 v vh
      omega
    rw [nl,card_empty] at bg
    omega
  have rich (v) (hv : v ∈ G) : 5 ≤ (nb E X v).card :=
    Nat.lt_of_not_ge fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨gb hv,h⟩)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < G.card by omega)
  let Q := nb E X y
  let D := nb E (s \ X) y
  have qx : Q ⊆ X := nb_sub _ _ _
  have qc : 5 ≤ Q.card := rich y hy
  have xc := g.card
  have com (v) (hv : v ∈ G) : 4 ≤ (Q ∩ nb E X v).card := by
    have sub (u) (hu : u ∈ G) : nb E X u ⊆ X \ A :=
      fun _ h => mem_sdiff.mpr ⟨(mem_nb.mp h).1,
        fun t => off _ t u (gb hu) (g.sym (mem_nb.mp h).2)⟩
    have c := inter_est (sub y hy) (sub v hv)
    rw [card_sdiff_of_subset ax] at c
    have r := rich v hv
    unfold Q at *
    omega
  obtain ⟨R,rg,rc⟩ := exists_subset_card_eq (show 3 ≤ (G.erase y).card by
    rw [card_erase_of_mem hy]; omega)
  have rd : R ⊆ D := by
    intro i h
    obtain ⟨n,j⟩ := mem_erase.mp (rg h)
    exact mem_nb.mpr ⟨bt (gb j),cl _ (gb hy) _ (gb j) n.symm⟩
  have stop (a) (ha : a ∈ Q) (v) (hv : v ∈ D \ R) : ¬ E a v := by
    intro e
    obtain ⟨vd,vr⟩ := mem_sdiff.mp hv
    have vt := (mem_nb.mp vd).1
    have va : v ≠ a := fun h => (mem_sdiff.mp vt).2 (h.symm ▸ qx ha)
    have sq : Q ⊆ nb E s y := nb_mono E g.sub y
    have sd : D ⊆ nb E s y := nb_mono E sdiff_subset y
    have cut : Disjoint D Q := disjoint_left.mpr
      fun _ h j => (mem_sdiff.mp (mem_nb.mp h).1).2 (qx j)
    apply g.red
    refine ⟨y,(mem_sdiff.mp (bt (gb hy))).1,a,sq ha,v,sd vd,va.symm,e,
      across (P:=R) (Q:=Q.erase a) ?_ ?_ (Disjoint.mono rd (erase_subset _ _) cut) rc.ge ?_⟩
    · intro u hu
      have ua : u ≠ a := fun h => disjoint_left.mp cut (rd hu) (h.symm ▸ ha)
      have uv : u ≠ v := fun h => vr (h ▸ hu)
      exact mem_sdiff.mpr ⟨sd (rd hu),by simp [ua,uv]⟩
    · intro u hu
      obtain ⟨ne,h⟩ := mem_erase.mp hu
      have uv : u ≠ v := fun t => disjoint_left.mp cut vd (t ▸ h)
      exact mem_sdiff.mpr ⟨sq h,by simp [ne,uv]⟩
    intro i h
    have u := com i (mem_erase.mp (rg h)).2
    have sub : Q ∩ nb E X i ⊆ insert a (nb E (Q.erase a) i) := by
      intro w hw
      obtain ⟨h,t⟩ := mem_inter.mp hw
      by_cases e : w = a
      · exact mem_insert.mpr (.inl e)
      exact mem_insert.mpr (.inr (mem_nb.mpr ⟨mem_erase.mpr ⟨e,h⟩,(mem_nb.mp t).2⟩))
    have c := le_trans (card_le_card sub) (card_insert_le _ _)
    change 3 ≤ (nb E (Q.erase a) i).card
    omega
  have zd : z ∈ D \ R := mem_sdiff.mpr ⟨mem_nb.mpr ⟨zt,g.sym (mem_nb.mp (bz (gb hy))).2⟩,
    fun h => g.irr z (mem_nb.mp (bz (gb (mem_erase.mp (rg h)).2))).2⟩
  have p := card_le_card (union_subset qx (nb_sub E X z))
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ h j =>
    stop _ h z zd (g.sym (mem_nb.mp j).2))] at p
  have e := g.deg y (mem_sdiff.mp (bt (gb hy))).1
  have d := outside_count E s X y
  have c := card_sdiff_add_card_eq_card rd
  apply g.locked qx (show D \ R ⊆ s \ X from Subset.trans sdiff_subset (nb_sub _ _ _))
    stop qc
  unfold D Q at *
  omega

theorem miss_limit (ax : A ⊆ X) (bt : B ⊆ s \ X)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) (ca : 1 ≤ A.card) : B.card ≤ 5 := by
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


theorem minimum (zt : z ∈ s \ X) (high : 4 ≤ (nb E X z).card) :
    6 ≤ (nb E X z).card := by
  by_contra bad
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
  exact g.obstruct zt high ax bt bq off (by omega) (by omega) (.inl (by omega))

theorem thin (ht : Y ⊆ s \ X) (top : ∀ v ∈ Y, 6 ≤ (nb E X v).card)
    (hz : z ∈ Y) : (nb E Y z).card < 4 := by
  by_contra bad
  have zt := ht hz
  have high := top z hz
  have sep : Disjoint (nb E X z) (nb E Y z) :=
    disjoint_left.mpr fun _ h j => (mem_sdiff.mp (ht (mem_nb.mp j).1)).2 (mem_nb.mp h).1
  obtain ⟨A,ap,B,bq,off,sz⟩ := absent_cross (nb_mono E g.sub z)
      (nb_mono E (Subset.trans ht sdiff_subset) z) sep (m:=4)
      (fun m => g.red ⟨z,(mem_sdiff.mp zt).1,m⟩)
  have ax := Subset.trans ap (nb_sub E X z)
  have bt := Subset.trans bq (Subset.trans (nb_sub _ _ _) ht)
  have ac := card_le_card ap
  have bc := card_le_card bq
  have cap := g.miss_limit ax bt off (by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have k := card_le_card (union_subset ax (nb_sub E X b))
  rw [card_union_of_disjoint (disjoint_left.mpr
    fun _ h j => off _ h b hb (g.sym (mem_nb.mp j).2)),g.card] at k
  have v := top b (mem_nb.mp (bq hb)).1
  exact g.obstruct zt (by omega) ax bt (Subset.trans bq (nb_mono E ht z)) off
    (by omega) (by omega) (.inr ⟨by omega,fun i h => top i (mem_nb.mp (bq h)).1⟩)

theorem finish :
    ∃ L ⊆ s \ X, L.card = 4 ∧ (∀ a ∈ L, (nb E X a).card ≤ 3) ∧
      (∀ y ∈ s \ (X ∪ L), 6 ≤ (nb E X y).card) ∧
      (∀ y ∈ s \ (X ∪ L), (nb E (s \ (X ∪ L)) y).card < 4) := by
  let T := s \ X
  let L := T.filter (fun u => (nb E X u).card ≤ 3)
  let Y := s \ (X ∪ L)
  have xc := g.card
  have lt : L ⊆ T := filter_subset _ _
  have ts : T ⊆ s := sdiff_subset
  have yt : Y ⊆ T := by
    intro i hi
    simp only [T,Y,mem_sdiff,mem_union] at hi ⊢
    grind
  have low (a) (ha : a ∈ L) : (nb E X a).card ≤ 3 := (mem_filter.mp ha).2
  have top (y) (hy : y ∈ Y) : 6 ≤ (nb E X y).card := by
    apply g.minimum (yt hy)
    by_contra bad
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨yt hy,by omega⟩))
  have thinY (y) (hy : y ∈ Y) := g.thin yt top hy
  have small : Y.card < 13 :=
    Nat.lt_of_not_ge fun h => g.no.larger (Subset.trans yt ts) h thinY
  have yc : Y.card + (X ∪ L).card = s.card :=
    card_sdiff_add_card_eq_card (union_subset g.sub (Subset.trans lt ts))
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ h j =>
    (mem_sdiff.mp (lt j)).2 h),g.size] at yc
  have miss (x) (hx : x ∈ X) : (nb (co E) L x).card ≤ 3 := by
    by_contra bad
    have nq : X.erase x ⊆ nb (co E) s x := by
      intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      exact mem_nb.mpr ⟨g.sub hz,ne.symm,g.cl x hx z hz⟩
    have se : Disjoint (nb (co E) L x) (X.erase x) := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp (lt (mem_nb.mp h).1)).2 (mem_erase.mp h').2)
    apply g.blue
    refine ⟨x,g.sub hx,blue_mixed_match (m:=1) (r:=2) (k:=4)
      (nb_mono (co E) (Subset.trans lt ts) x) nq se (by decide)
      (by rw [card_erase_of_mem hx]; omega) ?_ (by omega) ?_⟩
    · intro v hv
      have nil : nb E (X.erase x) v = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        exact g.cl v (mem_erase.mp hv).2 w (mem_erase.mp (mem_nb.mp hw).1).2 (mem_nb.mp hw).2
      simp [nil]
    intro v hv
    have vp := (mem_nb.mp hv).1
    have h := low v vp
    have q := Witness.loss (E:=E) (mem_sdiff.mp (lt vp)).2
    have b : nb (co E) X v ⊆ insert x (nb (co E) (X.erase x) v) := by
      intro w hw
      simp only [mem_nb,mem_insert,mem_erase] at hw ⊢
      grind
    have p := le_trans (card_le_card b) (card_insert_le _ _)
    omega
  have c := Witness.cost (a:=6) (b:=3) (T:=X) (Z:=L) g.sym (by
    intro a ha
    have v := low a ha
    have p := Witness.loss (E:=E) (mem_sdiff.mp (lt ha)).2
    omega) miss
  exact ⟨L,lt,by omega,low,top,thinY⟩
end Board
end TinyNine

theorem six_nine_reduction (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6) (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card)
    (no : Sev.NoSide E s 13) (xs : X ⊆ s) (xc : X.card = 9)
    (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) :
    ∃ L ⊆ s \ X, L.card = 4 ∧ (∀ a ∈ L, (nb E X a).card ≤ 3) ∧
      (∀ y ∈ s \ (X ∪ L), 6 ≤ (nb E X y).card) ∧
      (∀ y ∈ s \ (X ∪ L), (nb E (s \ (X ∪ L)) y).card < 4) :=
  (show TinyNine.Board E s X from ⟨hs,hi,size,red,blue,dg,xs,xc,cl,no⟩).finish

#print axioms six_nine_reduction
end Fan
