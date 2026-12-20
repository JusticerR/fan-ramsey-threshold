import N25Ceiling

namespace Fan.N25Five
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s X L Y A B M Q T : Finset V} {x z w : V}

structure Board (E : V → V → Prop) (s X L : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 25
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 6
  dg : ∀ v ∈ s, 11 ≤ (nb E s v).card
  no : Sev.NoSide E s 13
  xs : X ⊆ s
  xc : X.card = 8
  cl : ∀ u ∈ X, ∀ v ∈ X, ¬ E u v
  ls : L ⊆ s \ X
  lc : 5 ≤ L.card
  nt : ∀ a ∈ L, (nb E X a).card ≤ 3
  few : ∀ x ∈ X, (nb (co E) L x).card ≤ 4

theorem extra {k : ℕ} (mat : Mat (fun a b => a ∉ X ∧ co E a b) M k)
    (qx : Q ⊆ X) (qm : Q ⊆ M) (cq : k + 2 ≤ Q.card)
    (cl : ∀ u ∈ X, ∀ v ∈ X, ¬ E u v) : Mat (co E) M (1+k) := by
  induction k generalizing Q M with
  | zero =>
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp cq
    exact ⟨a,qm ha,b,qm hb,ne,⟨ne,cl a (qx ha) b (qx hb)⟩,True.intro⟩
  | succ k ih =>
    obtain ⟨a,ha,b,hb,ne,⟨ax,e⟩,m⟩ := mat
    refine ⟨a,ha,b,hb,ne,e,ih m (Subset.trans (erase_subset b Q) qx) ?_ ?_⟩
    · intro u hu
      obtain ⟨ne,h⟩ := mem_erase.mp hu
      have ua : u ≠ a := fun eq => ax (eq ▸ qx h)
      exact mem_sdiff.mpr ⟨qm h,by simp [ne,ua]⟩
    have := card_le_card (show Q ⊆ insert b (Q.erase b) by simp)
    have := card_insert_le b (Q.erase b)
    omega

namespace Board
variable (g : Board E s X L)
include g

theorem sep : Disjoint X L :=
  disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (g.ls k)).2 h)

theorem ceil : ∀ x ∈ s, (nb E s x).card ≤ 12 := n25_ceiling g.sym g.irr g.size g.red g.blue g.dg g.no

theorem cover (hx : x ∈ X) : L.card ≤ (nb E L x).card + 4 := by
  have t := loss (E:=E) (disjoint_left.mp g.sep hx)
  have := g.few x hx
  omega

theorem short : L.card ≤ 6 := by
  have t : (∑ a ∈ L, (nb E X a).card) ≤ L.card * 3 := by
    rw [← sum_const_nat (s:=L) (m:=3) (f:=fun _ => 3) (by intros; rfl)]
    exact sum_le_sum g.nt
  have h := bill_lower X X (fun x => (nb E L x).card) (Subset.refl _)
    (show ∀ x ∈ X, L.card - 4 ≤ (nb E L x).card from fun x hx =>
      Nat.sub_le_iff_le_add.mpr (g.cover hx))
  rw [degree_switch g.sym] at t
  rw [g.xc] at h
  omega

theorem tip :
    ∃ x ∈ X, L.card = (nb E L x).card + 4 ∧
      (L.card = 5 → ∃ w ∈ L, E x w ∧ 2 ≤ (nb E X w).card) := by
  by_contra bad
  let W := L.filter (fun w => (nb E X w).card ≤ 1)
  have sum : (∑ w ∈ L, (nb E X w).card) + (∑ w ∈ W, (nb E X w).card) ≤ L.card * 3 := by
    unfold W
    rw [sum_filter,← sum_add_distrib,← sum_const_nat (s:=L) (m:=3) (f:=fun _ => 3)
      (by intros; rfl)]
    apply sum_le_sum
    intro u hu
    have := g.nt u hu
    split <;> omega
  rw [degree_switch g.sym L X,degree_switch g.sym W X,← sum_add_distrib] at sum
  have pt (x) (hx : x ∈ X) :
      L.card - 3 ≤ (nb E L x).card + (nb E W x).card := by
    have cv := g.cover hx
    by_cases p : L.card = (nb E L x).card + 4
    · have q : ¬(L.card = 5 → ∃ w ∈ L, E x w ∧ 2 ≤ (nb E X w).card) :=
        fun v => bad ⟨x,hx,p,v⟩
      have lc : L.card = 5 := Classical.byContradiction (fun n => q (fun c => False.elim (n c)))
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nb E L x).card by omega)
      obtain ⟨hw,e⟩ := mem_nb.mp hw
      have low : (nb E X w).card ≤ 1 := Nat.le_of_not_lt (fun h => q (fun _ => ⟨w,hw,e,h⟩))
      have h : 0 < (nb E W x).card :=
        card_pos.mpr ⟨w,mem_nb.mpr ⟨mem_filter.mpr ⟨hw,low⟩,e⟩⟩
      omega
    omega
  have b := bill_lower X X (fun x => (nb E L x).card + (nb E W x).card) (Subset.refl _) pt
  rw [g.xc] at b
  have := g.lc
  omega

theorem many (bx : B ⊆ X) (al : A ⊆ L) (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) :
    B.card * (L.card - 4) ≤ (L.card - A.card) * 3 := by
  have d (x) (hx : x ∈ B) : L.card - 4 ≤ (nb E (L \ A) x).card := by
    have sub : nb E L x ⊆ nb E (L \ A) x := by
      intro a ha
      obtain ⟨ha,e⟩ := mem_nb.mp ha
      exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨ha,fun h => off _ h _ hx (g.sym e)⟩,e⟩
    exact le_trans (Nat.sub_le_iff_le_add.mpr (g.cover (bx hx))) (card_le_card sub)
  have t := bill_lower B B _ (Subset.refl _) d
  rw [degree_switch g.sym] at t
  have h : (∑ a ∈ L \ A, (nb E B a).card) ≤ (L \ A).card * 3 := by
    rw [← sum_const_nat (s:=L \ A) (m:=3) (f:=fun _ => 3) (by intros; rfl)]
    exact sum_le_sum (fun a ha => le_trans (card_le_card (nb_mono E bx a))
      (g.nt a (mem_sdiff.mp ha).1))
  rw [card_sdiff_of_subset al] at h
  exact le_trans t h

theorem blue4 (tl : T ⊆ L) (ct : T.card = 4) (qx : Q ⊆ X) (cq : Q.card = 6)
    (tm : T ⊆ M) (qm : Q ⊆ M) : Mat (co E) M 5 := by
  apply extra (k:=4) _ qx qm (by omega) g.cl
  apply cross_match tm qm (Disjoint.mono tl qx g.sep.symm)
  intro A at' B bq bad
  have ca := card_le_card at'
  have cb := card_le_card bq
  by_contra h
  have red (a) (ha : a ∈ A) (b) (hb : b ∈ B) : E a b := by
    by_contra off
    have ax := disjoint_right.mp g.sep (tl (at' ha))
    exact bad a ha b hb ⟨ax,fun e => ax (e.symm ▸ qx (bq hb)),off⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have al := Subset.trans at' tl
  have bx := Subset.trans bq qx
  have sub (u) (hu : u ∈ A) : B ⊆ nb E X u :=
    fun b hb => mem_nb.mpr ⟨bx hb,red u hu b hb⟩
  have lim := le_trans (card_le_card (sub a ha)) (g.nt a (al ha))
  have off (u) (hu : u ∈ A) (b) (hb : b ∈ X \ B) (e : E u b) : False := by
    have ih := card_le_card (insert_subset (mem_nb.mpr ⟨(mem_sdiff.mp hb).1,e⟩) (sub u hu))
    rw [card_insert_of_notMem (mem_sdiff.mp hb).2] at ih
    have := g.nt u (al hu)
    omega
  have f := g.many sdiff_subset al off
  rw [card_sdiff_of_subset bx,g.xc,show B.card = 3 by omega] at f
  have := g.lc
  omega

theorem miss (hx : x ∈ X) (tl : T ⊆ L) (ct : T.card = 4)
    (xt : ∀ v ∈ T, ¬ E x v) (hz : z ∈ s \ (X ∪ L)) (bad : ¬ E x z) :
    X.erase x ∪ T ⊆ nb E s z := by
  let B := X.erase x
  have bx : B ⊆ X := erase_subset _ _
  have cb : B.card = 7 := by unfold B; rw [card_erase_of_mem hx,g.xc]
  have ds : B ∪ T ⊆ s := union_subset (Subset.trans bx g.xs)
    (Subset.trans (Subset.trans tl g.ls) sdiff_subset)
  have off (u) (hu : u ∈ B ∪ T) : z ≠ u := fun e =>
    (mem_sdiff.mp hz).2 (e.symm ▸ (union_subset_union bx tl hu))
  have xb : B ∪ T ⊆ nb (co E) s x := by
    intro u hu
    refine mem_nb.mpr ⟨ds hu,?_⟩
    rcases mem_union.mp hu with h|h
    · exact ⟨(mem_erase.mp h).1.symm,g.cl x hx u (bx h)⟩
    exact ⟨fun e => disjoint_left.mp g.sep hx (e.symm ▸ tl h),xt u h⟩
  intro b hb
  refine mem_nb.mpr ⟨ds hb,?_⟩
  by_contra n
  have xz : co E x z := ⟨fun e => (mem_sdiff.mp hz).2 (e ▸ mem_union_left L hx),bad⟩
  apply g.blue
  refine ⟨x,g.xs hx,z,mem_nb.mpr ⟨(mem_sdiff.mp hz).1,xz⟩,b,xb hb,off b hb,⟨off b hb,n⟩,?_⟩
  let M := nb (co E) s x \ {z,b}
  have rest (u) (hu : u ∈ B ∪ T) (ne : u ≠ b) : u ∈ M :=
    mem_sdiff.mpr ⟨xb hu,by simp [ne,(off u hu).symm]⟩
  rcases mem_union.mp hb with h|h
  · refine g.blue4 tl ct (Subset.trans (erase_subset b B) bx)
      (by rw [card_erase_of_mem h,cb]) ?_ ?_
    · exact fun u hu => rest _ (mem_union_right _ hu) (fun e =>
        disjoint_left.mp g.sep (bx h) (e ▸ tl hu))
    exact fun u hu => rest _ (mem_union_left _ (mem_erase.mp hu).2) (mem_erase.mp hu).1
  have bm : B ⊆ M := fun u hu => rest _ (mem_union_left _ hu)
    (fun e => disjoint_left.mp g.sep (bx hu) (e.symm ▸ tl h))
  have tm : T.erase b ⊆ M := fun u hu =>
    rest _ (mem_union_right _ (mem_erase.mp hu).2) (mem_erase.mp hu).1
  apply blue_mixed_match (k:=3) (m:=1) (r:=2) tm bm
    (Disjoint.mono (Subset.trans (erase_subset _ _) tl) bx g.sep.symm)
    (by decide) (by omega) _ (by rw [card_erase_of_mem h,ct])
  · intro v hv
    have lv := tl (mem_erase.mp hv).2
    have f := loss (E:=E) (show v ∉ B from fun k => disjoint_left.mp g.sep (bx k) lv)
    have := le_trans (card_le_card (nb_mono E bx v)) (g.nt v lv)
    omega
  intro v hv
  have nil : nb E B v = ∅ := eq_empty_of_forall_notMem
    (fun w hw => g.cl v (bx hv) w (bx (mem_nb.mp hw).1) (mem_nb.mp hw).2)
  simp [nil]

theorem ae (al : A ⊆ L) (bx : B ⊆ X) (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    (big : 9 ≤ A.card+B.card) : ∃ u ∈ A, ∃ v ∈ A, E u v := by
  by_contra bad
  have sep := Disjoint.mono al bx g.sep.symm
  apply no_clique9 g.sym g.irr g.size g.red g.blue g.dg g.no
    (union_subset (Subset.trans (Subset.trans al g.ls) sdiff_subset) (Subset.trans bx g.xs))
    (by rw [card_union_of_disjoint sep]; exact big)
  intro u hu v hv
  rcases mem_union.mp hu with h|h <;> rcases mem_union.mp hv with k|k
  · exact fun e => bad ⟨u,h,v,k,e⟩
  · exact off u h v k
  · exact fun e => off v k u h (g.sym e)
  exact g.cl u (bx h) v (bx k)

theorem touch (hw : w ∈ L) : ∃ v ∈ X, E w v := by
  by_contra bad
  obtain ⟨u,hu,v,hv,e⟩ := g.ae (singleton_subset_iff.mpr hw) (Subset.refl X)
    (fun a ha b hb => by obtain rfl := mem_singleton.mp ha; exact fun t => bad ⟨_,hb,t⟩)
    (by rw [card_singleton,g.xc])
  rw [mem_singleton.mp hu,mem_singleton.mp hv] at e
  exact g.irr w e

theorem bound (hx : x ∈ X) (al : A ⊆ L) (xt : ∀ u ∈ A, ¬ E x u)
    (bx : B ⊆ X.erase x) (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) :
    A.card + B.card ≤ 8 ∧ (L.card = 6 → A.card + B.card ≤ 7) := by
  have bx' := Subset.trans bx (erase_subset _ _)
  have s : insert x B ⊆ X := insert_subset hx bx'
  have off' (u) (hu : u ∈ A) (v) (hv : v ∈ insert x B) : ¬ E u v := by
    rcases mem_insert.mp hv with h|h
    · subst v; exact fun e => xt u hu (g.sym e)
    exact off u hu v h
  have c := g.many s al off'
  have xn : x ∉ B := fun h => (mem_erase.mp (bx h)).1 rfl
  rw [card_insert_of_notMem xn] at c
  have b := card_le_card bx
  rw [card_erase_of_mem hx,g.xc] at b
  have size : 0 < A.card → B.card ≤ 6 := by
    intro p
    by_contra bad
    obtain ⟨u,hu⟩ := card_pos.mp p
    obtain ⟨v,hv,f⟩ := g.touch (al hu)
    have eq := eq_of_subset_of_card_le s (by rw [card_insert_of_notMem xn,g.xc]; omega)
    exact off' u hu v (eq.symm ▸ hv) f
  have ca := card_le_card al
  have lc := g.lc
  have short := g.short
  rcases (show L.card = 5 ∨ L.card = 6 by omega) with h|h <;>
    rw [h] at c <;> omega

theorem six (hx : x ∈ X) (tl : T ⊆ L) (ct : T.card = 4)
    (xt : ∀ v ∈ T, ¬ E x v) (hz : z ∈ s) (full : X.erase x ∪ T ⊆ nb E s z)
    (lc : L.card = 6) : False := by
  apply g.red
  refine ⟨z,hz,cross_match (Subset.trans subset_union_right full)
    (Subset.trans subset_union_left full)
    (Disjoint.mono tl (erase_subset _ _) g.sep.symm) ?_⟩
  intro A at' B bq off
  have t := (g.bound hx (Subset.trans at' tl) (fun u hu => xt _ (at' hu)) bq off).2 lc
  rw [card_erase_of_mem hx,g.xc,ct]
  omega

theorem isolate (hx : x ∈ X) (tl : T ⊆ L) (ct : T.card = 4)
    (xt : ∀ v ∈ T, ¬ E x v) (hz : z ∈ s) (full : X.erase x ∪ T ⊆ nb E s z)
    (high : ∀ h ∈ s \ (X ∪ L), 5 ≤ (nb E X h).card) :
    ∀ h ∈ s \ (X ∪ L), ¬ E z h := by
  intro h hh e
  have hX : h ∉ X := fun k => (mem_sdiff.mp hh).2 (mem_union_left _ k)
  have hT : h ∉ T := fun k => (mem_sdiff.mp hh).2 (mem_union_right _ (tl k))
  have sp : Disjoint (insert h T) (X.erase x) := by
    apply disjoint_left.mpr
    intro v hv k
    rcases mem_insert.mp hv with p|p
    · subst v; exact hX (mem_erase.mp k).2
    exact disjoint_left.mp g.sep (mem_erase.mp k).2 (tl p)
  apply g.red
  refine ⟨z,hz,cross_match (insert_subset (mem_nb.mpr ⟨(mem_sdiff.mp hh).1,e⟩)
    (Subset.trans subset_union_right full)) (Subset.trans subset_union_left full) sp ?_⟩
  intro A at' B bq off
  have ca := card_le_card at'
  rw [card_insert_of_notMem hT,ct] at ca
  rw [card_insert_of_notMem hT,ct,card_erase_of_mem hx,g.xc]
  by_cases a : h ∈ A
  · have c := card_le_card (union_subset (Subset.trans bq (erase_subset _ _)) (nb_sub E X h))
    rw [card_union_of_disjoint (disjoint_left.mpr fun _ u v => off _ a _ u (mem_nb.mp v).2),
      g.xc] at c
    have := high h hh
    omega
  have st : A ⊆ T := fun v hv =>
    (mem_insert.mp (at' hv)).resolve_left (fun f => a (f ▸ hv))
  have t := (g.bound hx (Subset.trans st tl) (fun u hu => xt _ (st hu)) bq off).1
  omega

theorem all_five (hx : x ∈ X) (hz : z ∈ s) (full : X.erase x ∪ L ⊆ nb E s z)
    (lc : L.card = 5) (hit : ∀ v ∈ L, ∃ t ∈ X.erase x, E v t) : False := by
  let Q := X.erase x
  have qx : Q ⊆ X := erase_subset _ _
  have cq : Q.card = 7 := by unfold Q; rw [card_erase_of_mem hx,g.xc]
  have lz : L ⊆ nb E s z := Subset.trans subset_union_right full
  have qz : Q ⊆ nb E s z := Subset.trans subset_union_left full
  have sep := Disjoint.mono_left qx g.sep
  obtain ⟨A,al,B,bq,off,big⟩ := absent_cross lz qz sep.symm
    (show ¬ Mat E (nb E s z) 4 from fun m => g.red ⟨z,hz,m⟩)
  have bx := Subset.trans bq qx
  have f := g.many bx al off
  rw [lc] at f
  have ca := card_le_card al
  have cb := card_le_card bq
  have lim : B.card ≤ 6 := by
    by_contra bad
    have eq := eq_of_subset_of_card_le bq (by omega)
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨v,hv,e⟩ := hit u (al hu)
    exact off u hu v (eq.symm ▸ hv) e
  have aa : A.card = 3 := by omega
  have bb : B.card = 6 := by omega
  have cov (b) (hb : b ∈ B) : ∃ r ∈ L \ A, E b r := by
    have := g.cover (bx hb)
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (nb E L b).card by omega)
    obtain ⟨hr,e⟩ := mem_nb.mp hr
    exact ⟨r,mem_sdiff.mpr ⟨hr,fun a => off _ a _ hb (g.sym e)⟩,e⟩
  have mat : Mat E (B ∪ (L \ A)) 2 := TinyTip.cover_match g.sym
    (Disjoint.mono bq sdiff_subset sep) subset_union_left subset_union_right (by omega)
    (fun r hr => le_trans (card_le_card (nb_mono E bx r)) (g.nt r (mem_sdiff.mp hr).1)) cov
  obtain ⟨u,hu,v,hv,e⟩ := g.ae al bx off (by omega)
  have uv : u ≠ v := fun p => g.irr _ (p ▸ e)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (A \ {u,v}).card by
    have := NineCeiling.del2 hu hv uv; omega)
  obtain ⟨hw,ne⟩ := mem_sdiff.mp hw
  obtain ⟨t,ht,wt⟩ := hit w (al hw)
  have nt : t ∉ A := fun h => disjoint_left.mp sep ht (al h)
  have wt' : w ≠ t := fun h => nt (h ▸ hw)
  have tb : t ∉ B := fun h => off _ hw _ h wt
  have nz : t ∈ nb E s z := qz ht
  have wz : w ∈ nb E s z := lz (al hw)
  have tu : t ≠ u := fun h => nt (h.symm ▸ hu)
  have tv : t ≠ v := fun h => nt (h.symm ▸ hv)
  apply g.red
  refine ⟨z,hz,u,lz (al hu),v,lz (al hv),uv,e,
    w,mem_sdiff.mpr ⟨wz,ne⟩,t,mem_sdiff.mpr ⟨nz,by simp [tu,tv]⟩,wt',wt,mat_mono mat ?_⟩
  intro i h
  have iz : i ∈ nb E s z := (union_subset (Subset.trans bq qz) (Subset.trans sdiff_subset lz)) h
  have ia : i ∉ A := by
    rcases mem_union.mp h with k|k
    · exact fun y => disjoint_left.mp sep (bq k) (al y)
    exact (mem_sdiff.mp k).2
  have it : i ≠ t := by
    rintro rfl
    rcases mem_union.mp h with k|k
    · exact tb k
    exact disjoint_left.mp sep ht (mem_sdiff.mp k).1
  simp only [mem_sdiff,mem_insert,mem_singleton]
  grind

theorem finish (high : ∀ h ∈ s \ (X ∪ L), 5 ≤ (nb E X h).card)
    (lowH : ∀ h ∈ s \ (X ∪ L), (nb E (s \ (X ∪ L)) h).card < 5) : False := by
  obtain ⟨x,hx,cx,option⟩ := g.tip
  let Y := X ∪ L
  let H := s \ Y
  let T := L \ nb E L x
  have ys : Y ⊆ s := union_subset g.xs (Subset.trans g.ls sdiff_subset)
  have hs : H ⊆ s := sdiff_subset
  have cy : Y.card = 8 + L.card := by unfold Y; rw [card_union_of_disjoint g.sep,g.xc]
  have ch : H.card = 17 - L.card := by
    unfold H; rw [card_sdiff_of_subset ys,g.size,cy]; omega
  have tl : T ⊆ L := sdiff_subset
  have ct : T.card = 4 := by unfold T; rw [card_sdiff_of_subset (nb_sub _ _ _)]; omega
  have xt (v) (hv : v ∈ T) : ¬ E x v :=
    fun e => (mem_sdiff.mp hv).2 (mem_nb.mpr ⟨tl hv,e⟩)
  have cap := g.ceil x (g.xs hx)
  have lc := g.lc
  have short := g.short
  obtain ⟨z,hz,n⟩ : ∃ z ∈ H, ¬ E x z := by
    by_contra bad
    have lf := nb_mono E (Subset.trans g.ls (show s \ X ⊆ s from sdiff_subset)) x
    have sub : H ⊆ nb E s x := fun u hu => mem_nb.mpr
      ⟨hs hu,Classical.byContradiction (fun h => bad ⟨u,hu,h⟩)⟩
    have b := le_trans (card_le_card (union_subset sub lf)) cap
    rw [card_union_of_disjoint (disjoint_left.mpr (fun _ h k =>
      (mem_sdiff.mp h).2 (mem_union_right _ (mem_nb.mp k).1)))] at b
    change H.card + (nb E L x).card ≤ 12 at b
    omega
  have full := g.miss hx tl ct xt hz n
  have five : L.card = 5 := by
    by_contra p
    exact g.six hx tl ct xt (hs hz) full (by omega)
  have iso := g.isolate hx tl ct xt (hs hz) full high
  obtain ⟨w,hw,xw,dw⟩ := option five
  have wy : w ∈ Y := mem_union_right _ hw
  have ws := ys wy
  have wh : w ∈ s \ H := mem_sdiff.mpr ⟨ws,fun h => (mem_sdiff.mp h).2 wy⟩
  have wz : E w z := by
    have cut := TenCase.near_clique g.sym (by decide : 6 ≤ 6) g.blue hs (by omega)
      lowH (singleton_subset_iff.mpr hz)
      (fun i h => by obtain rfl := mem_singleton.mp h; exact iso) wh
    rcases cut with h|h
    · exact (mem_nb.mp (h (mem_singleton_self z))).2
    have t := le_trans (card_le_card (union_subset (nb_mono E g.xs w)
      (nb_mono E hs w))) (g.ceil w ws)
    rw [card_union_of_disjoint (disjoint_left.mpr fun _ u v =>
      (mem_sdiff.mp (mem_nb.mp v).1).2 (mem_union_left _ (mem_nb.mp u).1))] at t
    change (nb E X w).card + (nb E H w).card ≤ 12 at t
    omega
  have unk (v) (hv : v ∈ L) (e : E x v) : v = w :=
    card_le_one.mp (show (nb E L x).card ≤ 1 by omega)
      v (mem_nb.mpr ⟨hv,e⟩) w (mem_nb.mpr ⟨hw,xw⟩)
  have all : L ⊆ nb E s z := by
    intro v hv
    by_cases e : E x v
    · rw [unk v hv e]; exact mem_nb.mpr ⟨ws,g.sym wz⟩
    exact full (mem_union_right _ (mem_sdiff.mpr ⟨hv,fun h => e (mem_nb.mp h).2⟩))
  apply g.all_five hx (hs hz) (union_subset (Subset.trans subset_union_left full) all) five
  intro v hv
  by_cases h : v = w
  · subst v
    obtain ⟨u,hu,ne⟩ := exists_mem_ne dw x
    exact ⟨u,mem_erase.mpr ⟨ne,(mem_nb.mp hu).1⟩,(mem_nb.mp hu).2⟩
  obtain ⟨u,hu,e⟩ := g.touch hv
  exact ⟨u,mem_erase.mpr ⟨fun eq => h (unk v hv (g.sym (eq ▸ e))),hu⟩,e⟩

#print axioms finish
end Board
end Fan.N25Five
