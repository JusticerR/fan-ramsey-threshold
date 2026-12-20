import SevHall
import DeepEnd
import DeepPent

/-! A clique of order 2n−4 yields a partition with small red degree
on both sides, by applying the empty rectangle criterion twice. -/
namespace Fan
open Finset
open scoped Classical
open Witness
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {s X Y Z L : Finset V} {m n : ℕ}

set_option maxHeartbeats 1500000 in
theorem ten_split (hs : Sym E) (hi : Irr E)
    (pm : m=5 ∧ n=10) {l : ℕ} (lh : l=2 ∨ l=4)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (dg : ∀ x ∈ s, 32+l ≤ 2*(nb E s x).card)
    (xs : X ⊆ s) (cx : X.card = 2*n-l)
    (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) :
    ∃ Y ⊆ s, (l = 2 → 21 ≤ Y.card) ∧ X ⊆ s \ Y ∧ (∀ y ∈ Y, (nb E Y y).card < m) ∧
      ∀ z ∈ s \ Y, (nb E (s \ Y) z).card < m := by
  let T := s \ X
  let H := T.filter (fun h => m ≤ (nb E X h).card)
  let L := T \ H
  let Z := s \ H
  have ht : H ⊆ T := filter_subset _ _
  have ts : T ⊆ s := sdiff_subset
  have hsub := Subset.trans ht ts
  have zs : Z ⊆ s := sdiff_subset
  have lt' : L ⊆ T := sdiff_subset
  have tx : T.card = 2*n+1+l := by
    have q := card_sdiff_add_card_eq_card xs
    unfold T; omega
  have ch : L.card + H.card = T.card := card_sdiff_add_card_eq_card ht
  have sl (a) (ha : a ∈ L) : (nb E X a).card < m := by
    obtain ⟨h,nh⟩ := mem_sdiff.mp ha
    exact Nat.lt_of_not_ge fun b => nh (mem_filter.mpr ⟨h,b⟩)
  have miss (x) (hx : x ∈ X) : (nb (co E) L x).card ≤ l := by
    by_contra bad
    have sq : X.erase x ⊆ nb (co E) s x := by
      intro u hu
      obtain ⟨ne,h⟩ := mem_erase.mp hu
      exact mem_nb.mpr ⟨xs h,ne.symm,cl _ hx _ h⟩
    have sep : Disjoint (nb (co E) L x) (X.erase x) := disjoint_left.mpr
      fun _ hv hw => (mem_sdiff.mp (lt' (mem_nb.mp hv).1)).2 (mem_erase.mp hw).2
    apply blue
    refine ⟨x,xs hx,?_⟩
    rw [← Nat.sub_add_cancel (show l+1 ≤ n by omega)]
    apply blue_mixed_match (m:=1) (k:=l+1) (nb_mono (co E) (Subset.trans lt' ts) x)
      sq sep (by omega) (by rw [card_erase_of_mem hx]; omega) _ (by omega)
    · intro a ha
      have al := (mem_nb.mp ha).1
      have low := sl a al
      have e := loss (E:=E) (mem_sdiff.mp (lt' al)).2
      have v : nb (co E) X a ⊆ insert x (nb (co E) (X.erase x) a) := by
        intro b hb
        simp only [mem_nb,mem_insert,mem_erase] at hb ⊢
        grind
      have p := le_trans (card_le_card v) (card_insert_le _ _)
      omega
    intro v hv
    have nil : nb E (X.erase x) v = ∅ := eq_empty_of_forall_notMem
      (fun w hw => cl v (mem_erase.mp hv).2 w (mem_erase.mp (mem_nb.mp hw).1).2 (mem_nb.mp hw).2)
    simp [nil]
  have lc' : (l=2 → L.card ≤ 2) ∧ L.card ≤ 5 := by
    have c := cost (a:=X.card+1-m) (b:=l) (T:=X) (Z:=L) hs (by
      intro a ha
      have e := loss (E:=E) (mem_sdiff.mp (lt' ha)).2
      have k := sl a ha
      omega) miss
    rw [cx] at c
    obtain ⟨rfl,rfl⟩ := pm
    rcases lh with rfl|rfl <;> omega
  have lc := lc'.2
  have small (h) (hh : h ∈ H) : 4 + X.card ≤ 2*(nb E X h).card := by
    by_contra bad
    have dx := dg h (hsub hh)
    have d := outside_count E s X h
    change _ ≤ (nb E T h).card + _ at d
    have high : m ≤ (nb E X h).card := (mem_filter.mp hh).2
    have sep : Disjoint (nb E X h) (nb E T h) := disjoint_left.mpr
      fun _ u v => (mem_sdiff.mp (mem_nb.mp v).1).2 (mem_nb.mp u).1
    obtain ⟨A,ap,B,bq,off,large⟩ := absent_cross (nb_mono E xs h) (nb_mono E ts h)
      sep (fun mt => red ⟨h,hsub hh,mt⟩)
    have ax := Subset.trans ap (nb_sub E X h)
    have bt := Subset.trans bq (nb_sub E T h)
    have u := card_le_card ap
    have v := card_le_card bq
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    have sa : nb E s a ⊆ T \ B := by
      intro x hx
      obtain ⟨us,e⟩ := mem_nb.mp hx
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨us,fun j => cl a (ax ha) x j e⟩,
        fun k => off a ha x k e⟩
    have g := dg a (xs (ax ha))
    have k := card_le_card sa
    rw [card_sdiff_of_subset bt] at k
    apply blue
    have p := rectangle_fan (r:=n-(l+1)) (l:=l+1) (k:=0) hs xs cl ax bt off
      True.intro (by omega) (by omega) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : l+1 ≤ n)] at p
  have xz : X ⊆ s \ H := fun u hu => mem_sdiff.mpr ⟨xs hu,fun k => (mem_sdiff.mp (ht k)).2 hu⟩
  have lowH (x) (hx : x ∈ H) : (nb E H x).card < m := by
    by_contra bad
    have sep : Disjoint (nb E X x) (nb E H x) := disjoint_left.mpr
      fun _ u v => (mem_sdiff.mp (ht (mem_nb.mp v).1)).2 (mem_nb.mp u).1
    obtain ⟨A,ap,B,bq,off,large⟩ := absent_cross (nb_mono E xs x) (nb_mono E hsub x)
      sep (fun mt => red ⟨x,hsub hx,mt⟩)
    have ax := Subset.trans ap (nb_sub E X x)
    have bt := Subset.trans bq (Subset.trans (nb_sub E H x) ht)
    have u := card_le_card ap
    have v := card_le_card bq
    have g := small x hx
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
    have k := small b (mem_nb.mp (bq hb)).1
    have q : nb E X b ⊆ X \ A := fun _ hv => mem_sdiff.mpr
      ⟨(mem_nb.mp hv).1, fun ha => off _ ha b hb (hs (mem_nb.mp hv).2)⟩
    have j := card_le_card q
    rw [card_sdiff_of_subset ax] at j
    apply blue
    have p := rectangle_fan (r:=n-(l+1)) (l:=l+1) (k:=0) hs xs cl ax bt off
      True.intro (by omega) (by omega) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : l+1 ≤ n)] at p
  refine ⟨H,hsub,by omega,xz,lowH,?_⟩
  have fromX (x) (hx : x ∈ X) : nb E Z x ⊆ L := by
    intro u hu
    obtain ⟨h,e⟩ := mem_nb.mp hu
    obtain ⟨us,nn⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨us,fun ux => cl x hx u ux e⟩,nn⟩
  have cap (x) (hx : x ∈ Z) : (nb E Z x).card + 2 ≤ m+L.card := by
    by_cases h : x ∈ X
    · have := card_le_card (fromX x h)
      omega
    have xl : x ∈ L := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩,(mem_sdiff.mp hx).2⟩
    have g : nb E Z x ⊆ nb E X x ∪ L.erase x := by
      intro v hv
      obtain ⟨vz,e⟩ := mem_nb.mp hv
      by_cases j : v ∈ X
      · exact mem_union_left _ (mem_nb.mpr ⟨j,e⟩)
      have ne : v ≠ x := by rintro rfl; exact hi _ e
      exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp vz).1,j⟩,(mem_sdiff.mp vz).2⟩⟩)
    have p := le_trans (card_le_card g) (card_union_le _ _)
    have ce := card_erase_add_one xl
    have := sl x xl
    omega
  intro x hx
  change (nb E Z x).card < m
  by_contra bad
  have d := outside_count E s H x
  change _ ≤ (nb E Z x).card + _ at d
  have g := dg x (zs hx)
  have h := cap x hx
  have sep : Disjoint (nb E Z x) (nb E H x) := disjoint_left.mpr
    fun _ u v => (mem_sdiff.mp (mem_nb.mp u).1).2 (mem_nb.mp v).1
  obtain ⟨A,ap,B,bq,off,large⟩ := absent_cross (nb_mono E zs x) (nb_mono E hsub x)
    sep (fun mt => red ⟨x,zs hx,mt⟩)
  have az := Subset.trans ap (nb_sub E Z x)
  have bh := Subset.trans bq (nb_sub E H x)
  have u := card_le_card ap
  have v := card_le_card bq
  have smallB (a) (ha : a ∈ A) : B.card + (nb E s a).card ≤ H.card + (nb E Z a).card := by
    have f : nb E H a ⊆ H \ B := fun _ hv => mem_sdiff.mpr
      ⟨(mem_nb.mp hv).1,fun k => off a ha _ k (mem_nb.mp hv).2⟩
    have q := card_le_card f
    rw [card_sdiff_of_subset bh] at q
    have r := outside_count E s H a
    change _ ≤ (nb E Z a).card + _ at r
    have := card_le_card bh
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have r := smallB a ha
  have sa := cap a (az ha)
  have ga := dg a (zs (az ha))
  by_cases azl : A ⊆ L
  case neg =>
    obtain ⟨b,hb,nb'⟩ := not_subset.mp azl
    have bx : b ∈ X := Classical.byContradiction fun k => nb' (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨zs (az hb),k⟩,(mem_sdiff.mp (az hb)).2⟩)
    have db := card_le_card (fromX b bx)
    have r' := smallB b hb
    have gb := dg b (xs bx)
    have zc : Z.card + H.card = s.card := card_sdiff_add_card_eq_card hsub
    obtain ⟨v0,vb⟩ := card_pos.mp (show 0 < B.card by omega)
    have vh := bh vb
    have vlow := lowH v0 vh
    have vd := dg v0 (hsub vh)
    have vr := outside_count E s H v0
    have cut : nb E Z v0 ⊆ Z \ A := fun _ h =>
      mem_sdiff.mpr ⟨(mem_nb.mp h).1,fun k => off _ k v0 vb (hs (mem_nb.mp h).2)⟩
    have cv := card_le_card cut
    rw [card_sdiff_of_subset az] at cv
    change _ ≤ (nb E Z v0).card + _ at vr
    have ll : l = 4 := by omega
    have eq : L.card = 5 := by omega
    have ac : A.card = 7 := by omega
    have ia := inter_est az xz
    have cb : 2 ≤ (X ∩ A).card := by rw [inter_comm]; omega
    have row (w) (wx : w ∈ X) :
        1 + (if w ∈ A then 4 else 0) ≤ (nb E L w).card := by
      have e := loss (E:=E) (show w ∉ L from fun q => (mem_sdiff.mp (lt' q)).2 wx)
      have f := miss w wx
      split
      next wa =>
        have t := smallB w wa
        have j := dg w (xs wx)
        have sub : nb E Z w ⊆ nb E L w := fun _ h =>
          mem_nb.mpr ⟨fromX w wx h,(mem_nb.mp h).2⟩
        have := card_le_card sub
        omega
      omega
    have pay := sum_le_sum row
    rw [sum_add_distrib,sum_const_nat (m:=1) (by intros; rfl),← sum_filter,
      sum_const_nat (m:=4) (by intros; rfl),degree_switch hs X L] at pay
    have filt : X.filter (fun v => v ∈ A) = X ∩ A := by ext; simp
    rw [filt] at pay
    have lim : (∑ w ∈ L, (nb E X w).card) ≤ L.card * 4 := by
      rw [← sum_const_nat (s:=L) (f:=fun _ => 4) (m:=4) (by intros; rfl)]
      exact sum_le_sum fun w hw => by have := sl w hw; omega
    omega

  
  
  have zz : x ∉ X := by
    intro x0
    have xlow := card_le_card (fromX x x0)
    have l4 : l = 4 := by omega
    have l5 : L.card = 5 := by omega
    have ax : 4 ≤ A.card := by omega
    have ex : nb E Z x = L := eq_of_subset_of_card_le (fromX x x0) (by omega)
    have xl (y) (hy : y ∈ L) : E x y := (mem_nb.mp (show y ∈ nb E Z x by rwa [ex])).2
    have full (a) (ha : a ∈ L) : (nb E X a).card = 4 := by
      have f : (∑ y ∈ L, (nb E X y).card) ≥ 20 := by
        rw [degree_switch hs,← add_sum_erase X _ x0]
        have p := bill_lower (a:=1) (X.erase x) (X.erase x) (fun y => (nb E L y).card)
          (Subset.refl _) (by
            intro y hy
            have yx := (mem_erase.mp hy).2
            have t := miss y yx
            have w := loss (E:=E) (show y ∉ L from fun h => (mem_sdiff.mp (lt' h)).2 yx)
            omega)
        have r := card_erase_add_one x0
        have k := card_le_card (show L ⊆ nb E L x from fun y hy => mem_nb.mpr ⟨hy,xl y hy⟩)
        omega
      rw [← add_sum_erase L _ ha] at f
      have p : (∑ y ∈ L.erase a, (nb E X y).card) ≤ (L.erase a).card*4 := by
        rw [← sum_const_nat (s:=L.erase a) (f:=fun _ => 4) (m:=4) (by intros; rfl)]
        exact sum_le_sum fun y hy => by have := sl y (mem_erase.mp hy).2; omega
      have t := sl a ha
      have := card_erase_add_one ha
      omega
    have high (y) (hy : y ∈ A) : 3 ≤ (nb E L y).card := by
      have t := smallB y hy
      have dy := dg y (zs (az hy))
      have bound : nb E Z y ⊆ nb E X y ∪ nb E L y := by
        intro w hw
        obtain ⟨wz,e⟩ := mem_nb.mp hw
        by_cases j : w ∈ X
        · exact mem_union_left _ (mem_nb.mpr ⟨j,e⟩)
        exact mem_union_right _ (mem_nb.mpr ⟨mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨zs wz,j⟩,(mem_sdiff.mp wz).2⟩,e⟩)
      have up := le_trans (card_le_card bound) (card_union_le _ _)
      have k := full y (azl hy)
      have al := card_le_card azl
      omega
    have ca := high a ha
    obtain ⟨y,yh⟩ := card_pos.mp (show 0 < (nb E L a ∩ A).card by
      have := inter_est (nb_sub E L a) azl
      omega)
    obtain ⟨yn,ya⟩ := mem_inter.mp yh
    have cy := high y ya
    obtain ⟨w,wh⟩ := card_pos.mp (show 0 < (nb E L a ∩ nb E L y).card by
      have := inter_est (nb_sub E L a) (nb_sub E L y)
      omega)
    obtain ⟨wn,wy⟩ := mem_inter.mp wh
    have yw := (mem_nb.mp wy).2
    have ne : y ≠ w := by rintro rfl; exact hi _ yw
    obtain ⟨v,vh⟩ := card_pos.mp (show 0 < (nb E L a \ {y,w}).card by
      have := le_card_sdiff ({y,w} : Finset V) (nb E L a)
      have : ({y,w} : Finset V).card ≤ 2 := card_le_two
      omega)
    obtain ⟨vn,vnw⟩ := mem_sdiff.mp vh
    have nx : x ∉ L := fun h => (mem_sdiff.mp (lt' h)).2 x0
    have vx : x ≠ v := fun h => nx (h.symm ▸ (mem_nb.mp vn).1)
    let K := insert x (nb E L a)
    have kn : K ⊆ nb E s a := insert_subset
      (mem_nb.mpr ⟨xs x0,hs (xl a (azl ha))⟩) (nb_mono E (Subset.trans lt' ts) a)
    have mx : Mat E K 2 := by
      have yx : y ≠ x := fun h => nx (h ▸ (mem_nb.mp yn).1)
      have wx : w ≠ x := fun h => nx (h ▸ (mem_nb.mp wn).1)
      refine ⟨y,mem_insert_of_mem yn,w,mem_insert_of_mem wn,ne,yw,
        x,mem_sdiff.mpr ⟨mem_insert_self _ _,by simp [yx.symm,wx.symm]⟩,v,
        mem_sdiff.mpr ⟨mem_insert_of_mem vn,vnw⟩,vx,xl v (mem_nb.mp vn).1,True.intro⟩
    let P := (nb E X a).erase x
    have p : 3 ≤ P.card := by
      have t := full a (azl ha)
      have k : x ∈ nb E X a := mem_nb.mpr ⟨x0,hs (xl a (azl ha))⟩
      unfold P; rw [card_erase_of_mem k]; omega
    have qq : 10 ≤ (nb E H a).card := by
      have v := outside_count E s H a
      change _ ≤ (nb E Z a).card + _ at v
      omega
    have ah : Disjoint K (nb E H a) := by
      apply disjoint_left.mpr
      intro z hz hj
      have zh := (mem_nb.mp hj).1
      rcases mem_insert.mp hz with rfl|h0
      · exact (mem_sdiff.mp (ht zh)).2 x0
      exact (mem_sdiff.mp (mem_nb.mp h0).1).2 zh
    have ak : Disjoint K P := by
      apply disjoint_left.mpr
      intro z hz hj
      obtain ⟨no,zz⟩ := mem_erase.mp hj
      have zl := (mem_nb.mp ((mem_insert.mp hz).resolve_left no)).1
      exact (mem_sdiff.mp (lt' zl)).2 (mem_nb.mp zz).1
    apply red
    obtain ⟨rfl,rfl⟩ := pm
    have ps := Subset.trans (erase_subset x (nb E X a)) (nb_mono E xs a)
    refine ⟨a,zs (az ha),join (k:=2) (j:=3) mx ?_ kn
      (union_subset ps (nb_mono E hsub a)) (disjoint_union_right.mpr ⟨ak,ah⟩)⟩
    apply across (P:=P) (Q:=nb E H a) subset_union_left subset_union_right
      (disjoint_left.mpr fun _ t j => (mem_sdiff.mp (ht (mem_nb.mp j).1)).2
        (mem_nb.mp (mem_erase.mp t).2).1) p
    intro y hy
    have yx := (mem_nb.mp (mem_erase.mp hy).2).1
    have gy := dg y (xs yx)
    have sub : nb E s y ⊆ T := fun w hw =>
      mem_sdiff.mpr ⟨(mem_nb.mp hw).1,fun wx => cl y yx w wx (mem_nb.mp hw).2⟩
    have k := inter_est sub (Subset.trans (nb_sub E H a) ht)
    have sub' : nb E s y ∩ nb E H a ⊆ nb E (nb E H a) y := fun w hw =>
      mem_nb.mpr ⟨(mem_inter.mp hw).2,(mem_nb.mp (mem_inter.mp hw).1).2⟩
    have := card_le_card sub'
    omega
  have xl : x ∈ L := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zs hx,zz⟩,(mem_sdiff.mp hx).2⟩
  have xl' : A ⊆ L.erase x := fun y hy =>
    mem_erase.mpr ⟨by intro e; subst y; exact hi _ (mem_nb.mp (ap hy)).2,azl hy⟩
  have ca := card_le_card xl'
  have ce := card_erase_add_one xl
  have ac : A.card = 4 := by omega
  have complete (y) (hy : y ∈ A) (z) (hz : z ∈ A) (ne : y ≠ z) : E y z := by
    by_contra no
    have yL := azl hy
    have t := smallB y hy
    have dy := dg y (zs (az hy))
    have bound : nb E Z y ⊆ nb E X y ∪ (L.erase y).erase z := by
      intro w hw
      obtain ⟨wz,e⟩ := mem_nb.mp hw
      by_cases j : w ∈ X
      · exact mem_union_left _ (mem_nb.mpr ⟨j,e⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨by rintro rfl; contradiction,
        mem_erase.mpr ⟨by rintro rfl; exact hi _ e,mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨zs wz,j⟩,(mem_sdiff.mp wz).2⟩⟩⟩)
    have up := le_trans (card_le_card bound) (card_union_le _ _)
    have r1 := card_erase_add_one yL
    have r2 := card_erase_add_one (mem_erase.mpr ⟨ne.symm,azl hz⟩)
    have k := sl y yL
    omega

  have xa : x ∉ A := fun k => hi x (mem_nb.mp (ap k)).2
  let K := insert x (A.erase a)
  have kl : K ⊆ L := insert_subset xl (Subset.trans (erase_subset _ _) azl)
  have kn : K ⊆ nb E s a := by
    intro y hy
    refine mem_nb.mpr ⟨ts (lt' (kl hy)),?_⟩
    rcases mem_insert.mp hy with rfl|t
    · exact hs (mem_nb.mp (ap ha)).2
    exact complete a ha y (mem_erase.mp t).2 (mem_erase.mp t).1.symm
  have mx := Uniform.clique_matching (u:=K) (m:=2) (by
    unfold K
    rw [card_insert_of_notMem (fun h => xa (mem_erase.mp h).2),card_erase_of_mem ha]; omega) (by
      intro y hy w hw ne
      rcases mem_insert.mp hy with rfl|yh
      · exact (mem_nb.mp (ap (mem_erase.mp ((mem_insert.mp hw).resolve_left ne.symm)).2)).2
      rcases mem_insert.mp hw with rfl|j
      · exact hs (mem_nb.mp (ap (mem_erase.mp yh).2)).2
      exact complete y (mem_erase.mp yh).2 w (mem_erase.mp j).2 ne)
  have dx' := outside_count E s H a
  change _ ≤ (nb E Z a).card + _ at dx'
  have el := card_erase_add_one (azl ha)
  have p : 3 ≤ (nb E X a).card := by
    have sub : nb E Z a ⊆ nb E X a ∪ L.erase a := by
      intro w hw
      obtain ⟨wz,e⟩ := mem_nb.mp hw
      by_cases j : w ∈ X
      · exact mem_union_left _ (mem_nb.mpr ⟨j,e⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨by rintro rfl; exact hi _ e,
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zs wz,j⟩,(mem_sdiff.mp wz).2⟩⟩)
    have k := le_trans (card_le_card sub) (card_union_le _ _)
    omega
  have qq : 10 ≤ (nb E H a).card := by omega
  have ah : Disjoint K (nb E H a) := disjoint_left.mpr fun _ h j =>
    (mem_sdiff.mp (kl h)).2 (mem_nb.mp j).1
  have ax : Disjoint K (nb E X a) := disjoint_left.mpr fun _ h j =>
    (mem_sdiff.mp (lt' (kl h))).2 (mem_nb.mp j).1
  apply red
  obtain ⟨rfl,rfl⟩ := pm
  refine ⟨a,zs (az ha),join (k:=2) (j:=3) mx ?_ kn
    (union_subset (nb_mono E xs a) (nb_mono E hsub a)) (disjoint_union_right.mpr ⟨ax,ah⟩)⟩
  apply across (P:=nb E X a) (Q:=nb E H a) subset_union_left subset_union_right
    (disjoint_left.mpr fun _ h j => (mem_sdiff.mp (ht (mem_nb.mp j).1)).2 (mem_nb.mp h).1) p
  intro y hy
  have yx := (mem_nb.mp hy).1
  have gy := dg y (xs yx)
  have sub : nb E s y ⊆ T := fun w hw =>
    mem_sdiff.mpr ⟨(mem_nb.mp hw).1,fun wx => cl y yx w wx (mem_nb.mp hw).2⟩
  have k := inter_est sub (Subset.trans (nb_sub E H a) ht)
  have sub' : nb E s y ∩ nb E H a ⊆ nb E (nb E H a) y := fun w hw =>
    mem_nb.mpr ⟨(mem_inter.mp hw).2,(mem_nb.mp (mem_inter.mp hw).1).2⟩
  have := card_le_card sub'
  omega

#print axioms ten_split
end Fan
