import TinyEightLink

namespace Fan.TinyEight.Board
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s X H L A B P Q K U : Finset V} {x y z w u v h : V}

variable (g : Board E s X)
include g

private theorem touch (ut : u ∈ s \ X) : 1 ≤ (nb E X u).card := by
  by_contra bad
  obtain ⟨us,ux⟩ := mem_sdiff.mp ut
  have miss (x) (hx : x ∈ X) (e : E u x) : False :=
    bad (card_pos.mpr ⟨x,mem_nb.mpr ⟨hx,e⟩⟩)
  apply no_clique9 g.sym g.irr g.size g.red g.blue g.deg g.no
    (insert_subset us g.sub) (by rw [card_insert_of_notMem ux,g.card])
  intro a ha b hb
  rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
  · exact g.irr _
  · exact miss _ hb'
  · exact fun e => miss _ ha' (g.sym e)
  exact g.cl a ha' b hb'

private theorem bridge (ht : h ∈ s \ X)
    (zt : z ∈ s \ X) (ut : u ∈ s \ X) (zu : z ≠ u)
    (hz : E h z) (hu : E h u)
    (pq : 2 ≤ (nb E (nb E X h) z).card)
    (uq : 1 ≤ (nb E (nb E X h) u).card)
    (kh : K ⊆ nb E (s \ X) h) (ck : 2 ≤ K.card) (zn : z ∉ K) (un : u ∉ K)
    (hk : ∀ a ∈ K, 4 ≤ (nb E (nb E X h) a).card) : False := by
  let W := insert z (insert u K)
  let R := nb E X h
  have ws : W ⊆ nb E (s \ X) h := insert_subset (mem_nb.mpr ⟨zt,hz⟩)
    (insert_subset (mem_nb.mpr ⟨ut,hu⟩) kh)
  have cw : 4 ≤ W.card := by
    unfold W
    rw [card_insert_of_notMem (by simp [zu,zn]),card_insert_of_notMem un]
    omega
  have sep : Disjoint W R := disjoint_left.mpr fun _ hw hr =>
    (mem_sdiff.mp (mem_nb.mp (ws hw)).1).2 (mem_nb.mp hr).1
  apply g.red
  refine ⟨h,(mem_sdiff.mp ht).1,cross_match (Subset.trans ws (nb_mono _ sdiff_subset h))
    (nb_mono E g.sub h) sep ?_⟩
  intro C c D d off
  have lim (i) (ic : i ∈ C) : (nb E R i).card + D.card ≤ R.card := by
    have cut : Disjoint (nb E R i) D := disjoint_left.mpr
      (fun j jn jd => off i ic j jd (mem_nb.mp jn).2)
    rw [← card_union_of_disjoint cut]
    exact card_le_card (union_subset (nb_sub _ _ _) d)
  have cm := card_le_card c
  change C.card + D.card + 4 ≤ W.card + R.card
  by_contra bad
  have nk (i) (ic : i ∈ C) : i ∉ K := by
    intro ik
    have l := lim i ic
    have k := hk i ik
    unfold R at *
    omega
  have sub : C ⊆ {z,u} := by
    intro i ih
    have t := c ih
    have a := nk i ih
    simp only [W,mem_insert,mem_singleton] at t ⊢
    tauto
  have s' := le_trans (card_le_card sub) card_le_two
  have nz : z ∉ C := by
    intro zc
    have t := lim z zc
    unfold R at *
    omega
  have su : C ⊆ {u} := by
    intro i ih
    have t := sub ih
    simp only [mem_insert,mem_singleton] at t ⊢
    grind
  have m := card_le_card su
  rw [card_singleton] at m
  have rr : D.card ≤ R.card := card_le_card d
  obtain ⟨a,ac⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain rfl := mem_singleton.mp (su ac)
  have t := lim _ ac
  unfold R at *
  omega

private theorem two_high (dx : 5 ≤ (nb E X h).card)
    (p : 5 ≤ (nb E X z).card) : 2 ≤ (nb E (nb E X h) z).card := by
  have := inter_est (nb_sub E X h) (nb_sub E X z)
  have := g.card
  rw [codeg]
  omega

private theorem cap (zt : z ∈ s \ X) (p : (nb E X z).card = 5)
    (ax : A ⊆ X) (bq : B ⊆ nb E (s \ X) z)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    (ca : 2 ≤ A.card) (kb : K ⊆ B) (high : ∀ x ∈ K, 5 ≤ (nb E X x).card)
    (hk : h ∈ K) (ub : u ∈ B) (hu : E h u) (good : 3 ≤ A.card ∨ u ∈ K)
    (rh : P ⊆ nb E K h) (cp : 2 ≤ P.card) (un : u ∉ P) : False := by
  have bt := Subset.trans bq (nb_sub _ _ _)
  have ht := bt (kb hk)
  have ut := bt ub
  have all (i) (ib : i ∈ B) : nb E X i ⊆ X \ A := by
    intro a ha
    exact mem_sdiff.mpr ⟨(mem_nb.mp ha).1,fun e => off a e i ib (g.sym (mem_nb.mp ha).2)⟩
  have d := high h hk
  have cx := g.card
  have c := card_sdiff_add_card_eq_card ax
  have large (i) (ik : i ∈ K) : 4 ≤ (nb E (nb E X h) i).card := by
    have := inter_est (all h (kb hk)) (all i (kb ik))
    have := high i ik
    rw [codeg]
    omega
  have uq : 1 ≤ (nb E (nb E X h) u).card := by
    rcases good with a|ik
    · have := inter_est (all h (kb hk)) (all u ub)
      have := g.touch ut
      rw [codeg]
      omega
    exact le_trans (by decide) (large u ik)
  have zn (i) (ib : i ∈ B) : z ≠ i := fun e => g.irr z (e.symm ▸ (mem_nb.mp (bq ib)).2)
  have pre := Subset.trans rh (nb_mono E (Subset.trans kb bt) h)
  exact g.bridge ht zt ut (zn u ub) (g.sym (mem_nb.mp (bq (kb hk))).2) hu
    (g.two_high d (by omega)) uq pre cp
    (fun e => zn _ (kb (mem_nb.mp (rh e)).1) rfl) un
    (fun _ e => large _ (mem_nb.mp (rh e)).1)

private theorem cap_one (zt : z ∈ s \ X) (p : (nb E X z).card = 5)
    (ax : A ⊆ X) (bq : B ⊆ nb E (s \ X) z)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    (ca : 3 ≤ A.card) (cb : 5 ≤ B.card)
    (kb : K ⊆ B) (high : ∀ x ∈ K, 5 ≤ (nb E X x).card)
    (no : ¬ Mat (co E) B 2) (h) (hk : h ∈ K) :
    (nb E K h).card < 2 := by
  by_contra! bad
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp bad
  obtain ⟨ak,eha⟩ := mem_nb.mp ha
  obtain ⟨bk,ehb⟩ := mem_nb.mp hb
  have ah : a ≠ h := fun e => g.irr h (e ▸ eha)
  have bh : b ≠ h := fun e => g.irr h (e ▸ ehb)
  have aB := kb ak
  have bB := kb bk
  have hB := kb hk
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < (B \ {h,a,b}).card by
    have := le_card_sdiff ({h,a,b} : Finset V) B
    have : ({h,a,b} : Finset V).card ≤ 3 := card_le_three
    omega)
  obtain ⟨ub,un⟩ := mem_sdiff.mp hu
  obtain ⟨vb,vn⟩ := mem_sdiff.mp hv
  simp only [mem_insert,mem_singleton] at un vn
  have uh : ¬ E h u := by
    intro hu
    exact g.cap zt p ax bq off (by omega) kb high hk ub hu (.inl ca)
      (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [card_insert_of_notMem (by simp [ab]),card_singleton]) (by simp; grind)
  have eab : E a b := by
    by_contra e
    apply no
    refine ⟨h,hB,u,ub,by grind,⟨by grind,uh⟩,a,?_,b,?_,ab,⟨ab,e⟩,trivial⟩ <;>
      simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
  have va : ¬ E a v := by
    intro av
    have n1 : h ∈ nb E K a := mem_nb.mpr ⟨hk,g.sym eha⟩
    have n2 : b ∈ nb E K a := mem_nb.mpr ⟨bk,eab⟩
    exact g.cap zt p ax bq off (by omega) kb high ak vb av (.inl ca)
      (insert_subset n1 (singleton_subset_iff.mpr n2))
      (by rw [card_insert_of_notMem (by simp [bh.symm]),card_singleton]) (by simp; grind)
  apply no
  refine ⟨h,hB,u,ub,by grind,⟨by grind,uh⟩,a,?_,v,?_,by grind,⟨by grind,va⟩,trivial⟩ <;>
    simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind

private theorem gap (zt : z ∈ s \ X) (p : (nb E X z).card = 5)
    (ax : A ⊆ X) (bq : B ⊆ nb E (s \ X) z)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    (ca : 2 ≤ A.card) (cb : 5 ≤ B.card)
    (kb : K ⊆ B) (high : ∀ x ∈ K, 5 ≤ (nb E X x).card)
    (ck : 3 ≤ K.card) (ak : 6 ≤ A.card + K.card)
    (no : ¬ Mat (co E) B 2) :
    ∃ i ∈ K, ∃ j ∈ K, i ≠ j ∧ ¬ E i j := by
  by_contra! cl
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < K.card by omega)
  have sub : K.erase a ⊆ nb E K a := by
    intro i ih
    obtain ⟨ne,ik⟩ := mem_erase.mp ih
    exact mem_nb.mpr ⟨ik,cl a ha i ik ne.symm⟩
  by_cases big : 3 ≤ A.card
  · have d := g.cap_one zt p ax bq off big cb kb high no a ha
    have e := card_erase_add_one ha
    have m := card_le_card sub
    omega
  have t : K \ {a,b} ⊆ K.erase a := by
    intro i ih
    obtain ⟨ik,ni⟩ := mem_sdiff.mp ih
    exact mem_erase.mpr ⟨fun e => ni (mem_insert.mpr (Or.inl e)),ik⟩
  refine g.cap zt p ax bq off ca kb high ha (kb hb) (cl a ha b hb ab)
    (.inr hb) (Subset.trans t sub) ?_ (by simp)
  have := le_card_sdiff ({a,b} : Finset V) K
  have : ({a,b} : Finset V).card ≤ 2 := card_le_two
  omega

private theorem prepare (zt : z ∈ s \ X) (p : (nb E X z).card = 5)
    (q : (nb E (s \ X) z).card = 6)
    (hq : H ⊆ nb E (s \ X) z) (ch : H.card = 4)
    (high : ∀ v ∈ H, 5 ≤ (nb E X v).card) :
    ∃ B ⊆ nb E (s \ X) z, 3 ≤ (B ∩ H).card ∧ 2 ≤ (B \ H).card ∧
      ¬ Mat (co E) B 2 ∧ ∃ i ∈ B ∩ H, ∃ j ∈ B ∩ H, i ≠ j ∧ ¬ E i j := by
  have sep : Disjoint (nb E X z) (nb E (s \ X) z) :=
    disjoint_left.mpr fun _ h j => (mem_sdiff.mp (mem_nb.mp j).1).2 (mem_nb.mp h).1
  obtain ⟨A,ap,B,bq,off,sz⟩ := absent_cross (nb_mono E g.sub z)
    (nb_mono E (show s \ X ⊆ s from sdiff_subset) z) sep (m:=4)
    (fun m => g.red ⟨z,(mem_sdiff.mp zt).1,m⟩)
  have ax := Subset.trans ap (nb_sub E X z)
  have bt := Subset.trans bq (nb_sub E (s \ X) z)
  have ac := card_le_card ap
  have bc := card_le_card bq
  have reach := inter_est bq hq
  have ca : 2 ≤ A.card := by omega
  have le : A.card ≤ 3 := by
    obtain ⟨v,vh⟩ := card_pos.mp (show 0 < (B ∩ H).card by omega)
    obtain ⟨vb,vh⟩ := mem_inter.mp vh
    have no : nb E X v ⊆ X \ A := by
      intro i ih
      exact mem_sdiff.mpr ⟨(mem_nb.mp ih).1,fun ia => off i ia v vb (g.sym (mem_nb.mp ih).2)⟩
    have h := high v vh
    have a := card_le_card no
    have c := card_sdiff_add_card_eq_card ax
    have t := g.card
    omega
  have cb : 5 ≤ B.card := by omega
  have no : ¬ Mat (co E) B 2 := fun m =>
    g.blue (rectangle_fan (r:=3) (l:=1) g.sym g.sub g.cl ax bt off m
      (by decide) (by rw [g.card]) ca cb)
  have kd (v) (vh : v ∈ B ∩ H) := high v (mem_inter.mp vh).2
  have ck := card_le_card (show B ∩ H ⊆ H from inter_subset_right)
  refine ⟨B,bq,by omega,?_,no,g.gap zt p ax bq off ca cb inter_subset_left kd
    (by omega) (by omega) no⟩
  have eq : B \ (B ∩ H) = B \ H := by
    ext i
    simp only [mem_sdiff,mem_inter]
    tauto
  have e := card_sdiff_add_card_eq_card (show B ∩ H ⊆ B from inter_subset_left)
  rw [eq] at e
  by_contra bad
  have h := g.cap_one zt p ax bq off (by omega) cb inter_subset_left kd no
  exact no (mat_mono (blue_match_general (by decide : 2 ≤ 2) (by omega) h) inter_subset_left)

theorem five (zt : z ∈ s \ X) (p : (nb E X z).card = 5)
    (q : (nb E (s \ X) z).card = 6) (ht : H ⊆ s \ X)
    (high : ∀ y ∈ H, 5 ≤ (nb E X y).card) : (nb E H z).card < 4 := by
  by_contra! bad
  obtain ⟨F,fh,cf⟩ := exists_subset_card_eq bad
  have fq := Subset.trans fh (nb_mono E ht z)
  have hF (a) (ha : a ∈ F) := high a (mem_nb.mp (fh ha)).1
  obtain ⟨B,bq,ck,cu,no,off⟩ := g.prepare zt p q fq cf hF
  have sep : Disjoint F (B \ F) := disjoint_left.mpr fun _ h j => (mem_sdiff.mp j).2 h
  have ks : B ∩ F ⊆ B := inter_subset_left
  have us : B \ F ⊆ B := sdiff_subset
  obtain ⟨i,hi,j,hj,ij,nij⟩ := off
  obtain ⟨c,hc,cn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset V).card < (B ∩ F).card from lt_of_le_of_lt card_le_two (by omega))
  have ib := ks hi
  have jb := ks hj
  have cb := ks hc
  have iF := (mem_inter.mp hi).2
  have jF := (mem_inter.mp hj).2
  have cF := (mem_inter.mp hc).2
  simp only [mem_insert,mem_singleton] at cn
  have see (u) (hu : u ∈ B \ F) : E c u := by
    by_contra e
    obtain ⟨ub,nu⟩ := mem_sdiff.mp hu
    apply no
    refine ⟨i,ib,j,jb,ij,⟨ij,nij⟩,c,?_,u,?_,by grind,⟨by grind,e⟩,trivial⟩ <;>
      simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp cu
  have ub := us hu
  have vb := us hv
  have nu := (mem_sdiff.mp hu).2
  have nv := (mem_sdiff.mp hv).2
  have iu : ¬ E i u := fun e =>
    g.link zt p fq cf hF (Subset.trans us bq) sep i c u v iF cF hu hv
      (by grind) uv e (see _ hv)
  have jv : ¬ E j v := fun e =>
    g.link zt p fq cf hF (Subset.trans us bq) sep j c v u jF cF hv hu
      (by grind) uv.symm e (see _ hu)
  apply no
  refine ⟨i,ib,u,ub,by grind,⟨by grind,iu⟩,j,?_,v,?_,by grind,⟨by grind,jv⟩,trivial⟩ <;>
    simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind

#print axioms five
end Fan.TinyEight.Board
