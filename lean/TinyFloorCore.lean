import SevFloor
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z I A B : Finset V}
  {x y z : V}
namespace Tiny

def NoNear (E : V → V → Prop) (s : Finset V) : Prop :=
  ∀ Z ⊆ s, Z.card = 12 → ∀ I ⊆ Z, 4 ≤ I.card → (∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) →
    (∀ y ∈ s \ Z, (nb E (s \ Z) y).card < 4) →
    (∀ y ∈ s \ Z, I ⊆ nb E Z y ∨ 11 ≤ (nb E Z y).card) → False

structure Board (E : V → V → Prop) (s X : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 25
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 6
  deg : ∀ v ∈ s, 10 ≤ (nb E s v).card
  sub : X ⊆ s
  card : X.card = 10
  cl : ∀ v ∈ X, ∀ w ∈ X, ¬ E v w
  near : NoNear E s

namespace Board
variable (g : Board E s X)
include g

theorem large_side (tt : Y ⊆ s \ X) (big : 14 ≤ Y.card)
    (low : ∀ y ∈ Y, (nb E Y y).card < 4) : False := by
  have ts : Y ⊆ s := Subset.trans tt sdiff_subset
  have xc := g.card
  obtain ⟨R,rt,cr,mr⟩ := Witness.pack (NarrowFloor.exists_edges g.sym g.irr
    (by decide : 2 ≤ 4) (by decide) (by decide) g.blue ts (by omega) low)
  have co1 (y) (hy : y ∈ Y) : (nb (co E) X y).card ≤ 1 := by
    by_contra bad
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (Nat.lt_of_not_ge bad)
    have q := colour_balance E hy
    have r := low _ hy
    have sub : nb (co E) Y y ⊆ nb (co E) s y \ {u,v} := by
      intro z hz
      have zt := (mem_nb.mp hz).1
      have ux := (mem_nb.mp hu).1
      have vx := (mem_nb.mp hv).1
      have out := (mem_sdiff.mp (tt zt)).2
      exact mem_sdiff.mpr ⟨nb_mono _ ts _ hz,by simp only [mem_insert,mem_singleton]; grind⟩
    apply g.blue
    refine ⟨y,ts hy,u,nb_mono _ g.sub _ hu,v,nb_mono _ g.sub _ hv,uv,
      ⟨uv,g.cl u (mem_nb.mp hu).1 v (mem_nb.mp hv).1⟩,
      mat_mono (blue_match_general (by decide : 4 ≤ 5) (by change 10 ≤ (nb (co E) Y y).card; omega) ?_) sub⟩
    exact fun z hz => lt_of_le_of_lt (card_le_card (nb_mono E (nb_sub _ _ _) z))
      (low z (mem_nb.mp hz).1)
  have c := Witness.cost (a:=1) (b:=1) (T:=R) (Z:=X) g.sym (by
    intro u hu
    exact (Witness.at_least_one g.red (g.sub hu) (Subset.trans rt ts) mr).resolve_right
      (fun h => (mem_sdiff.mp (tt (rt h))).2 hu)) (fun u hu => co1 u (rt hu))
  omega

/-- At most two vertices outside the clique can be included in Z. -/
theorem split (zs : Z ⊆ s) (cz : Z.card = 12)
    (iz : I ⊆ Z) (ci : 4 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v)
    (ix : I ⊆ X) (small : (Z \ X).card ≤ 2)
    (hx : x ∈ s \ Z) : I ⊆ nb E Z x ∨ 11 ≤ (nb E Z x).card := by
  have hs := g.sym
  have blue := g.blue
  let n := 6
  have iss := iz
  by_cases yes : I ⊆ nb E Z x
  · exact Or.inl yes
  right
  obtain ⟨a,ha,na⟩ := not_subset.mp yes
  have az := iss ha
  obtain ⟨hx,nx⟩ := mem_sdiff.mp hx
  have ax : co E a x :=
    ⟨fun h => nx (h ▸ az),fun e => na (mem_nb.mpr ⟨az,hs e⟩)⟩
  by_contra bad
  have ineq := le_card_sdiff (nb E Z x) Z
  obtain ⟨b,hb,ba⟩ := exists_mem_ne (show 1 < (Z \ nb E Z x).card by omega) a
  obtain ⟨hb,nb'⟩ := mem_sdiff.mp hb
  have xb : co E x b :=
    ⟨fun h => nx (h.symm ▸ hb),fun e => nb' (mem_nb.mpr ⟨hb,e⟩)⟩
  have left : 2*(n-1) ≤ (Z \ {a,b}).card := by
    have hd := le_card_sdiff ({a,b} : Finset V) Z
    have hp : ({a,b} : Finset V).card ≤ 2 := card_le_two
    omega
  let D := Z \ {a,b}
  let P := D \ X
  let Q := D ∩ X
  let k := P.card
  have cap : k ≤ 2 := le_trans (card_le_card
    (sdiff_subset_sdiff (show D ⊆ Z from sdiff_subset) (Subset.refl X))) small
  have count : k + Q.card = D.card := card_sdiff_add_card_inter D X
  have mat : Mat (co E) (Z \ {a,b}) (n-1) := by
    rw [← Nat.sub_add_cancel (show k ≤ n-1 by omega)]
    apply blue_mixed_match (P:=P) (Q:=Q) (m:=1) sdiff_subset inter_subset_left
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2)
      (by omega) (by unfold D at count; omega) _ (le_refl k)
    · intro v hv
      have sub : I \ {a,b} ⊆ nb (co E) Q v := by
        intro w hw
        obtain ⟨wi,ne⟩ := mem_sdiff.mp hw
        exact mem_nb.mpr ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨iz wi,ne⟩,ix wi⟩,
          fun e => (mem_sdiff.mp hv).2 (e.symm ▸ ix wi),
          fun e => isol w wi v (mem_sdiff.mp (mem_sdiff.mp hv).1).1 (hs e)⟩
      have := le_card_sdiff ({a,b} : Finset V) I
      have hp : ({a,b} : Finset V).card ≤ 2 := card_le_two
      exact le_trans (by omega) (card_le_card sub)
    intro v hv
    have nil : nb E Q v = ∅ := eq_empty_of_forall_notMem fun w hw =>
      g.cl v (mem_inter.mp hv).2 w (mem_inter.mp (mem_nb.mp hw).1).2 (mem_nb.mp hw).2
    simp [nil]
  have rem : Z \ {a,b} ⊆ nb (co E) s a \ {x,b} := by
    intro u hu
    obtain ⟨hu,hout⟩ := mem_sdiff.mp hu
    have hu' := zs hu
    have ne := isol a ha u hu
    simp only [mem_insert,mem_singleton] at hout
    simp only [mem_sdiff,mem_nb,mem_insert,mem_singleton,co]
    grind
  apply blue
  refine ⟨a,zs az,?_⟩
  change Mat (co E) (nb (co E) s a) (n-1+1)
  exact ⟨x,mem_nb.mpr ⟨hx,ax⟩,b,mem_nb.mpr ⟨zs hb,ba.symm,isol a ha b hb⟩,
    xb.1,xb,mat_mono mat rem⟩


theorem pair_off (ax : A ⊆ X) (bt : B ⊆ s \ X)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) (ca : 4 ≤ A.card) (cb : 2 ≤ B.card)
    (need : 5 ≤ A.card ∨ ∀ v ∈ s \ X, (nb E X v).card ≠ 4) :
    False := by
  obtain ⟨F,fb,cf⟩ := exists_subset_card_eq cb
  let Z := X ∪ F
  have fx : Disjoint X F := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (bt (fb h'))).2 h
  have zs : Z ⊆ s := union_subset g.sub (Subset.trans fb (Subset.trans bt sdiff_subset))
  have cz : Z.card = 12 := by unfold Z; rw [card_union_of_disjoint fx,cf,g.card]
  have az : A ⊆ Z := Subset.trans ax subset_union_left
  have iso (u) (hu : u ∈ A) (v) (hv : v ∈ Z) : ¬ E u v := by
    rcases mem_union.mp hv with h|h
    · exact g.cl _ (ax hu) v h
    exact off u hu v (fb h)
  have sm : (Z \ X).card ≤ 2 := by
    rw [card_sdiff_of_subset (show X ⊆ Z from subset_union_left),cz,g.card]
  have cut (u) (hu : u ∈ s \ Z) := g.split zs cz az ca iso ax sm hu
  apply g.near Z zs cz A az (by omega) iso _ cut
  apply many_outside g.red (show s \ Z ⊆ s from sdiff_subset)
  intro u hu v hv
  have zz : s \ (s \ Z) = Z := by
    ext w
    simp only [mem_sdiff]
    exact ⟨fun h => Classical.byContradiction (fun n => h.2 ⟨h.1,n⟩),
      fun h => ⟨zs h,fun hh => hh.2 h⟩⟩
  rw [zz]
  have d (w) (hw : w ∈ s \ Z) : 5 ≤ (nb E Z w).card := by
    rcases cut w hw with h|h
    · rcases need with h5|no
      · exact le_trans h5 (card_le_card h)
      have xt : X ⊆ Z := subset_union_left
      have sub : A ⊆ nb E X w := fun _ j => mem_nb.mpr ⟨ax j,(mem_nb.mp (h j)).2⟩
      have wt : w ∈ s \ X := mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1,fun e => (mem_sdiff.mp hw).2 (xt e)⟩
      have q := no w wt
      have c := card_le_card sub
      have r := card_le_card (nb_mono E xt w)
      omega
    omega
  have a := d u hu
  have b := d v hv
  have t := inter_est (nb_sub E Z u) (nb_sub E Z v)
  rcases cut u hu with c|c
  · rcases cut v hv with f|f
    · exact le_trans (by omega) (card_le_card (subset_inter c f))
    omega
  omega


theorem pack_extra {D Q : Finset V} {k : ℕ}
    (ds : Q ⊆ D) (qx : Q ⊆ X) (c : 6+k ≤ Q.card)
    (mt : Mat (fun v w => v ∉ X ∧ co E v w) D k) : Mat (co E) D (3+k) := by
  induction k generalizing D Q with
  | zero =>
    exact mat_mono (Uniform.clique_matching (m:=3) c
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
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) (ca : 2 ≤ A.card) (cb : 4 ≤ B.card) :
    A.card + (B.filter (fun b => (nb E X b).card ≤ 6)).card ≤ 3 := by
  let L := B.filter (fun b => (nb E X b).card ≤ 6)
  by_cases large : 4 ≤ A.card
  · exact False.elim (g.blue (rectangle_fan (r:=3) (l:=3) (k:=0) g.sym g.sub g.cl ax bt off
      True.intro (by decide) (by rw [g.card]) large (by omega)))
  by_contra bad
  change ¬ A.card + L.card ≤ 3 at bad
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  let Q := X.erase x
  have qc : Q.card = 9 := by unfold Q; rw [card_erase_of_mem (ax hx),g.card]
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
  have m : Mat (fun v w => v ∉ X ∧ co E v w) (B ∪ Q) 3 := by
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

/-- A rectangle with few vertices on the clique side must have
    several vertices almost completely joined back into X. -/
theorem obstruct (zt : z ∈ s \ X) (high : 4 ≤ (nb E X z).card)
    (ax : A ⊆ X) (bt : B ⊆ s \ X) (bz : B ⊆ nb E (s \ X) z)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    (ca : 2 ≤ A.card) (cb : 2 ≤ B.card) (sum : 7 ≤ A.card + B.card) : False := by
  by_cases big : 5 ≤ A.card
  · exact g.pair_off ax bt off (by omega) cb (.inl big)
  by_cases mid : 4 ≤ A.card
  · exact g.blue (rectangle_fan (r:=3) (l:=3) (k:=0) g.sym g.sub g.cl ax bt off
      True.intro (by decide) (by rw [g.card]) mid (by omega))
  have cl (v) (hv : v ∈ B) (w) (hw : w ∈ B) (ne : v ≠ w) : E v w := by
    by_contra bad
    have m1 : Mat (co E) B 1 := ⟨v,hv,w,hw,ne,⟨ne,bad⟩,trivial⟩
    exact g.blue (rectangle_fan (r:=4) (l:=1) g.sym g.sub g.cl ax bt off m1
      (by decide) (by rw [g.card]) ca (by omega))
  let L := B.filter (fun b => (nb E X b).card ≤ 6)
  let G := B \ L
  have bl : A.card + L.card ≤ 3 := g.few ax bt off ca (by omega)
  have bg : G.card + L.card = B.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have gb : G ⊆ B := sdiff_subset
  have rich (v) (hv : v ∈ G) : 7 ≤ (nb E X v).card :=
    Nat.lt_of_not_ge fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨gb hv,h⟩)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < G.card by omega)
  let P := insert z (G.erase y)
  let Q := nb E X y
  have zn : z ∉ G := fun h => g.irr z (mem_nb.mp (bz (gb h))).2
  have pc : 4 ≤ P.card := by unfold P; simp [zn,card_erase_of_mem hy]; omega
  have pt : P ⊆ s \ X := insert_subset zt (Subset.trans (erase_subset _ _) (Subset.trans gb bt))
  have pn : P ⊆ nb E s y := by
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact mem_nb.mpr ⟨(mem_sdiff.mp zt).1,g.sym (mem_nb.mp (bz (gb hy))).2⟩
    obtain ⟨ne,h⟩ := mem_erase.mp h
    exact mem_nb.mpr ⟨(mem_sdiff.mp (bt (gb h))).1,cl y (gb hy) v (gb h) ne.symm⟩
  have qx : Q ⊆ X := nb_sub _ _ _
  have qc : 7 ≤ Q.card := rich y hy
  have xc := g.card
  apply g.red
  refine ⟨y,(mem_sdiff.mp (bt (gb hy))).1,cross_match pn (nb_mono E g.sub y)
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (pt h)).2 (qx h')) ?_⟩
  intro F fp D dq nil
  have fc := card_le_card fp
  have dc : D.card ≤ Q.card := card_le_card dq
  have lim (v) (hv : v ∈ F) : D.card + (nb E X v).card ≤ X.card := by
    have r := card_le_card (union_subset (Subset.trans dq qx) (nb_sub E X v))
    rw [card_union_of_disjoint (disjoint_left.mpr
      fun _ h j => nil v hv _ h (mem_nb.mp j).2)] at r
    exact r
  change F.card + D.card + 4 ≤ P.card + Q.card
  by_cases u : ∃ i ∈ F, i ≠ z
  · obtain ⟨i,fi,ne⟩ := u
    have h := rich i (mem_erase.mp ((mem_insert.mp (fp fi)).resolve_left ne)).2
    have d := lim _ fi
    omega
  have sub : F ⊆ {z} := fun i hi =>
    mem_singleton.mpr (Classical.byContradiction fun h => u ⟨i,hi,h⟩)
  have c := card_le_card sub
  rw [card_singleton] at c
  by_cases p : z ∈ F
  · have := lim z p
    omega
  have := card_eq_zero.mpr (eq_empty_of_forall_notMem
    (show ∀ i, i ∉ F from fun i hi => p ((mem_singleton.mp (sub hi)) ▸ hi)))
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

theorem no_block (zt : z ∈ s \ X) (high : 4 ≤ (nb E X z).card)
    (ht : Y ⊆ s \ X) (many : 4 ≤ (nb E Y z).card)
    (sum : 10 ≤ (nb E Y z).card + (nb E X z).card) :
    (nb E Y z).card ≤ 4 ∧ ∃ b ∈ nb E Y z, (nb E X b).card ≤ 4 := by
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
  by_cases sm : 2 ≤ B.card
  · exact False.elim (g.obstruct zt high ax bt (Subset.trans bq (nb_mono E ht z)) off
      (by omega) sm (by omega))
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have c := card_le_card (union_subset ax (nb_sub E X b))
  rw [card_union_of_disjoint (disjoint_left.mpr
    fun _ h j => off _ h b hb (g.sym (mem_nb.mp j).2)),g.card] at c
  exact ⟨by omega,b,bq hb,by omega⟩

theorem minimum (zt : z ∈ s \ X) (high : 4 ≤ (nb E X z).card) :
    6 ≤ (nb E X z).card := by
  by_contra bad
  have u := outside_count E s X z
  have v := g.deg z (mem_sdiff.mp zt).1
  have q := (g.no_block zt high (Subset.refl (s \ X)) (by omega) (by omega)).1
  omega

theorem full : False := by
  let T := s \ X
  let H := T.filter (fun v => 4 ≤ (nb E X v).card)
  let L := T \ H
  have ht : H ⊆ T := filter_subset _ _
  have ts : T ⊆ s := sdiff_subset
  have xt := g.card
  have tc : T.card = 15 := by unfold T; rw [card_sdiff_of_subset g.sub,g.size,xt]
  have lc : L.card ≤ 1 := by
    by_contra bad
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (Nat.lt_of_not_ge bad)
    have low (v) (hv : v ∈ L) : (nb E X v).card < 4 :=
      Nat.lt_of_not_ge fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h⟩)
    let A := X \ (nb E X a ∪ nb E X b)
    have ca : 4 ≤ A.card := by
      have h := card_union_le (nb E X a) (nb E X b)
      have t := le_card_sdiff (nb E X a ∪ nb E X b) X
      have l := low a ha
      have r := low b hb
      unfold A; omega
    have sub : ({a,b} : Finset V) ⊆ T :=
      insert_subset (mem_sdiff.mp ha).1 (singleton_subset_iff.mpr (mem_sdiff.mp hb).1)
    apply g.pair_off (show A ⊆ X from sdiff_subset) sub _ ca (by simp [ab]) (.inr ?_)
    · intro u hu v hv e
      obtain ⟨h,n⟩ := mem_sdiff.mp hu
      rcases mem_insert.mp hv with rfl|h'
      · exact n (mem_union_left _ (mem_nb.mpr ⟨h,g.sym e⟩))
      obtain rfl := mem_singleton.mp h'
      exact n (mem_union_right _ (mem_nb.mpr ⟨h,g.sym e⟩))
    intro v hv d
    have := g.minimum hv (by omega)
    omega
  have hc : 14 ≤ H.card := by
    have h : L.card + H.card = T.card := card_sdiff_add_card_eq_card ht
    omega
  apply g.large_side ht hc
  intro z hz
  by_contra bad
  have d := g.minimum (ht hz) (mem_filter.mp hz).2
  obtain ⟨_,b,hb,lo⟩ := g.no_block (ht hz) (mem_filter.mp hz).2 ht (by omega) (by omega)
  have hb' := (mem_nb.mp hb).1
  have := g.minimum (ht hb') (mem_filter.mp hb').2
  omega
end Board
end Tiny

theorem six_no_ten (hs : Sym E) (hi : Irr E)
    (size : s.card = 25) (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (no : Tiny.NoNear E s) (xs : X ⊆ s) (xc : 10 ≤ X.card)
    (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) : False := by
  obtain ⟨R,rx,cr⟩ := exists_subset_card_eq xc
  have g : Tiny.Board E s R :=
    ⟨hs,hi,size,red,blue,NarrowFloor.four_floor hs hi (by decide) size red blue,
      Subset.trans rx xs,cr,fun a ha b hb => cl a (rx ha) b (rx hb),no⟩
  exact g.full

theorem six_floor11_aux (hs : Sym E) (hi : Irr E)
    (size : s.card = 25) (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (no : Tiny.NoNear E s) : ∀ x ∈ s, 11 ≤ (nb E s x).card := by
  let n := 6
  by_contra badfloor
  push Not at badfloor
  obtain ⟨x,hx,bad⟩ := badfloor
  have h : s.erase x ⊆ nb E s x ∪ nb (co E) s x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    by_cases e : E x y
    · exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hy,e⟩))
    · exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hy,Ne.symm hne,e⟩))
  have c := le_trans (card_le_card h) (card_union_le _ _)
  rw [card_erase_of_mem hx,size] at c
  obtain ⟨u,sub,uc⟩ := exists_subset_card_eq
    (show 2*n+2 ≤ (nb (co E) s x).card by omega)
  have us : u ⊆ s := fun _ h => (mem_nb.mp (sub h)).1
  have nbm : ¬ Mat (co E) u n := fun mt => blue ⟨x,hx,mat_mono mt sub⟩
  obtain ⟨b,bu,hc,cl⟩ := second_rigid hs hi (by decide : 3 ≤ 4) (by omega) (by omega : u.card = 2*n+4-2) (fun h' => red (has_mono h' us)) nbm
  have xc (a) (ha : a ∈ b) : co E x a := (mem_nb.mp (sub (bu ha))).2
  have xt : x ∉ b := fun h' => (xc x h').1 rfl
  have sz : 2*n-2 ≤ (insert x b).card := by rw [card_insert_of_notMem xt]; omega
  have ss : insert x b ⊆ s := insert_subset hx (fun _ h' => us (bu h'))
  have cl' : ∀ a ∈ insert x b, ∀ w ∈ insert x b, ¬ E a w := by
    intro a ha w hw
    rcases mem_insert.mp ha with rfl | ma <;> rcases mem_insert.mp hw with rfl | mw
    · exact hi _
    · exact (xc _ mw).2
    · exact fun e => (xc _ ma).2 (hs e)
    · exact cl _ ma _ mw
  exact six_no_ten hs hi size red blue no ss sz cl'

#print axioms six_no_ten
#print axioms six_floor11_aux
end Fan
