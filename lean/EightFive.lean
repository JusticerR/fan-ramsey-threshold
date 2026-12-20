import EightFind
import NoSmall17
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s X L Y Z P Q I : Finset V} {x y z : V}
namespace EightFive
open Witness

theorem cover_match {k : ℕ} (hs : Sym E) (sep : Disjoint P Q)
    (ps : P ⊆ s) (qs : Q ⊆ s) (cp : 3*k ≤ P.card)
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
  size : s.card = 33
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 8
  deg : ∀ u ∈ s, 15 ≤ (nb E s u).card
  xs : X ⊆ s
  xc : X.card = 12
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
  refine ⟨x,g.xs hx,blue_mixed_match (m:=1) (r:=3) (k:=5) sub sq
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

theorem leaves : 9 ≤ (X.filter (fun x => (nb E L x).card = 1)).card := by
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
  have dc : D.card = 15 := by
    unfold D
    rw [card_union_of_disjoint sep,card_erase_of_mem hx,card_erase_of_mem hw,g.xc,lc]
  have low (a) (ha : a ∈ D) : (nb E D a).card < 7 := by
    have sub : nb E D a ⊆ nb E X a ∪ (L.erase w).erase a := by
      intro u hu
      obtain ⟨hu,e⟩ := mem_nb.mp hu
      rcases mem_union.mp hu with h|h
      · exact mem_union_left _ (mem_nb.mpr ⟨(mem_erase.mp h).2,e⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨by intro h; subst u; exact g.irr a e,h⟩)
    have c := le_trans (card_le_card sub) (card_union_le _ _)
    rcases mem_union.mp ha with h|h
    · have nil : nb E X a = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        exact g.cl a (mem_erase.mp h).2 v (mem_nb.mp hv).1 (mem_nb.mp hv).2
      rw [nil,card_empty] at c
      have f := card_le_card (erase_subset a (L.erase w))
      rw [card_erase_of_mem hw] at f
      omega
    have a0 := g.nt _ (mem_erase.mp h).2
    rw [card_erase_of_mem h,card_erase_of_mem hw] at c
    omega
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
    mat_mono (blue_match_general (E:=E) (t:=D.erase b) (by decide : 7 ≤ 7)
      (by rw [card_erase_of_mem hb,dc]) ?_) ?_⟩
  · exact fun v hv => lt_of_le_of_lt (card_le_card (nb_mono E (erase_subset _ _) v))
      (low _ (mem_erase.mp hv).2)
  · intro v hv
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    exact mem_sdiff.mpr ⟨xb hv,by simp [ne,(off v hv).symm]⟩
theorem finish : False := by
  let W := X ∪ L
  let Z := s \ W
  let J := X.filter (fun x => (nb E L x).card = 1)
  have jx : J ⊆ X := filter_subset _ _
  have jw : J ⊆ W := Subset.trans jx subset_union_left
  have cj : 9 ≤ J.card := g.leaves
  have ws : W ⊆ s := union_subset g.xs (Subset.trans g.ls sdiff_subset)
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint W Z := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
  have cw : W.card = 17 := by unfold W; rw [card_union_of_disjoint g.sep,g.xc,g.lc]
  have cz : Z.card = 16 := by unfold Z; rw [card_sdiff_of_subset ws,g.size,cw]
  have close (z) (hz : z ∈ Z) : (nb (co E) J z).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    obtain ⟨ha,_,na⟩ := mem_nb.mp ha
    obtain ⟨hb,_,nb'⟩ := mem_nb.mp hb
    obtain ⟨w,eq⟩ := card_eq_one.mp (mem_filter.mp ha).2
    have hw := (mem_nb.mp (show w ∈ nb E L a by simp [eq])).1
    have f := g.miss (jx ha) hw eq hz (fun e => na (g.sym e))
    exact nb' (mem_nb.mp (f (mem_union_left _ (mem_erase.mpr ⟨Ne.symm ne,jx hb⟩)))).2
  have common (z) (hz : z ∈ Z) (t) (ht : t ∈ Z) :
      7 ≤ (nb E J z ∩ nb E J t).card := by
    have m := inter_est (nb_sub E J z) (nb_sub E J t)
    have u := loss (E:=E) (show z ∉ J from fun h => (mem_sdiff.mp hz).2 (jw h))
    have v := loss (E:=E) (show t ∉ J from fun h => (mem_sdiff.mp ht).2 (jw h))
    have c1 := close z hz
    have c2 := close t ht
    omega
  have dz : ∀ z ∈ Z, (nb E Z z).card < 4 := by
    have sub : J ⊆ s \ Z := fun _ h =>
      mem_sdiff.mpr ⟨ws (jw h),fun hz => (mem_sdiff.mp hz).2 (jw h)⟩
    apply many_outside g.red zs
    intro z hz t ht
    exact le_trans (by decide : 4 ≤ 7) (le_trans (common z hz t ht)
      (card_le_card (inter_subset_inter (nb_mono _ sub z) (nb_mono _ sub t))))
  let I := Z \ active E Z
  have isub : I ⊆ Z := sdiff_subset
  have few : I.card < 6 := by
    by_contra bad
    apply EightFloor.near16 g.sym g.irr g.size g.red g.blue zs cz
      (fun z hz => by have := dz z hz; omega) isub (by omega)
    intro a ha b hb e
    exact (mem_sdiff.mp ha).2 (mem_active.mpr ⟨isub ha,card_pos.mpr ⟨b,mem_nb.mpr ⟨hb,e⟩⟩⟩)
  have miss_active (z) (hz : z ∈ Z) (x) (hx : x ∈ J) (bad : ¬ E x z) : z ∈ I := by
    obtain ⟨w,eq⟩ := card_eq_one.mp (mem_filter.mp hx).2
    have hw := (mem_nb.mp (show w ∈ nb E L x by simp [eq])).1
    have d := g.miss (jx hx) hw eq hz bad
    let A := X \ nb E X w
    let B := L.erase w
    let D := X.erase x ∪ B
    have ax : A ⊆ X := sdiff_subset
    have ad : A ⊆ X.erase x := by
      intro u hu
      obtain ⟨hu,off⟩ := mem_sdiff.mp hu
      refine mem_erase.mpr ⟨?_,hu⟩
      intro e
      subst u
      exact off (mem_nb.mpr ⟨hu,g.sym (mem_nb.mp (show w ∈ nb E L x by simp [eq])).2⟩)
    have mat : Mat E D 3 := by
      apply cover_match g.sym (Disjoint.mono ax (erase_subset _ _) g.sep)
        (Subset.trans ad subset_union_left) subset_union_right
      · have p := g.nt w hw
        have r := le_card_sdiff (nb E X w) X
        have xc := g.xc
        unfold A; omega
      · intro b hb
        exact le_trans (card_le_card (nb_mono _ ax b)) (g.nt b (mem_erase.mp hb).2)
      · intro u hu
        obtain ⟨v,hv,e⟩ := g.cover (ax hu)
        refine ⟨v,mem_erase.mpr ⟨?_,hv⟩,e⟩
        intro ve
        subst v
        exact (mem_sdiff.mp hu).2 (mem_nb.mpr ⟨ax hu,g.sym e⟩)
    obtain ⟨T,td,ct,mt⟩ := pack mat
    refine mem_sdiff.mpr ⟨hz,?_⟩
    intro act
    obtain ⟨v,hv⟩ := card_pos.mp (mem_active.mp act).2
    have vz := (mem_nb.mp hv).1
    obtain ⟨u,hu,ut⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < (nb E J z ∩ nb E J v).card by have := common z hz v vz; omega)
    obtain ⟨huz,huv⟩ := mem_inter.mp hu
    have uw := jw (mem_nb.mp huz).1
    have vu : v ≠ u := by intro e; exact (mem_sdiff.mp vz).2 (e.symm ▸ uw)
    apply g.red
    refine ⟨z,zs hz,v,nb_mono E zs z hv,u,nb_mono E (Subset.trans jw ws) z huz,vu,
      (mem_nb.mp huv).2,mat_mono mt ?_⟩
    intro t ht
    have tw : t ∈ W := union_subset_union (erase_subset _ _) (erase_subset _ _) (td ht)
    have tv : t ≠ v := by intro e; exact (mem_sdiff.mp vz).2 (e ▸ tw)
    have tu : t ≠ u := by intro e; exact ut (e ▸ ht)
    exact mem_sdiff.mpr ⟨d (td ht),by simp [tv,tu]⟩
  have bill : (I.biUnion (nb (co E) J)).card ≤ I.card * 1 := by
    refine le_trans card_biUnion_le ?_
    rw [← sum_const_nat (s:=I) (f:=fun _ => 1) (m:=1) (by intros; rfl)]
    exact sum_le_sum (fun i h => close i (isub h))
  obtain ⟨u,hu,off⟩ := exists_mem_notMem_of_card_lt_card
    (show (I.biUnion (nb (co E) J)).card < J.card by omega)
  have all (z) (hz : z ∈ Z) : E u z := by
    by_contra bad
    have ne : z ≠ u := by intro e; exact (mem_sdiff.mp hz).2 (e.symm ▸ jw hu)
    exact off (mem_biUnion.mpr ⟨z,miss_active z hz u hu bad,
      mem_nb.mpr ⟨hu,ne,fun e => bad (g.sym e)⟩⟩)
  obtain ⟨w,hw,e⟩ := g.cover (jx hu)
  have out : 8 ≤ (nb E Z w).card := by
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
    unfold Z; omega
  have no : ¬ Mat E Z (2+1) := by
    intro m
    obtain ⟨T,tz,ct,mt⟩ := pack m
    obtain ⟨v,hv,off⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < (nb E Z w).card by omega)
    have wz : w ∉ Z := fun h => (mem_sdiff.mp h).2 (mem_union_right _ hw)
    have vz := (mem_nb.mp hv).1
    have ne : w ≠ v := fun h => wz (h.symm ▸ vz)
    apply g.red
    refine ⟨u,ws (jw hu),w,mem_nb.mpr ⟨(mem_sdiff.mp (g.ls hw)).1,e⟩,
      v,mem_nb.mpr ⟨zs vz,all v vz⟩,ne,(mem_nb.mp hv).2,mat_mono mt ?_⟩
    intro a ha
    have aw : a ≠ w := fun p => wz (p ▸ tz ha)
    have av : a ≠ v := fun p => off (p ▸ ha)
    exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨zs (tz ha),all a (tz ha)⟩,by simp [aw,av]⟩
  have act := active_bound (d:=3) g.sym g.irr no (fun z hz => Nat.le_of_lt_succ (dz z hz))
  have := le_card_sdiff (active E Z) Z
  unfold I at few
  omega
end Board

theorem no_five (hs : Sym E) (hi : Irr E) (size : s.card = 33)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 8) : EightFind.Five E s := by
  intro X xs xc cl L ls lc nt
  have g : Board E s X L :=
    ⟨hs,hi,size,red,blue,EightFloor.eight_floor hs hi size red blue,xs,xc,cl,ls,lc,nt⟩
  exact g.finish
#print axioms no_five
end EightFive
end Fan
