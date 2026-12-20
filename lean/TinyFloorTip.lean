import TinyFloor
import NearSix
import CorePeel
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s X L Y Z P Q I : Finset V} {x y z : V}
namespace TinyTip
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
  size : s.card = 25
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 6
  deg : ∀ u ∈ s, 11 ≤ (nb E s u).card
  xs : X ⊆ s
  xc : X.card = 9
  cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b
  ls : L ⊆ s \ X
  lc : L.card = 4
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
  refine ⟨x,g.xs hx,blue_mixed_match (m:=1) (r:=2) (k:=4) sub sq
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

theorem leaves : 6 ≤ (X.filter (fun x => (nb E L x).card = 1)).card := by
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
  have dc : D.card = 11 := by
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
  have left : A.card ≤ 3 := by
    have v := card_le_card (erase_subset b (L.erase w))
    rw [card_erase_of_mem hw] at v
    unfold A
    omega
  have eq : D.erase b = B ∪ A := by
    ext i
    simp only [D,B,A,mem_erase,mem_union]
    grind
  have sum : B.card + A.card = 10 := by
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
  change Mat (co E) (nb (co E) s x \ {z,b}) 5
  rw [← Nat.sub_add_cancel (show A.card ≤ 5 by omega)]
  refine blue_mixed_match (m:=1) (r:=5-A.card) (k:=A.card) sa sb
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



theorem active (w : V) (hw : w ∈ L) (hx : x ∈ X) (ux : nb E L x = {w})
    (hz : z ∈ s \ (X ∪ L)) (bad : ¬ E x z) (hy : y ∈ s \ (X ∪ L)) (zy : E z y)
    (dy : 6 ≤ (nb E X y).card) : False := by
  have f := g.miss hx hw ux hz bad
  let R := insert y (L.erase w)
  have ys := (mem_sdiff.mp hy).1
  have ny := (mem_sdiff.mp hy).2
  have yx : y ∉ X := fun h => ny (mem_union_left _ h)
  have yl : y ∉ L := fun h => ny (mem_union_right _ h)
  have rp : R ⊆ nb E s z := insert_subset (mem_nb.mpr ⟨ys,zy⟩) (Subset.trans subset_union_right f)
  have rx : Disjoint R X := by
    apply disjoint_left.mpr
    intro i h j
    rcases mem_insert.mp h with rfl|a
    · exact yx j
    exact disjoint_left.mp g.sep j (mem_erase.mp a).2
  have xc := g.xc
  have lc := g.lc
  have rc : R.card = 4 := by unfold R; rw [card_insert_of_notMem (by simp [yl]),card_erase_of_mem hw,lc]
  have cx := card_erase_add_one hx
  apply g.red
  refine ⟨z,(mem_sdiff.mp hz).1,cross_match rp (Subset.trans subset_union_left f)
    (Disjoint.mono_right (erase_subset _ _) rx) ?_⟩
  intro A ar B bx off
  have ac := card_le_card ar
  have bc := card_le_card bx
  have bs := Subset.trans bx (erase_subset x X)
  by_cases ya : y ∈ A
  · have c := card_le_card (union_subset bs (nb_sub E X y))
    rw [card_union_of_disjoint (disjoint_left.mpr fun _ h j => off _ ya _ h (mem_nb.mp j).2)] at c
    omega
  have al : A ⊆ L := fun _ h => (mem_erase.mp
    ((mem_insert.mp (ar h)).resolve_left (fun e => ya (e ▸ h)))).2
  have cnt : B.card ≤ (L \ A).card * 3 := by
    have sub : B ⊆ (L \ A).biUnion (nb E X) := by
      intro b h
      obtain ⟨i,ih,e⟩ := g.cover (bs h)
      exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨ih,fun j => off i j b h (g.sym e)⟩,
        mem_nb.mpr ⟨bs h,g.sym e⟩⟩
    refine le_trans (card_le_card sub) (le_trans card_biUnion_le ?_)
    rw [← sum_const_nat (s:=L \ A) (m:=3) (f:=fun _ => 3) (by intros; rfl)]
    exact sum_le_sum fun i h => g.nt i (mem_sdiff.mp h).1
  rw [card_sdiff_of_subset al] at cnt
  by_contra h
  obtain ⟨i,ih⟩ := card_pos.mp (show 0 < A.card by omega)
  have eq := eq_of_subset_of_card_le bx (by omega)
  have ni := (mem_erase.mp ((mem_insert.mp (ar ih)).resolve_left (fun e => ya (e ▸ ih)))).1
  have np : i ∉ X := disjoint_left.mp rx (ar ih)
  have null (b) (h : b ∈ X) : ¬ E i b := by
    by_cases t : b = x
    · subst b
      intro e
      have r := mem_nb.mpr (show i ∈ L ∧ E x i from ⟨al ih,g.sym e⟩)
      rw [ux,mem_singleton] at r
      exact ni r
    exact off i ih b (eq.symm ▸ mem_erase.mpr ⟨t,h⟩)
  apply six_no_clique10 g.sym g.irr g.size g.red g.blue
    (insert_subset (mem_sdiff.mp (g.ls (al ih))).1 g.xs)
    (by rw [card_insert_of_notMem np,xc])
  intro a ha b hb
  rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hb with rfl|v
  · exact g.irr _
  · exact null _ v
  · exact fun e => null _ u (g.sym e)
  exact g.cl _ u _ v

theorem nofour (high : ∀ y ∈ s \ (X ∪ L), 6 ≤ (nb E X y).card) :
    ¬ Mat E (s \ (X ∪ L)) 4 := by
  intro m
  obtain ⟨x,h⟩ := card_pos.mp (show 0 < _ from lt_of_lt_of_le (by decide : 0 < 6) g.leaves)
  obtain ⟨hx,c⟩ := mem_filter.mp h
  obtain ⟨w,r⟩ := card_eq_one.mp c
  have hw := (mem_nb.mp (show w ∈ nb E L x by simp [r])).1
  obtain ⟨P,pt,pc,pm⟩ := pack m
  apply g.red
  refine ⟨x,g.xs hx,mat_mono pm ?_⟩
  intro z hz
  obtain ⟨y,hy,_,e,_⟩ := Core.peel (k:=3) g.sym pc pm hz
  exact mem_nb.mpr ⟨(mem_sdiff.mp (pt hz)).1,Classical.byContradiction fun a =>
    g.active w hw hx r (pt hz) a (pt hy) e (high y (pt hy))⟩

theorem three (no : Sev.NoSide E s 13)
    (low : ∀ y ∈ s \ (X ∪ L), (nb E (s \ (X ∪ L)) y).card < 4) :
    Mat E (s \ (X ∪ L)) 3 := by
  let Z := X ∪ L
  let H := s \ Z
  have zs : Z ⊆ s := union_subset g.xs (Subset.trans g.ls sdiff_subset)
  have cz : Z.card = 13 := by unfold Z; rw [card_union_of_disjoint g.sep,g.xc,g.lc]
  have ch : H.card = 12 := by unfold H; rw [card_sdiff_of_subset zs,g.size,cz]
  have hs : H ⊆ s := sdiff_subset
  by_contra bad
  have b := active_bound (d:=3) (m:=2) g.sym g.irr bad (fun v h => Nat.le_of_lt_succ (low v h))
  let I := H \ Fan.active E H
  have ci : 4 ≤ I.card := by
    have := le_card_sdiff (Fan.active E H) H
    unfold I H Z at *
    omega
  have iso (u) (hu : u ∈ I) (v) (hv : v ∈ H) (e : E u v) : False :=
    (mem_sdiff.mp hu).2 (mem_active.mpr ⟨(mem_sdiff.mp hu).1,card_pos.mpr ⟨v,mem_nb.mpr ⟨hv,e⟩⟩⟩)
  have lim (u) (hu : u ∈ Z) : 5 ≤ (nb E H u).card := by
    have c := outside_count E s Z u
    have d := g.deg u (zs hu)
    have r : nb E Z u ⊆ nb E X u ∪ L.erase u := by
      intro i h
      obtain ⟨h,e⟩ := mem_nb.mp h
      rcases mem_union.mp h with j|j
      · exact mem_union_left _ (mem_nb.mpr ⟨j,e⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨by rintro rfl; exact g.irr _ e,j⟩)
    have p := le_trans (card_le_card r) (card_union_le _ _)
    have l := g.lc
    unfold H
    rcases mem_union.mp hu with t|t
    · have f : nb E X u = ∅ := eq_empty_of_forall_notMem
        fun v h => g.cl u t v (mem_nb.mp h).1 (mem_nb.mp h).2
      rw [f,card_empty] at p
      have := card_le_card (erase_subset u L)
      omega
    have := card_erase_add_one t
    have := g.nt u t
    omega
  have cut (u) (hu : u ∈ Z) := TenCase.near_clique g.sym (by decide) g.blue hs ch
    (fun i ih => lt_trans (low i ih) (by decide)) sdiff_subset iso
    (mem_sdiff.mpr ⟨zs hu,fun h => (mem_sdiff.mp h).2 hu⟩)
  apply no Z zs cz
  apply many_outside g.red zs
  intro a ha b hb
  have p := lim a ha
  have q := lim b hb
  have c := inter_est (nb_sub E H a) (nb_sub E H b)
  change 4 ≤ (nb E H a ∩ nb E H b).card
  rcases cut a ha with f|f
  · rcases cut b hb with j|j
    · exact le_trans ci (card_le_card (subset_inter f j))
    omega
  omega

#print axioms nofour
#print axioms three
end Board
end TinyTip
end Fan
