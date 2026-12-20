import ThirteenLowMore
import ThirteenLowFinish
import CorePeel

/-!
Tightness for a matching plus a single vertex. If the vertex has
as many neighbours as there are endpoints, every matching endpoint
is compulsory and there are no other active vertices.
-/
namespace Fan.MaxFour
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z A B R T : Finset V} {x y z w u : V} {k : ℕ}

theorem mandatory_subset (hs : Sym E) (hi : Irr E) (rs : R ⊆ s) (xs : x ∈ s)
    (xr : x ∉ R) (big : 2*(k+1) ≤ (nb E R x).card)
    (mat : Mat E R (k+1)) (no : ¬ Mat E s (k+2)) :
    active E R ⊆ nb E R x ∧ (active E R).card ≤ 2*(k+1) := by
  obtain ⟨D,dr,cd,md⟩ := pack mat
  have sub : nb E R x ⊆ D := by
    intro i ih
    obtain ⟨ir,xi⟩ := mem_nb.mp ih
    by_contra id
    apply no
    refine ⟨x,xs,i,rs ir,by grind,xi,mat_mono md ?_⟩
    intro v hv
    have vr := dr hv
    refine mem_sdiff.mpr ⟨rs vr,?_⟩
    simp only [mem_insert,mem_singleton]
    grind
  have eq := eq_of_subset_of_card_le sub (by omega)
  rw [← cd,eq]
  suffices supp : active E R ⊆ D from ⟨supp,card_le_card supp⟩
  intro i ih
  obtain ⟨ir,di⟩ := mem_active.mp ih
  obtain ⟨j,hj⟩ := card_pos.mp di
  obtain ⟨jr,ij⟩ := mem_nb.mp hj
  have ne : i ≠ j := by rintro rfl; exact hi i ij
  by_contra id
  have jd : j ∈ D := by
    by_contra jn
    apply no
    refine ⟨i,rs ir,j,rs jr,ne,ij,mat_mono md ?_⟩
    intro v hv
    refine mem_sdiff.mpr ⟨rs (dr hv),?_⟩
    simp only [mem_insert,mem_singleton]
    grind
  obtain ⟨a,ad,ja,_,mr⟩ := Core.peel hs cd md jd
  have ar := dr ad
  have xa : E x a := (mem_nb.mp (show a ∈ nb E R x by rw [eq]; exact ad)).2
  have is' := rs ir
  have js := rs jr
  apply no
  refine ⟨x,xs,a,rs ar,by grind,xa,i,?_,j,?_,ne,ij,mat_mono mr ?_⟩
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · intro v hv
    have vd := (mem_sdiff.mp hv).1
    have vr := dr vd
    have vs := rs vr
    simp only [mem_sdiff,mem_insert,mem_singleton] at hv ⊢
    grind

/-- Every active vertex lost when deleting x, other than x itself,
has x as its only possible neighbour. -/
theorem after_delete (hs : Sym E) (R : Finset V) (x : V) :
    active E R \ insert x (active E (R.erase x)) ⊆ nb E R x := by
  intro i hi
  obtain ⟨ia,ni⟩ := mem_sdiff.mp hi
  obtain ⟨ir,di⟩ := mem_active.mp ia
  obtain ⟨j,hj⟩ := card_pos.mp di
  obtain ⟨jr,ij⟩ := mem_nb.mp hj
  simp only [mem_insert] at ni
  have eq : j = x := by
    by_contra ne
    exact ni (Or.inr (mem_active.mpr ⟨mem_erase.mpr ⟨by grind,ir⟩,
      card_pos.mpr ⟨j,mem_nb.mpr ⟨mem_erase.mpr ⟨ne,jr⟩,ij⟩⟩⟩))
  exact mem_nb.mpr ⟨ir,hs (eq ▸ ij)⟩

theorem after_delete_bound (hs : Sym E) (R : Finset V) (x : V) :
    (active E R).card ≤ (active E (R.erase x)).card + (nb E R x).card + 1 := by
  have a := card_le_card (after_delete hs R x)
  have b := le_card_sdiff (insert x (active E (R.erase x))) (active E R)
  have c := card_insert_le x (active E (R.erase x))
  omega

structure Board (E : V → V → Prop) (s Y Z : Finset V) : Prop extends TinyWide.Board E s Y Z where
  size : s.card = 25
  high : ∀ z ∈ Z, 7 ≤ (nb E Y z).card
  bound : ∀ z ∈ Z, (nb E Z z).card ≤ 4
  no : ¬ Mat E Z 4

namespace Board
variable (g : Board E s Y Z)
include g

theorem active_ten : 10 ≤ (active E Z).card := by
  by_contra bad
  let I := Z \ active E Z
  have cz := g.cz
  have ci : 3 ≤ I.card := by have := le_card_sdiff (active E Z) Z; unfold I; omega
  have iz : I ⊆ Z := sdiff_subset
  have iso (u) (hu : u ∈ I) (v) (hv : v ∈ Z) (e : E u v) : False :=
    (mem_sdiff.mp hu).2 (mem_active.mpr ⟨iz hu,card_pos.mpr ⟨v,mem_nb.mpr ⟨hv,e⟩⟩⟩)
  exact tiny_three g.sym g.irr g.size g.red g.blue g.zs g.cz iz ci iso
    (by rw [g.zy]; exact g.ly) (fun v hv => Nat.lt_succ_of_le (g.bound v hv))

theorem has_three (hx : x ∈ Z) (dx : (nb E Z x).card = 4) : Mat E Z 3 := by
  let R := Z.erase x
  have rz : R ⊆ Z := erase_subset _ _
  have ca := g.active_ten
  have b := after_delete_bound g.sym Z x
  by_contra bad
  have no : ¬ Mat E R 2 := by
    intro mt
    have eq : nb E R x = nb E Z x := by
      ext i
      have no := g.irr x
      simp only [R,mem_nb,mem_erase]
      grind
    have h := mandatory_subset (k:=1) g.sym g.irr rz hx (notMem_erase _ _)
      (by rw [eq,dx]) mt bad
    have cc := h.2
    unfold R at *
    omega
  have cap := active_bound (m:=1) (d:=4) g.sym g.irr no
    (fun v hv => (card_le_card (nb_mono E rz v)).trans (g.bound v (rz hv)))
  let L := active E Z \ insert x (active E R)
  have sub : L ⊆ nb E Z x := after_delete g.sym Z x
  have cl : 4 ≤ L.card := by
    have a := le_card_sdiff (insert x (active E R)) (active E Z)
    have c := card_insert_le x (active E R)
    unfold L
    omega
  apply g.red
  refine ⟨x,g.zs hx,across (Subset.trans sub (nb_mono E g.zs x))
    (nb_mono E g.ys x) (Disjoint.mono (Subset.trans sub (nb_sub _ _ _)) (nb_sub _ _ _) g.sep.symm) cl ?_⟩
  intro v hv
  have vz := (mem_nb.mp (sub hv)).1
  have leaf : nb E Z v ⊆ {x} := by
    intro i ih
    obtain ⟨iz,vi⟩ := mem_nb.mp ih
    have ni := (mem_sdiff.mp hv).2
    simp only [mem_insert] at ni
    by_contra ne
    rw [mem_singleton] at ne
    exact ni (Or.inr (mem_active.mpr ⟨mem_erase.mpr ⟨by grind,vz⟩,
      card_pos.mpr ⟨i,mem_nb.mpr ⟨mem_erase.mpr ⟨ne,iz⟩,vi⟩⟩⟩))
  have d := card_le_card leaf
  rw [card_singleton] at d
  have h := g.dg v (g.zs vz)
  have t := outside_count E s Y v
  rw [g.yz] at t
  have a := g.high x hx
  have r := inter_est (nb_sub E Y x) (nb_sub E Y v)
  have c := g.cy
  rw [codeg]
  omega


theorem inside_four : Mat E Y 4 :=
  NarrowFloor.exists_edges g.sym g.irr (by decide) (by decide)
    (by decide) g.blue g.ys (by rw [g.cy]) g.ly

theorem one_missed (hz : z ∈ Z) : 1 ≤ (nb (co E) Y z).card :=
  (at_least_one g.red (g.zs hz) g.ys g.inside_four).resolve_right
    (disjoint_right.mp g.sep hz)

/-- If z has a red neighbour w on its own side, omitting only one point
of the other side leaves too many active points for every matching to
cover all possible partners of w. -/
theorem two_missed (hz : z ∈ Z) (d : 1 ≤ (nb E Z z).card) :
    2 ≤ (nb (co E) Y z).card := by
  by_contra bad
  obtain ⟨w,hw⟩ := card_pos.mp d
  obtain ⟨wz,zw⟩ := mem_nb.mp hw
  obtain ⟨y,hy⟩ := card_pos.mp (g.one_missed hz)
  obtain ⟨yy,zy⟩ := mem_nb.mp hy
  let R := nb E Y z
  have l := loss (E:=E) (disjoint_right.mp g.sep hz)
  have cs := g.cy
  have cost : 12 ≤ R.card := by unfold R; omega
  have eq : R = Y.erase y := by
    apply eq_of_subset_of_card_le
    · intro i ih
      obtain ⟨iy,zi⟩ := mem_nb.mp ih
      exact mem_erase.mpr ⟨fun e => zy.2 (e ▸ zi),iy⟩
    · rw [card_erase_of_mem yy]; omega
  have mt : Mat E R 3 := by
    apply Witness.shrink g.inside_four
    rw [card_sdiff_of_subset (show R ⊆ Y from nb_sub _ _ _)]
    omega
  have big : 2*(2+1) ≤ (nb E R w).card := by
    have h := g.high w wz
    have a := inter_est (nb_sub E Y z) (nb_sub E Y w)
    unfold R at *
    rw [codeg]
    omega
  have cap := mandatory_subset (k:=2) g.sym g.irr (nb_mono E g.ys z)
    (mem_nb.mpr ⟨g.zs wz,zw⟩)
    (fun h => disjoint_right.mp g.sep wz (mem_nb.mp h).1)
    big mt (fun h => g.red ⟨z,g.zs hz,h⟩)
  have all : Y ⊆ active E Y := fun _ h => mem_active.mpr ⟨h,g.pos h⟩
  have a := card_le_card all
  have b := after_delete_bound g.sym Y y
  have c := g.ly y yy
  unfold R at eq
  rw [eq] at cap
  have d' := cap.2
  omega

theorem saturated (hy : y ∈ Y) (hz : z ∈ Z) (e : co E y z)
    (mat : Mat E (Z.erase z) 3) :
    (nb (co E) Z y).card = (nb E Y y).card + 1 := by
  have u := (g.cross_y hy).2
  by_contra bad
  have l := loss (E:=E) (disjoint_left.mp g.sep hy)
  have many (v) (hv : v ∈ Y) :
      2*4 ≤ (nb E Z y ∩ nb E Z v).card + (nb E Y y).card := by
    have d := (g.cross_y hv).1
    have h := inter_est (nb_sub E Z y) (nb_sub E Z v)
    omega
  have h := need_adaptive g.zs g.ys g.sep.symm hy g.red (Nat.le_of_lt (g.ly y hy))
    many (erase_subset z Z) mat
  have eq : nb (co E) (Z.erase z) y = (nb (co E) Z y).erase z := by
    ext v; simp only [mem_nb,mem_erase]; grind
  rw [eq] at h
  have t := card_erase_add_one (mem_nb.mpr ⟨hz,e⟩)
  omega


theorem options (hz : z ∈ Z) (small : (nb E Z z).card ≤ 1)
    (mat : Mat E (Z.erase z) 3) (v : V) (hv : v ∈ nb (co E) Y z) :
    2 ≤ (nb (co E) (nb (co E) Z z) v).card := by
  have c := colour_balance E hz
  have cz := g.cz
  obtain ⟨vy,zv⟩ := mem_nb.mp hv
  have vz : z ∈ nb (co E) Z v := mem_nb.mpr ⟨hz,g.flip zv⟩
  have sat := g.saturated vy hz (g.flip zv) mat
  have d := g.saturated_low vy sat
  have t : 3 ≤ (nb E Y v).card := by
    by_contra bad
    have sub : (nb (co E) Z v).erase z ⊆ nb E Z z := by
      intro w hw
      obtain ⟨ne,hw⟩ := mem_erase.mp hw
      exact mem_nb.mpr ⟨(mem_nb.mp hw).1,g.clique vy (by omega) vz hw ne.symm⟩
    have t := card_le_card sub
    have r := card_erase_add_one vz
    omega
  have u := inter_est (nb_sub (co E) Z z) (nb_sub (co E) Z v)
  rw [codeg]
  omega

theorem nonisolated (mat : Mat E Z 3) (hz : z ∈ Z) : 1 ≤ (nb E Z z).card := by
  by_contra bad
  obtain ⟨T,tz,ct,mt⟩ := pack mat
  have rest : Mat E (Z.erase z) 3 := by
    refine mat_mono mt ?_
    intro i ih
    refine mem_erase.mpr ⟨?_,tz ih⟩
    intro e
    subst i
    obtain ⟨w,wt,_,zw,_⟩ := Core.peel (k:=2) g.sym ct mt ih
    exact bad (card_pos.mpr ⟨w,mem_nb.mpr ⟨tz wt,zw⟩⟩)
  have cut := Disjoint.mono (nb_sub (co E) Y z) (nb_sub (co E) Z z) g.sep
  have c := colour_balance E hz
  have cz := g.cz
  apply g.blue
  refine ⟨z,g.zs hz,blue_mixed_match (m:=5) (k:=1) (r:=5)
    (nb_mono _ g.ys z) (nb_mono _ g.zs z) cut (by decide)
    (by omega) ?_ (g.one_missed hz) (fun v hv => le_trans (by decide) (g.options hz (by omega) rest v hv))⟩
  intro v hv
  exact Nat.lt_succ_of_le (le_trans (card_le_card (nb_mono E (nb_sub _ _ _) v))
    (g.bound v (mem_nb.mp hv).1))

theorem unmatched_leaf (mat : Mat E Z 3) :
    ∃ z ∈ Z, (nb E Z z).card = 1 ∧ Mat E (Z.erase z) 3 := by
  obtain ⟨U,uz,cu,mt⟩ := LocalDegree.unused mat
  have inc := exposed_incidence_bound g.sym g.irr (by decide : 4 ≤ 5)
    (fun v hv => Nat.lt_succ_of_le (g.bound v hv)) uz mt g.no
  rw [degree_switch g.sym Z U] at inc
  have cz := g.cz
  by_contra bad
  have two (z) (hz : z ∈ U) : 2 ≤ (nb E Z z).card := by
    have a := g.nonisolated mat (uz hz)
    by_contra low
    apply bad
    refine ⟨z,uz hz,by omega,mat_mono mt ?_⟩
    intro i ih
    obtain ⟨iz,iu⟩ := mem_sdiff.mp ih
    exact mem_erase.mpr ⟨fun e => iu (e.symm ▸ hz),iz⟩
  have d : U.card * 2 ≤ (5-2)*3 := by
    apply le_trans _ inc
    rw [← sum_const_nat (s:=U) (f:=fun _ => 2) (m:=2) (by intros; rfl)]
    exact sum_le_sum two
  omega

#print axioms has_three
#print axioms two_missed
#print axioms unmatched_leaf
end Board
end Fan.MaxFour
