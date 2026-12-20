import TightBalance
import FourCritical
import LowOther15

/-! Two sparse parts of orders thirteen and twelve.
Once a large matching exists on the opposite side, every vertex sends
the maximum possible number of blue edges across the partition. -/
namespace Fan
namespace Tiny13
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z A B T : Finset V} {y u z v w : V}

structure Board (E : V → V → Prop) (s Y Z : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 6
  dg : ∀ x ∈ s, 11 ≤ (nb E s x).card
  ys : Y ⊆ s
  zs : Z ⊆ s
  sep : Disjoint Y Z
  yz : s \ Y = Z
  zy : s \ Z = Y
  cy : Y.card = 13
  cz : Z.card = 12
  ly : ∀ y ∈ Y, (nb E Y y).card < 4
  lz : ∀ z ∈ Z, (nb E Z z).card < 4

namespace Board
variable (g : Board E s Y Z)
include g

theorem pos (hy : y ∈ Y) : 1 ≤ (nb E Y y).card := by
  by_contra bad
  exact g.blue (NarrowFloor.finish g.sym g.irr (by decide) (by decide) g.ys
    (by rw [g.cy]) g.ly ⟨y,hy,by omega⟩)

theorem cross_y (hy : y ∈ Y) :
    8 ≤ (nb E Z y).card ∧ (nb (co E) Z y).card ≤ (nb E Y y).card + 1 := by
  have a := g.dg y (g.ys hy)
  have b := outside_count E s Y y
  rw [g.yz] at b
  have c := g.ly y hy
  have l := loss (E:=E) (disjoint_left.mp g.sep hy)
  have h := g.cz
  omega

theorem cross_z (hz : z ∈ Z) :
    8 ≤ (nb E Y z).card ∧ (nb (co E) Y z).card ≤ (nb E Z z).card + 2 := by
  have a := g.dg z (g.zs hz)
  have b := outside_count E s Z z
  rw [g.zy] at b
  have c := g.lz z hz
  have l := loss (E:=E) (disjoint_right.mp g.sep hz)
  have h := g.cy
  omega

theorem demand (hz : z ∈ Z) :
    (nb E Z z).card + 1 ≤ (nb (co E) Y z).card := by
  by_contra bad
  have mat := NarrowFloor.exists_edges g.sym g.irr (by decide) (by decide)
    (by decide) g.blue g.ys (by rw [g.cy]) g.ly
  have l := loss (E:=E) (disjoint_right.mp g.sep hz)
  have many (w) (hw : w ∈ Z) :
      2*4 ≤ (nb E Y z ∩ nb E Y w).card + (nb E Z z).card := by
    have d := (g.cross_z hw).1
    have h := inter_est (nb_sub E Y z) (nb_sub E Y w)
    omega
  have h := need_adaptive g.ys g.zs g.sep hz g.red (Nat.le_of_lt (g.lz z hz))
    many (Subset.refl Y) mat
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

theorem y_saturation (hy : y ∈ Y) (mat : Mat E Z 4) :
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
    many (Subset.refl Z) mat
  omega

theorem flip {x u : V} (e : co E x u) : co E u x := ⟨e.1.symm,fun h => e.2 (g.sym h)⟩

/-- A blue pair outside the part can fill a deficit of two. -/
theorem clique (hy : y ∈ Y) (dy : (nb E Y y).card ≤ 2)
    (hz : z ∈ nb (co E) Z y) (hw : w ∈ nb (co E) Z y) (ne : z ≠ w) : E z w := by
  by_contra bad
  obtain ⟨zz,yz⟩ := mem_nb.mp hz
  obtain ⟨wz,yw⟩ := mem_nb.mp hw
  have sub : nb (co E) Y y ⊆ nb (co E) s y \ {z,w} := by
    intro v hv
    have vs := nb_mono (co E) g.ys y hv
    have nz := disjoint_left.mp g.sep (mem_nb.mp hv).1
    refine mem_sdiff.mpr ⟨vs,?_⟩
    simp only [mem_insert,mem_singleton]; grind
  have h := colour_balance E hy
  have cy := g.cy
  apply g.blue
  refine ⟨y,g.ys hy,z,mem_nb.mpr ⟨g.zs zz,yz⟩,w,mem_nb.mpr ⟨g.zs wz,yw⟩,
    ne,⟨ne,bad⟩,mat_mono (blue_match_general (by decide : 4 ≤ 5)
      (show 2*5 ≤ (nb (co E) Y y).card by omega) ?_) sub⟩
  intro v hv
  exact lt_of_le_of_lt (card_le_card (nb_mono E (nb_sub _ _ _) v)) (g.ly v (mem_nb.mp hv).1)

theorem leaf_set (hy : y ∈ Y) (dy : (nb E Y y).card = 1)
    (hz : z ∈ nb (co E) Z y) : nb (co E) Y y ⊆ nb E Y z := by
  intro i hi
  obtain ⟨zz,yz⟩ := mem_nb.mp hz
  have iy := (mem_nb.mp hi).1
  refine mem_nb.mpr ⟨iy,?_⟩
  by_contra bad
  have nz : z ≠ i := fun h => disjoint_left.mp g.sep iy (h ▸ zz)
  have sub : (nb (co E) Y y).erase i ⊆ nb (co E) s y \ {z,i} := by
    intro v hv
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    have vz := disjoint_left.mp g.sep (mem_nb.mp hv).1
    refine mem_sdiff.mpr ⟨nb_mono _ g.ys _ hv,?_⟩
    simp only [mem_insert,mem_singleton]; grind
  have h := colour_balance E hy
  have cy := g.cy
  have cr := card_erase_add_one hi
  apply g.blue
  refine ⟨y,g.ys hy,z,mem_nb.mpr ⟨g.zs zz,yz⟩,i,nb_mono _ g.ys _ hi,
    nz,⟨nz,bad⟩,mat_mono (blue_match_general (by decide : 4 ≤ 5)
      (show 2*5 ≤ ((nb (co E) Y y).erase i).card by omega) ?_) sub⟩
  intro v hv
  have t := Subset.trans (erase_subset i (nb (co E) Y y)) (nb_sub _ _ _)
  exact lt_of_le_of_lt (card_le_card (nb_mono E t v)) (g.ly v (t hv))


/-- Isolated vertices left over after removing a closed neighbourhood
and a few further vertices must send all their red edges to the cut. -/
theorem inside_mat {d k : ℕ} (hy : y ∈ Y) (dy : (nb E Y y).card = d)
    (lo : ∀ v ∈ Y, d ≤ (nb E Y v).card) (ty : T ⊆ nb (co E) Y y)
    (lost : (nb (co E) Y y \ T).card + 1 ≤ d)
    (cases : (d=1 ∧ k=2) ∨ (d=2 ∧ k=1)) : Mat E T (k+1) := by
  by_contra bad
  let I := T \ active E T
  let D := nb (co E) Y y \ T
  let P := nb E Y y
  have tY := Subset.trans ty (nb_sub (co E) Y y)
  have iY : I ⊆ Y := Subset.trans sdiff_subset tY
  have dY : D ⊆ Y := Subset.trans sdiff_subset (nb_sub _ _ _)
  have cap := active_bound (d:=3) g.sym g.irr bad
    (fun v hv => le_trans (card_le_card (nb_mono E tY v))
      (Nat.le_of_lt_succ (g.ly _ (tY hv))))
  have pay (v) (hv : v ∈ I) : d ≤ (nb E P v).card + (nb E D v).card := by
    have cover : nb E Y v ⊆ nb E P v ∪ nb E D v := by
      intro w hw
      obtain ⟨wy,e⟩ := mem_nb.mp hw
      by_cases yw : E y w
      · exact mem_union_left _ (mem_nb.mpr ⟨mem_nb.mpr ⟨wy,yw⟩,e⟩)
      have ne : y ≠ w := by
        intro eq
        subst w
        exact (mem_nb.mp (ty (mem_sdiff.mp hv).1)).2.2 (g.sym e)
      have nt : w ∉ T := fun h => (mem_sdiff.mp hv).2
        (mem_active.mpr ⟨(mem_sdiff.mp hv).1,card_pos.mpr ⟨w,mem_nb.mpr ⟨h,e⟩⟩⟩)
      exact mem_union_right _ (mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_nb.mpr ⟨wy,ne,yw⟩,nt⟩,e⟩)
    exact le_trans (lo v (iY hv)) (le_trans (card_le_card cover) (card_union_le _ _))
  have costP : (∑ v ∈ P, (nb E I v).card) ≤ P.card*2 := by
    rw [← sum_const_nat (s:=P) (f:=fun _ => 2) (m:=2) (by intros; rfl)]
    apply sum_le_sum
    intro v hv
    obtain ⟨vy,yv⟩ := mem_nb.mp hv
    have sub : insert y (nb E I v) ⊆ nb E Y v :=
      insert_subset (mem_nb.mpr ⟨hy,g.sym yv⟩) (nb_mono E iY v)
    have ny : y ∉ nb E I v := fun h =>
      (mem_nb.mp (ty (mem_sdiff.mp (mem_nb.mp h).1).1)).2.1 rfl
    have t := lt_of_le_of_lt (card_le_card sub) (g.ly v vy)
    rw [card_insert_of_notMem ny] at t
    omega
  have costD : (∑ v ∈ D, (nb E I v).card) ≤ D.card*3 := by
    rw [← sum_const_nat (s:=D) (f:=fun _ => 3) (m:=3) (by intros; rfl)]
    exact sum_le_sum fun v hv => le_trans (card_le_card (nb_mono E iY v))
      (Nat.le_of_lt_succ (g.ly v (dY hv)))
  have total := sum_le_sum pay
  rw [sum_add_distrib,degree_switch g.sym I P,degree_switch g.sym I D,
    sum_const_nat (m:=d) (by intros; rfl)] at total
  have cp : P.card = d := dy
  have cd : D.card + T.card = (nb (co E) Y y).card := card_sdiff_add_card_eq_card ty
  have ci : T.card - (active E T).card ≤ I.card := le_card_sdiff _ _
  have c := colour_balance E hy
  have cy := g.cy
  change D.card + 1 ≤ d at lost
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem no_leaf (hy : y ∈ Y) (dy : (nb E Y y).card = 1)
    (wide : 2 ≤ (nb (co E) Z y).card) : False := by
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp wide
  have e := g.clique hy (by omega) hz hw ne
  let Q := nb (co E) Y y
  have sy : Q ⊆ Y := nb_sub _ _ _
  have mz := g.leaf_set hy dy hz
  have mw := g.leaf_set hy dy hw
  have mat : Mat E Q 3 := g.inside_mat (k:=2) hy dy (fun _ h => g.pos h)
    (Subset.refl _) (by simp [Q]) (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨D,dq,cd,md⟩ := pack mat
  have c := colour_balance E hy
  have cy := g.cy
  obtain ⟨v,vq,nv⟩ := exists_mem_notMem_of_card_lt_card (show D.card < Q.card by
    unfold Q at *; omega)
  have wz := (mem_nb.mp hw).1
  have zz := (mem_nb.mp hz).1
  have nw := disjoint_right.mp g.sep wz
  apply g.red
  refine ⟨z,g.zs zz,w,mem_nb.mpr ⟨g.zs wz,e⟩,v,nb_mono E g.ys z (mz vq),
    fun h => nw (h ▸ sy vq),(mem_nb.mp (mw vq)).2,mat_mono md ?_⟩
  intro a ha
  have ay := sy (dq ha)
  refine mem_sdiff.mpr ⟨nb_mono E g.ys z (mz (dq ha)),?_⟩
  simp only [mem_insert,mem_singleton]; grind

theorem saturated_low (hy : y ∈ Y)
    (sat : (nb (co E) Z y).card = (nb E Y y).card + 1) : 2 ≤ (nb E Y y).card := by
  have := g.pos hy
  by_contra bad
  exact g.no_leaf hy (by omega) (by omega)

end Board
end Tiny13
end Fan
