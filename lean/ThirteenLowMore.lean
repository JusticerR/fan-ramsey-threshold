import TightBalance
import FourCritical
import LowOther15

/-! Two sparse parts of orders thirteen and twelve.
Once a large matching exists on the opposite side, every vertex sends
the maximum possible number of blue edges across the partition. -/
namespace Fan
namespace TinyWide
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
  lz : ∀ z ∈ Z, 3 ≤ (nb E Y z).card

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
private theorem one_first {P Q : Finset V} {m n k : ℕ} (sp : P ⊆ s) (sq : Q ⊆ s) (sep : Disjoint P Q)
    (nk : m + k + 1 ≤ n) (qc : 2*n ≤ Q.card + k + 1)
    (hd : ∀ z ∈ Q, (nb E Q z).card < m)
    (pc : k+1 ≤ P.card) {x : V} (hx : x ∈ P)
    (first : 1 ≤ (nb (co E) Q x).card)
    (strong : ∀ w ∈ P, w ≠ x → k+1 ≤ (nb (co E) Q w).card) :
    Mat (co E) s n := by
  obtain ⟨z,hz⟩ := card_pos.mp first
  obtain ⟨zq,blue⟩ := mem_nb.mp hz
  have diff (p) (hp : p ∈ P) (q) (hq : q ∈ Q) : p ≠ q := by
    rintro rfl
    exact disjoint_left.mp sep hp hq
  have vp : P.erase x ⊆ s \ ({x,z} : Finset V) := by
    intro w hw
    obtain ⟨ne,hw⟩ := mem_erase.mp hw
    exact mem_sdiff.mpr ⟨sp hw,by simpa using And.intro ne (diff w hw z zq)⟩
  have vq : Q.erase z ⊆ s \ ({x,z} : Finset V) := by
    intro w hw
    obtain ⟨ne,hw⟩ := mem_erase.mp hw
    exact mem_sdiff.mpr ⟨sq hw,by simpa using And.intro (diff x hx w hw).symm ne⟩
  have cut := Disjoint.mono (erase_subset x P) (erase_subset z Q) sep
  have small (w) (hw : w ∈ Q.erase z) : (nb E (Q.erase z) w).card < m :=
    lt_of_le_of_lt (card_le_card (nb_mono E (erase_subset _ _) w))
      (hd w (mem_erase.mp hw).2)
  have later (w) (hw : w ∈ P.erase x) : k ≤ (nb (co E) (Q.erase z) w).card := by
    obtain ⟨ne,hw⟩ := mem_erase.mp hw
    have old := strong w hw ne
    have sub : nb (co E) Q w ⊆ insert z (nb (co E) (Q.erase z) w) := by
      intro u hu
      obtain ⟨uq,e⟩ := mem_nb.mp hu
      by_cases uz : u = z
      · exact mem_insert.mpr (.inl uz)
      · exact mem_insert.mpr (.inr (mem_nb.mpr ⟨mem_erase.mpr ⟨uz,uq⟩,e⟩))
    have b := le_trans (card_le_card sub) (card_insert_le z _)
    omega
  have done := blue_mixed_match vp vq cut (by omega : m ≤ n-k-1)
    (by rw [card_erase_of_mem zq]; omega : 2*(n-k-1)+k ≤ (Q.erase z).card)
    small (by rw [card_erase_of_mem hx]; omega) later
  rw [show n-k-1+k = n-1 by omega] at done
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),Mat]
  exact ⟨x,sp hx,z,sq zq,blue.1,blue,done⟩


namespace Board
private theorem handshake (hs : Sym E) (hi : Irr E) (s : Finset V) :
    ∃ k : ℕ, (∑ x ∈ s, (nb E s x).card) = 2*k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k, hk⟩ := ih
    have self : nb E (insert a s) a = nb E s a := by
      ext x
      simp only [mem_nb, mem_insert]
      have := hi a
      grind
    have step (x : V) : (nb E (insert a s) x).card =
        (nb E s x).card + (if E a x then 1 else 0) := by
      by_cases h : E a x
      · have h' := hs h
        have pos : nb E (insert a s) x = insert a (nb E s x) := by
          ext z
          simp only [mem_nb, mem_insert]
          grind
        have na : a ∉ nb E s x := fun m => ha (mem_nb.mp m).1
        rw [pos, card_insert_of_notMem na, ite_eq_left h]
      · have h' : ¬ E x a := fun hxa => h (hs hxa)
        have neg : nb E (insert a s) x = nb E s x := by
          ext z
          simp only [mem_nb, mem_insert]
          grind
        rw [neg, ite_eq_right h, add_zero]
    have inc : (∑ x ∈ s, if E a x then 1 else 0 : ℕ) = (nb E s a).card := by
      rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), Nat.mul_one]
      rfl
    refine ⟨k + (nb E s a).card, ?_⟩
    rw [sum_insert ha, self, sum_congr rfl (fun x _ => step x), sum_add_distrib, hk, inc]
    omega

variable (g : Board E s Y Z)
include g

theorem degree_two (lo : ∀ v ∈ Y, 2 ≤ (nb E Y v).card) :
    ∃ y ∈ Y, (nb E Y y).card = 2 := by
  by_contra bad
  have reg (v) (hv : v ∈ Y) : (nb E Y v).card = 3 := by
    have d := g.ly v hv
    have h := lo v hv
    have e : (nb E Y v).card ≠ 2 := fun e => bad ⟨v,hv,e⟩
    omega
  obtain ⟨k,hk⟩ := handshake g.sym g.irr Y
  rw [sum_const_nat reg,g.cy] at hk
  omega

theorem few (hy : y ∈ Y) (dy : (nb E Y y).card = 2) :
    ((nb (co E) Z y).filter (fun x => 2 ≤ (nb (co E) (nb (co E) Y y) x).card)).card < 2 := by
  by_contra! big
  let Q := nb (co E) Y y
  let P := (nb (co E) Z y).filter (fun x => 2 ≤ (nb (co E) Q x).card)
  have pz : P ⊆ nb (co E) Z y := filter_subset _ _
  have cut : Disjoint P Q := Disjoint.mono (Subset.trans pz (nb_sub _ _ _)) (nb_sub _ _ _) g.sep.symm
  have h := colour_balance E hy
  have c := g.cy
  apply g.blue
  refine ⟨y,g.ys hy,blue_mixed_match (k:=2) (r:=4) (m:=4)
    (Subset.trans pz (nb_mono _ g.zs _)) (nb_mono _ g.ys _) cut (by decide)
    (by omega) ?_ big (fun _ hx => (mem_filter.mp hx).2)⟩
  intro v hv
  exact lt_of_le_of_lt (card_le_card (nb_mono E (nb_sub _ _ _) v)) (g.ly v (mem_nb.mp hv).1)

theorem missed (hz : z ∈ Z) (ty : T ⊆ Y) :
    T \ nb E Y z ⊆ nb (co E) T z := by
  intro i hi
  obtain ⟨it,ne⟩ := mem_sdiff.mp hi
  exact mem_nb.mpr ⟨it,fun e => disjoint_left.mp g.sep (ty it) (e ▸ hz),
    fun red => ne (mem_nb.mpr ⟨ty it,red⟩)⟩

theorem finish (mat : Mat E Z 4) : False := by
  have lo (v) (hv : v ∈ Y) : 2 ≤ (nb E Y v).card :=
    g.saturated_low hv (g.y_saturation hv mat)
  obtain ⟨y,hy,dy⟩ := g.degree_two lo
  let P := nb (co E) Z y
  let Q := nb (co E) Y y
  let G := P.filter (fun x => 2 ≤ (nb (co E) Q x).card)
  have cp : P.card = 3 := by unfold P; rw [g.y_saturation hy mat,dy]
  have cq : 10 ≤ Q.card := by
    have := colour_balance E hy
    have := g.cy
    unfold Q
    omega
  have cg : G.card < 2 := g.few hy dy
  have extra : 1 < (P \ G).card := by
    have := le_card_sdiff G P
    omega
  obtain ⟨z,hz,w,hw,zw⟩ := one_lt_card.mp extra
  have zp := (mem_sdiff.mp hz).1
  have wp := (mem_sdiff.mp hw).1
  have zz := (mem_nb.mp zp).1
  have wz := (mem_nb.mp wp).1
  obtain ⟨v,vp,vne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z,w} : Finset V).card < P.card from lt_of_le_of_lt card_le_two (by omega))
  have vz := (mem_nb.mp vp).1
  simp only [mem_insert,mem_singleton] at vne
  have zv := g.clique hy (by omega) zp vp (by grind)
  have zw' := g.clique hy (by omega) zp wp zw
  have qy : Q ⊆ Y := nb_sub _ _ _
  have few (x) (hx : x ∈ P \ G) : (Q \ nb E Y x).card ≤ 1 := by
    obtain ⟨xp,xg⟩ := mem_sdiff.mp hx
    have t := card_le_card (g.missed (mem_nb.mp xp).1 qy)
    have h : ¬ 2 ≤ (nb (co E) Q x).card := fun a => xg (mem_filter.mpr ⟨xp,a⟩)
    omega
  let T := Q ∩ nb E Y z
  have tq : T ⊆ Q := inter_subset_left
  have ty := Subset.trans tq qy
  have miss : (Q \ T).card ≤ 1 := by
    have eq : Q \ T = Q \ nb E Y z := by ext i; simp only [T,mem_inter,mem_sdiff]; tauto
    rw [eq]
    exact few z hz
  have ct : 9 ≤ T.card := by have := card_sdiff_add_card_eq_card tq; omega
  have hv : T ⊆ Y.erase y := by
    intro i it
    exact mem_erase.mpr ⟨(mem_nb.mp (tq it)).2.1.symm,ty it⟩
  have hv' : nb E Y v ⊆ Y.erase y := by
    intro i iv
    refine mem_erase.mpr ⟨?_,(mem_nb.mp iv).1⟩
    rintro rfl
    exact (mem_nb.mp vp).2.2 (g.sym (mem_nb.mp iv).2)
  have av := inter_est hv hv'
  have ev := card_erase_add_one hy
  have cy := g.cy
  have main : ∃ b ∈ T ∩ nb E Y v, Mat E (T.erase b) 2 := by
    by_cases large : 8 ≤ (nb E Y v).card
    · have mt : Mat E T 2 := g.inside_mat (k:=1) hy dy lo tq (by change (Q \ T).card + 1 ≤ 2; omega)
        (Or.inr ⟨rfl,rfl⟩)
      obtain ⟨D,dt,cd,md⟩ := pack mt
      obtain ⟨b,hb,bd⟩ := exists_mem_notMem_of_card_lt_card
        (show D.card < (T ∩ nb E Y v).card by omega)
      refine ⟨b,hb,mat_mono md ?_⟩
      intro i ih
      exact mem_erase.mpr ⟨fun e => bd (e ▸ ih),dt ih⟩
    have strong : 2 ≤ (nb (co E) Q v).card := by
      have u := le_card_sdiff (nb E Y v) Q
      have d := card_le_card (g.missed vz qy)
      omega
    have sub : Q ⊆ nb E Y z := by
      by_contra e
      obtain ⟨i,iq,iz⟩ := not_subset.mp e
      have first : 1 ≤ (nb (co E) Q z).card := card_pos.mpr ⟨i,g.missed zz qy (mem_sdiff.mpr ⟨iq,iz⟩)⟩
      have pp : ({z,v} : Finset V) ⊆ P := by
        intro j hj
        simp only [mem_insert,mem_singleton] at hj
        grind
      have sep := Disjoint.mono (Subset.trans pp (nb_sub _ _ _)) qy g.sep.symm
      have ne : z ≠ v := by grind
      apply g.blue
      refine ⟨y,g.ys hy,one_first (m:=4) (k:=1)
        (Subset.trans pp (nb_mono _ g.zs y)) (nb_mono _ g.ys _) sep
        (by decide) (by change 12 ≤ Q.card+1+1; omega) ?_ (by simp [ne])
        (mem_insert_self _ _) first ?_⟩
      · intro a ha
        exact lt_of_le_of_lt (card_le_card (nb_mono E qy a)) (g.ly a (qy ha))
      · intro a ha ane
        have e : a = v := by simpa [ane] using ha
        exact e.symm ▸ strong
    have eq : T = Q := inter_eq_left.mpr sub
    have d := g.lz v vz
    have ct' : T.card = Q.card := congrArg Finset.card eq
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (T ∩ nb E Y v).card by omega)
    have ub := (mem_inter.mp hb).1
    have er := card_erase_add_one ub
    have sub' := Subset.trans (erase_subset b T) tq
    have c := card_sdiff_add_card_eq_card sub'
    refine ⟨b,hb,g.inside_mat (k:=1) hy dy lo sub' ?_ (Or.inr ⟨rfl,rfl⟩)⟩
    change (Q \ T.erase b).card + 1 ≤ 2
    omega
  obtain ⟨b,hb,mb⟩ := main
  obtain ⟨D,de,cd,md⟩ := pack mb
  have dt := Subset.trans de (erase_subset b T)
  have bd : b ∉ D := fun h => (mem_erase.mp (de h)).1 rfl
  obtain ⟨bt,bn⟩ := mem_inter.mp hb
  have bw : 8 ≤ (T ∩ nb E Y w).card := by
    have h : T \ nb E Y w ⊆ Q \ nb E Y w := sdiff_subset_sdiff tq (Subset.refl _)
    have r := le_trans (card_le_card h) (few w hw)
    have eq : T \ (T ∩ nb E Y w) = T \ nb E Y w := by ext i; simp only [mem_sdiff,mem_inter]; tauto
    have d := card_sdiff_add_card_eq_card (show T ∩ nb E Y w ⊆ T from inter_subset_left)
    rw [eq] at d
    omega
  obtain ⟨c,hc,cd'⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert b D).card < (T ∩ nb E Y w).card by rw [card_insert_of_notMem bd]; omega)
  obtain ⟨ct',cn⟩ := mem_inter.mp hc
  have ts : T ⊆ nb E s z := Subset.trans inter_subset_right (nb_mono _ g.ys _)
  have by' := ty bt
  have cy' := ty ct'
  have nyv := disjoint_right.mp g.sep vz
  have nyw := disjoint_right.mp g.sep wz
  simp only [mem_insert] at cd'
  apply g.red
  refine ⟨z,g.zs zz,v,mem_nb.mpr ⟨g.zs vz,zv⟩,b,ts bt,by grind,(mem_nb.mp bn).2,
    w,mem_sdiff.mpr ⟨mem_nb.mpr ⟨g.zs wz,zw'⟩,?_⟩,c,mem_sdiff.mpr ⟨ts ct',?_⟩,
    by grind,(mem_nb.mp cn).2,mat_mono md ?_⟩
  · simp only [mem_insert,mem_singleton]; grind
  · simp only [mem_insert,mem_singleton]; grind
  · intro i ih
    have iy := ty (dt ih)
    have h := ts (dt ih)
    simp only [mem_sdiff,mem_insert,mem_singleton]; grind


end Board
end TinyWide
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y : Finset V}

theorem no_small13_four (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (ys : Y ⊆ s) (cy : Y.card = 13)
    (low : ∀ y ∈ Y, (nb E Y y).card < 4)
    (lz : ∀ z ∈ s \ Y, 3 ≤ (nb E Y z).card) (mat : Mat E (s \ Y) 4) : False := by
  let Z := s \ Y
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint Y Z := disjoint_sdiff_self_right
  have zy : s \ Z = Y := by
    ext i
    simp only [Z,mem_sdiff]
    grind
  have cz : Z.card = 12 := by unfold Z; rw [card_sdiff_of_subset ys,size,cy]
  have g : TinyWide.Board E s Y Z := ⟨hs,hi,red,blue,dg,ys,zs,sep,rfl,zy,cy,cz,low,lz⟩
  exact g.finish mat

#print axioms no_small13_four
end Fan
