import ThirteenLowDegree
import TinyNear

namespace Fan
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z A B T : Finset V} {y u z v w : V}
namespace Tiny13.Board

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
  have mt : Mat E T 2 := g.inside_mat (k:=1) hy dy lo tq (by change (Q \ T).card + 1 ≤ 2; omega)
    (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨D,dt,cd,md⟩ := pack mt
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
  have bv := (g.cross_z vz).1
  have cy := g.cy
  obtain ⟨b,hb,bd⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < (T ∩ nb E Y v).card by omega)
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

end Tiny13.Board

theorem no_small13_pair (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (ys : Y ⊆ s) (cy : Y.card = 13)
    (low : ∀ y ∈ Y, (nb E Y y).card < 4)
    (lz : ∀ z ∈ s \ Y, (nb E (s \ Y) z).card < 4) : False := by
  let Z := s \ Y
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint Y Z := disjoint_sdiff_self_right
  have zy : s \ Z = Y := by
    ext i
    simp only [Z,mem_sdiff]
    grind
  have cz : Z.card = 12 := by unfold Z; rw [card_sdiff_of_subset ys,size,cy]
  have g : Tiny13.Board E s Y Z := ⟨hs,hi,red,blue,dg,ys,zs,sep,rfl,zy,cy,cz,low,lz⟩
  apply g.finish
  apply g.four
  by_contra no
  have cap := active_bound (d:=3) (m:=2) hs hi no (fun z hz => Nat.le_of_lt_succ (g.lz z hz))
  let I := Z \ active E Z
  have ci : 3 ≤ I.card := by have := le_card_sdiff (active E Z) Z; unfold I; omega
  have iz : I ⊆ Z := sdiff_subset
  have isol (u) (hu : u ∈ I) (v) (hv : v ∈ Z) (e : E u v) : False :=
    (mem_sdiff.mp hu).2 (mem_active.mpr ⟨iz hu,card_pos.mpr ⟨v,mem_nb.mpr ⟨hv,e⟩⟩⟩)
  exact tiny_three hs hi size red blue zs cz iz ci isol (by rw [zy]; exact low)
    (fun z hz => by have := g.lz z hz; omega)

#print axioms no_small13_pair
end Fan
