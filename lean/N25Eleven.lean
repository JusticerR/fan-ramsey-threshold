import N25ElevenCore
import ElevenMiss

namespace Fan
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Z I A B : Finset V} {y v i : V}

namespace Eleven.Board
variable (g : Board E s Z I)
include g

theorem finish : N25.Eight E s := by
  let T := good E s Z I
  have ty : T ⊆ s \ Z := filter_subset _ _
  have ts : T ⊆ s := Subset.trans ty sdiff_subset
  have ct : 13 ≤ T.card := g.count
  have cz := g.cz
  have ci := g.ci
  have size := g.size
  have seen (v) (hv : v ∈ T) : 3 ≤ (nb E I v).card := (mem_filter.mp hv).2
  by_contra none
  apply g.no.larger ts ct
  intro y hy
  by_contra! high
  have dy : 4 ≤ (nb E Z y).card := by
    by_contra bad
    exact none (n25_six g.sym g.irr g.size g.red g.deg g.zs cz g.iz g.iso (ty hy)
      (by omega) (seen y hy))
  have sep : Disjoint T Z := Disjoint.mono_left ty disjoint_sdiff_self_right.symm
  have all : 10 ≤ (nb E T y).card + (nb E Z y).card := by
    have c := outside_count E s (T ∪ Z) y
    have h := card_le_card (nb_sub E (s \ (T ∪ Z)) y)
    rw [card_sdiff_of_subset (union_subset ts g.zs),card_union_of_disjoint sep] at h
    have sub : nb E (T ∪ Z) y ⊆ nb E T y ∪ nb E Z y := by
      intro w hw
      simp only [mem_nb,mem_union] at hw ⊢
      tauto
    have := le_trans (card_le_card sub) (card_union_le _ _)
    have := g.deg y (ts hy)
    omega
  obtain ⟨A,ap,B,bq,off,fail⟩ := absent_cross (nb_mono E ts y) (nb_mono E g.zs y)
    (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) sep)
    (show ¬ Mat E (nb E s y) 4 from fun t => g.red ⟨y,ts hy,t⟩)
  have ca := card_le_card ap
  have cb := card_le_card bq
  have at' : A ⊆ T := Subset.trans ap (nb_sub _ _ _)
  have bz := Subset.trans bq (nb_sub _ _ _)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have small (u) (hu : u ∈ A) : B.card + (nb E Z u).card ≤ 11 := by
    have s := card_le_card (union_subset bz (nb_sub E Z u))
    have d : Disjoint B (nb E Z u) := disjoint_left.mpr
      (fun _ h e => off u hu _ h (mem_nb.mp e).2)
    rwa [card_union_of_disjoint d,cz] at s
  have full : 2 ≤ A.card := by
    by_contra bad
    have eq := eq_of_subset_of_card_le bq (by omega)
    have c := inter_est (nb_sub E I y) (nb_sub E I a)
    have p := seen y hy
    have q := seen a (at' ha)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (nb E I y ∩ nb E I a).card by omega)
    have jj := nb_mono E g.iz y (mem_inter.mp hj).1
    exact off a ha j (eq.symm ▸ jj) (mem_nb.mp (mem_inter.mp hj).2).2
  have nd : Disjoint B I := by
    apply disjoint_left.mpr
    intro i ib ii
    have ny : nb E s i ⊆ s \ Z := fun _ h => mem_sdiff.mpr
      ⟨(mem_nb.mp h).1,fun z => g.iso _ ii _ z (mem_nb.mp h).2⟩
    have c := card_le_card (union_subset (Subset.trans at' ty) ny)
    have d : Disjoint A (nb E s i) := disjoint_left.mpr
      (fun _ h n => off _ h i ib (g.sym (mem_nb.mp n).2))
    rw [card_union_of_disjoint d,card_sdiff_of_subset g.zs] at c
    have l := g.deg i (g.zs (g.iz ii))
    obtain ⟨w,hw,ne⟩ := exists_mem_ne full a
    have na := small a ha
    have nw := small w hw
    have k := g.miss (ty (at' hw)) (ty (at' ha)) ne ii (off w hw i ib) (off a ha i ib) (by omega)
    omega
  have u : B.card + (nb E I y).card ≤ (nb E Z y).card := by
    have su := card_le_card (union_subset bq (nb_mono E g.iz y))
    rwa [card_union_of_disjoint (Disjoint.mono_right (nb_sub _ _ _) nd)] at su
  have p := seen y hy
  have eq := eq_of_subset_of_card_le ap (by omega)
  have upper := n25_ceiling g.sym g.irr g.size g.red g.blue g.deg g.no y (ts hy)
  have tot := card_le_card (union_subset (nb_mono E ts y) (nb_mono E g.zs y))
  rw [card_union_of_disjoint (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) sep)] at tot
  obtain ⟨i,ii,n⟩ := exists_mem_notMem_of_card_lt_card (show (nb E I y).card < I.card by omega)
  obtain ⟨v,hv,q⟩ := g.partner (ty hy) ii (fun e => n (mem_nb.mpr ⟨ii,e⟩)) (by omega)
  exact off v (eq.symm ▸ hv) b hb (mem_nb.mp (q (bq hb))).2

end Eleven.Board

theorem n25_eleven (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (no : Sev.NoSide E s 13)
    (zs : Z ⊆ s) (cz : Z.card = 11) (low : ∀ z ∈ Z, (nb E Z z).card ≤ 4)
    (iz : I ⊆ Z) (ci : 5 ≤ I.card) (iso : ∀ i ∈ I, ∀ z ∈ Z, ¬ E i z)
    (nm : ¬ Mat E Z 3) : N25.Eight E s := by
  obtain ⟨J,ji,cj⟩ := exists_subset_card_eq ci
  have g : Eleven.Board E s Z J := ⟨hs,hi,size,red,blue,dg,no,zs,cz,low,Subset.trans ji iz,cj,
    (fun i h => iso i (ji h)),(fun hy hv ne ii => eleven_miss hs hi size red blue dg zs cz low
      iz ci iso nm hy hv ne (ji ii))⟩
  exact g.finish

theorem n25_wide (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6) : N25.Eight E s := by
  have no := n25_no_side hs hi size red blue
  have dg := six_floor11 hs hi size red blue
  rcases N25.reduction hs hi size red blue dg no with h|⟨Z,zs,cz,low,I,iz,ci,iso,nm⟩
  · exact h
  exact n25_eleven hs hi size red blue dg no zs cz low iz ci iso nm

#print axioms n25_eleven
#print axioms n25_wide
end Fan
