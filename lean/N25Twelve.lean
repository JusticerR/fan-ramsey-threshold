import N25Ceiling
import NoSmall14
import ThirteenReduction
import MaxFourBlue

namespace Fan
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z I A B : Finset V} {y : V}

theorem n25_no_side (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6) : Sev.NoSide E s 13 := by
  intro Y ys cy low
  rcases thirteen_reduction hs hi size red blue ys cy low with ⟨T,ts,ct,lt⟩ | ⟨a,b,c⟩
  · exact no_small14 hs hi size red blue ts ct lt
  exact no_small13_maxfour hs hi size red blue (six_floor11 hs hi size red blue)
    ys cy low a b c

theorem n25_twelve (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (no : Sev.NoSide E s 13)
    (zs : Z ⊆ s) (cz : Z.card = 12) (iz : I ⊆ Z)
    (ci : 4 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v)
    (sp : ∀ y ∈ s \ Z, I ⊆ nb E Z y ∨ 11 ≤ (nb E Z y).card) : False := by
  let Y := s \ Z
  have ys : Y ⊆ s := sdiff_subset
  have cy : Y.card = 13 := by unfold Y; rw [card_sdiff_of_subset zs,size,cz]
  apply no Y ys cy
  intro y hy
  by_contra! big
  have yall := n25_ceiling hs hi size red blue dg no y (ys hy)
  have cut : Disjoint (nb E Y y) (nb E Z y) := Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _)
    disjoint_sdiff_self_right.symm
  have u := card_le_card (union_subset (nb_mono E ys y) (nb_mono E zs y))
  rw [card_union_of_disjoint cut] at u
  have h := (sp y hy).resolve_right (by omega)
  obtain ⟨A,ap,B,bq,off,fail⟩ := absent_cross (nb_mono E ys y) (Subset.trans h (nb_mono E zs y))
    (Disjoint.mono_right h cut) (show ¬ Mat E (nb E s y) 4 from fun m => red ⟨y,ys hy,m⟩)
  have ca := card_le_card ap
  have cb := card_le_card bq
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨i,ii⟩ := card_pos.mp (show 0 < B.card by omega)
  have bz : B ⊆ Z := Subset.trans bq iz
  have ds : Disjoint B (nb E Z v) := disjoint_left.mpr (fun _ x e => off v hv _ x (mem_nb.mp e).2)
  have p := card_le_card (union_subset bz (nb_sub E Z v))
  rw [card_union_of_disjoint ds,cz] at p
  have q := (sp v (mem_nb.mp (ap hv)).1).resolve_left fun r => disjoint_left.mp ds ii (r (bq ii))
  have ay : A ⊆ Y := Subset.trans ap (nb_sub _ _ _)
  have ny : nb E s i ⊆ Y := fun t ht => mem_sdiff.mpr
    ⟨(mem_nb.mp ht).1,fun tz => isol _ (bq ii) _ tz (mem_nb.mp ht).2⟩
  have d : Disjoint A (nb E s i) := disjoint_left.mpr (fun _ x e => off _ x i ii (hs (mem_nb.mp e).2))
  have t := card_le_card (union_subset ay ny)
  rw [card_union_of_disjoint d,cy] at t
  have := dg i (zs (bz ii))
  omega

#print axioms n25_no_side
#print axioms n25_twelve
end Fan
