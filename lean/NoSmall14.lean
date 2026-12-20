import Row14
import LowOther15
namespace Fan
open Finset
open scoped Classical
open Witness Block14
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y Z U : Finset V}

theorem no_small14 (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (ys : Y ⊆ s) (cy : Y.card = 14) (low : ∀ y ∈ Y, (nb E Y y).card < 4) : False := by
  let Z := s \ Y
  have cz : Z.card = 11 := by unfold Z; rw [card_sdiff_of_subset ys]; omega
  have hd (y x) (hx : x ∈ nb (co E) Y y) : (nb E (nb (co E) Y y) x).card < 4 :=
    lt_of_le_of_lt (card_le_card (nb_mono _ (nb_sub _ _ _) x)) (low x (mem_nb.mp hx).1)
  have pos (y) (hy : y ∈ Y) : 2 ≤ (nb E Y y).card := by
    by_contra h
    have c := colour_balance E hy
    exact blue ⟨y,ys hy,mat_mono (blue_match_general (by decide : 4 ≤ 6)
      (by omega) (hd y)) (nb_mono _ ys y)⟩
  have column (y) (hy : y ∈ Y) : (nb (usable E Y) Z y).card ≤ 1 := by
    by_contra! high
    let P := nb (usable E Y) Z y
    let Q := nb (co E) Y y
    have ps : P ⊆ nb (co E) s y := fun _ h => mem_nb.mpr ⟨(mem_sdiff.mp
      (mem_nb.mp h).1).1,(mem_nb.mp h).2.1⟩
    have qs : Q ⊆ nb (co E) s y := nb_mono _ ys y
    have sep : Disjoint P Q := disjoint_left.mpr fun _ hp hq =>
      (mem_sdiff.mp (mem_nb.mp hp).1).2 (mem_nb.mp hq).1
    have cq : 10 ≤ Q.card := by
      have := colour_balance E hy
      have := low y hy
      unfold Q; omega
    have sub (x) : nb (co E) Y y ∩ nb (co E) Y x ⊆ nb (co E) Q x :=
      fun _ hz => mem_nb.mpr ⟨(mem_inter.mp hz).1,(mem_nb.mp (mem_inter.mp hz).2).2⟩
    have opts (x) (hx : x ∈ P) : 1 ≤ (nb (co E) Q x).card := by
      have t := card_le_card (sub x)
      rcases (mem_nb.mp hx).2.2 with h|⟨h,_⟩ <;> omega
    have poor (x) (hx : x ∈ P) : (nb (co E) Q x).card < 2 := by
      by_contra! bad
      exact blue ⟨y,ys hy,Small15.last_match (k:=1) (r:=4) ps qs sep
        (by decide : 4 ≤ 4) (by omega) (hd y) high opts hx bad⟩
    obtain ⟨z,hz,w,hw,zw⟩ := one_lt_card.mp high
    have e : E z w := by
      by_contra n
      apply blue
      refine ⟨y,ys hy,z,ps hz,w,ps hw,zw,⟨zw,n⟩,mat_mono
        (blue_match_general (by decide : 4 ≤ 5) cq (hd y)) ?_⟩
      intro t ht
      have a := disjoint_right.mp sep ht
      refine mem_sdiff.mpr ⟨qs ht,?_⟩
      simp only [mem_insert,mem_singleton]; grind
    have zn := (mem_sdiff.mp (mem_nb.mp hz).1).2
    have wn := (mem_sdiff.mp (mem_nb.mp hw).1).2
    have mat : Mat E (Y \ nb (co E) Y z) 3 := by
      have p := poor z hz
      have t := card_le_card (sub z)
      rcases (mem_nb.mp hz).2.2 with h|⟨_,_,h⟩
      · omega
      exact h.resolve_left zn
    obtain ⟨D,ds,cd,md⟩ := pack mat
    have b := card_union_le (nb (co E) Q z) (nb (co E) Q w)
    have b' := card_union_le D (nb (co E) Q z ∪ nb (co E) Q w)
    obtain ⟨a,aq,out⟩ := exists_mem_notMem_of_card_lt_card
      (show (D ∪ (nb (co E) Q z ∪ nb (co E) Q w)).card < Q.card by
        have := poor z hz; have := poor w hw; omega)
    have ay := (mem_nb.mp aq).1
    have az : E z a := by
      by_contra n
      exact out (mem_union_right _ (mem_union_left _ (mem_nb.mpr ⟨aq,fun r => zn (r.symm ▸ ay),n⟩)))
    have aw : E w a := by
      by_contra n
      exact out (mem_union_right _ (mem_union_right _ (mem_nb.mpr ⟨aq,fun r => wn (r.symm ▸ ay),n⟩)))
    have sz := (mem_sdiff.mp (mem_nb.mp hz).1).1
    have sw := (mem_sdiff.mp (mem_nb.mp hw).1).1
    apply red
    refine ⟨z,sz,w,mem_nb.mpr ⟨sw,e⟩,a,mem_nb.mpr ⟨ys ay,az⟩,fun r => wn (r.symm ▸ ay),
      aw,mat_mono md ?_⟩
    intro i di
    obtain ⟨iy,n⟩ := mem_sdiff.mp (ds di)
    refine mem_sdiff.mpr ⟨mem_nb.mpr ⟨ys iy,?_⟩,?_⟩
    · exact Classical.byContradiction fun h => n (mem_nb.mpr ⟨iy,fun r => zn (r.symm ▸ iy),h⟩)
    have na : a ∉ D := fun m => out (mem_union_left _ m)
    simp only [mem_insert,mem_singleton]; grind
  have pay : (∑ z ∈ Z, (nb (usable E Y) Y z).card) ≤ Y.card * 1 := by
    rw [degree_switch (Block14.flip hs),← sum_const_nat (s:=Y) (f:=fun _ => 1) (m:=1) (by intros; rfl)]
    exact sum_le_sum column
  have row (z) (hz : z ∈ Z) := Block14.row hs hi red ys cy low pos z hz
  have v := bill_lower (a:=2) Z Z (fun z => (nb (usable E Y) Y z).card) (Subset.refl _) row
  omega

#print axioms no_small14
end Fan
