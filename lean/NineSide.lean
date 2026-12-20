import NineCeiling
import Unbalanced
import BlueLoss
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y Z : Finset V}
namespace NineSide

theorem split_card (E : V → V → Prop) (ys : Y ⊆ s) (x : V) :
    (nb E Y x).card + (nb E (s \ Y) x).card = (nb E s x).card := by
  have sep : Disjoint (nb E Y x) (nb E (s \ Y) x) :=
    disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (mem_nb.mp b).1).2 (mem_nb.mp a).1)
  have eq : nb E Y x ∪ nb E (s \ Y) x = nb E s x := by
    ext v
    simp only [mem_nb,mem_union,mem_sdiff]
    grind
  rw [← card_union_of_disjoint sep,eq]

/-- A point of internal red degree one would force every blue neighbour
outside the part to have at least three blue neighbours inside. -/
theorem branch (hs : Sym E) (hi : Irr E) (red : ¬ Has E s 4)
    (ys : Y ⊆ s) (cy : Y.card = 19)
    (low : ∀ u ∈ Y, (nb E Y u).card < 4)
    (pos : ∀ u ∈ Y, 1 ≤ (nb E Y u).card)
    {y z : V} (hy : y ∈ Y) (dy : (nb E Y y).card = 1)
    (hz : z ∈ s \ Y) (miss : co E y z) : 3 ≤ (nb (co E) Y z).card := by
  let A := nb E Y z
  let B := nb (co E) Y z
  have as' : A ⊆ Y := nb_sub _ _ _
  have bs : B ⊆ Y := nb_sub _ _ _
  have yb : y ∈ B := mem_nb.mpr ⟨hy,miss.1.symm,fun e => miss.2 (hs e)⟩
  have ca : B.card + A.card = Y.card := Witness.loss (mem_sdiff.mp hz).2
  have na : ¬ Mat E A (3+1) := fun h =>
    red ⟨z,(mem_sdiff.mp hz).1,mat_mono h (nb_mono E ys z)⟩
  have ab := active_bound (d:=3) hs hi na (by
    intro v hv
    have := low v (as' hv)
    exact le_trans (card_le_card (nb_mono _ as' v)) (by omega))
  change 3 ≤ B.card
  by_contra small
  let I := A \ active E A
  have ci : 5 ≤ I.card := by
    have := le_card_sdiff (active E A) A
    unfold I
    omega
  have covers : I ⊆ nb E Y y ∪ (B.erase y).biUnion (nb E Y) := by
    intro v hv
    obtain ⟨va,ina⟩ := mem_sdiff.mp hv
    obtain ⟨w,hw⟩ := card_pos.mp (pos v (as' va))
    obtain ⟨wy,vw⟩ := mem_nb.mp hw
    have nw : ¬ E z w := fun zw => ina (mem_active.mpr
      ⟨va,card_pos.mpr ⟨w,mem_nb.mpr ⟨mem_nb.mpr ⟨wy,zw⟩,vw⟩⟩⟩)
    have wb : w ∈ B := mem_nb.mpr ⟨wy,by
      intro eq
      exact (mem_sdiff.mp hz).2 (eq ▸ wy),nw⟩
    have e := mem_nb.mpr (show v ∈ Y ∧ E w v from ⟨as' va,hs vw⟩)
    by_cases k : w = y
    · subst w
      exact mem_union_left _ e
    exact mem_union_right _ (mem_biUnion.mpr ⟨w,mem_erase.mpr ⟨k,wb⟩,e⟩)
  have f := le_trans (card_le_card covers) (card_union_le _ _)
  have u : ((B.erase y).biUnion (nb E Y)).card ≤ (B.erase y).card * 3 := by
    apply le_trans card_biUnion_le
    rw [← sum_const_nat (s:=B.erase y) (m:=3) (f:=fun _ => 3) (by intros; rfl)]
    exact sum_le_sum (fun v hv => Nat.le_of_lt_succ (low v (bs (mem_erase.mp hv).2)))
  have := card_erase_add_one yb
  omega

theorem closed (hs : Sym E) (hi : Irr E) (size : s.card = 37)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 9)
    (ys : Y ⊆ s) (cy : Y.card = 19) (low : ∀ y ∈ Y, (nb E Y y).card < 4) : False := by
  let Z := s \ Y
  have cz : Z.card = 18 := by unfold Z; rw [card_sdiff_of_subset ys]; omega
  have pos (y) (hy : y ∈ Y) : 1 ≤ (nb E Y y).card := by
    by_contra bad
    exact blue (finish_blue_general hs hi (by decide : 2 ≤ 4) (by decide) ys (by omega)
      low ⟨y,hy,by omega⟩)
  have large (y) (hy : y ∈ Y) : 2 ≤ (nb E Y y).card := by
    by_contra bad
    have one : (nb E Y y).card = 1 := by have := pos y hy; omega
    have a := blue_loss_variable (W:=Z) (by decide : 2*4 ≤ 9) blue ys (by omega) low
      (Subset.refl _) y hy (by
        intro z hz
        have k := branch hs hi red ys cy low pos hy one (mem_nb.mp hz).1 (mem_nb.mp hz).2
        omega)
    have u := NineCeiling.max18 hs hi size red blue (ys hy)
    have l := Witness.loss (E:=E) (show y ∉ Z from fun h => (mem_sdiff.mp h).2 hy)
    have p : (nb E Y y).card + (nb E Z y).card = (nb E s y).card := split_card E ys y
    omega
  have mat := matching_from_degrees (k:=6) hs hi (by decide) low large (by omega)
  obtain ⟨T,ty,ct,mt⟩ := Witness.pack mat
  have c := Witness.cost (T:=T) (Z:=Z) (a:=4) (b:=4) hs (by
    intro z hz
    by_contra bad
    have sub : T \ nb E s z ⊆ nb (co E) T z := by
      intro v hv
      obtain ⟨vt,ne⟩ := mem_sdiff.mp hv
      refine mem_nb.mpr ⟨vt,?_,fun e => ne (mem_nb.mpr ⟨ys (ty vt),e⟩)⟩
      intro h
      exact (mem_sdiff.mp hz).2 (h ▸ ty vt)
    have l := card_le_card sub
    exact red ⟨z,(mem_sdiff.mp hz).1,Witness.shrink mt (by omega)⟩) (by
    intro y hy
    have b := low y (ty hy)
    have mn := Nine.nine_floor hs hi size red blue y (ys (ty hy))
    have l := Witness.loss (E:=E) (show y ∉ Z from fun h => (mem_sdiff.mp h).2 (ty hy))
    have p : (nb E Y y).card + (nb E Z y).card = (nb E s y).card := split_card E ys y
    omega)
  omega
end NineSide

theorem no_small19 (hs : Sym E) (hi : Irr E) (size : s.card = 37)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 9)
    (ys : Y ⊆ s) (cy : 19 ≤ Y.card) (low : ∀ y ∈ Y, (nb E Y y).card < 4) : False := by
  obtain ⟨T,ty,ct⟩ := exists_subset_card_eq cy
  exact NineSide.closed hs hi size red blue (Subset.trans ty ys) ct
    (fun y hy => lt_of_le_of_lt (card_le_card (nb_mono E ty y)) (low y (ty hy)))

#print axioms no_small19
end Fan
