import EightFloor
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y Z : Finset V} {y z : V}
namespace Small17
open Witness

theorem leaf (hs : Sym E) (hi : Irr E) (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 8)
    (ys : Y ⊆ s) (cy : Y.card = 17) (low : ∀ v ∈ Y, (nb E Y v).card < 4)
    (pos : ∀ v ∈ Y, 1 ≤ (nb E Y v).card)
    (hy : y ∈ Y) (dy : (nb E Y y).card = 1) (hz : z ∈ s \ Y) : E y z := by
  by_contra bad
  have hzy : z ≠ y := fun h => (mem_sdiff.mp hz).2 (h ▸ hy)
  have miss : co E y z := ⟨hzy.symm,bad⟩
  let A := nb E Y z
  let B := nb (co E) Y z
  have as' : A ⊆ Y := nb_sub _ _ _
  have bs : B ⊆ Y := nb_sub _ _ _
  have yb : y ∈ B := mem_nb.mpr ⟨hy,hzy,fun e => bad (hs e)⟩
  have ca : B.card + A.card = Y.card := loss (mem_sdiff.mp hz).2
  have na : ¬ Mat E A (3+1) := fun h =>
    red ⟨z,(mem_sdiff.mp hz).1,mat_mono h (nb_mono E ys z)⟩
  have ab := active_bound (d:=3) hs hi na (by
    intro v hv
    have := low v (as' hv)
    exact le_trans (card_le_card (nb_mono _ as' v)) (by omega))
  have inside : B.erase y ⊆ nb E Y y := by
    intro b hb
    obtain ⟨ne,bb⟩ := mem_erase.mp hb
    have by' := bs bb
    refine mem_nb.mpr ⟨by',?_⟩
    by_contra no
    let R := (Y.erase y) \ nb E Y y
    have cr : 2*7 ≤ (R.erase b).card := by
      have c1 := card_erase_add_one hy
      have c2 := le_card_sdiff (nb E Y y) (Y.erase y)
      have br : b ∈ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,by'⟩,fun h => no (mem_nb.mp h).2⟩
      have c3 := card_erase_add_one br
      unfold R at *
      omega
    have rt : R.erase b ⊆ Y := fun _ h => (mem_erase.mp (mem_sdiff.mp (mem_erase.mp h).2).1).2
    have mr := blue_match_general (E:=E) (by decide : 4 ≤ 7) cr (fun x hx =>
      lt_of_le_of_lt (card_le_card (nb_mono E rt x)) (low x (rt hx)))
    apply blue
    refine ⟨y,ys hy,z,mem_nb.mpr ⟨(mem_sdiff.mp hz).1,miss⟩,
      b,mem_nb.mpr ⟨ys by',ne.symm,no⟩,(mem_nb.mp bb).2.1,(mem_nb.mp bb).2,mat_mono mr ?_⟩
    intro x hx
    have xy := rt hx
    have xs := ys xy
    have nz : x ≠ z := fun h => (mem_sdiff.mp hz).2 (h ▸ xy)
    simp only [R,mem_erase,mem_sdiff,mem_nb,mem_insert,mem_singleton,co] at hx ⊢
    grind
  have cb := card_le_card inside
  have e := card_erase_add_one yb
  let I := A \ active E A
  have ci : 3 ≤ I.card := by
    have := le_card_sdiff (active E A) A
    unfold I; omega
  obtain ⟨w,heq⟩ := card_eq_one.mp dy
  have wy := (mem_nb.mp (show w ∈ nb E Y y by simp [heq])).1
  have yw := (mem_nb.mp (show w ∈ nb E Y y by simp [heq])).2
  have yn : y ∉ I := fun h => (mem_nb.mp (mem_sdiff.mp h).1).2 |> fun a => bad (hs a)
  have cover : I ⊆ (nb E Y w).erase y := by
    intro v hv
    obtain ⟨va,ina⟩ := mem_sdiff.mp hv
    obtain ⟨u,hu⟩ := card_pos.mp (pos v (as' va))
    obtain ⟨uy,vu⟩ := mem_nb.mp hu
    have nu : ¬ E z u := fun zu => ina (mem_active.mpr
      ⟨va,card_pos.mpr ⟨u,mem_nb.mpr ⟨mem_nb.mpr ⟨uy,zu⟩,vu⟩⟩⟩)
    have ub : u ∈ B := mem_nb.mpr ⟨uy,fun h => (mem_sdiff.mp hz).2 (h ▸ uy),nu⟩
    have vw : E w v := by
      by_cases h : u = y
      · subst u
        have eq : v = w := mem_singleton.mp (heq ▸ (show v ∈ nb E Y y from mem_nb.mpr ⟨as' va,hs vu⟩))
        subst v
        have no : w ∉ B := fun t => (mem_nb.mp t).2.2 (mem_nb.mp va).2
        have by0 : B.erase y = ∅ := eq_empty_of_forall_notMem (by
          intro q hq
          have qw := inside hq
          rw [heq,mem_singleton] at qw
          subst q
          exact no (mem_erase.mp hq).2)
        rw [by0,card_empty] at e
        have hsize : 4 ≤ I.card := by
          have := le_card_sdiff (active E A) A
          unfold I; omega
        have one : I ⊆ nb E Y y := by
          intro i ii
          obtain ⟨a,an⟩ := mem_sdiff.mp ii
          obtain ⟨j,hj⟩ := card_pos.mp (pos i (as' a))
          obtain ⟨js,ij⟩ := mem_nb.mp hj
          by_cases je : j = y
          · subst j; exact mem_nb.mpr ⟨as' a,hs ij⟩
          have jb : j ∈ B := mem_nb.mpr ⟨js,fun h => (mem_sdiff.mp hz).2 (h ▸ js),
            fun zj => an (mem_active.mpr ⟨a,card_pos.mpr ⟨j,mem_nb.mpr ⟨mem_nb.mpr ⟨js,zj⟩,ij⟩⟩⟩)⟩
          have h' := mem_erase.mpr (show j ≠ y ∧ j ∈ B from ⟨je,jb⟩)
          simp [by0] at h'
        have q := card_le_card one
        omega
      have eq := inside (mem_erase.mpr ⟨h,ub⟩)
      rw [heq,mem_singleton] at eq
      exact eq ▸ hs vu
    exact mem_erase.mpr ⟨fun h => yn (h ▸ hv),mem_nb.mpr ⟨as' va,vw⟩⟩
  have c := card_le_card cover
  have y' : y ∈ nb E Y w := mem_nb.mpr ⟨hy,hs yw⟩
  have a := card_erase_add_one y'
  have q := low w wy
  omega

#print axioms leaf
end Small17
end Fan
