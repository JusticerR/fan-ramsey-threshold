import ThirteenSix
import ThirteenLow
import TinyFloor
import SevHall
namespace Fan
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z A B T Q P : Finset V} {y u z v w : V}

theorem thirteen_wide (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (ys : Y ⊆ s) (cy : Y.card = 13)
    (low : ∀ y ∈ Y, (nb E Y y).card < 4)
    (hz : z ∈ s \ Y) (dz : 4 ≤ (nb E Y z).card)
    (q5 : 5 ≤ (nb E (s \ Y) z).card) : ∃ w ∈ s \ Y, (nb E Y w).card ≤ 3 := by
  have p6 := thirteen_gap hs hi size red blue dg ys cy low hz dz
  by_contra! bad
  have zs : s \ Y ⊆ s := sdiff_subset
  have cz : (s \ Y).card = 12 := by rw [card_sdiff_of_subset ys,size,cy]
  have sep : Disjoint (nb E Y z) (nb E (s \ Y) z) := disjoint_left.mpr
    (fun _ ha hb => (mem_sdiff.mp (mem_nb.mp hb).1).2 (mem_nb.mp ha).1)
  have d := dg z (zs hz)
  have e := outside_count E s Y z
  obtain ⟨A,ap,B,bq,off,fail⟩ := absent_cross (nb_mono E ys z)
    (nb_mono E zs z) sep (show ¬ Mat E (nb E s z) 4 from fun h => red ⟨z,zs hz,h⟩)
  have pa := card_le_card ap
  have qb := card_le_card bq
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have ay := (mem_nb.mp (ap ha)).1
  have sub : B ⊆ nb (co E) (s \ Y) a := by
    intro i h
    have iz := (mem_nb.mp (bq h)).1
    exact mem_nb.mpr ⟨iz,fun r => (mem_sdiff.mp iz).2 (r ▸ ay),off a ha i h⟩
  have t := card_le_card sub
  have l := low a ay
  have g := dg a (ys ay)
  have p := outside_count E s Y a
  have r := loss (E:=E) (show a ∉ s \ Y from fun h => (mem_sdiff.mp h).2 ay)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have bz := (mem_nb.mp (bq hb)).1
  have bs := bad b bz
  have b6 := thirteen_gap hs hi size red blue dg ys cy low bz (by omega)
  have ax : A ⊆ nb (co E) Y b := by
    intro i h
    have iy := (mem_nb.mp (ap h)).1
    exact mem_nb.mpr ⟨iy,fun r => (mem_sdiff.mp bz).2 (r.symm ▸ iy),fun q => off i h b hb (hs q)⟩
  have atmost := card_le_card ax
  have rr := loss (E:=E) (mem_sdiff.mp bz).2
  by_cases large : 5 ≤ A.card
  · exact five_two hs hi size red blue dg ys cy low hz (by omega) q5 ap bq large (by omega) off
  exact four_four hs hi size red dg ys cy low hz (by omega) ap bq (by omega) (by omega) off

theorem thirteen_reduction (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (ys : Y ⊆ s) (cy : Y.card = 13) (low : ∀ y ∈ Y, (nb E Y y).card < 4) :
    (∃ T ⊆ s, T.card = 14 ∧ ∀ t ∈ T, (nb E T t).card < 4) ∨
    ((∀ z ∈ s \ Y, 7 ≤ (nb E Y z).card ∧ (nb E (s \ Y) z).card ≤ 4) ∧
     (∃ z ∈ s \ Y, (nb E (s \ Y) z).card = 4) ∧ ¬ Mat E (s \ Y) 4) := by
  have dg := six_floor11 hs hi size red blue
  by_cases small : ∃ w ∈ s \ Y, (nb E Y w).card ≤ 3
  · obtain ⟨w,hw,dw⟩ := small
    exact .inl ⟨insert w Y,insert_subset (mem_sdiff.mp hw).1 ys,
      by rw [card_insert_of_notMem (mem_sdiff.mp hw).2,cy],
      extend_four hs hi size red dg ys cy low hw dw⟩
  have h (z) (hz : z ∈ s \ Y) : 7 ≤ (nb E Y z).card ∧ (nb E (s \ Y) z).card ≤ 4 := by
    have p : 4 ≤ (nb E Y z).card := by
      by_contra bad
      exact small ⟨z,hz,by omega⟩
    have q : (nb E (s \ Y) z).card ≤ 4 := by
      by_contra bad
      exact small (thirteen_wide hs hi size red blue dg ys cy low hz p (by omega))
    have d := dg z (mem_sdiff.mp hz).1
    have t := outside_count E s Y z
    exact ⟨by omega,q⟩
  refine .inr ⟨h,?_,no_small13_four hs hi size red blue dg ys cy low (fun z hz => by have := h z hz; omega)⟩
  by_contra! no
  exact no_small13_pair hs hi size red blue dg ys cy low (fun z hz => by
    have := h z hz
    have := no z hz
    omega)
#print axioms thirteen_reduction
end Fan
