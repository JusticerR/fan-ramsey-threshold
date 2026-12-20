import ThirteenLowRect
import SevHall
namespace Fan
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z A B T Q P : Finset V} {y u z v w : V}

theorem thirteen_gap (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (ys : Y ⊆ s) (cy : Y.card = 13)
    (low : ∀ y ∈ Y, (nb E Y y).card < 4)
    (hz : z ∈ s \ Y) (dz : 4 ≤ (nb E Y z).card) : 6 ≤ (nb E Y z).card := by
  by_contra bad
  have zs : s \ Y ⊆ s := sdiff_subset
  have cz : (s \ Y).card = 12 := by rw [card_sdiff_of_subset ys,size,cy]
  have sep : Disjoint (nb E Y z) (nb E (s \ Y) z) := disjoint_left.mpr
    (fun _ ha hb => (mem_sdiff.mp (mem_nb.mp hb).1).2 (mem_nb.mp ha).1)
  have d := dg z (zs hz)
  have e := outside_count E s Y z
  have bound {C D : Finset V} (cp : C ⊆ nb E Y z) (dq : D ⊆ nb E (s \ Y) z)
      (off : ∀ a ∈ C, ∀ b ∈ D, ¬ E a b) (sum : 8 ≤ C.card + D.card) (pos : 0 < C.card) :
      D.card ≤ 3 := by
    by_cases big : 4 ≤ C.card
    · by_contra bad'
      exact four_four hs hi size red dg ys cy low hz (by omega) cp dq big (by omega) off
    obtain ⟨a,ha⟩ := card_pos.mp pos
    have ay := (mem_nb.mp (cp ha)).1
    have sub : D ⊆ nb (co E) (s \ Y) a := by
      intro i h
      have iz := (mem_nb.mp (dq h)).1
      exact mem_nb.mpr ⟨iz,fun r => (mem_sdiff.mp iz).2 (r ▸ ay),off a ha i h⟩
    have t := card_le_card sub
    have l := low a ay
    have g := dg a (ys ay)
    have p := outside_count E s Y a
    have r := loss (E:=E) (show a ∉ s \ Y from fun h => (mem_sdiff.mp h).2 ay)
    omega
  obtain ⟨A,ap,B,bq,off,fail⟩ := absent_cross (nb_mono E ys z)
    (nb_mono E zs z) sep (show ¬ Mat E (nb E s z) 4 from fun h => red ⟨z,zs hz,h⟩)
  have pa := card_le_card ap
  have qb := card_le_card bq
  have cap := bound ap bq off (by omega) (by omega)
  have eq : A = nb E Y z := eq_of_subset_of_card_le ap (by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have ay := (mem_nb.mp (ap ha)).1
  obtain ⟨i,ib,j,jb,ij⟩ := one_lt_card.mp (show 1 < B.card by omega)
  have edge : E i j := by
    by_contra n
    have q : B ⊆ nb (co E) s a := by
      intro w hw
      have wz := (mem_nb.mp (bq hw)).1
      exact mem_nb.mpr ⟨zs wz,fun r => (mem_sdiff.mp wz).2 (r ▸ ay),off a ha w hw⟩
    have cut : Disjoint B (nb (co E) Y a) := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp (mem_nb.mp (bq h)).1).2 (mem_nb.mp h').1)
    have l := low a ay
    have t := colour_balance E ay
    apply blue
    refine ⟨a,ys ay,i,q ib,j,q jb,ij,⟨ij,n⟩,?_⟩
    refine blue_mixed_match (m:=4) (r:=4) (k:=1)
      (sdiff_subset_sdiff q (Subset.refl ({i,j} : Finset V))) ?_
      (Disjoint.mono_left sdiff_subset cut) (by decide) (by omega) ?_ ?_ ?_
    · intro w hw
      have out := disjoint_right.mp cut hw
      refine mem_sdiff.mpr ⟨nb_mono (co E) ys a hw,?_⟩
      simp only [mem_insert,mem_singleton]; grind
    · intro w hw
      exact lt_of_le_of_lt (card_le_card (nb_mono E (nb_sub _ _ _) w)) (low w (mem_nb.mp hw).1)
    · have p := le_card_sdiff ({i,j} : Finset V) B
      have r : ({i,j} : Finset V).card ≤ 2 := card_le_two
      omega
    intro w hw
    have wb := (mem_sdiff.mp hw).1
    have wz := (mem_nb.mp (bq wb)).1
    have h := inter_est (Subset.trans ap (nb_sub E Y z)) (nb_sub (co E) Y a)
    have sub : A ∩ nb (co E) Y a ⊆ nb (co E) (nb (co E) Y a) w := by
      intro t ht
      obtain ⟨ta,tc⟩ := mem_inter.mp ht
      exact mem_nb.mpr ⟨tc,fun r => (mem_sdiff.mp wz).2 (r.symm ▸ (mem_nb.mp tc).1),
        fun p => off t ta w wb (hs p)⟩
    have := card_le_card sub
    omega
  have ii := bq ib
  have jj := bq jb
  have ps : nb E Y z ⊆ nb E s z \ {i,j} := by
    intro a ha
    have hn := disjoint_left.mp sep ha
    refine mem_sdiff.mpr ⟨nb_mono E ys z ha,?_⟩
    simp only [mem_insert,mem_singleton]; grind
  let D := nb E (s \ Y) z \ {i,j}
  have ds : D ⊆ nb E s z \ {i,j} := sdiff_subset_sdiff (nb_mono E zs z) (Subset.refl _)
  have nm : ¬ Mat E (nb E s z \ {i,j}) 3 := fun m => red
    ⟨z,zs hz,i,nb_mono E zs z ii,j,nb_mono E zs z jj,ij,edge,m⟩
  obtain ⟨U,up,W,wd,nw,f⟩ := absent_cross ps ds (Disjoint.mono_right sdiff_subset sep) nm
  have ud := card_le_card up
  have ww := card_le_card wd
  have dc : D.card + 2 = (nb E (s \ Y) z).card := by
    have sc : ({i,j} : Finset V) ⊆ nb E (s \ Y) z := insert_subset ii (singleton_subset_iff.mpr jj)
    simpa [D,ij] using card_sdiff_add_card_eq_card sc
  have wt : W ∪ {i,j} ⊆ nb E (s \ Y) z :=
    union_subset (Subset.trans wd sdiff_subset) (insert_subset ii (singleton_subset_iff.mpr jj))
  have cw : (W ∪ {i,j}).card = W.card + 2 := by
    rw [card_union_of_disjoint (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (wd h)).2 h')]
    simp [ij]
  have h := bound up wt (by
    intro a ha w hw
    have av : a ∈ A := eq.symm ▸ up ha
    rcases mem_union.mp hw with h | h
    · exact nw a ha w h
    exact off a av w (insert_subset ib (singleton_subset_iff.mpr jb) h)) (by omega) (by omega)
  omega
#print axioms thirteen_gap
end Fan
