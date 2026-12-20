import UniformFan
import SecondRigid
import BlueSplit
import WideTen
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V} {n : ℕ}

theorem four_on (hs : Sym E) (hi : Irr E) (hn : 11 ≤ n)
    (size : s.card = 4*n+1) : Has E s 4 ∨ Has (co E) s n := by
  by_cases red : Has E s 4
  · exact Or.inl red
  right
  by_contra blue
  have hd := red_floor hs hi (by decide : 3 ≤ 4) (by omega) (by omega) size red blue
  by_cases high : ∀ x ∈ s, 2*n ≤ (nb E s x).card + 1
  · obtain ⟨t,st,big,out⟩ := wide_side_ten hs hi (by omega) size red high
    apply blue
    apply cross_finish hs hi (by decide) (by omega) size red st big
    intro x hx y hy
    have := card_sdiff_add_card_eq_card st
    have ax := out x hx
    have ay := out y hy
    have c := inter_est (nb_sub E (s \ t) x) (nb_sub E (s \ t) y)
    omega
  push Not at high
  obtain ⟨x,hx,bad⟩ := high
  have h : s.erase x ⊆ nb E s x ∪ nb (co E) s x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    by_cases e : E x y
    · exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hy,e⟩))
    · exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hy,Ne.symm hne,e⟩))
  have c := le_trans (card_le_card h) (card_union_le _ _)
  rw [card_erase_of_mem hx,size] at c
  obtain ⟨u,sub,uc⟩ := exists_subset_card_eq
    (show 2*n+2 ≤ (nb (co E) s x).card by omega)
  have us : u ⊆ s := fun _ h => (mem_nb.mp (sub h)).1
  have nbm : ¬ Mat (co E) u n := fun mt => blue ⟨x,hx,mat_mono mt sub⟩
  obtain ⟨b,bu,hc,cl⟩ := second_rigid hs hi (by decide : 3 ≤ 4) (by omega) (by omega : u.card = 2*n+4-2) (fun h' => red (has_mono h' us)) nbm
  have xc (a) (ha : a ∈ b) : co E x a := (mem_nb.mp (sub (bu ha))).2
  have xt : x ∉ b := fun h' => (xc x h').1 rfl
  have sz : 2*n-2 ≤ (insert x b).card := by rw [card_insert_of_notMem xt]; omega
  have ss : insert x b ⊆ s := insert_subset hx (fun _ h' => us (bu h'))
  have cl' : ∀ a ∈ insert x b, ∀ w ∈ insert x b, ¬ E a w := by
    intro a ha w hw
    rcases mem_insert.mp ha with rfl | ma <;> rcases mem_insert.mp hw with rfl | mw
    · exact hi _
    · exact (xc _ mw).2
    · exact fun e => (xc _ ma).2 (hs e)
    · exact cl _ ma _ mw
  obtain ⟨v,vt,cv⟩ := exists_subset_card_eq sz
  obtain ⟨Y,ys,cy,dy⟩ := large_side_of_clique (b:=2) (r:=2) hi (by decide : 2 ≤ 4)
    size red (fun z hz => by have := hd z hz; omega) (Subset.trans vt ss) (by omega)
    (fun z hz w hw => cl' z (vt hz) w (vt hw)) (by omega) (by omega)
  apply blue
  apply cross_finish hs hi (by decide) (by omega) size red ys (by omega)
  intro z hz w hw
  have := card_sdiff_add_card_eq_card ys
  have az := hd z (ys hz)
  have aw := hd w (ys hw)
  have dz := dy z hz
  have dw := dy w hw
  have oz := outside_count E s Y z
  have ow := outside_count E s Y w
  have c' := inter_est (nb_sub E (s \ Y) z) (nb_sub E (s \ Y) w)
  omega

theorem four_eleven (hn : 11 ≤ n) : Exact 4 n (4*n+1) :=
  exact_general (by omega) (fun _ hs hi => four_on hs hi hn (card_fin _))

#print axioms four_eleven
end Fan
