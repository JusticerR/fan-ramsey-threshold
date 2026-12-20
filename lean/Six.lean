import GateEnd
import Regular25
import Thirteen
import Seven

/-! The last missing entry for the three-fan against Fₙ at n ≥ 6. -/
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}

theorem six_on (hs : Sym E) (hi : Irr E) (size : s.card = 25) :
    Has E s 3 ∨ Has (co E) s 6 := by
  by_cases red : Has E s 3
  · exact Or.inl red
  right
  by_contra blue
  apply blue
  apply regular25 hs hi size red
  intro x hx
  by_contra bad
  have h : s.erase x ⊆ nb E s x ∪ nb (co E) s x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    by_cases e : E x y
    · exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hy,e⟩))
    · exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hy,Ne.symm hne,e⟩))
  have c := le_trans (card_le_card h) (card_union_le _ _)
  rw [card_erase_of_mem hx,size] at c
  obtain ⟨u,sub,uc⟩ := exists_subset_card_eq (show 13 ≤ (nb (co E) s x).card by omega)
  have us : u ⊆ s := fun _ h => (mem_nb.mp (sub h)).1
  have nbm : ¬ Mat (co E) u 6 := fun m => blue ⟨x,hx,mat_mono m sub⟩
  obtain ⟨t,tu,hc,cl⟩ := thirteen hs hi uc (fun h' => red (has_mono h' us)) nbm
  have xc (a) (ha : a ∈ t) : co E x a := (mem_nb.mp (sub (tu ha))).2
  have xt : x ∉ t := fun h' => (xc x h').1 rfl
  have sz : 10 ≤ (insert x t).card := by rw [card_insert_of_notMem xt]; omega
  have ss : insert x t ⊆ s := insert_subset hx (fun _ h' => us (tu h'))
  apply exclude_near_clique hs hi (by decide) size red blue ss sz
  intro a ha b hb
  rcases mem_insert.mp ha with rfl | ma <;> rcases mem_insert.mp hb with rfl | mb
  · exact hi _
  · exact (xc _ mb).2
  · exact fun e => (xc _ ma).2 (hs e)
  · exact cl _ ma _ mb

theorem R_3_6 : Exact 3 6 25 :=
  exact_of_upper (n := 6) (fun _ hs hi => six_on hs hi (card_fin _))

theorem from_six {n : ℕ} (hn : 6 ≤ n) : Exact 3 n (4*n+1) := by
  by_cases he : n = 6
  · subst n; exact R_3_6
  exact from_seven (by omega)

#print Exact
#print Forces
#print axioms R_3_6
#print axioms from_six
end Fan
