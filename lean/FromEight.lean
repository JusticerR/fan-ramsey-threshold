import Triangle
import WideCut
import Rich
import BigClique

/-! Strengthening the degree estimate brings the threshold down to eight. -/
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {n : ℕ}

theorem min_strong (hs : Sym E) (hi : Irr E) (red : ¬ Has E s 3) (blue : ¬ Has (co E) s n)
    (hn : 6 ≤ n) (size : s.card = 4*n+1) (x : V) (hx : x ∈ s) :
    2*n ≤ (nb E s x).card + 1 := by
  have h : s.erase x ⊆ nb E s x ∪ nb (co E) s x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    by_cases e : E x y
    · exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hy,e⟩))
    · exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hy,Ne.symm hne,e⟩))
  have c := le_trans (card_le_card h) (card_union_le _ _)
  rw [card_erase_of_mem hx,size] at c
  by_contra bad
  obtain ⟨u,sub,uc⟩ := exists_subset_card_eq
    (show 2*n+2 ≤ (nb (co E) s x).card by omega)
  have us : u ⊆ s := fun _ h => (mem_nb.mp (sub h)).1
  have nbm : ¬ Mat (co E) u n := fun m => blue ⟨x,hx,mat_mono m sub⟩
  obtain ⟨t,tu,hc,cl⟩ := clique_obstruction hs hi hn uc nbm (fun h' => red (has_mono h' us))
  have xc (a) (ha : a ∈ t) : co E x a := (mem_nb.mp (sub (tu ha))).2
  have xt : x ∉ t := fun h' => (xc x h').1 rfl
  have sz : 2*n ≤ (insert x t).card := by rw [card_insert_of_notMem xt]; omega
  have ss : insert x t ⊆ s := insert_subset hx (fun _ h' => us (tu h'))
  apply no_clique_five hs hi (by omega) size red blue ss sz
  intro a ha b hb
  rcases mem_insert.mp ha with rfl | ma <;> rcases mem_insert.mp hb with rfl | mb
  · exact hi _
  · exact (xc _ mb).2
  · exact fun e => (xc _ ma).2 (hs e)
  · exact cl _ ma _ mb

theorem eight_on (hn : 8 ≤ n) (hs : Sym E) (hi : Irr E) (size : s.card = 4*n+1) :
    Has E s 3 ∨ Has (co E) s n := by
  by_cases red : Has E s 3
  · exact Or.inl red
  right
  by_contra blue
  have low := min_strong hs hi red blue (by omega) size
  have r : Region E s := by
    refine ⟨by omega, ?_, hs,hi,red,?_⟩
    · intro sm x hx y hy
      exact no_tight_triangle hs hi red (by omega)
        (fun z hz => by have := low z hz; omega) hx hy
    · intro x hx
      have := low x hx
      omega
  exact blue (r.impossible size)

theorem from_eight {n : ℕ} (hn : 8 ≤ n) : Exact 3 n (4*n+1) :=
  exact_of_upper (fun _ hs hi => eight_on hn hs hi (card_fin _))

theorem R_3_8 : Exact 3 8 33 := from_eight (by decide)
theorem R_3_9 : Exact 3 9 37 := from_eight (by decide)

#print axioms from_eight
#print axioms R_3_8
#print axioms R_3_9
end Fan
