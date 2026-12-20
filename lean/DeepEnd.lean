import DeepSplit
namespace Fan
open Finset
open scoped Classical
open Witness
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {s X Y Z L : Finset V} {m n : ℕ}

theorem select_large_side (hs : Sym E) (hi : Irr E)
    (size : s.card = 4*n+1)
    (part : ∃ Y ⊆ s, (∀ y ∈ Y, (nb E Y y).card < m) ∧
      ∀ z ∈ s \ Y, (nb E (s \ Y) z).card < m) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧ (∀ y ∈ Y, (nb E Y y).card < m) ∧
      ∀ z ∈ s \ Y, (nb E (s \ Y) z).card < m := by
  obtain ⟨Y,ys,iy,iz⟩ := part
  by_cases h : 2*n+1 ≤ Y.card
  · exact ⟨Y,ys,h,iy,iz⟩
  have c := card_sdiff_add_card_eq_card ys
  refine ⟨s \ Y,sdiff_subset,by omega,iz,?_⟩
  have yz : s \ (s \ Y) = Y := by
    ext x
    simp only [mem_sdiff]
    grind
  rwa [yz]

theorem min_clique (hs : Sym E) (hi : Irr E)
    (hm : 5 ≤ m) (hn : 2*m ≤ n)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    {x : V} (hx : x ∈ s) (bad : (nb E s x).card + m ≤ 2*n+3) :
    ∃ X ⊆ s, X.card = 2*n-4 ∧ ∀ a ∈ X, ∀ b ∈ X, ¬ E a b := by
  have h : s.erase x ⊆ nb E s x ∪ nb (co E) s x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    by_cases e : E x y
    · exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hy,e⟩))
    · exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hy,Ne.symm hne,e⟩))
  have c := le_trans (card_le_card h) (card_union_le _ _)
  rw [card_erase_of_mem hx,size] at c
  obtain ⟨u,sub,uc⟩ := exists_subset_card_eq
    (show 2*n+m-3 ≤ (nb (co E) s x).card by omega)
  have us : u ⊆ s := fun _ h => (mem_nb.mp (sub h)).1
  have nbm : ¬ Mat (co E) u n := fun mt => blue ⟨x,hx,mat_mono mt sub⟩
  obtain ⟨b,bu,hc,cl⟩ := third_rigid hs hi hm hn (by omega : u.card = 2*n+m-3) (fun h' => red (has_mono h' us)) nbm
  have xc (a) (ha : a ∈ b) : co E x a := (mem_nb.mp (sub (bu ha))).2
  have xt : x ∉ b := fun h' => (xc x h').1 rfl
  have sz : 2*n-4 ≤ (insert x b).card := by rw [card_insert_of_notMem xt]; omega
  have ss : insert x b ⊆ s := insert_subset hx (fun _ h' => us (bu h'))
  have cl' : ∀ a ∈ insert x b, ∀ w ∈ insert x b, ¬ E a w := by
    intro a ha w hw
    rcases mem_insert.mp ha with rfl | ma <;> rcases mem_insert.mp hw with rfl | mw
    · exact hi _
    · exact (xc _ mw).2
    · exact fun e => (xc _ ma).2 (hs e)
    · exact cl _ ma _ mw
  obtain ⟨v,vt,cv⟩ := exists_subset_card_eq sz

  exact ⟨v,Subset.trans vt ss,cv,fun z hz w hw => cl' z (vt hz) w (vt hw)⟩

theorem deep_end (hs : Sym E) (hi : Irr E)
    (pm : (m=5 ∧ n=11) ∨ (m=6 ∧ n=15))
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n) : False := by
  have hq : m*(m-1) ≤ 2*n := by rcases pm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨dg,x,hx,dx⟩ := forced_minimum hs hi pm size red blue
  obtain ⟨X,xs,cx,cl⟩ := min_clique hs hi (by omega) (by omega) size red blue hx dx.le
  obtain ⟨Y,ys,big,iy,iz⟩ := select_large_side hs hi size (deep_split hs hi (by omega) size red blue
    dg (fun z hz => by have := dg z hz; omega) xs cx cl)
  by_cases bal : Y.card = 2*n+1
  · exact near_balanced hs hi pm size red blue (fun z hz => by have := dg z hz; omega) ys bal iy iz
  have sep : Disjoint Y (s \ Y) := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have sz := card_sdiff_add_card_eq_card ys
  apply exclude_tight hs hi (by omega) (by omega) hq (by omega) size red blue ys
    sdiff_subset sep (by omega) (by omega) iy
  intro y hy
  have r := outside_count E s Y y
  have a := dg y (ys hy)
  have b := iy y hy
  omega

theorem deep_exact (pm : (m=5 ∧ n=11) ∨ (m=6 ∧ n=15)) : Exact m n (4*n+1) := by
  apply exact_general (by omega)
  intro E hs hi
  by_cases red : Has E univ m
  · exact Or.inl red
  right
  by_contra blue
  exact deep_end hs hi pm (card_fin _) red blue

theorem five_eleven : Exact 5 11 45 := deep_exact (.inl ⟨rfl,rfl⟩)
theorem six_fifteen : Exact 6 15 61 := deep_exact (.inr ⟨rfl,rfl⟩)

#print axioms deep_end
#print axioms five_eleven
#print axioms six_fifteen
end Fan
