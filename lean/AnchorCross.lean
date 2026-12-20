import Across
/-! A common red anchor clique uses up part of the matching budget. -/
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s A W : Finset V}

private theorem attach_hubs {k : ℕ} (sa : A ⊆ s) (sw : W ⊆ s)
    (cw : 2*k + A.card ≤ W.card) (sep : Disjoint A W)
    (all : ∀ x ∈ A, ∀ y ∈ W, E x y) (mw : Mat E W k) :
    Mat E s (A.card+k) := by
  induction k generalizing W s with
  | zero =>
    apply across sa sw sep le_rfl
    intro x hx
    have u : W ⊆ nb E W x := fun y hy => mem_nb.mpr ⟨hy,all x hx y hy⟩
    exact le_trans (by omega) (card_le_card u)
  | succ k ih =>
    obtain ⟨x,hx,y,hy,xy,exy,rest⟩ := mw
    rw [← Nat.add_assoc]
    refine ⟨x,sw hx, y,sw hy,xy,exy,ih ?_ ?_ ?_ ?_ ?_ rest⟩
    · intro a ha
      have off := disjoint_left.mp sep ha
      refine mem_sdiff.mpr ⟨sa ha,?_⟩
      simp only [mem_insert,mem_singleton]
      grind
    · exact fun z hz => mem_sdiff.mpr ⟨sw (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
    · have h := le_card_sdiff ({x,y} : Finset V) W
      have c : ({x,y} : Finset V).card ≤ 2 := card_le_two
      omega
    · exact Disjoint.mono (Subset.refl _) sdiff_subset sep
    · exact fun a ha b hb => all a ha b (mem_sdiff.mp hb).1

theorem anchor_bound {k : ℕ} (sa : A ⊆ s) (sw : W ⊆ s)
    (ca : 1 ≤ A.card) (cw : 2*k + (A.card-1) ≤ W.card) (sep : Disjoint A W)
    (cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → E x y)
    (all : ∀ x ∈ A, ∀ y ∈ W, E x y) (mw : Mat E W k) :
    Has E s (A.card-1+k) := by
  obtain ⟨z,hz⟩ := card_pos.mp ca
  have ar : A.erase z ⊆ nb E s z := by
    intro x hx
    obtain ⟨h,xA⟩ := mem_erase.mp hx
    exact mem_nb.mpr ⟨sa xA,cl z hz x xA h.symm⟩
  have wr : W ⊆ nb E s z := fun x hx => mem_nb.mpr ⟨sw hx,all z hz x hx⟩
  have mt := attach_hubs ar wr (by rw [card_erase_of_mem hz]; omega : 2*k+(A.erase z).card ≤ W.card)
    (Disjoint.mono (erase_subset _ _) (Subset.refl _) sep)
    (fun x hx y hy => all x (mem_erase.mp hx).2 y hy) mw
  rw [card_erase_of_mem hz] at mt
  exact ⟨z,sa hz,mt⟩

theorem three_hubs (_hs : Sym E) (hi : Irr E) (hr : ¬ Has E s 4)
    (sa : A ⊆ s) (sw : W ⊆ s) (ca : A.card = 3) (cw : 8 ≤ W.card)
    (sep : Disjoint A W) (cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → E x y)
    (all : ∀ x ∈ A, ∀ y ∈ W, E x y) :
    ∃ t ⊆ s, W.card-2 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  by_cases h : ∃ x ∈ W, ∃ y ∈ W, E x y
  · obtain ⟨x,hx,y,hy,exy⟩ := h
    refine ⟨W \ {x,y},Subset.trans sdiff_subset sw,?_,?_⟩
    · have p := le_card_sdiff ({x,y} : Finset V) W
      have q : ({x,y} : Finset V).card ≤ 2 := card_le_two
      omega
    · intro a ha b hb ab
      have xy : x ≠ y := by intro e; subst y; exact hi x exy
      have ne : a ≠ b := by intro e; subst b; exact hi a ab
      have mw : Mat E W 2 := ⟨x,hx,y,hy,xy,exy,a,ha,b,hb,ne,ab,True.intro⟩
      have f := anchor_bound (k := 2) sa sw (by omega) (by omega) sep cl all mw
      rw [ca] at f
      exact hr f
  · exact ⟨W,sw,by omega,fun a ha b hb ab => h ⟨a,ha,b,hb,ab⟩⟩

theorem four_hubs (_hs : Sym E) (hi : Irr E) (hr : ¬ Has E s 4)
    (sa : A ⊆ s) (sw : W ⊆ s) (ca : A.card = 4) (cw : 8 ≤ W.card)
    (sep : Disjoint A W) (cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → E x y)
    (all : ∀ x ∈ A, ∀ y ∈ W, E x y) :
    ∀ a ∈ W, ∀ b ∈ W, ¬ E a b := by
  intro a ha b hb ab
  have ne : a ≠ b := by intro e; subst b; exact hi a ab
  have mw : Mat E W 1 := ⟨a,ha,b,hb,ne,ab,True.intro⟩
  have f := anchor_bound (k := 1) sa sw (by omega) (by omega) sep cl all mw
  rw [ca] at f
  exact hr f

#print axioms three_hubs
#print axioms four_hubs
end Fan
