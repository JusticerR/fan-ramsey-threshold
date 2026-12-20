import CorePeel
namespace Fan.Core
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s t A T : Finset V} {x y z : V} {k : ℕ}

theorem boosted (hs : Sym E) (hi : Irr E) (no : ¬ Mat E s (k+1)) :
    ∃ A, Profile E s A k ∧ ¬ Mat E (s \ A) (k+1-A.card) := by
  induction k generalizing s with
  | zero =>
    refine ⟨∅,⟨empty_subset _,by simp,?_,?_⟩,by simpa using no⟩
    · intro x hx _
      have p := covered (T:=∅) hi no (empty_subset _) trivial hx (by simp)
      have := card_le_card p
      simp at this ⊢
      exact this
    · intro x hx _ y hy _ e
      exact False.elim (no ⟨x,hx,y,hy,fun h => hi _ (h ▸ e),e,trivial⟩)
  | succ k ih =>
    by_cases ex : ∀ v ∈ s, Mat E (s.erase v) (k+1)
    · refine ⟨∅,⟨empty_subset _,by simp,?_,?_⟩,by simpa using no⟩
      · intro x hx _
        obtain ⟨T,ts,ct,mt⟩ := Witness.pack (ex x hx)
        have h := card_le_card (covered hi no (Subset.trans ts (erase_subset x s)) mt hx
          (fun h => (mem_erase.mp (ts h)).1 rfl))
        rw [card_empty]
        omega
      · intro x hx _ y hy _ e
        rw [card_empty]
        exact together hs hi no ex hx hy e
    push Not at ex
    obtain ⟨v,hv,bad⟩ := ex
    obtain ⟨A,p,more⟩ := ih bad
    have av : v ∉ A := fun h => (mem_erase.mp (p.sub h)).1 rfl
    have c := p.cap
    have sub (x) : nb E s x ⊆ insert v (nb E (s.erase v) x) := by
      intro w hw
      simp only [mem_nb,mem_insert,mem_erase] at hw ⊢; grind
    refine ⟨insert v A,⟨insert_subset hv (Subset.trans p.sub (erase_subset _ _)),?_,?_,?_⟩,?_⟩
    · rw [card_insert_of_notMem av]; omega
    · intro x hx nx
      simp only [mem_insert] at nx
      have d := p.degree x (mem_erase.mpr ⟨by grind,hx⟩) (by grind)
      have e := le_trans (card_le_card (sub x)) (card_insert_le _ _)
      rw [card_insert_of_notMem av]; omega
    · intro x hx nx y hy ny xy
      simp only [mem_insert] at nx ny
      have d := p.edge x (mem_erase.mpr ⟨by grind,hx⟩) (by grind) y
        (mem_erase.mpr ⟨by grind,hy⟩) (by grind) xy
      have together : nb E s x ∪ nb E s y ⊆
          insert v (nb E (s.erase v) x ∪ nb E (s.erase v) y) := by
        intro w hw
        simp only [mem_nb,mem_insert,mem_erase,mem_union] at hw ⊢; grind
      have b := le_trans (card_le_card together) (card_insert_le _ _)
      rw [card_insert_of_notMem av]; omega

    · have h : s \ insert v A = s.erase v \ A := by
        ext z
        simp only [mem_sdiff,mem_insert,mem_erase]
        grind
      rw [h,card_insert_of_notMem av,show k.succ+1-(A.card+1)=k+1-A.card by omega]
      exact more

#print axioms boosted
end Fan.Core
