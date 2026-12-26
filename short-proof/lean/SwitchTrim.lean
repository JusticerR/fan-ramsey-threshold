import SwitchTable

/-! The first row. Remove one vertex while leaving at most five nonisolates. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}


omit [Fintype V] in
theorem force_six (hs : Sym E) (hi : Irr E) (no : ¬ Mat E S 4)
    (ls : l ∈ S) (st : T ⊆ S) (lt : l ∉ T)
    (rich : 6 ≤ (nb E T l).card) (m3 : Mat E T 3) :
    (active E T).card ≤ 6 := by
  have tight (A : Finset V) (aT : A ⊆ T) (sz : A.card=6) (ma : Mat E A 3) :
      A = nb E T l := by
    have c := covered hi no (Subset.trans aT st) ma ls (fun h => lt (aT h))
    exact (eq_of_subset_of_card_le (Subset.trans (nb_mono E st l) c) (by omega)).symm
  obtain ⟨A,aT,ca,ma⟩ := Exchange.Witness.pack m3
  have eq := tight A aT ca ma
  have m2 : Mat E T 2 := by
    obtain ⟨a,_,b,_,_,_,mt⟩ := m3
    exact mat_mono mt sdiff_subset
  have sub : active E T ⊆ A := by
    intro u hu
    obtain ⟨ut,hu⟩ := mem_active.mp hu
    obtain ⟨v,vh⟩ := card_pos.mp hu
    obtain ⟨vt,e⟩ := mem_nb.mp vh
    have d : u ≠ v := fun a => hi v (a ▸ e)
    have c : ({u,v} : Finset V).card=2*1 := by simp [d]
    have p : Mat E {u,v} 1 := ⟨u,by simp,v,by simp,d,e,True.intro⟩
    obtain ⟨B,sb,ub,cb,bm⟩ := extend_match hs
      (insert_subset ut (singleton_subset_iff.mpr vt)) c p m2
    obtain ⟨C,sc,bc,cc,cm⟩ := extend_match hs sb cb bm m3
    rw [eq,← tight C sc cc cm]
    exact bc (ub (mem_insert_self _ _))
  exact (card_le_card sub).trans_eq ca

omit [Fintype V] in
theorem remove_one (non : T.Nonempty) (few : (active E T).card ≤ 6) :
    ∃ U ⊆ T, U.card + 1 = T.card ∧ (active E U).card ≤ 5 := by
  by_cases a : (active E T).Nonempty
  · obtain ⟨u,hu⟩ := a
    have ut := (mem_active.mp hu).1
    refine ⟨T.erase u,erase_subset _ _,card_erase_add_one ut,?_⟩
    have sub : active E (T.erase u) ⊆ (active E T).erase u := fun v hv =>
      mem_erase.mpr ⟨(mem_erase.mp (mem_active.mp hv).1).1,active_mono E (erase_subset _ _) hv⟩
    have := card_le_card sub
    have := card_erase_add_one hu
    omega
  obtain ⟨u,ut⟩ := non
  refine ⟨T.erase u,erase_subset _ _,card_erase_add_one ut,?_⟩
  have c := card_le_card (active_mono E (erase_subset u T))
  rw [not_nonempty_iff_eq_empty.mp a,card_empty] at c
  omega

namespace Data
variable (h : Data E n)
include h

theorem trim (ct : T.card+2=2*n) (tb : T ⊆ B E z) (tx : T ⊆ R E x)
    (lx : l ∈ R E x) (lt : l ∉ T) (d : 6 ≤ (nb E T l).card) :
    ∃ U ⊆ T, U.card+3=2*n ∧ (active E U).card ≤ 5 := by
  have n6 := h.large
  have rm (few : (active E T).card ≤ 6) :
      ∃ U ⊆ T, U.card+3=2*n ∧ (active E U).card ≤ 5 := by
    obtain ⟨U,ut,sz,c⟩ := remove_one (card_pos.mp (show 0 < T.card by omega)) few
    exact ⟨U,ut,by omega,c⟩
  by_cases b : Mat E T 3
  · exact rm (force_six h.sym h.irr (h.nomat x) lx tx lt d b)
  obtain ⟨A,at',k,c,e⟩ := peel_all (a:=2) b
  have ic := h.independent_bound (Subset.trans at' tb) e.top
  have few := support_le h.sym h.irr e
  have := card_sdiff_add_card_eq_card at'
  by_cases eq : A=T
  · subst A
    exact rm (by omega)
  have smaller : A.card < T.card := lt_of_not_ge fun q =>
    eq (eq_of_subset_of_card_le at' q)
  exact ⟨A,at',by omega,by omega⟩

/-- If a set of at most four potential outside neighbours and the centre
account for everything outside T, at least six neighbours remain in T. -/
theorem many_left (sub : R E l ⊆ insert x (A ∪ nb E T l)) (ca : A.card ≤ 4) :
    6 ≤ (nb E T l).card := by
  have := h.large
  have := h.floor l
  have := (card_le_card sub).trans (card_insert_le _ _)
  have := card_union_le A (nb E T l)
  omega

end Data
end
end FanShort.Switch

