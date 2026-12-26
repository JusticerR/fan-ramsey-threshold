import FourSeven

/-! A uniform criterion for completing a blue matching inside a red neighbourhood. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}


/-- A consequence of the isolated-set lemma. Only this input is used
when the red induced maximum degree could exceed four. -/
def NoLoose (E : V → V → Prop) (n : ℕ) : Prop :=
  ∀ Y : Finset V, Y.card=2*n → (active E Y).card+4 ≤ 2*n →
    (∀ P ⊆ Y, P.card+2=2*n → Mat (co E) P (n-1)) → False

omit [Fintype V] in
theorem loose_low (nl : NoLoose E n) (hn : 6 ≤ n)
    (sz : U.card=2*n) (lo : Low E U 4) (ac : (active E U).card+4 ≤ 2*n) : False := by
  apply nl U sz ac
  intro P pu cp
  exact blue_match_general (m:=5) (by omega) (by omega)
    (fun v hv => Nat.lt_succ_of_le ((card_le_card (nb_mono E pu v)).trans (lo v (pu hv))))

namespace Data
variable (h : Data E n)
include h

theorem six_of_neighbours (sub : T ⊆ R E x) (ca : 6 ≤ T.card)
    (few : (active (co E) T).card+4 ≤ T.card) : False := by
  have hx : x ∉ T := fun a => h.irr x (mem_R.mp (sub a))
  have cnt := le_card_sdiff (active (co E) T) T
  obtain ⟨P,pt,c⟩ := exists_subset_card_eq (show 4 ≤ (T \ active (co E) T).card by omega)
  have pp : P ⊆ T := Subset.trans pt sdiff_subset
  have := card_sdiff_add_card_eq_card pp
  obtain ⟨Q,qt,d⟩ := exists_subset_card_eq (show 2 ≤ (T \ P).card by omega)
  have dis : Disjoint P Q := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (qt b)).2 a
  have st : P ∪ Q ⊆ T := union_subset pp (Subset.trans qt sdiff_subset)
  have cp : (insert x P).card = 5 := by
    rw [card_insert_of_notMem (fun a => hx (pp a)),c]
  have cs : (insert x (P ∪ Q)).card = 7 := by
    rw [card_insert_of_notMem (fun a => hx (st a)),card_union_of_disjoint dis,c,d]
  refine h.no_seven ?_ (insert_subset_insert x (show P ⊆ P ∪ Q from subset_union_left)) cp cs
  intro a ha b hb ne
  rcases mem_insert.mp ha with rfl | ap
  · exact mem_R.mp (sub (st ((mem_insert.mp hb).resolve_left ne.symm)))
  rcases mem_insert.mp hb with rfl | bs
  · exact h.sym (mem_R.mp (sub (pp ap)))
  by_contra bad
  exact (mem_sdiff.mp (pt ap)).2 (mem_active.mpr ⟨pp ap,card_pos.mpr
    ⟨b,mem_nb.mpr ⟨st bs,ne,bad⟩⟩⟩)

theorem even_match (sx : S ⊆ R E x) (ex : Exposable E S j) (j3 : j ≤ 3)
    (ps : P ⊆ S) (cp : P.card = 2*k) (k5 : 5 ≤ k) : Mat (co E) P k := by
  by_contra bad
  have nm : ¬ Mat (co E) P (k-1+1) := by rwa [Nat.sub_add_cancel (show 1 ≤ k by omega)]
  obtain ⟨T,tp,a,c,f⟩ := peel_all nm
  have := card_sdiff_add_card_eq_card tp
  obtain ⟨I,it,ci,m⟩ := LocalDegree.unused
    (maximum f (card_pos.mp (show 0 < T.card by omega)))
  have := card_sdiff_add_card_eq_card it
  have F : Free E T I a := ⟨h.sym,it,by omega,m,f.top,f.avoid⟩
  obtain ⟨u,ui,v,vi,d⟩ := one_lt_card.mp (show 1 < I.card by omega)
  have e := LocalDegree.red it m f.top ui vi d
  have ts := Subset.trans tp ps
  have sub : T ⊆ nb E S u ∪ nb E S v := by
    intro w wt
    by_cases uw : E u w
    · exact mem_union_left _ (mem_nb.mpr ⟨ts wt,uw⟩)
    by_cases vw : E v w
    · exact mem_union_right _ (mem_nb.mpr ⟨ts wt,vw⟩)
    have wu : w ∈ region E T u := Classical.byContradiction fun g => uw (outgoing (it ui) wt g)
    have wv : w ∈ region E T v := Classical.byContradiction fun g => vw (outgoing (it vi) wt g)
    exact False.elim (disjoint_left.mp (F.dis ui vi d) wu wv)
  have bound := (card_le_card sub).trans (together h.sym h.irr ex.top ex.avoid
    (ts (it ui)) (ts (it vi)) e)
  have few := support_le (symblue h.sym) (irrblue E) f
  exact h.six_of_neighbours (Subset.trans ts sx) (by omega) (by omega)

theorem undeleted (nl : NoLoose E n) (e : Exposable E (R E x) k) (k3 : k ≤ 3) :
    Low E (R E x) 2 := by
  intro v vx
  by_contra bad
  have vac := mem_active.mpr ⟨vx,show 0 < (nb E (R E x) v).card by omega⟩
  have bound := (support_degree h.sym h.irr e vac).2
  obtain ⟨Y,yx,cy⟩ := exists_subset_card_eq (h.raise_degree x)
  have := card_le_card (active_mono E yx)
  have := h.large
  apply nl _ cy (by omega)
  intro P py cp
  exact h.even_match (x:=x) Subset.rfl e k3 (Subset.trans py yx) (by omega) (by omega)

end Data
end
end FanShort.Switch

