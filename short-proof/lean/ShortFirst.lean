import ShortHeavy

/-! The first clique exclusion and the two possible sizes of the light set. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


omit [Fintype V] in
theorem outside_iso (hs : Sym E) (b : ∀ y ∈ L, (nb E X y).card ≤ d) :
    ∃ I ⊆ X, Sep E I L ∧ X.card ≤ I.card+L.card*d := by
  let I := X.filter fun x => ∀ y ∈ L, ¬ E x y
  have p : I ⊆ X := filter_subset _ _
  have t (x : V) (h : x ∈ X \ I) : 1 ≤ (nb E L x).card := by
    obtain ⟨hx,n⟩ := mem_sdiff.mp h
    by_contra bad
    exact n (mem_filter.mpr ⟨hx,no_of_zero (x:=x) (by omega)⟩)
  have c := double_count hs t (fun y hy => (card_le_card
    (nb_mono E (show X \ I ⊆ X from sdiff_subset) y)).trans (b y hy))
  have := card_sdiff_add_card_eq_card p
  exact ⟨I,p,fun _ h => (mem_filter.mp h).2,by omega⟩

namespace Four
variable (g : Four E n)
include g

theorem first (ind : Sep E X X) : X.card+3 ≤ 2*n := by
  by_contra bad
  have hn := g.large
  obtain ⟨U,ux,c⟩ := exists_subset_card_eq (show 2*n-2 ≤ X.card by omega)
  obtain ⟨T,L,H,b⟩ := g.near (s:=2) (ind.weaken ux ux) (by omega) (by omega) (by omega)
  have h : Tight E n 2 U T L H := ⟨b,le_rfl,by decide,fun z => by have := g.floor z; omega⟩
  have := h.no_large_sparse h.sparseH.2
  have := h.ct
  have := h.sides
  obtain ⟨P,pl,pc⟩ := exists_subset_card_eq (show 2 ≤ L.card by omega)
  obtain ⟨I,iu,iso,ci⟩ := outside_iso (d:=3) g.sym (X:=U) (L:=P)
    (fun v hv => Nat.le_of_lt_succ (h.light _ (pl hv)))
  have := h.common iu (Subset.trans pl h.lt) pc.ge iso
  omega

theorem floor' (v : V) : 2*n ≤ (R E v).card+1 := by
  by_contra bad
  have := g.large
  obtain ⟨X,sep,c⟩ := g.barrier (j:=2) (x:=v) (by decide) (by omega)
    (by decide) (by decide) (by omega)
  have := g.first sep
  omega
end Four

namespace Tight
variable (g : Tight E n 3 X T L H)
include g

theorem rangeL : L.card=3 ∨ L.card=4 := by
  have := g.no_large_sparse g.sparseH.2
  have := g.ct
  have := g.sides
  have := g.size
  have := g.large
  have cap := g.limit
  by_cases b : 5 ≤ L.card
  · have := (Nat.mul_le_mul_right _ b).trans cap
    omega
  omega

theorem sees (hl : l ∈ L) : 1 ≤ (nb E X l).card := by
  by_contra bad
  have s := insert_indep g.ind g.sym g.irr (no_of_zero (x:=l) (by omega))
  have e := g.toFrame.four.first s
  rw [card_insert_of_notMem (g.part.flip.other (g.lt hl))] at e
  have := g.size
  omega

theorem high_L (hl : l ∈ L) : 2*n+1 ≤ (nb E H l).card + L.card+4 := by
  have := g.cut.split E l
  have := g.minimum l
  have := g.light l hl
  have ca := colour_sum g.irr hl
  have b : nb E (X ∪ L) l ⊆ nb E X l ∪ nb E L l := by
    intro u hu
    simp only [mem_nb,mem_union] at hu ⊢
    grind
  have := (card_le_card b).trans (card_union_le _ _)
  omega

theorem cover_three (pl : P ⊆ L) (cp : P.card=3)
    (cap : ∀ I ⊆ X, Sep E I P → I.card ≤ 3) : Cross E P X 3 := by
  by_contra bad
  have dis := Disjoint.mono pl Subset.rfl g.xL.symm
  obtain ⟨A,ap,D,dx,e,c⟩ := rectangle dis cp.ge bad
  have b := card_le_card ap
  have b' := card_le_card dx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A.card by omega)
  have d : Disjoint (nb E X y) D := disjoint_left.mpr fun _ hv vd =>
    e y hy _ vd (mem_nb.mp hv).2
  have t := card_le_card (union_subset (nb_sub E X y) dx)
  rw [card_union_of_disjoint d] at t
  have := g.sees (pl (ap hy))
  have q : 2 ≤ A.card := by omega
  obtain ⟨I,id',iso,size⟩ := outside_iso (d:=3) (X:=D) (L:=P \ A) g.sym (by
    intro v hv
    have := g.light v (pl (mem_sdiff.mp hv).1)
    exact (card_le_card (nb_mono E dx v)).trans (by omega))
  have z : Sep E I P := by
    intro u hu v hv
    by_cases va : v ∈ A
    · exact (e.flip g.sym) _ (id' hu) _ va
    exact iso _ hu _ (mem_sdiff.mpr ⟨hv,va⟩)
  have := cap _ (Subset.trans id' dx) z
  have := card_sdiff_add_card_eq_card ap
  have := g.large
  have := g.size
  omega

end Tight
end
end FanShort.Switch

