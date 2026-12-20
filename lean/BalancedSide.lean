import WideExtra
import WideTen

/-! A cut in the retained graph with cross-degree bounds on both parts. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {m n : ℕ}

namespace FanSide

/-- At a fixed vertex u, put the vertices with a common retained neighbour
    with u on one side. A retained edge there would close an odd walk of
    length five. A retained edge in the complement would give three
    pairwise disjoint retained neighbourhoods, impossible by the degree sum. -/
theorem two_sides {r : ℕ} (hs : Sym E) (size : s.card = 4*n+1)
    (enough : 4*n+1+6*m < 3*(2*n+r))
    (floor : ∀ x ∈ s, 2*n+r ≤ (keep m E s x).card + 2*m)
    (triangle : ∀ x ∈ s, ∀ y ∈ keep m E s x, Disjoint (keep m E s x) (keep m E s y))
    (pentagon : ∀ {a b c d e : V}, a ∈ s → b ∈ keep m E s a → c ∈ keep m E s b →
      d ∈ keep m E s c → e ∈ keep m E s d → a ∈ keep m E s e → False) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧
      (∀ y ∈ Y, 2*n+r ≤ (nb E (s \ Y) y).card + 2*m) ∧
      ∀ z ∈ s \ Y, 2*n+r ≤ (nb E Y z).card + 2*m := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < s.card by omega)
  have du := floor u hu
  let t := s.filter (fun y => (keep m E s u ∩ keep m E s y).Nonempty)
  have tb : t ⊆ s := filter_subset _ _
  have same (y) (hy : y ∈ t) (z) (hz : z ∈ t) : z ∉ keep m E s y := by
    intro h
    obtain ⟨p,hp⟩ := (mem_filter.mp hy).2
    obtain ⟨q,hq⟩ := (mem_filter.mp hz).2
    obtain ⟨up,yp⟩ := mem_inter.mp hp
    obtain ⟨uq,zq⟩ := mem_inter.mp hq
    exact pentagon hu up (flip hs (tb hy) yp) h zq (flip hs hu uq)
  have rest (y) (hy : y ∈ s \ t) (z) (hz : z ∈ s \ t) : z ∉ keep m E s y := by
    intro e
    obtain ⟨hy1,hy2⟩ := mem_sdiff.mp hy
    obtain ⟨hz1,hz2⟩ := mem_sdiff.mp hz
    have dy := floor y hy1
    have dz := floor z hz1
    have sep : ¬ (keep m E s u ∩ keep m E s y).Nonempty :=
      fun q => hy2 (mem_filter.mpr ⟨hy1,q⟩)
    have b : ¬ ((keep m E s u ∪ keep m E s y) ∩ keep m E s z).Nonempty := by
      rintro ⟨i,hi⟩
      obtain ⟨h1,h2⟩ := mem_inter.mp hi
      rcases mem_union.mp h1 with h | h
      · exact hz2 (mem_filter.mpr ⟨hz1,i,mem_inter.mpr ⟨h,h2⟩⟩)
      · exact disjoint_left.mp (triangle y hy1 z e) h h2
    have p := inter_out (union_subset (sub m E s u) (sub m E s y)) (sub m E s z) b
    have q := card_union_add_card_inter (keep m E s u) (keep m E s y)
    rw [not_nonempty_iff_eq_empty.mp sep,card_empty] at q
    omega
  have cross (Y : Finset V) (st : Y ⊆ s)
      (ind : ∀ x ∈ Y, ∀ y ∈ Y, y ∉ keep m E s x)
      (x) (hx : x ∈ Y) : 2*n+r ≤ (nb E (s \ Y) x).card + 2*m := by
    have b : keep m E s x ⊆ nb E (s \ Y) x := by
      intro y hy
      obtain ⟨hy',e,_⟩ := kept.mp hy
      exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨hy',fun h => ind x hx y h hy⟩,e⟩
    exact le_trans (floor x (st hx)) (Nat.add_le_add_right (card_le_card b) _)
  have eq : s \ (s \ t) = t := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => Classical.byContradiction fun no => h.2 ⟨h.1,no⟩,
      fun h => ⟨tb h,fun v => v.2 h⟩⟩
  have ct := cross t tb same
  have cr := cross (s \ t) sdiff_subset rest
  rw [eq] at cr
  by_cases k : 2*n+1 ≤ t.card
  · exact ⟨t,tb,k,ct,cr⟩
  · refine ⟨s \ t,sdiff_subset,by rw [card_sdiff_of_subset tb]; omega,?_,?_⟩
    · rwa [eq]
    · rwa [eq]

end FanSide

theorem balanced_side (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m) (hn : 5*m ≤ n+8)
    (size : s.card = 4*n+1) (red : ¬ Has E s m)
    (hd : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧
      (∀ y ∈ Y, 2*n+3 ≤ (nb E (s \ Y) y).card + 2*m) ∧
      ∀ z ∈ s \ Y, 2*n+3 ≤ (nb E Y z).card + 2*m := by
  have d : FanSide.EdgeDense m n E s := ⟨hs,hi,hm,hn,size,red,hd⟩
  exact FanSide.two_sides (m := m) (r := 3) hs size (by omega)
    (fun _ hx => d.floor_degree hx) (fun _ hx _ hy => d.triangle hx hy)
    (fun a b c d' e f => d.pentagon a b c d' e f)

theorem balanced_ten (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m) (hn : 5*m ≤ n+10)
    (size : s.card = 4*n+1) (red : ¬ Has E s m)
    (hd : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧
      (∀ y ∈ Y, 2*n+4 ≤ (nb E (s \ Y) y).card + 2*m) ∧
      ∀ z ∈ s \ Y, 2*n+4 ≤ (nb E Y z).card + 2*m := by
  have d : FanSide.TenDense m n E s := ⟨hs,hi,hm,hn,size,red,hd⟩
  exact FanSide.two_sides (m := m) (r := 4) hs size (by omega)
    (fun _ hx => d.floor_degree hx) (fun _ hx _ hy => d.triangle hx hy)
    (fun a b c d' e f => d.pentagon a b c d' e f)

#print axioms balanced_side
#print axioms balanced_ten
end Fan
