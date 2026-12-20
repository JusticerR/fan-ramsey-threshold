import Twelve

/-! The star-forest colouring of Zhang, Broersma and Chen (2015).
    The larger part consists of residue classes modulo m−1. Its first
    m−1 vertices are the respective star centres. -/
namespace Fan
open Finset

namespace StarForest

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s C : Finset V}
  {m n : ℕ}

/-- Every edge of a matching must use a different point of a vertex cover. -/
private theorem cover_bound (h : Mat E s n)
    (cover : ∀ x ∈ s, ∀ y ∈ s, E x y → x ∈ C ∨ y ∈ C) : n ≤ C.card := by
  induction n generalizing s C with
  | zero => omega
  | succ n ih =>
    obtain ⟨x,hx,y,hy,_,exy,r⟩ := h
    have small := ih (C := C \ {x,y}) r (by
      intro a ha b hb e
      obtain ⟨ha,na⟩ := mem_sdiff.mp ha
      obtain ⟨hb,nb'⟩ := mem_sdiff.mp hb
      exact (cover a ha b hb e).imp (fun h => mem_sdiff.mpr ⟨h,na⟩)
        (fun h => mem_sdiff.mpr ⟨h,nb'⟩))
    have cut : C \ {x,y} ⊂ C := by
      refine ⟨sdiff_subset,?_⟩
      intro back
      rcases cover x hx y hy exy with h | h
      · exact (mem_sdiff.mp (back h)).2 (by simp)
      · exact (mem_sdiff.mp (back h)).2 (by simp)
    have := card_lt_card cut
    omega

abbrev Point (n : ℕ) := Fin (4*n+1)

def left (n : ℕ) : Finset (Point n) :=
  univ.filter (fun x => x.val < 2*n+1)

def right (n : ℕ) : Finset (Point n) :=
  univ \ left n

def centres (m n : ℕ) : Finset (Point n) :=
  (left n).filter (fun x => x.val < m-1)

def block (m : ℕ) (x : Point n) : Finset (Point n) :=
  (left n).filter (fun y => y.val % (m-1) = x.val % (m-1))

def red (m n : ℕ) (x y : Point n) : Prop :=
  (x ∈ left n ∧ y ∉ left n) ∨ (x ∉ left n ∧ y ∈ left n) ∨
  (x ∈ left n ∧ y ∈ left n ∧ (x ∈ centres m n ∨ y ∈ centres m n) ∧
   x ≠ y ∧ x.val % (m-1) = y.val % (m-1))

theorem sym (m n : ℕ) : Sym (red m n) := by
  intro x y e
  unfold red at *
  grind

theorem irr (m n : ℕ) : Irr (red m n) := by
  intro x e
  unfold red at e
  grind

theorem left_iff {x : Point n} : x ∈ left n ↔ x.val < 2*n+1 := by
  simp [left]

private theorem left_count (n : ℕ) : (left n).card ≤ 2*n+1 := by
  apply le_trans _ (card_range (2*n+1)).le
  apply card_le_card_of_injOn Fin.val
  · intro x hx
    exact mem_range.mpr (left_iff.mp hx)
  · exact fun _ _ _ _ e => Fin.ext e

private theorem right_count (n : ℕ) : (right n).card ≤ 2*n := by
  apply le_trans _ (card_range (2*n)).le
  apply card_le_card_of_injOn (fun x : Point n => x.val - (2*n+1))
  · intro x hx
    have nx : x ∉ left n := (mem_sdiff.mp hx).2
    rw [left_iff] at nx
    exact mem_range.mpr (show x.val - (2*n+1) < 2*n by omega)
  · intro x hx y hy eq
    have nx : x ∉ left n := (mem_sdiff.mp hx).2
    have ny : y ∉ left n := (mem_sdiff.mp hy).2
    rw [left_iff] at nx ny
    change x.val - (2*n+1) = y.val - (2*n+1) at eq
    apply Fin.ext
    omega

private theorem centres_count (m n : ℕ) : (centres m n).card ≤ m-1 := by
  apply le_trans _ (card_range (m-1)).le
  apply card_le_card_of_injOn Fin.val
  · intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  · exact fun _ _ _ _ e => Fin.ext e

/- The quotient is an injection from one residue class into [0,m). -/
private theorem block_count (hm : 2 ≤ m) (small : 2*n < m*(m-1)) (x : Point n) :
    (block m x).card ≤ m := by
  apply le_trans _ (card_range m).le
  apply card_le_card_of_injOn (fun y : Point n => y.val / (m-1))
  · intro y hy
    have yl := left_iff.mp (mem_filter.mp hy).1
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < m-1)).mpr
    omega
  · intro a ha b hb eq
    have ea : a.val % (m-1) = x.val % (m-1) := (mem_filter.mp ha).2
    have eb : b.val % (m-1) = x.val % (m-1) := (mem_filter.mp hb).2
    change a.val / (m-1) = b.val / (m-1) at eq
    have qa := Nat.mod_add_div a.val (m-1)
    rw [ea,eq] at qa
    have qb := Nat.mod_add_div b.val (m-1)
    rw [eb] at qb
    exact Fin.ext (qa.symm.trans qb)

/- No isolated vertices in the star forest. -/
private theorem neighbour (hm : 2 ≤ m) (hn : m ≤ n) {x : Point n} (hx : x ∈ left n) :
    ∃ y ∈ left n, x ≠ y ∧ red m n x y := by
  by_cases core : x.val < m-1
  · let y : Point n := ⟨x.val + (m-1),by omega⟩
    have hy : y ∈ left n := left_iff.mpr (show x.val+(m-1) < 2*n+1 by omega)
    have ne : x ≠ y := by
      intro e
      have q := congrArg Fin.val e
      change x.val = x.val + (m-1) at q
      omega
    refine ⟨y,hy,ne,.inr (.inr ⟨hx,hy,.inl (mem_filter.mpr ⟨hx,core⟩),ne,?_⟩)⟩
    exact (Nat.add_mod_right x.val (m-1)).symm
  · have l := Nat.mod_lt x.val (show 0 < m-1 by omega)
    let y : Point n := ⟨x.val % (m-1),by omega⟩
    have hy : y ∈ left n := left_iff.mpr (show x.val % (m-1) < 2*n+1 by omega)
    have ne : x ≠ y := by
      intro e
      have q := congrArg Fin.val e
      change x.val = x.val % (m-1) at q
      omega
    exact ⟨y,hy,ne,.inr (.inr ⟨hx,hy,.inr (mem_filter.mpr ⟨hy,l⟩),ne,
      (Nat.mod_eq_of_lt l).symm⟩)⟩

/- At a vertex in the first part the other vertices of its own block
   cover the red link. At a vertex in the second part the star centres do. -/
theorem avoid_red (hm : 2 ≤ m) (small : 2*n < m*(m-1)) :
    ¬ Has (red m n) univ m := by
  rintro ⟨x,_,mx⟩
  by_cases hx : x ∈ left n
  · have mem_x : x ∈ block m x := mem_filter.mpr ⟨hx,rfl⟩
    have inside {v : Point n} (hv : v ∈ nb (red m n) univ x) (vl : v ∈ left n) :
        v ∈ (block m x).erase x := by
      have e := (mem_nb.mp hv).2
      unfold red at e
      exact mem_erase.mpr ⟨by grind,mem_filter.mpr ⟨vl,by grind⟩⟩
    have cap := cover_bound (C := (block m x).erase x) mx (by
      intro y hy z hz yz
      by_cases yl : y ∈ left n
      · exact .inl (inside hy yl)
      · unfold red at yz
        exact .inr (inside hz (by grind)))
    rw [card_erase_of_mem mem_x] at cap
    have := block_count hm small x
    omega
  · have cap := cover_bound (C := centres m n) mx (by
      intro y hy z hz yz
      have xy := (mem_nb.mp hy).2
      have xz := (mem_nb.mp hz).2
      unfold red at xy xz yz
      grind)
    have := centres_count m n
    omega

/- Every vertex has at most 2n−1 blue neighbours. -/
theorem avoid_blue (hm : 2 ≤ m) (hn : m ≤ n) :
    ¬ Has (co (red m n)) univ n := by
  rintro ⟨x,_,mx⟩
  obtain ⟨_,_,count,_⟩ := LocalDegree.unused mx
  by_cases hx : x ∈ left n
  · obtain ⟨y,hy,ne,xy⟩ := neighbour hm hn hx
    have sub : nb (co (red m n)) univ x ⊆ (left n).erase x \ {y} := by
      intro z hz
      obtain ⟨d,no⟩ := (mem_nb.mp hz).2
      have zl : z ∈ left n := Classical.byContradiction (fun h => no (.inl ⟨hx,h⟩))
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨d.symm,zl⟩,by
        intro h
        exact no ((mem_singleton.mp h).symm ▸ xy)⟩
    have ymem : y ∈ (left n).erase x := mem_erase.mpr ⟨ne.symm,hy⟩
    have lt : (left n).erase x \ {y} ⊂ (left n).erase x :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h ymem)).2 (by simp)⟩
    have b := (card_le_card sub).trans_lt (card_lt_card lt)
    rw [card_erase_of_mem hx] at b
    have := left_count n
    omega
  · have xr : x ∈ right n := mem_sdiff.mpr ⟨mem_univ _,hx⟩
    have sub : nb (co (red m n)) univ x ⊆ (right n).erase x := by
      intro z hz
      obtain ⟨d,no⟩ := (mem_nb.mp hz).2
      exact mem_erase.mpr ⟨d.symm,mem_sdiff.mpr ⟨mem_univ _,fun h => no (.inr (.inl ⟨hx,h⟩))⟩⟩
    have b := card_le_card sub
    rw [card_erase_of_mem xr] at b
    have := right_count n
    omega

end StarForest

/-- The star-forest lower bound of Zhang, Broersma and Chen (2015).
    Below the triangular-number threshold, 4n+1 vertices do not suffice. -/
theorem star_barrier {m n : ℕ} (hm : 4 ≤ m) (hn : m ≤ n) (small : 2*n < m*(m-1)) :
    ¬ Forces (4*n+1) m n := by
  intro force
  exact (force (StarForest.red m n) (StarForest.sym m n) (StarForest.irr m n)).elim
    (StarForest.avoid_red (by omega) small) (StarForest.avoid_blue (by omega) hn)

#print axioms star_barrier
end Fan
