import Base

/-! Matchings in the complement of a graph of maximum degree at most two. -/
namespace Fan
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}

private theorem deg_subset (hd : ∀ x ∈ s, (nb E s x).card ≤ 2)
    {t : Finset V} (h : t ⊆ s) : ∀ x ∈ t, (nb E t x).card ≤ 2 := by
  intro x hx
  refine le_trans (card_le_card ?_) (hd x (h hx))
  intro y hy
  exact mem_nb.mpr ⟨h (mem_nb.mp hy).1,(mem_nb.mp hy).2⟩

private theorem choose_blue (hc : 4 ≤ s.card) (hd : ∀ x ∈ s, (nb E s x).card ≤ 2) :
    ∃ x ∈ s, ∃ y ∈ s, co E x y := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hb := card_insert_le x (nb E s x)
  have hd' := hd x hx
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x (nb E s x)).card < s.card by omega)
  simp only [mem_insert, mem_nb] at hy'
  exact ⟨x,hx,y,hy,by unfold co; grind⟩

private theorem shrink (s : Finset V) (a b : V) :
    s.card ≤ (s \ {a,b}).card + 2 := by
  have h := le_card_sdiff ({a,b} : Finset V) s
  have hh : ({a,b} : Finset V).card ≤ 2 := card_le_two
  omega

/-- After a red edge pq is fixed, p cannot miss both of two
other vertices in blue. -/
private theorem choice_pair {p q x y : V} (hd : (nb E s p).card ≤ 2)
    (hq : q ∈ s) (hx : x ∈ s) (hy : y ∈ s) (hpq : E p q)
    (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y) (hxy : x ≠ y) :
    co E p x ∨ co E p y := by
  by_cases px : E p x
  · right
    refine ⟨hpy,fun py => ?_⟩
    apply Nat.not_lt_of_ge hd
    exact Finset.two_lt_card.mpr ⟨q,mem_nb.mpr ⟨hq,hpq⟩,x,mem_nb.mpr ⟨hx,px⟩,
      y,mem_nb.mpr ⟨hy,py⟩,hqx,hqy,hxy⟩
  · exact .inl ⟨hpx,px⟩

/-- Start with two blue edges and two unused vertices. If the unused pair
is red, replace one of the blue edges by two blue edges. -/
private theorem blue_three (hs : Sym E) (hc : 6 ≤ s.card)
    (hd : ∀ x ∈ s, (nb E s x).card ≤ 2) : Mat (co E) s 3 := by
  obtain ⟨a,ha,b,hb,ab⟩ := choose_blue (E := E) (by omega : 4 ≤ s.card) hd
  have sz := shrink s a b
  obtain ⟨c,hc',d,hd',cd⟩ := choose_blue (s := s \ {a,b}) (by omega)
    (deg_subset hd sdiff_subset)
  have sz' := shrink (s \ {a,b}) c d
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp
    (show 1 < ((s \ {a,b}) \ {c,d}).card by omega)
  by_cases red : E p q
  swap
  · exact ⟨a,ha,b,hb,ab.1,ab,c,hc',d,hd',cd.1,cd,p,hp,q,hq,pq,⟨pq,red⟩,True.intro⟩
  have hab := ab.1
  have hcd := cd.1
  simp only [mem_sdiff,mem_insert,mem_singleton] at hc' hd' hp hq
  have first := choice_pair (hd p hp.1.1) hq.1.1 ha hb red
    (by grind) (by grind) (by grind) (by grind) hab
  have second := choice_pair (hd q hq.1.1) hp.1.1 ha hb (hs red)
    (by grind) (by grind) (by grind) (by grind) hab
  have decision : (co E p a ∧ co E q b) ∨ (co E p b ∧ co E q a) ∨
      (co E p c ∧ co E q d) := by
    have pac := choice_pair (hd p hp.1.1) hq.1.1 ha hc'.1 red
      (by grind) (by grind) (by grind) (by grind) (by grind)
    have pbc := choice_pair (hd p hp.1.1) hq.1.1 hb hc'.1 red
      (by grind) (by grind) (by grind) (by grind) (by grind)
    have qad := choice_pair (hd q hq.1.1) hp.1.1 ha hd'.1 (hs red)
      (by grind) (by grind) (by grind) (by grind) (by grind)
    have qbd := choice_pair (hd q hq.1.1) hp.1.1 hb hd'.1 (hs red)
      (by grind) (by grind) (by grind) (by grind) (by grind)
    grind
  rcases decision with ⟨pa,qb⟩ | ⟨pb,qa⟩ | ⟨pc,qd⟩
  · refine ⟨c,hc'.1,d,hd'.1,hcd,cd,p,?_,a,?_,pa.1,pa,q,?_,b,?_,qb.1,qb,True.intro⟩ <;>
      simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
  · refine ⟨c,hc'.1,d,hd'.1,hcd,cd,p,?_,b,?_,pb.1,pb,q,?_,a,?_,qa.1,qa,True.intro⟩ <;>
      simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
  · refine ⟨a,ha,b,hb,hab,ab,p,?_,c,?_,pc.1,pc,q,?_,d,?_,qd.1,qd,True.intro⟩ <;>
      simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind

/-- Any set of at least 2n vertices in a graph of maximum degree two
contains an n-edge matching in its complement, provided n ≥ 3. -/
theorem blue_match (hs : Sym E) (_hi : Irr E) {n : ℕ} (hn : 3 ≤ n)
    (hc : 2*n ≤ s.card) (hd : ∀ x ∈ s, (nb E s x).card ≤ 2) :
    Mat (co E) s n := by
  induction n, hn using Nat.le_induction generalizing s with
  | base => exact blue_three hs hc hd
  | succ k hk ih =>
    obtain ⟨a,ha,b,hb,ab⟩ := choose_blue (show 4 ≤ s.card by omega) hd
    have sz := shrink s a b
    exact ⟨a,ha,b,hb,ab.1,ab,ih (s := s \ {a,b}) (by omega) (deg_subset hd sdiff_subset)⟩

#print axioms blue_match
end
end Fan
