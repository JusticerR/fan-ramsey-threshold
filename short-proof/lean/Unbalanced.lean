import ActiveBound

/-!
A matching bound for a graph of sufficiently large minimum degree. For a
maximum matching each matched edge has few incidences with the uncovered
vertices, because two disjoint incidences would augment the matching.
-/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {Y U : Finset V}
  {m n k : ℕ}

omit [DecidableEq V] in
theorem degree_switch (hs : Sym E) (Y U : Finset V) :
    ∑ v ∈ Y, (nb E U v).card = ∑ u ∈ U, (nb E Y u).card := by
  calc
    _ = ∑ v ∈ Y, ∑ u ∈ U, if E v u then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro v _
      exact (sum_ind U (E v)).symm
    _ = ∑ u ∈ U, ∑ v ∈ Y, if E v u then (1 : ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      rw [show (nb E Y u).card = ∑ v ∈ Y, if E u v then (1 : ℕ) else 0 from
        (sum_ind Y (E u)).symm]
      apply sum_congr rfl
      intro v _
      by_cases e : E v u
      · simp [e,hs e]
      · have h : ¬ E u v := fun e' => e (hs e')
        simp [e,h]

private theorem edge_to_exposed (hs : Sym E) (hm : 4 ≤ m)
    (hd : ∀ y ∈ Y, (nb E Y y).card < m) (hu : U ⊆ Y)
    {a b : V} (ha : a ∈ Y \ U) (hb : b ∈ Y \ U) (ne : a ≠ b) (ab : E a b)
    (no : ¬ Mat E Y (k+2)) (rest : Mat E ((Y \ U) \ {a,b}) k) :
    (nb E U a).card + (nb E U b).card ≤ m-2 := by
  obtain ⟨sa,au⟩ := mem_sdiff.mp ha
  obtain ⟨sb,bu⟩ := mem_sdiff.mp hb
  have cap {x y : V} (sx : x ∈ Y) (sy : y ∈ Y) (ny : y ∉ U) (xy : E x y) :
      (nb E U x).card ≤ m-2 := by
    have sub : insert y (nb E U x) ⊆ nb E Y x := by
      intro z hz
      rcases mem_insert.mp hz with rfl | h
      · exact mem_nb.mpr ⟨sy,xy⟩
      exact nb_mono E hu x h
    have cy : y ∉ nb E U x := fun h => ny (mem_nb.mp h).1
    have c := lt_of_le_of_lt (card_le_card sub) (hd x sx)
    rw [card_insert_of_notMem cy] at c
    omega
  have ca := cap sa sb bu ab
  have cb := cap sb sa au (hs ab)
  by_cases na : (nb E U a).card = 0
  · omega
  by_cases nb' : (nb E U b).card = 0
  · omega
  have coincide {x y : V} (hx : x ∈ nb E U a) (hy : y ∈ nb E U b) : x = y := by
    obtain ⟨xu,ax⟩ := mem_nb.mp hx
    obtain ⟨yu,by'⟩ := mem_nb.mp hy
    by_contra neq
    have ys := hu yu
    apply no
    refine ⟨a,sa,x,hu xu,by grind,ax,b,?_,y,?_,by grind,by',mat_mono rest ?_⟩
    · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    · intro v hv
      simp only [mem_sdiff,mem_insert,mem_singleton] at hv ⊢
      grind
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero na)
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero nb')
  have s1 : nb E U a ⊆ {y} := fun _ h => mem_singleton.mpr (coincide h hy)
  have s2 : nb E U b ⊆ {x} := fun _ h => mem_singleton.mpr (coincide hx h).symm
  have p := card_le_card s1
  have q := card_le_card s2
  rw [card_singleton] at p q
  omega

theorem exposed_incidence_bound (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m)
    (hd : ∀ y ∈ Y, (nb E Y y).card < m) (hu : U ⊆ Y)
    (mt : Mat E (Y \ U) k) (no : ¬ Mat E Y (k+1)) :
    (∑ v ∈ Y, (nb E U v).card) ≤ (m-2)*k := by
  induction k generalizing Y with
  | zero =>
    have zero (v) (hv : v ∈ Y) : (nb E U v).card = 0 := by
      rw [card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro u h
      obtain ⟨ux,vu⟩ := mem_nb.mp h
      have ne : v ≠ u := by intro e; subst u; exact hi v vu
      exact no ⟨v,hv,u,hu ux,ne,vu,True.intro⟩
    rw [sum_eq_zero zero]
    exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨a,ha,b,hb,ab,e,rest⟩ := mt
    have inc := edge_to_exposed hs hm hd hu ha hb ab e no rest
    obtain ⟨sa,au⟩ := mem_sdiff.mp ha
    obtain ⟨sb,bu⟩ := mem_sdiff.mp hb
    have sp : ({a,b} : Finset V) ⊆ Y := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      grind
    have low (v) (hv : v ∈ Y \ ({a,b} : Finset V)) :
        (nb E (Y \ {a,b}) v).card < m :=
      lt_of_le_of_lt (card_le_card (nb_mono E sdiff_subset v)) (hd v (mem_sdiff.mp hv).1)
    have uu : U ⊆ Y \ ({a,b} : Finset V) := by
      intro v hv
      refine mem_sdiff.mpr ⟨hu hv,?_⟩
      simp only [mem_insert,mem_singleton]
      grind
    have rest' : Mat E ((Y \ {a,b}) \ U) k := by
      apply mat_mono rest
      intro v hv
      simp only [mem_sdiff] at hv ⊢
      grind
    have no' : ¬ Mat E (Y \ {a,b}) (k+1) := fun mx => no ⟨a,sa,b,sb,ab,e,mx⟩
    have prev := ih low uu rest' no'
    rw [← sum_sdiff sp, sum_insert (by simpa using ab : a ∉ ({b} : Finset V)),
      sum_singleton,Nat.mul_succ]
    exact Nat.add_le_add prev inc

/-- A counting criterion for a large matching. -/
theorem matching_from_degrees (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m)
    (hd : ∀ y ∈ Y, (nb E Y y).card < m)
    (low : ∀ y ∈ Y, 2 ≤ (nb E Y y).card)
    (size : (m+2)*k < 2*Y.card) : Mat E Y (k+1) := by
  by_contra bad
  obtain ⟨l,hl,mat,no⟩ := LocalDegree.getMax bad
  obtain ⟨U,hu,cu,mt⟩ := LocalDegree.unused mat
  have inc := exposed_incidence_bound hs hi hm hd hu mt no
  rw [degree_switch hs Y U] at inc
  have bound : U.card * 2 ≤ (m-2)*l := by
    apply le_trans _ inc
    rw [← sum_const_nat (s := U) (m := 2) (f := fun _ => 2) (by intros; rfl)]
    exact sum_le_sum (fun v hv => low v (hu hv))
  have a := Nat.mul_le_mul_left (m+2) (Nat.le_of_lt_succ hl)
  have b := Nat.add_mul (m-2) 4 l
  rw [show m-2+4 = m+2 by omega] at b
  omega

theorem unbalanced_match (hs : Sym E) (hi : Irr E) (hm : 12 ≤ m)
    (hn : m*(m-1) ≤ 2*n) (big : 2*n+2 ≤ Y.card)
    (hd : ∀ y ∈ Y, (nb E Y y).card < m)
    (low : ∀ y ∈ Y, 2 ≤ (nb E Y y).card) : Mat E Y (m+5) := by
  apply matching_from_degrees (k := m+4) hs hi (by omega) hd low
  have sq := Nat.mul_le_mul_right m hm
  rw [Nat.mul_sub,Nat.mul_one] at hn
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm m 4]
  omega

#print axioms exposed_incidence_bound
#print axioms matching_from_degrees
#print axioms unbalanced_match
end Fan
