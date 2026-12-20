import SevenFloor
/-! A finite bipartite matching criterion in terms of the sizes of
rectangles with no red edge. The proof uncrosses tight rectangles. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s P Q A B X : Finset V} {m k r l : ℕ}

theorem cross_match (ps : P ⊆ s) (qs : Q ⊆ s) (sep : Disjoint P Q)
    (bound : ∀ A ⊆ P, ∀ B ⊆ Q, (∀ a ∈ A, ∀ b ∈ B, ¬ E a b) →
      A.card + B.card + m ≤ P.card + Q.card) : Mat E s m := by
  induction m generalizing s P Q with
  | zero => trivial
  | succ m ih =>
    by_contra bad
    obtain ⟨x,hx,y,hy,edge⟩ : ∃ x ∈ P, ∃ y ∈ Q, E x y := by
      by_contra h
      have := bound P (Subset.refl _) Q (Subset.refl _) (fun a ha b hb e => h ⟨a,ha,b,hb,e⟩)
      omega
    have tight (v) (hv : v ∈ Q) (xv : E x v) :
        ∃ A ⊆ P, ∃ B ⊆ Q, (∀ a ∈ A, ∀ b ∈ B, ¬ E a b) ∧ x ∉ A ∧ v ∉ B ∧
          A.card + B.card + (m+1) = P.card + Q.card := by
      have fail : ¬ ∀ A ⊆ P.erase x, ∀ B ⊆ Q.erase v, (∀ a ∈ A, ∀ b ∈ B, ¬ E a b) →
          A.card + B.card + m ≤ (P.erase x).card + (Q.erase v).card := by
        intro h
        have dist (a) (ha : a ∈ P) (b) (hb : b ∈ Q) : a ≠ b := by
          intro e; subst b; exact disjoint_left.mp sep ha hb
        apply bad
        refine ⟨x,ps hx,v,qs hv,dist x hx v hv,xv,ih ?_ ?_
          (Disjoint.mono (erase_subset _ _) (erase_subset _ _) sep) h⟩
        · intro a ha
          obtain ⟨ne,ha⟩ := mem_erase.mp ha
          exact mem_sdiff.mpr ⟨ps ha,by simp [ne,dist a ha v hv]⟩
        · intro b hb
          obtain ⟨ne,hb⟩ := mem_erase.mp hb
          exact mem_sdiff.mpr ⟨qs hb,by simp [ne,(dist x hx b hb).symm]⟩
      push Not at fail
      obtain ⟨A,ha,B,hb,off,n⟩ := fail
      have ap := Subset.trans ha (erase_subset _ _)
      have bq := Subset.trans hb (erase_subset _ _)
      refine ⟨A,ap,B,bq,off,fun h => (mem_erase.mp (ha h)).1 rfl,
        fun h => (mem_erase.mp (hb h)).1 rfl,?_⟩
      have := bound A ap B bq off
      have := card_erase_add_one hx
      have := card_erase_add_one hv
      omega
    have descend (j : ℕ) (A B : Finset V) (ap : A ⊆ P) (bq : B ⊆ Q)
        (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) (xa : x ∉ A)
        (eq : A.card + B.card + (m+1) = P.card + Q.card) (small : B.card ≤ j) : False := by
      induction j generalizing A B with
      | zero =>
        have f := bound P (Subset.refl _) ∅ (empty_subset _) (by simp)
        have low := card_le_card (insert_subset hx ap)
        rw [card_insert_of_notMem xa] at low
        omega
      | succ j ind =>
        obtain ⟨v,hv,xv⟩ : ∃ v ∈ B, E x v := by
          by_contra no
          have higher := bound (insert x A) (insert_subset hx ap) B bq (by
            intro a ha b hb e
            rcases mem_insert.mp ha with rfl|h
            · exact no ⟨b,hb,e⟩
            exact off a h b hb e)
          rw [card_insert_of_notMem xa] at higher
          omega
        obtain ⟨C,cp,D,dq,off',xc,vd,eq'⟩ := tight v (bq hv) xv
        have left : ∀ a ∈ A ∪ C, ∀ b ∈ B ∩ D, ¬ E a b := by
          intro a ha b hb
          rcases mem_union.mp ha with h|h
          · exact off a h b (mem_inter.mp hb).1
          exact off' a h b (mem_inter.mp hb).2
        have right := bound (A ∩ C) (Subset.trans inter_subset_left ap)
          (B ∪ D) (union_subset bq dq) (by
            intro a ha b hb
            rcases mem_union.mp hb with h|h
            · exact off a (mem_inter.mp ha).1 b h
            exact off' a (mem_inter.mp ha).2 b h)
        apply ind (A ∪ C) (B ∩ D) (union_subset ap cp)
          (Subset.trans inter_subset_left bq) left (by simp [xa,xc])
        · have eq1 := card_union_add_card_inter A C
          have eq2 := card_union_add_card_inter B D
          have b := bound (A ∪ C) (union_subset ap cp) (B ∩ D)
            (Subset.trans inter_subset_left bq) left
          omega
        · have h : B ∩ D ⊆ B.erase v := by
            intro z hz
            obtain ⟨hz,zd⟩ := mem_inter.mp hz
            exact mem_erase.mpr ⟨fun e => vd (e ▸ zd),hz⟩
          have t := card_le_card h
          have := card_erase_add_one hv
          omega
    obtain ⟨A,ap,B,bq,off,xa,_,eq⟩ := tight y hy edge
    exact descend B.card A B ap bq off xa eq le_rfl

theorem absent_cross (ps : P ⊆ s) (qs : Q ⊆ s) (sep : Disjoint P Q)
    (bad : ¬ Mat E s m) :
    ∃ A ⊆ P, ∃ B ⊆ Q, (∀ a ∈ A, ∀ b ∈ B, ¬ E a b) ∧
      P.card + Q.card < A.card + B.card + m := by
  by_contra h
  exact bad (cross_match ps qs sep (fun a ha b hb off =>
    Nat.le_of_not_lt (fun p => h ⟨a,ha,b,hb,off,p⟩)))

#print axioms cross_match
/-- Complete a blue fan at a vertex in the empty rectangle.
Use k internal pairs in B and l pairs between B and A. -/
theorem rectangle_fan (hs : Sym E) (xs : X ⊆ s)
    (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b)
    (ax : A ⊆ X) (bt : B ⊆ s \ X)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    (mt : Mat (co E) B k) (hr : 1 ≤ r)
    (cx : 2*r+l+1 ≤ X.card) (ca : l+1 ≤ A.card) (cb : 2*k+l ≤ B.card) :
    Has (co E) s (r+l+k) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨T,tb,ct,mk⟩ := Witness.pack mt
  have xu : X.erase x ⊆ nb (co E) s x := by
    intro u hu
    obtain ⟨ne,hu⟩ := mem_erase.mp hu
    exact mem_nb.mpr ⟨xs hu,ne.symm,cl x (ax hx) u hu⟩
  have bu : B ⊆ nb (co E) s x := by
    intro v hv
    obtain ⟨vs,nx⟩ := mem_sdiff.mp (bt hv)
    exact mem_nb.mpr ⟨vs,fun e => nx (e ▸ ax hx),off x hx v hv⟩
  have sep : Disjoint B (X.erase x) :=
    disjoint_left.mpr (fun _ v u => (mem_sdiff.mp (bt v)).2 (mem_erase.mp u).2)
  let D := B \ T ∪ X.erase x
  have mixed : Mat (co E) D (r+l) := by
    apply blue_mixed_match (P:=B \ T) (Q:=X.erase x) subset_union_left subset_union_right
      (Disjoint.mono_left sdiff_subset sep) hr
    · rw [card_erase_of_mem (ax hx)]; omega
    · intro v hv
      have nil : nb E (X.erase x) v = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        exact cl v (mem_erase.mp hv).2 w (mem_erase.mp (mem_nb.mp hw).1).2 (mem_nb.mp hw).2
      simp [nil]
    · rw [card_sdiff_of_subset tb]; omega
    · intro v hv
      have vb := (mem_sdiff.mp hv).1
      have sub : A.erase x ⊆ nb (co E) (X.erase x) v := by
        intro a ha
        obtain ⟨ne,ha⟩ := mem_erase.mp ha
        exact mem_nb.mpr ⟨mem_erase.mpr ⟨ne,ax ha⟩,
          fun e => (mem_sdiff.mp (bt vb)).2 (e.symm ▸ ax ha),
          fun e => off a ha v vb (hs e)⟩
      exact le_trans (by rw [card_erase_of_mem hx]; omega) (card_le_card sub)
  refine ⟨x,xs (ax hx),Witness.join mk mixed (Subset.trans tb bu)
    (union_subset (Subset.trans sdiff_subset bu) xu) ?_⟩
  exact disjoint_left.mpr (fun _ ht hd => (mem_union.mp hd).elim
    (fun p => (mem_sdiff.mp p).2 ht) (fun p => disjoint_left.mp sep (tb ht) p))

#print axioms rectangle_fan
end Fan
