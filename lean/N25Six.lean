import N25Reduction

namespace Fan
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Z I : Finset V} {y : V}

theorem n25_six (_hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card)
    (zs : Z ⊆ s) (cz : Z.card = 11) (isub : I ⊆ Z)
    (iso : ∀ i ∈ I, ∀ z ∈ Z, ¬ E i z) (hy : y ∈ s \ Z)
    (d : (nb E Z y).card ≤ 3) (py : 3 ≤ (nb E I y).card) : N25.Eight E s := by
  let Y := s \ Z
  let Q := nb E Y y
  let A := nb E I y
  have cy : Y.card = 14 := by unfold Y; rw [card_sdiff_of_subset zs,size,cz]
  have cq : 8 ≤ Q.card := by
    have sub : nb E s y ⊆ Q ∪ nb E Z y := by
      intro v hv
      obtain ⟨hv,e⟩ := mem_nb.mp hv
      by_cases h : v ∈ Z
      · exact mem_union_right _ (mem_nb.mpr ⟨h,e⟩)
      exact mem_union_left _ (mem_nb.mpr ⟨mem_sdiff.mpr ⟨hv,h⟩,e⟩)
    have := le_trans (dg y (mem_sdiff.mp hy).1)
      (le_trans (card_le_card sub) (card_union_le _ _))
    omega
  have qy : Q ⊆ Y := nb_sub _ _ _
  have qs : Q ⊆ nb E s y := nb_mono E sdiff_subset y
  have az : A ⊆ Z := Subset.trans (nb_sub _ _ _) isub
  have sep : Disjoint A Q :=
    disjoint_left.mpr (fun _ ha hq => (mem_sdiff.mp (qy hq)).2 (az ha))
  refine ⟨Q,Subset.trans qy sdiff_subset,cq,?_⟩
  intro a ha b hb ab
  have ne : a ≠ b := fun h => hi _ (h ▸ ab)
  let P := Q \ {a,b}
  have pq : P ⊆ Q := sdiff_subset
  have ps : P ⊆ nb E s y \ {a,b} := sdiff_subset_sdiff qs (Subset.refl _)
  have sub : A ⊆ nb E s y \ {a,b} := by
    intro i h
    exact mem_sdiff.mpr ⟨nb_mono E (Subset.trans isub zs) y h,
      fun t => disjoint_left.mp sep h (insert_subset ha (singleton_subset_iff.mpr hb) t)⟩
  apply red
  refine ⟨y,(mem_sdiff.mp hy).1,a,qs ha,b,qs hb,ne,ab,
    across sub ps (Disjoint.mono_right pq sep) py ?_⟩
  intro i h
  have su : nb E s i ⊆ Y := by
    intro t ht
    obtain ⟨ht,e⟩ := mem_nb.mp ht
    exact mem_sdiff.mpr ⟨ht,fun z => iso i (mem_nb.mp h).1 _ z e⟩
  have c := inter_est su (Subset.trans pq qy)
  have ca := dg i (zs (az h))
  have ce := NineCeiling.del2 ha hb ne
  have eq : nb E s i ∩ P = nb E P i := by
    ext t
    simp only [mem_inter,mem_nb]
    exact ⟨fun t => ⟨t.2,t.1.2⟩,fun m => ⟨⟨(mem_sdiff.mp (qy (pq m.1))).1,m.2⟩,m.1⟩⟩
  rw [eq] at c
  change 3 ≤ (nb E P i).card
  unfold P at c ⊢
  omega

#print axioms n25_six
end Fan
