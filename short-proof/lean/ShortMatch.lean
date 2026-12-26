import FourEnd
import Mathlib.Combinatorics.Hall.Finite

/-! Bipartite matchings, the rectangle form of König's theorem and a matching completion rule. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}


variable {X Y Z D : Finset V} {m s : ℕ}

omit [Fintype V] in
theorem merge (p : Mat E P k) (q : Mat E Q j) (ps : P ⊆ S) (qs : Q ⊆ S)
    (d : Disjoint P Q) : Mat E S (j+k) := by
  induction k generalizing S P with
  | zero => exact mat_mono q qs
  | succ k ih =>
    obtain ⟨u,h,v,g,ne,e,rest⟩ := p
    refine ⟨u,ps h,v,ps g,ne,e,ih rest ?_ ?_ (Disjoint.mono sdiff_subset Subset.rfl d)⟩
    · intro z hz
      exact mem_sdiff.mpr ⟨ps (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
    intro z hz
    have no := disjoint_left.mp d.symm hz
    exact mem_sdiff.mpr ⟨qs hz,by simp only [mem_insert,mem_singleton];grind⟩

def Cross (E : V → V → Prop) (P Q : Finset V) (k : ℕ) : Prop :=
  ∃ A ⊆ P, ∃ D ⊆ Q, A.card=k ∧ D.card=k ∧ Mat E (A ∪ D) k

omit [Fintype V] in
theorem Cross.into (m : Cross E P Q k) (ps : P ⊆ S) (qs : Q ⊆ S) : Mat E S k := by
  obtain ⟨A,ap,D,dq,_,_,p⟩ := m
  exact mat_mono p (union_subset (Subset.trans ap ps) (Subset.trans dq qs))

omit [Fintype V] in
theorem injection_edges {ι : Type} [DecidableEq ι] {g f : ι → V}
    (gu : Function.Injective g) (fu : Function.Injective f) (U : Finset ι)
    (d : ∀ a ∈ U, ∀ b ∈ U, g a ≠ f b) (pairs : ∀ a ∈ U, E (g a) (f a)) :
    Mat E (U.image g ∪ U.image f) U.card := by
  induction U using Finset.induction_on with
  | empty => simp [Mat]
  | @insert a T na ih =>
    have ax := mem_insert_self a T
    rw [card_insert_of_notMem na]
    refine ⟨g a,mem_union_left _ (mem_image_of_mem _ ax),f a,mem_union_right _ (mem_image_of_mem _ ax),
      d a ax a ax,pairs a ax,mat_mono (ih (fun i hi j hj =>
        d i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
        (fun i hi => pairs i (mem_insert_of_mem hi))) ?_⟩
    intro v hv
    rcases mem_union.mp hv with u|u
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp u
      have i' : i ∈ insert a T := mem_insert_of_mem hi
      have x : g i ≠ g a := fun t => na (gu t ▸ hi)
      exact mem_sdiff.mpr ⟨mem_union_left _ (mem_image_of_mem _ i'),by simp [x,d i i' a ax]⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp u
    have i' : i ∈ insert a T := mem_insert_of_mem hi
    have x : f i ≠ f a := fun t => na (fu t ▸ hi)
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem _ i'),by simp [x,(d a ax i i').symm]⟩

omit [Fintype V] in
theorem inject_cross (dis : Disjoint P Q) (f : P → V) (inj : Function.Injective f)
    (U : Finset P) (edges : ∀ u ∈ U, f u ∈ nb E Q u.val) :
    Cross E P Q U.card := by
  let g (u : P) : V := u.val
  have gi : Function.Injective g := Subtype.val_injective
  refine ⟨U.image g,?_,U.image f,?_,card_image_of_injective U gi,
    card_image_of_injective U inj,injection_edges gi inj U ?_ (fun i hi => (mem_nb.mp (edges i hi)).2)⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact i.property
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (mem_nb.mp (edges i hi)).1
  intro a _ b hb e
  exact disjoint_left.mp dis (show g a ∈ P from a.property) (e.symm ▸ (mem_nb.mp (edges b hb)).1)

omit [Fintype V] in
theorem rectangle (dis : Disjoint P Q) (pk : k ≤ P.card) (no : ¬ Cross E P Q k) :
    ∃ A ⊆ P, ∃ D ⊆ Q, Sep E A D ∧ P.card+Q.card+1 ≤ A.card+D.card+k := by
  obtain ⟨F,fp,cf⟩ := exists_subset_card_eq (show P.card-k ≤ P.card by omega)
  let t (u : P) := nb E Q u.val ∪ F
  have bad : ¬∀ I : Finset P, I.card ≤ (I.biUnion t).card := by
    intro all
    obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp all
    let A := (univ : Finset P).filter (fun u => f u ∈ nb E Q u.val)
    have drop : ((univ \ A).image f) ⊆ F := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (mem_union.mp (mem u)).resolve_left
        (fun a => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _,a⟩))
    have b := card_le_card drop
    rw [card_image_of_injective _ inj] at b
    have c := card_sdiff_add_card_eq_card (subset_univ A)
    rw [card_univ,Fintype.card_coe] at c
    obtain ⟨U,ua,cu⟩ := exists_subset_card_eq (show k ≤ A.card by omega)
    apply no
    rw [← cu]
    exact inject_cross dis f inj U (fun u hu => (mem_filter.mp (ua hu)).2)
  obtain ⟨I,b⟩ := not_forall.mp bad
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
  let H := I.biUnion t
  let A := I.image (fun u : P => u.val)
  have ah : A.card = I.card := card_image_of_injective _ Subtype.val_injective
  have ap : A ⊆ P := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    exact u.property
  have fh : F ⊆ H := fun v hv => mem_biUnion.mpr ⟨i,hi,mem_union_right _ hv⟩
  have st : Q ∩ H ⊆ H \ F := fun _ h => mem_sdiff.mpr
    ⟨(mem_inter.mp h).2,fun u => disjoint_left.mp dis (fp u) (mem_inter.mp h).1⟩
  refine ⟨A,ap,Q \ H,sdiff_subset,?_,?_⟩
  · intro u hu v hv e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr
      ⟨a,ha,mem_union_left _ (mem_nb.mpr ⟨(mem_sdiff.mp hv).1,e⟩)⟩)
  have := card_le_card st
  have := card_sdiff_add_card_eq_card fh
  have := card_sdiff_add_card_inter Q H
  change ¬ I.card ≤ H.card at b
  omega

omit [Fintype V] in
theorem greedy (d : Disjoint P Q) (pc : k ≤ P.card) (h : ∀ u ∈ P, k ≤ (nb E Q u).card) :
    Cross E P Q k := by
  by_contra bad
  obtain ⟨A,ap,D,dq,sep,s⟩ := rectangle d pc bad
  have := card_le_card dq
  have := card_le_card ap
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have sub : nb E Q a ⊆ Q \ D := fun _ hv => mem_sdiff.mpr
    ⟨(mem_nb.mp hv).1,fun v => sep _ ha _ v (mem_nb.mp hv).2⟩
  have := (h a (ap ha)).trans (card_le_card sub)
  have := card_sdiff_add_card_eq_card dq
  omega

omit [Fintype V] in
theorem cross_join (d : Disjoint P Q) (m : Cross E P Q k)
    (pc : P ⊆ S) (qc : Q ⊆ S) (finish : ∀ T ⊆ Q, T.card+k=Q.card → Mat E T j) :
    Mat E S (j+k) := by
  obtain ⟨A,ap,D,dq,_,cd,mat⟩ := m
  have sz := card_sdiff_add_card_eq_card dq
  apply merge mat (finish (Q \ D) sdiff_subset (by omega)) (union_subset (Subset.trans ap pc)
    (Subset.trans dq qc)) (Subset.trans sdiff_subset qc)
  apply disjoint_left.mpr
  intro v hv vv
  rcases mem_union.mp hv with a|b
  · exact disjoint_left.mp d (ap a) (mem_sdiff.mp vv).1
  exact (mem_sdiff.mp vv).2 b

end
end FanShort.Switch

