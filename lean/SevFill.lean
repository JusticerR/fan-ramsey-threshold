import SevClique
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s U R D K : Finset V} {m : ℕ} {x : V}

theorem no_red8 (hs : Sym E) (hi : Irr E) (size : s.card = 29) (red : ¬ Has E s 4)
    (dg : ∀ x∈s,13 ≤ (nb E s x).card) (ks : K ⊆ s) (ck : K.card = 8)
    (cl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → E a b) : False := by
  have each (v) (hv : v ∈ s \ K) : (nb E K v).card ≤ 1 := by
    by_contra bad
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge bad)
    obtain ⟨ak,va⟩ := mem_nb.mp ha
    obtain ⟨bk,vb⟩ := mem_nb.mp hb
    have vb' : v ≠ b := fun h => (mem_sdiff.mp hv).2 (h.symm ▸ bk)
    have mt := Uniform.clique_matching (u:=K \ {a,b}) (m:=3) (by
      have := le_card_sdiff ({a,b} : Finset V) K
      have : ({a,b} : Finset V).card ≤ 2 := card_le_two
      omega) (fun u hu w hw => cl _ (mem_sdiff.mp hu).1 _ (mem_sdiff.mp hw).1)
    apply red
    refine ⟨a,ks ak,v,mem_nb.mpr ⟨(mem_sdiff.mp hv).1,hs va⟩,b,
      mem_nb.mpr ⟨ks bk,cl a ak b bk ne⟩,vb',vb,mat_mono mt ?_⟩
    intro w hw
    obtain ⟨wk,off⟩ := mem_sdiff.mp hw
    have vw : v ≠ w := fun h => (mem_sdiff.mp hv).2 (h.symm ▸ wk)
    simp only [mem_insert,mem_singleton] at off
    exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨ks wk,cl _ ak w wk (by grind)⟩,by simp [vw.symm]; grind⟩
  have q : (∑ v ∈ s \ K, (nb E K v).card) ≤ (s \ K).card*1 := by
    rw [← sum_const_nat (s:=s \ K) (f:=fun _ => 1) (m:=1) (by intros; rfl)]
    exact sum_le_sum each
  rw [degree_switch hs,card_sdiff_of_subset ks] at q
  have p := Witness.bill_lower (a:=5) K K (fun y => (nb E (s \ K) y).card)
    (Subset.refl _) (by
      intro y hy
      have := dg y (ks hy)
      have := outside_count E s K y
      have := card_le_card (nb_sub E K y)
      omega)
  omega

theorem sev_fill (hs : Sym E) (hi : Irr E) (size : s.card = 29) (red : ¬ Has E s 4)
    (dg : ∀ x∈s,13 ≤ (nb E s x).card) (hx : x∈s) (sub : U ∪ R ⊆ nb E s x)
    (sep : Disjoint U R) (cl : ∀ a∈U,∀ b∈U,¬ E a b) (low : ∀ a∈R,(nb E U a).card ≤ 1)
    (cm : m = 6 ∨ m = 5 ∧ ∃ a∈R,(nb E U a).card = 0) (cr : R.card = m)
    (ds : D ⊆ U ∪ R) (dc : 2*m ≤ D.card) : Mat (co E) D m := by
  have suff : m ≤ (D ∩ U).card := by
    have h : D ⊆ (D ∩ U) ∪ R := by intro y hy; have := ds hy; simp only [mem_union,mem_inter] at *; grind
    have := le_trans (card_le_card h) (card_union_le _ _)
    omega
  obtain ⟨A,aa,ca⟩ := exists_subset_card_eq suff
  have ad := Subset.trans aa inter_subset_left
  have au := Subset.trans aa inter_subset_right
  let P := D \ A
  have cp : m ≤ P.card := by unfold P; rw [card_sdiff_of_subset ad]; omega
  have dis : Disjoint P A := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  by_contra bad
  obtain ⟨B,bp,C,cc,off,sum⟩ := absent_cross (show P ⊆ D from sdiff_subset) ad dis bad
  have u := card_le_card bp
  have v := card_le_card cc
  have yes (b) (hb : b ∈ B) (c) (hc : c ∈ C) : E b c := Classical.byContradiction
    fun e => off _ hb _ hc ⟨fun eq => disjoint_left.mp dis (bp hb) (eq.symm ▸ cc hc),e⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < C.card by omega)
  have zu := au (cc hz)
  have br : B ⊆ R := by
    intro b hb
    exact (mem_union.mp (ds (mem_sdiff.mp (bp hb)).1)).resolve_left
      (fun h => cl b h z zu (yes b hb z hz))
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have q := le_trans (card_le_card (show C ⊆ nb E U b from
    fun w hw => mem_nb.mpr ⟨au (cc hw),yes b hb w hw⟩)) (low b (br hb))
  have eq := eq_of_subset_of_card_le br (by omega)
  subst B
  have six : m = 6 := by
    rcases cm with h|⟨_,a,ha,l⟩
    · exact h
    have e := card_pos.mpr (show (nb E U a).Nonempty from ⟨z,mem_nb.mpr ⟨zu,yes _ ha _ hz⟩⟩)
    omega
  rw [six] at bad cr ca
  have vn (a) (ha : a ∈ U ∪ R) : x ≠ a := by
    intro e
    have t := (mem_nb.mp (sub ha)).2
    exact hi x (e.symm ▸ t)
  have pair : ∃ a ∈ R, ∃ b ∈ R, co E a b := by
    by_contra no
    let K := insert x (insert z R)
    have ku : insert z R ⊆ U ∪ R := insert_subset (mem_union_left _ zu) subset_union_right
    have xs := Subset.trans (Subset.trans ku sub) (nb_sub _ _ _)
    apply no_red8 hs hi size red dg (insert_subset hx xs)
    · rw [card_insert_of_notMem (fun h => vn _ (ku h) rfl),
        card_insert_of_notMem (disjoint_left.mp sep zu)]
      omega
    intro a ha w hw ne
    rcases mem_insert.mp ha with rfl|h
    · exact (mem_nb.mp (sub (ku ((mem_insert.mp hw).resolve_left ne.symm)))).2
    rcases mem_insert.mp hw with rfl|k
    · exact hs (mem_nb.mp (sub (ku h))).2
    rcases mem_insert.mp h with rfl|p <;> rcases mem_insert.mp k with rfl|r
    · exact False.elim (ne rfl)
    · exact hs (yes _ r _ hz)
    · exact yes _ p _ hz
    exact Classical.byContradiction fun e => no ⟨a,p,w,r,ne,e⟩
  obtain ⟨a,ha,c,hc,ac⟩ := pair
  have rd : R ⊆ D := Subset.trans bp sdiff_subset
  apply bad
  refine ⟨a,rd ha,c,rd hc,ac.1,ac,?_⟩
  have se : Disjoint R A := Disjoint.mono_left bp dis
  have ar : A ⊆ D \ {a,c} := by
    intro y hy
    exact mem_sdiff.mpr ⟨ad hy,fun h => disjoint_right.mp se hy ((insert_subset ha (singleton_subset_iff.mpr hc)) h)⟩
  apply blue_mixed_match (k:=4) (r:=1) (m:=1) (sdiff_subset_sdiff rd (Subset.refl _)) ar
    (Disjoint.mono_left sdiff_subset se) (by decide) (by omega)
  · intro y hy
    have e : nb E A y = ∅ := eq_empty_of_forall_notMem (fun v hv =>
      cl y (au hy) v (au (mem_nb.mp hv).1) (mem_nb.mp hv).2)
    simp [e]
  · have := le_card_sdiff ({a,c} : Finset V) R
    have : ({a,c} : Finset V).card ≤ 2 := card_le_two
    omega
  intro y hy
  have yr := (mem_sdiff.mp hy).1
  have t := Witness.loss (E:=E) (disjoint_left.mp se yr)
  have := le_trans (card_le_card (nb_mono E au y)) (low y yr)
  omega

#print axioms sev_fill
end Fan
