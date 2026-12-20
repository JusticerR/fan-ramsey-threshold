import Rich
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s T : Finset V} {i j k : V}

/-- Two vertices of a red triangle see all of T. The third one and T
contain a blue clique of order at least |T|−1 when |T| ≥ 5. -/
theorem two_hub_general (hs : Sym E) (hi : Irr E) (hr : ¬ Has E s 3) (hT : T ⊆ s)
    (ct : 5 ≤ T.card) (ii : i ∈ s) (jj : j ∈ s) (kk : k ∈ s)
    (it : i ∉ T) (jt : j ∉ T) (kt : k ∉ T) (ij : E i j) (jk : E j k) (ki : E k i)
    (full : ∀ x ∈ T, E j x ∧ E k x) :
    ∃ t ⊆ s, T.card - 1 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  have hj : T ⊆ nb E s j := fun _ h => mem_nb.mpr ⟨hT h,(full _ h).1⟩
  have ik : i ≠ k := by intro h; subst i; exact hi _ ki
  have jn : j ∉ T := jt
  have kn := mem_nb.mpr (show k ∈ s ∧ E j k from ⟨kk,jk⟩)
  have ni := mem_nb.mpr (show i ∈ s ∧ E j i from ⟨ii,hs ij⟩)
  have adj {a b} (h : E a b) : a ≠ b := by intro e; subst b; exact hi _ h
  by_cases ix : ∃ x ∈ T, E i x
  · obtain ⟨x,hx,ex⟩ := ix
    refine ⟨T.erase x, Subset.trans (erase_subset _ _) hT, (card_erase_of_mem hx).ge, ?_⟩
    intro a ha b hb e
    obtain ⟨ax,ha⟩ := mem_erase.mp ha
    obtain ⟨bx,hb⟩ := mem_erase.mp hb
    obtain ⟨r,hr',rn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,a,b} : Finset V).card < T.card from lt_of_le_of_lt card_le_three (by omega))
    have ar := hj ha
    have br := hj hb
    have rr := hj hr'
    have er := (full r hr').2
    simp only [mem_insert,mem_singleton] at rn
    apply hr
    refine ⟨j,jj,i,ni,x,hj hx,adj ex,ex,a,?_,b,?_,adj e,e,k,?_,r,?_,adj er,er,True.intro⟩ <;>
      simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
  by_cases ab : ∃ a ∈ T, ∃ b ∈ T, E a b
  · obtain ⟨a,ha,b,hb,e⟩ := ab
    let U := T \ {a,b}
    have iu : i ∉ U := fun h => it (mem_sdiff.mp h).1
    have big : T.card - 1 ≤ (insert i U).card := by
      rw [card_insert_of_notMem iu]
      have cc := le_card_sdiff ({a,b} : Finset V) T
      have c : ({a,b} : Finset V).card ≤ 2 := card_le_two
      unfold U; omega
    have isub : insert i U ⊆ s := insert_subset ii (fun _ h => hT (mem_sdiff.mp h).1)
    refine ⟨insert i U,isub,big,?_⟩
    intro p hp q hq epq
    rcases mem_insert.mp hp with pi|hp'
    · subst p
      rcases mem_insert.mp hq with rfl|hq'
      · exact hi _ epq
      · exact ix ⟨q,(mem_sdiff.mp hq').1,epq⟩
    rcases mem_insert.mp hq with qi|hq'
    · subst q; exact ix ⟨p,(mem_sdiff.mp hp').1,hs epq⟩
    obtain ⟨hp,hpn⟩ := mem_sdiff.mp hp'
    obtain ⟨hq,hqn⟩ := mem_sdiff.mp hq'
    have np := hj hp
    have nq := hj hq
    obtain ⟨r,hr',rn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a,b,p,q} : Finset V).card < T.card from lt_of_le_of_lt card_le_four ct)
    have nr := hj hr'
    have er := (full r hr').2
    simp only [mem_insert,mem_singleton] at rn hpn hqn
    apply hr
    refine ⟨j,jj,a,hj ha,b,hj hb,adj e,e,p,?_,q,?_,adj epq,epq,k,?_,r,?_,adj er,er,True.intro⟩ <;>
      simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
  · exact ⟨T,hT,by omega,fun a ha b hb h => ab ⟨a,ha,b,hb,h⟩⟩

theorem two_hub (hs : Sym E) (hi : Irr E) (hr : ¬ Has E s 3) (hT : T ⊆ s)
    (ct : T.card = 10) (ii : i ∈ s) (jj : j ∈ s) (kk : k ∈ s)
    (it : i ∉ T) (jt : j ∉ T) (kt : k ∉ T) (ij : E i j) (jk : E j k) (ki : E k i)
    (full : ∀ x ∈ T, E j x ∧ E k x) :
    ∃ t ⊆ s, 9 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  have h := two_hub_general hs hi hr hT (by omega) ii jj kk it jt kt ij jk ki full
  rw [ct] at h
  exact h

#print axioms two_hub
end Fan
