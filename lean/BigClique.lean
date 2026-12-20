import Twelve

/-! A blue clique of size 2n cannot occur in a counterexample. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V} {n : ℕ}

/-- A vertex outside a 2n-clique in blue has at most one blue neighbour
in that clique. Otherwise a blue fan can be centred at one such neighbour,
using the other and the outside vertex as its first pair. -/
theorem clique_miss (hs : Sym E) (hi : Irr E) (hn : 4 ≤ n) (blue : ¬ Has (co E) s n)
    (sub : t ⊆ s) (hc : 2*n ≤ t.card) (cl : ∀ a ∈ t, ∀ b ∈ t, ¬ E a b)
    {x : V} (hx : x ∈ s \ t) : (t \ nb E t x).card ≤ 1 := by
  by_contra bad
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (Nat.lt_of_not_ge bad)
  obtain ⟨ha,na⟩ := mem_sdiff.mp ha
  obtain ⟨hb,nB⟩ := mem_sdiff.mp hb
  obtain ⟨hx,nx⟩ := mem_sdiff.mp hx
  have ax : co E a x :=
    ⟨fun e => nx (e ▸ ha),fun e => na (mem_nb.mpr ⟨ha,hs e⟩)⟩
  have xb : co E x b :=
    ⟨fun e => nx (e.symm ▸ hb),fun e => nB (mem_nb.mpr ⟨hb,e⟩)⟩
  have left : 2*(n-1) ≤ (t \ {a,b}).card := by
    have hd := le_card_sdiff ({a,b} : Finset V) t
    have hp : ({a,b} : Finset V).card ≤ 2 := card_le_two
    omega
  have low (u) (hu : u ∈ t \ {a,b}) : (nb E (t \ {a,b}) u).card ≤ 2 := by
    have empty : nb E (t \ {a,b}) u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨hv,e⟩ := mem_nb.mp hv
      exact cl u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 e
    simp [empty]
  have mat := blue_match hs hi (by omega : 3 ≤ n-1) left low
  have rem : t \ {a,b} ⊆ nb (co E) s a \ {x,b} := by
    intro u hu
    obtain ⟨hu,hout⟩ := mem_sdiff.mp hu
    have hu' := sub hu
    have ne := cl a ha u hu
    simp only [mem_insert,mem_singleton] at hout
    simp only [mem_sdiff,mem_nb,mem_insert,mem_singleton,co]
    grind
  apply blue
  refine ⟨a,sub ha,?_⟩
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),Mat]
  exact ⟨x, mem_nb.mpr ⟨hx,ax⟩, b, mem_nb.mpr ⟨sub hb,hab,cl a ha b hb⟩,
    xb.1,xb,mat_mono mat rem⟩

theorem no_clique_five (hs : Sym E) (hi : Irr E) (hn : 5 ≤ n) (size : s.card = 4*n+1)
    (red : ¬ Has E s 3) (blue : ¬ Has (co E) s n) (sub : t ⊆ s) (hc : 2*n ≤ t.card)
    (cl : ∀ a ∈ t, ∀ b ∈ t, ¬ E a b) : False := by
  obtain ⟨u,ut,cu⟩ := exists_subset_card_eq hc
  have us : u ⊆ s := Subset.trans ut sub
  have uq (a) (ha : a ∈ u) (b) (hb : b ∈ u) : ¬ E a b := cl a (ut ha) b (ut hb)
  have cross (x) (hx : x ∈ s \ u) : 2*n ≤ (nb E u x).card + 1 := by
    have miss := clique_miss hs hi (by omega) blue us (le_of_eq cu.symm) uq hx
    have add := card_sdiff_add_card_eq_card (nb_sub E u x)
    omega
  have us' : s \ (s \ u) = u := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => by by_contra no; exact h.2 ⟨h.1,no⟩, fun h => ⟨us h,fun h' => h'.2 h⟩⟩
  have out (x) (hx : x ∈ s \ u) (y) (hy : y ∈ s \ u) :
      8 ≤ (nb E (s \ (s \ u)) x ∩ nb E (s \ (s \ u)) y).card := by
    rw [us']
    have a := cross x hx
    have b := cross y hy
    have c := inter_est (nb_sub E u x) (nb_sub E u y)
    omega
  have cardY := card_sdiff_add_card_eq_card us
  have ys : s \ u ⊆ s := sdiff_subset
  have low := three_out hs hi red ys
    (fun x hx y hy => le_trans (by decide : 3 ≤ 8) (out x hx y hy))
  have isol := centre hs hi red ys (by rw [us']; omega) out low
  exact blue (finish_blue hs hi (by omega) ys (by omega) low isol)

theorem no_clique (hs : Sym E) (hi : Irr E) (hn : 9 ≤ n) (size : s.card = 4*n+1)
    (red : ¬ Has E s 3) (blue : ¬ Has (co E) s n) (sub : t ⊆ s) (hc : 2*n ≤ t.card)
    (cl : ∀ a ∈ t, ∀ b ∈ t, ¬ E a b) : False :=
  no_clique_five hs hi (by omega) size red blue sub hc cl

#print axioms no_clique
end Fan
