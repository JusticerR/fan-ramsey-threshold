import Rigid
namespace Fan
open Finset LocalDegree Uniform
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s u A W : Finset V} {n m : ℕ}

/- First match all supplied outside vertices into the clique of anchors,
   then pair the remaining anchors inside that clique. -/
private theorem partial_fan (sa : A ⊆ s) (sw : W ⊆ s) (sep : Disjoint A W)
    (cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → E x y)
    (ample : 2*m ≤ A.card + W.card) (small : W.card ≤ m) (room : W.card+1 ≤ A.card)
    (rich : ∀ x ∈ W, ∃ v, MissAt E A x v) : Mat E s m := by
  induction m generalizing A W s with
  | zero => trivial
  | succ m ih =>
    by_cases empty : W.card = 0
    · exact shrink (clique_matching (by omega) cl) sa
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
    obtain ⟨v,hv⟩ := rich x hx
    obtain ⟨y,hy,yv⟩ := exists_mem_ne (show 1 < A.card by omega) v
    have ny := disjoint_left.mp sep hy
    have nx := disjoint_right.mp sep hx
    rw [Mat]
    refine ⟨x,sw hx,y,sa hy,by grind,hv y hy yv,?_⟩
    apply ih (A := A.erase y) (W := W.erase x)
    · intro a ha
      obtain ⟨ay,aa⟩ := mem_erase.mp ha
      exact mem_sdiff.mpr ⟨sa aa,by simp only [mem_insert,mem_singleton]; grind⟩
    · intro a ha
      obtain ⟨ax,aw⟩ := mem_erase.mp ha
      exact mem_sdiff.mpr ⟨sw aw,by simp only [mem_insert,mem_singleton]; grind⟩
    · exact Disjoint.mono (erase_subset _ _) (erase_subset _ _) sep
    · exact fun a ha b hb => cl a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
    · rw [card_erase_of_mem hy,card_erase_of_mem hx]; omega
    · rw [card_erase_of_mem hx]; omega
    · rw [card_erase_of_mem hy,card_erase_of_mem hx]; omega
    · intro r hr
      obtain ⟨u,hu⟩ := rich r (mem_erase.mp hr).2
      exact ⟨u,fun i hi => hu i (mem_erase.mp hi).2⟩

/-- The upper bound for a fan against a matching in its whole off-diagonal range. -/
theorem sharp_force (hs : Sym E) (hm : 2 ≤ m) (hn : m ≤ n)
    (hc : 2*n+m ≤ s.card) (h : ¬ Mat (co E) s n) : Has E s m := by
  classical
  obtain ⟨k,hk,hmk,hmx⟩ := getMax h
  obtain ⟨u,hu,cu,mu⟩ := unused hmk
  have cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b :=
    fun _ ha _ hb hne => red hu mu hmx ha hb hne
  obtain ⟨R,sr,rc,rr⟩ := selected hu (card_pos.mp (by omega)) mu hmx
  obtain ⟨W,sub,wc⟩ := exists_subset_card_eq
    (show 2*m+1-u.card ≤ R.card by omega)
  let f := fun x => if hx : x ∈ R then Classical.choose (rr x hx) else x
  have ff (x : V) (hx : x ∈ W) : MissAt E u x (f x) := by
    simp only [f,dite_eq_left (sub hx)]
    exact (Classical.choose_spec (rr x (sub hx))).2
  have small : (W.image f).card < u.card := by
    have := card_image_le (s := W) (f := f)
    omega
  obtain ⟨c,hc',nc⟩ := exists_mem_notMem_of_card_lt_card small
  have sa : u.erase c ⊆ nb E s c := by
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact mem_nb.mpr ⟨hu hx,cl c hc' x hx ne.symm⟩
  have sw : W ⊆ nb E s c := by
    intro x hx
    have nf : c ≠ f x := fun e => nc (mem_image.mpr ⟨x,hx,e.symm⟩)
    exact mem_nb.mpr ⟨(mem_sdiff.mp (sr (sub hx))).1,hs (ff x hx c hc' nf)⟩
  have sep : Disjoint (u.erase c) W :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (sr (sub hy))).2 (mem_erase.mp hx).2
  have cc := card_erase_of_mem hc'
  refine ⟨c,hu hc',partial_fan sa sw sep ?_ (by omega) (by omega) (by omega) ?_⟩
  · exact fun a ha b hb => cl a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
  · exact fun x hx => ⟨f x,fun i hi => ff x hx i (mem_erase.mp hi).2⟩

theorem sharp_rigid (hs : Sym E) (hi : Irr E) (hm : 2 ≤ m)
    (hn : m+1 ≤ n) (hc : s.card = 2*n+m-1)
    (h : ¬ Mat (co E) s n) (hr : ¬ Has E s m) :
    ∃ t ⊆ s, 2*n-1 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  apply Rigidity.conclude hs hi hm hn hc h hr
  by_contra bad
  exact hr (sharp_force hs hm (by omega) (by omega) bad)

#print axioms sharp_force
#print axioms sharp_rigid
end Fan
