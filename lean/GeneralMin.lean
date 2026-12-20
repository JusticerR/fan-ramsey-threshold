import Across
/-! A degree estimate uniform in both fan orders. -/
namespace Fan
open Finset LocalDegree
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s u t : Finset V} {m n : ℕ}
namespace Uniform
def MissAt (E : V → V → Prop) (u : Finset V) (p z : V) : Prop :=
    ∀ y ∈ u, y ≠ z → E p y

theorem selected (hu : u ⊆ s) (hne : u.Nonempty)
    (h : Mat (co E) (s \ u) n) (hm : ¬ Mat (co E) s (n+1)) :
    ∃ v ⊆ s \ u, n ≤ v.card ∧ ∀ p ∈ v, ∃ z ∈ u, MissAt E u p z := by
  induction n generalizing s with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp, z, rp, t, ht, hpt, hut, m, hnm⟩ := pickRich hu h hm
    obtain ⟨v, hv, hc, r⟩ := ih hut m hnm
    have np : p ∉ v := fun h' => hpt (mem_sdiff.mp (hv h')).1
    refine ⟨insert p v, ?_, by rw [card_insert_of_notMem np]; omega, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | xv
      · exact hp
      obtain ⟨xt, nx⟩ := mem_sdiff.mp (hv xv)
      exact mem_sdiff.mpr ⟨ht xt, nx⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | xv
      · by_cases hz : z ∈ u
        · exact ⟨z, hz, rp⟩
        obtain ⟨a, ha⟩ := hne
        exact ⟨a, ha, fun y hy _ => rp y hy (by grind)⟩
      · exact r x xv


theorem clique_matching (sz : 2*m ≤ u.card)
    (cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b) : Mat E u m := by
  induction m generalizing u with
  | zero => trivial
  | succ m ih =>
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < u.card by omega)
    refine ⟨a,ha,b,hb,ab,cl _ ha _ hb ab,ih ?_ ?_⟩
    · have h := le_card_sdiff ({a,b} : Finset V) u
      have q : ({a,b} : Finset V).card ≤ 2 := card_le_two
      omega
    · exact fun x hx y hy => cl _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1

theorem clique_fan (hu : u ⊆ s) (sz : 2*m+1 ≤ u.card)
    (cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b) : Has E s m := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < u.card by omega)
  have f : u.erase x ⊆ nb E s x := by
    intro y hy
    obtain ⟨ne,hy⟩ := mem_erase.mp hy
    exact mem_nb.mpr ⟨hu hy, cl _ hx _ hy ne.symm⟩
  refine ⟨x,hu hx, mat_mono (clique_matching ?_ ?_) f⟩
  · rw [card_erase_of_mem hx];omega
  · exact fun a ha b hb => cl _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2

theorem force_aux (hs : Sym E) (hm : 2 ≤ m) (hn : 5*m ≤ 2*n+3)
    (hc : 2*n+m ≤ s.card) (h : ¬ Mat (co E) s n) : Has E s m := by
  obtain ⟨k,hk,hmk,hmx⟩ := getMax h
  obtain ⟨u,hu,cu,mu⟩ := unused hmk
  have cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b :=
    fun _ ha _ hb hne => red hu mu hmx ha hb hne
  by_cases sm : k+1 < 2*m
  · exact clique_fan hu (by omega) cl
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < u.card by omega)
  obtain ⟨v,hv,cv,f⟩ := selected hu ⟨a,ha⟩ mu hmx
  have cover : v ⊆ nb E v a ∪ nb E v b := by
    intro y hy
    obtain ⟨z,_,hry⟩ := f _ hy
    by_cases az : a = z
    · have bz : b ≠ z := fun h => ab (az.trans h.symm)
      exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hy,hs (hry b hb bz)⟩))
    exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hy,hs (hry a ha az)⟩))
  have count := le_trans (card_le_card cover) (card_union_le _ _)
  have z : ∃ w ∈ u, m ≤ (nb E v w).card := by
    by_cases ha' : m ≤ (nb E v a).card
    · exact ⟨a,ha,ha'⟩
    exact ⟨b,hb,by omega⟩
  obtain ⟨w,hw,mw⟩ := z
  have p : nb E v w ⊆ nb E s w :=
    nb_mono E (Subset.trans hv sdiff_subset) w
  have q : u.erase w ⊆ nb E s w := by
    intro x hx
    obtain ⟨d,hx⟩ := mem_erase.mp hx
    exact mem_nb.mpr ⟨hu hx,cl _ hw _ hx d.symm⟩
  refine ⟨w,hu hw,across p q ?_ mw ?_⟩
  · apply disjoint_left.mpr
    intro y hy hy'
    exact (mem_sdiff.mp (hv (mem_nb.mp hy).1)).2 (mem_erase.mp hy').2
  · intro y hy
    obtain ⟨r,_,fr⟩ := f y (mem_nb.mp hy).1
    have th : u \ {w,r} ⊆ nb E (u.erase w) y := by
      intro j hj
      obtain ⟨hj,nj⟩ := mem_sdiff.mp hj
      simp only [mem_insert,mem_singleton,not_or] at nj
      exact mem_nb.mpr ⟨mem_erase.mpr ⟨nj.1,hj⟩,fr _ hj nj.2⟩
    have kk := le_card_sdiff ({w,r} : Finset V) u
    have ww : ({w,r} : Finset V).card ≤ 2 := card_le_two
    exact le_trans (by omega) (card_le_card th)
end Uniform

theorem general_force (hs : Sym E) (_hi : Irr E) (hm : 2 ≤ m) (hn : 3*m ≤ n)
    (hc : 2*n+m ≤ s.card) (h : ¬ Mat (co E) s n) : Has E s m :=
  Uniform.force_aux hs hm (by omega) hc h

theorem general_min (hs : Sym E) (hm : 2 ≤ m) (hn : 5*m ≤ 2*n+3)
    (size : s.card = 4*n+1) (hr : ¬ Has E s m) (hb : ¬ Has (co E) s n)
    (x : V) (hx : x ∈ s) : 2*n+1 ≤ (nb E s x).card + m := by
  have h : s.erase x ⊆ nb E s x ∪ nb (co E) s x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    by_cases e : E x y
    · exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hy,e⟩))
    · exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hy,Ne.symm hne,e⟩))
  have c := le_trans (card_le_card h) (card_union_le _ _)
  rw [card_erase_of_mem hx,size] at c
  by_contra bad
  have h0 : ¬ Mat (co E) (nb (co E) s x) n := fun mt => hb ⟨x,hx,mt⟩
  exact hr (has_mono (Uniform.force_aux hs hm hn (by omega) h0) (nb_sub _ _ _))

#print axioms general_min
end Fan
