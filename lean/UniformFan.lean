import FanLower
import WideExtra
import Rigid

/-! A uniform sufficient range in both fan orders. -/
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V} {m n : ℕ}

theorem red_floor (hs : Sym E) (hi : Irr E) (hm : 3 ≤ m) (hn : 5*m ≤ 2*n+1)
    (hq : m*(m-1)+2 ≤ 2*n) (size : s.card = 4*n+1)
    (red : ¬ Has E s m) (blue : ¬ Has (co E) s n) (x : V) (hx : x ∈ s) :
    2*n+2 ≤ (nb E s x).card + m := by
  by_contra bad
  have h : s.erase x ⊆ nb E s x ∪ nb (co E) s x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    by_cases e : E x y
    · exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hy,e⟩))
    · exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hy,Ne.symm hne,e⟩))
  have c := le_trans (card_le_card h) (card_union_le _ _)
  rw [card_erase_of_mem hx,size] at c
  obtain ⟨u,sub,uc⟩ := exists_subset_card_eq
    (show 2*n+m-1 ≤ (nb (co E) s x).card by omega)
  have us : u ⊆ s := fun _ h => (mem_nb.mp (sub h)).1
  have nbm : ¬ Mat (co E) u n := fun mt => blue ⟨x,hx,mat_mono mt sub⟩
  obtain ⟨b,bu,hc,cl⟩ := rigid hs hi hm hn uc nbm (fun h' => red (has_mono h' us))
  have xc (a) (ha : a ∈ b) : co E x a := (mem_nb.mp (sub (bu ha))).2
  have xt : x ∉ b := fun h' => (xc x h').1 rfl
  have sz : 2*n ≤ (insert x b).card := by rw [card_insert_of_notMem xt]; omega
  have ss : insert x b ⊆ s := insert_subset hx (fun _ h' => us (bu h'))
  apply no_blue_big hs hi (by omega) (by omega) hq size red blue ss sz
  intro a ha w hw
  rcases mem_insert.mp ha with rfl | ma <;> rcases mem_insert.mp hw with rfl | mw
  · exact hi _
  · exact (xc _ mw).2
  · exact fun e => (xc _ ma).2 (hs e)
  · exact cl _ ma _ mw

theorem cross_finish (hs : Sym E) (hi : Irr E) (hm : 2 ≤ m) (hn : 2*m ≤ n)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (st : t ⊆ s) (big : 2*n+1 ≤ t.card)
    (out : ∀ y ∈ t, ∀ z ∈ t, m*(m-1) ≤ (nb E (s \ t) y ∩ nb E (s \ t) z).card) :
    Has (co E) s n := by
  have mm : m ≤ m*(m-1) := by
    have f := Nat.mul_le_mul_left m (show 1 ≤ m-1 by omega)
    simpa using f
  have hd := many_outside red st (fun x hx y hy => le_trans mm (out x hx y hy))
  have c := card_sdiff_add_card_eq_card st
  have iso := centre_general hs hi hm red st (by omega) out hd
  exact finish_blue_general hs hi hm hn st big hd iso

theorem from_cross_degree (hs : Sym E) (hi : Irr E) (hm : 2 ≤ m) (hn : 2*m ≤ n)
    (hq : m*(m-1) + 4*m ≤ 2*n + 6)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (st : t ⊆ s) (big : 2*n+1 ≤ t.card)
    (cross : ∀ x ∈ t, 2*n+3 ≤ (nb E (s \ t) x).card + 2*m) :
    Has (co E) s n := by
  apply cross_finish hs hi hm hn size red st big
  intro x hx y hy
  have c := card_sdiff_add_card_eq_card st
  have a := cross x hx
  have b := cross y hy
  have eq := inter_est (nb_sub E (s \ t) x) (nb_sub E (s \ t) y)
  omega

theorem improved_on (hm : 4 ≤ m) (hn : 5*m ≤ n+8) (hq : m*(m-1) + 4*m ≤ 2*n+6)
    (hs : Sym E) (hi : Irr E) (size : s.card = 4*n+1) : Has E s m ∨ Has (co E) s n := by
  by_cases red : Has E s m
  · exact Or.inl red
  right
  by_contra blue
  have hd := red_floor hs hi (by omega) (by omega) (by omega) size red blue
  obtain ⟨t,st,big,cross⟩ := wide_side_extra hs hi hm hn size red hd
  exact blue (from_cross_degree hs hi (by omega) (by omega) hq size red st big cross)

/-- Equivalently n ≥ max(5m − 8, (m² + 3m − 6)/2), for m ≥ 4. -/
theorem uniform_fans (hm : 4 ≤ m) (hn : 5*m ≤ n+8) (hq : m*(m-1) + 4*m ≤ 2*n+6) :
    Exact m n (4*n+1) :=
  exact_general (by omega) (fun _ hs hi => improved_on hm hn hq hs hi (card_fin _))

theorem four_large (hn : 12 ≤ n) : Exact 4 n (4*n+1) :=
  uniform_fans (by decide) (by omega) (by omega)
theorem five_large (hn : 17 ≤ n) : Exact 5 n (4*n+1) :=
  uniform_fans (by decide) (by omega) (by omega)
theorem six_large (hn : 24 ≤ n) : Exact 6 n (4*n+1) :=
  uniform_fans (by decide) (by omega) (by omega)
theorem seven_large (hn : 32 ≤ n) : Exact 7 n (4*n+1) :=
  uniform_fans (by decide) (by omega) (by omega)

#print axioms red_floor
#print axioms uniform_fans
end Fan
