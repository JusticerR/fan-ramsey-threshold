import Cut
import Local
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-! A large side in the auxiliary graph forces a blue fan centre. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}

theorem mat_mono {n : ℕ} (h : Mat E s n) (ht : s ⊆ t) : Mat E t n := by
  induction n generalizing s t with
  | zero => simp [Mat]
  | succ n ih =>
    rw [Mat] at h ⊢
    obtain ⟨a, ha, b, hb, d, e, m⟩ := h
    refine ⟨a, ht ha, b, ht hb, d, e, ih m ?_⟩
    intro x hx
    obtain ⟨hs, hne⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨ht hs, hne⟩

theorem has_mono {n : ℕ} (h : Has E s n) (ht : s ⊆ t) : Has E t n := by
  obtain ⟨x,hx,hm⟩ := h
  exact ⟨x,ht hx,mat_mono hm (nb_mono E ht x)⟩

theorem three_out (_hs : Sym E) (_hi : Irr E) (red : ¬ Has E s 3) (sub : t ⊆ s)
    (out : ∀ y ∈ t, ∀ z ∈ t, 3 ≤ (nb E (s \ t) y ∩ nb E (s \ t) z).card) :
    ∀ y ∈ t, (nb E t y).card ≤ 2 := by
  intro y hy
  by_contra h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp (Nat.lt_of_not_ge h)
  obtain ⟨ta,ea⟩ := mem_nb.mp ha
  obtain ⟨tb,eb⟩ := mem_nb.mp hb
  obtain ⟨tc,ec⟩ := mem_nb.mp hc
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 3) (out y hy a ta))
  obtain ⟨q,hq,nq⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_lt_of_le (by simp : ({p} : Finset V).card < 3) (out y hy b tb))
  obtain ⟨r,hr,nr⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_le_two (a := p) (b := q))
      (Nat.lt_of_succ_le (out y hy c tc)))
  simp only [mem_inter,mem_nb,mem_sdiff,mem_singleton,mem_insert] at hp hq hr nq nr
  have hp0 := hp.2.2
  have hq0 := hq.2.2
  have hr0 := hr.2.2
  have sa := sub ta
  have sb := sub tb
  have sc := sub tc
  apply red
  refine ⟨y, sub hy, a, ?_, p, ?_, ?_, hp0, b, ?_, q, ?_, ?_, hq0, c, ?_, r, ?_, ?_, hr0, True.intro⟩ <;>
    (try simp only [mem_nb, mem_sdiff, mem_insert, mem_singleton]) <;> grind

omit [DecidableEq V] in
theorem sum_ind (s : Finset V) (p : V → Prop) [DecidablePred p] :
    (∑ x ∈ s, if p x then 1 else 0 : ℕ) = (s.filter p).card := by
  rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), Nat.mul_one]

omit [DecidableEq V] in
theorem filt_iff (s : Finset V) (p : V → Prop) (x : V) :
    x ∈ s.filter p ↔ x ∈ s ∧ p x := mem_filter

omit [DecidableEq V] in
theorem count_pairs (l r : Finset V) (p : V → V → Prop)
    (a : ∀ x ∈ l, 8 ≤ (r.filter (p x)).card)
    (b : ∀ y ∈ r, (l.filter (fun x => p x y)).card ≤ 8) :
    l.card ≤ r.card := by
  have hv : l.card * 8 ≤ r.card * 8 := by
    calc
      l.card * 8 = ∑ _x ∈ l, (8 : ℕ) := (sum_const_nat (by intros; rfl)).symm
      _ ≤ ∑ x ∈ l, ∑ y ∈ r, if p x y then (1 : ℕ) else 0 := by
        apply sum_le_sum
        intro x hx
        rw [sum_ind]
        exact a x hx
      _ = ∑ y ∈ r, ∑ x ∈ l, if p x y then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ _y ∈ r, (8 : ℕ) := by
        apply sum_le_sum
        intro y hy
        rw [sum_ind l (fun x => p x y)]
        exact b y hy
      _ = r.card * 8 := sum_const_nat (by intros; rfl)
  omega

theorem centre (hs : Sym E) (hi : Irr E) (red : ¬ Has E s 3) (sub : t ⊆ s)
    (big : (s \ t).card < t.card)
    (out : ∀ y ∈ t, ∀ z ∈ t, 8 ≤ (nb E (s \ t) y ∩ nb E (s \ t) z).card)
    (hd : ∀ y ∈ t, (nb E t y).card ≤ 2) :
    ∃ y ∈ t, (nb E t y).card = 0 := by
  by_contra h
  let p (y x : V) := y ∈ nb E t x ∧ 0 < (nb E (nb E t x) y).card
  apply Nat.not_le.mpr big
  apply count_pairs t (s \ t) p
  · intro y hy
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero (fun hh => h ⟨y,hy,hh⟩))
    obtain ⟨hz,eyz⟩ := mem_nb.mp hz
    apply le_trans (out y hy z hz)
    apply card_le_card
    intro x hx
    obtain ⟨hy',hz'⟩ := mem_inter.mp hx
    obtain ⟨hx,eyx⟩ := mem_nb.mp hy'
    have ezx := (mem_nb.mp hz').2
    exact (filt_iff _ (p y) x).mpr ⟨hx,mem_nb.mpr ⟨hy,hs eyx⟩,
      card_pos.mpr ⟨z,mem_nb.mpr ⟨mem_nb.mpr ⟨hz,hs ezx⟩,eyz⟩⟩⟩
  · intro x hx
    have hx' := (mem_sdiff.mp hx).1
    have mm : ¬ Mat E (nb E t x) 3 :=
      fun m => red ⟨x,hx',mat_mono m (nb_mono E sub x)⟩
    have deg (y) (hy : y ∈ nb E t x) : (nb E (nb E t x) y).card ≤ 2 :=
      le_trans (card_le_card (nb_mono E (nb_sub E t x) y)) (hd y (mem_nb.mp hy).1)
    refine le_trans (card_le_card ?_) (few_active_eight hs hi mm deg)
    intro y hy
    exact mem_filter.mpr ((filt_iff _ (fun z => p z x) y).mp hy).2

theorem outside_count (E : V → V → Prop) (s t : Finset V) (y : V) :
    (nb E s y).card ≤ (nb E (s \ t) y).card + (nb E t y).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  simp only [mem_nb,mem_union,mem_sdiff] at hz ⊢
  by_cases v : z ∈ t
  · exact Or.inr ⟨v,hz.2⟩
  · exact Or.inl ⟨⟨hz.1,v⟩,hz.2⟩

theorem dense_centre (d : Dense E s) (hi : Irr E) (red : ¬ Has E s 3) :
    ∃ t ⊆ s, 25 ≤ t.card ∧ (∀ y ∈ t, (nb E t y).card ≤ 2) ∧ ∃ y ∈ t, (nb E t y).card = 0 := by
  obtain ⟨t,sub,large,ind⟩ := d.side
  have dsize := d.size
  have c := card_sdiff_add_card_eq_card sub
  have small : (s \ t).card ≤ 24 := by omega
  have out (y) (hy : y ∈ t) : 17 ≤ (nb E (s \ t) y).card := by
    apply le_trans (d.deg y (sub hy))
    apply card_le_card
    intro z hz
    obtain ⟨hz',e,_⟩ := lit.mp hz
    exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨hz', fun h => ind y hy z h hz⟩,e⟩
  have cross (y) (hy : y ∈ t) (z) (hz : z ∈ t) :
      8 ≤ (nb E (s \ t) y ∩ nb E (s \ t) z).card := by
    have c1 := out y hy
    have c2 := out z hz
    have b := inter_est (nb_sub E (s \ t) y) (nb_sub E (s \ t) z)
    omega
  have l := three_out d.sym hi red sub (fun y hy z hz => le_trans (by decide : 3 ≤ 8) (cross y hy z hz))
  exact ⟨t,sub,large,l,centre d.sym hi red sub (by omega) cross l⟩

end Fan
