import SwitchReverse

/-! A single incidence bound excludes every seven-set with at most one blue edge. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}


def Universal (E : V → V → Prop) (P S : Finset V) : Prop :=
  ∀ u ∈ P, ∀ v ∈ S, u ≠ v → E u v

omit [Fintype V] in
theorem two_pairs (hi : Irr E) (core : Universal E P S) (ps : P ⊆ S)
    (pc : P.card = 5) (sc : S.card = 7) (ts : T ⊆ S) (tc : T.card = 4) :
    Mat E T 2 := by
  have := inter_est ps ts
  obtain ⟨A,at',ca⟩ := exists_subset_card_eq (show 2 ≤ (P ∩ T).card by omega)
  have sub : A ⊆ T := Subset.trans at' inter_subset_right
  refine join_only hi sub (show T \ A ⊆ T from sdiff_subset) ?_ ca.ge ?_
  · intro u hu v hv
    exact core u (mem_inter.mp (at' hu)).1 v (ts (mem_sdiff.mp hv).1)
      (fun e => (mem_sdiff.mp hv).2 (e ▸ hu))
  have := card_sdiff_add_card_eq_card sub
  omega

namespace Data
variable (h : Data E n)
include h

theorem rich_limit (core : Universal E P S) (ps : P ⊆ S)
    (pc : P.card = 5) (sc : S.card = 7) (out : ∀ v ∈ T, v ∉ S)
    (rich : ∀ v ∈ T, 3 ≤ (nb E S v).card) (xp : x ∈ P) :
    (nb E T x).card ≤ 1 := by
  by_contra bad
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (Nat.lt_of_not_ge bad)
  obtain ⟨at',xa⟩ := mem_nb.mp ha
  obtain ⟨bt,xb⟩ := mem_nb.mp hb
  have c := rich a at'
  have c' := rich b bt
  obtain ⟨u,ua⟩ := card_pos.mp (show 0 < (nb E S a \ {x}).card by
    have q := le_card_sdiff ({x} : Finset V) (nb E S a)
    rw [card_singleton] at q
    omega)
  obtain ⟨ua,ux⟩ := mem_sdiff.mp ua
  simp only [mem_singleton] at ux
  have ux : u ≠ x := ux
  obtain ⟨us,au⟩ := mem_nb.mp ua
  obtain ⟨v,vb⟩ := card_pos.mp (show 0 < (nb E S b \ {x,u}).card by
    have := le_card_sdiff ({x,u} : Finset V) (nb E S b)
    have : ({x,u} : Finset V).card ≤ 2 := card_le_two
    omega)
  obtain ⟨vb,nv⟩ := mem_sdiff.mp vb
  obtain ⟨vs,bv⟩ := mem_nb.mp vb
  simp only [mem_insert,mem_singleton,not_or] at nv
  have oa := out a at'
  have ob := out b bt
  have core' (y : V) (ys : y ∈ S) (yx : y ≠ x) :
      y ∈ R E x := mem_R.mpr (core x xp y ys yx.symm)
  have bu : b ≠ u := fun g => ob (g.symm ▸ us)
  have va : v ≠ a := fun g => oa (g ▸ vs)
  have cl : ({x,u,v} : Finset V).card=3 := by
    simp [ux.symm,Ne.symm nv.1,Ne.symm nv.2]
  have cur : {x,u,v} ⊆ S := insert_subset (ps xp) (insert_subset us (singleton_subset_iff.mpr vs))
  have left : (S \ {x,u,v}).card=4 := by rw [card_sdiff_of_subset cur,sc,cl]
  have mm := two_pairs h.irr core ps pc sc (show S \ {x,u,v} ⊆ S from sdiff_subset) left
  apply h.nomat x
  refine ⟨a,mem_R.mpr xa,u,core' u us ux,fun g => oa (g.symm ▸ us),au,
    b,mem_sdiff.mpr ⟨mem_R.mpr xb,by simp [ab.symm,bu]⟩,v,
    mem_sdiff.mpr ⟨core' v vs nv.1,by simp [va,nv.2]⟩,fun g => ob (g.symm ▸ vs),
    bv,mat_mono mm ?_⟩
  intro i hi
  obtain ⟨is',no⟩ := mem_sdiff.mp hi
  simp only [mem_insert,mem_singleton,not_or] at no
  have ia : i ≠ a := fun eq => oa (eq ▸ is')
  have ib : i ≠ b := fun eq => ob (eq ▸ is')
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨core' i is' no.1,by simp [ia,no.2.1]⟩,
    by simp [ib,no.2.2]⟩

theorem no_seven (core : Universal E P S) (ps : P ⊆ S) (pc : P.card=5) (sc : S.card=7) :
    False := by
  let Y := univ \ S
  let T := Y.filter (fun v => 3 ≤ (nb E S v).card)
  have ysize : Y.card+7=4*n+1 := by
    have := card_sdiff_add_card_eq_card (subset_univ S)
    rwa [sc,card_univ,h.order] at this
  have low (u) (hu : u ∈ S) : 2*n-6 ≤ (nb E Y u).card := by
    have := h.raise_degree u
    have := outside_count E univ S u
    have := small_low h.irr (k:=6) (by omega : S.card ≤ 6+1) u hu
    unfold R at *
    unfold Y
    omega
  have out (v) (hv : v ∈ T) := (mem_sdiff.mp (show v ∈ Y from (mem_filter.mp hv).1)).2
  have rich (v) (hv : v ∈ T) : 3 ≤ (nb E S v).card := (mem_filter.mp hv).2
  have cap : ∑ v ∈ T, (nb E P v).card ≤ 5 := by
    rw [degree_switch h.sym T P]
    calc
      _ ≤ ∑ _ ∈ P, (1:ℕ) := sum_le_sum fun _ hu => h.rich_limit core ps pc sc out rich hu
      _ = _ := by simp [pc]
  have cost (v) (hv : v ∈ Y) : (nb E S v).card ≤ 2+if v ∈ T then (nb E P v).card else 0 := by
    split
    · have := outside_count E S P v
      have := card_le_card (nb_sub E (S \ P) v)
      have := card_sdiff_add_card_eq_card ps
      omega
    next e =>
      have small : ¬ 3 ≤ (nb E S v).card := fun b => e (mem_filter.mpr ⟨hv,b⟩)
      omega
  have tot : S.card*(2*n-6) ≤ Y.card*2+5 := by
    calc
      _ = ∑ _ ∈ S, (2*n-6) := by simp
      _ ≤ ∑ u ∈ S, (nb E Y u).card := sum_le_sum low
      _ = ∑ v ∈ Y, (nb E S v).card := degree_switch h.sym S Y
      _ ≤ ∑ v ∈ Y, (2 + if v ∈ T then (nb E P v).card else 0) := sum_le_sum cost
      _ = Y.card*2+∑ v ∈ T, (nb E P v).card := by
        rw [sum_add_distrib,← sum_filter]
        have e : Y.filter (fun v => v ∈ T) = T := by
          ext v
          simp only [mem_filter,and_iff_right_iff_imp]
          exact fun h' => (mem_filter.mp h').1
        rw [e]
        simp
      _ ≤ _ := Nat.add_le_add_left cap _
  have := h.large
  rw [sc] at tot
  omega

end Data
end
end FanShort.Switch

