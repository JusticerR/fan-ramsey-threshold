import Wide

/-! A five-cycle of retained edges would have more heavy incidences than
    its low-coverage points can accommodate. Walks with repetitions are allowed. -/
namespace Fan
open Finset

private theorem pins (a b c d e k : ℕ)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2) (he : e ≤ 2)
    (sum : 8+k ≤ a+b+c+d+e)
    (pa : 2 ≤ b → 2 ≤ e → a ≤ k) (pb : 2 ≤ c → 2 ≤ a → b ≤ k)
    (pc : 2 ≤ d → 2 ≤ b → c ≤ k) (pd : 2 ≤ e → 2 ≤ c → d ≤ k)
    (pe : 2 ≤ a → 2 ≤ d → e ≤ k) :
    a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2 ∧ e = 2 ∧ k = 2 := by
  by_cases h : 2 ≤ k
  · omega
  by_cases h1 : 2 ≤ a
  · by_cases h2 : 2 ≤ b
    · by_cases h3 : 2 ≤ c
      · have := pb h3 h1; omega
      · by_cases h4 : 2 ≤ e
        · have := pa h2 h4; omega
        · have f : 2 ≤ d := by omega
          have := pc f h2
          have := pe h1 f
          omega
    · by_cases h3 : 2 ≤ c
      · by_cases h4 : 2 ≤ d
        · have := pb h3 h1
          have := pe h1 h4
          by_cases h5 : 2 ≤ e
          · have := pd h5 h3; omega
          · omega
        · have := pb h3 h1
          have f : 2 ≤ e := by omega
          have := pd f h3
          omega
      · have f : 2 ≤ d := by omega
        have := pe h1 f
        omega
  · by_cases h2 : 2 ≤ b
    · by_cases h3 : 2 ≤ c
      · by_cases h4 : 2 ≤ d
        · have := pc h4 h2; omega
        · have f : 2 ≤ e := by omega
          have := pa h2 f
          have := pd f h3
          omega
      · have f : 2 ≤ d := by omega
        have g : 2 ≤ e := by omega
        have := pc f h2
        have := pa h2 g
        omega
    · have f : 2 ≤ c := by omega
      have g : 2 ≤ e := by omega
      have := pd g f
      omega

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
namespace Region
variable (r : Region E s)
include r

theorem pentagon {a b c d e : V} (ha : a ∈ s)
    (ab : b ∈ wide E s a) (bc : c ∈ wide E s b) (cd : d ∈ wide E s c)
    (de : e ∈ wide E s d) (ea : a ∈ wide E s e) : False := by
  have hb := wide_sub E s a ab
  have hc := wide_sub E s b bc
  have hd := wide_sub E s c cd
  have he := wide_sub E s d de
  have ae := wide_flip r.sym he ea
  have ba := wide_flip r.sym ha ab
  have cb := wide_flip r.sym hb bc
  have dc := wide_flip r.sym hc cd
  have ed := wide_flip r.sym hd de
  let U := deficit s (wide E s a) (wide E s b) (wide E s c) (wide E s d) (wide E s e)
  have ua (b2 : 2 ≤ (heavy E s b).card) (e2 : 2 ≤ (heavy E s e).card) :
      heavy E s a ⊆ U := r.in_shortage ha ab ae b2 e2
  have ub (c2 : 2 ≤ (heavy E s c).card) (a2 : 2 ≤ (heavy E s a).card) :
      heavy E s b ⊆ U := by
    unfold U
    rw [deficit_rot]
    exact r.in_shortage hb bc ba c2 a2
  have uc (d2 : 2 ≤ (heavy E s d).card) (b2 : 2 ≤ (heavy E s b).card) :
      heavy E s c ⊆ U := by
    unfold U
    rw [deficit_rot, deficit_rot]
    exact r.in_shortage hc cd cb d2 b2
  have ud (e2 : 2 ≤ (heavy E s e).card) (c2 : 2 ≤ (heavy E s c).card) :
      heavy E s d ⊆ U := by
    unfold U
    rw [deficit_rot, deficit_rot, deficit_rot]
    exact r.in_shortage hd de dc e2 c2
  have ue (a2 : 2 ≤ (heavy E s a).card) (d2 : 2 ≤ (heavy E s d).card) :
      heavy E s e ⊆ U := by
    unfold U
    rw [deficit_rot, deficit_rot, deficit_rot, deficit_rot]
    exact r.in_shortage he ea ed a2 d2
  have total : 8 + U.card ≤ (heavy E s a).card + (heavy E s b).card +
      (heavy E s c).card + (heavy E s d).card + (heavy E s e).card := by
    have f := deficit_bound (wide_sub E s a) (wide_sub E s b) (wide_sub E s c)
      (wide_sub E s d) (wide_sub E s e) (r.triangle ha ab) (r.triangle hb bc)
      (r.triangle hc cd) (r.triangle hd de) (r.triangle he ea)
    have f1 := r.budget ha
    have f2 := r.budget hb
    have f3 := r.budget hc
    have f4 := r.budget hd
    have f5 := r.budget he
    unfold U
    omega
  obtain ⟨aa,bb,cc,dd,ee,uu⟩ := pins _ _ _ _ _ _ (r.heavy_le ha) (r.heavy_le hb)
    (r.heavy_le hc) (r.heavy_le hd) (r.heavy_le he) total
    (fun h k => card_le_card (ua h k)) (fun h k => card_le_card (ub h k))
    (fun h k => card_le_card (uc h k)) (fun h k => card_le_card (ud h k))
    (fun h k => card_le_card (ue h k))
  have ea' := eq_of_subset_of_card_le (ua bb.ge ee.ge) (le_of_eq (uu.trans aa.symm))
  have eb' := eq_of_subset_of_card_le (ub cc.ge aa.ge) (le_of_eq (uu.trans bb.symm))
  have ec' := eq_of_subset_of_card_le (uc dd.ge bb.ge) (le_of_eq (uu.trans cc.symm))
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < U.card by omega)
  have ta := heavy_flip r.sym ha (show t ∈ heavy E s a by rw [ea']; exact ht)
  have tb := heavy_flip r.sym hb (show t ∈ heavy E s b by rw [eb']; exact ht)
  have tc := heavy_flip r.sym hc (show t ∈ heavy E s c by rw [ec']; exact ht)
  have ac : a ≠ c := by
    intro q
    have h : a ∈ wide E s d := q.symm ▸ dc
    exact disjoint_left.mp (r.triangle hd de) h ea
  have hn := r.heavy_le (show t ∈ s from (mem_sdiff.mp ht).1)
  exact Nat.not_lt_of_ge hn (two_lt_card.mpr
    ⟨a,ta,b,tb,c,tc,r.distinct ha ab,ac,r.distinct hb bc⟩)

end Region
end Fan
