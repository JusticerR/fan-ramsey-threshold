import FanWeights

/-! The weighted Hall estimate in rational arithmetic, including its two endpoint tests. -/
namespace FanShort.Charge
open FanRevision.Weights Finset
open scoped Classical
noncomputable section

/-- B is four times a lower bound for C times the received weight. -/
structure Rate (C p B : ℕ) : Prop where
  pos : 0 < C
  edge : B ≤ 2*(C+p)
  square : ∃ a : ℕ, B+8 ≤ 4*p+a ∧ a*a ≤ 64*C

variable {C p B h d s : ℕ}

private theorem chord {C p B h d s a : ℚ} (hp : h=p+d) (lo : 1 ≤ s)
    (hi : s ≤ h) (small : h+d ≤ C) (nn : 0 ≤ d) (pp : 0 ≤ p)
    (edge : B ≤ 2*(C+p)) (ag : B+8 ≤ 4*p+a) (sq : a*a ≤ 64*C) :
    B*(s+d) ≤ 4*C*s+4*(h-s)*(s+d) := by
  subst h
  have first : B*(1+d) ≤ 4*C+4*(p+d-1)*(1+d) := by
    have e := mul_le_mul_of_nonneg_right ag (show 0 ≤ 1+d by linarith only [nn])
    nlinarith only [e,sq,sq_nonneg (8*(1+d)-a)]
  have last : B*(p+d+d) ≤ 4*C*(p+d) := by
    have e := mul_le_mul_of_nonneg_right edge (show 0 ≤ p+d+d by linarith only [lo,hi,nn])
    have f := mul_le_mul_of_nonneg_left small pp
    nlinarith only [e,f]
  by_cases good : B + 4*(1+s+d) ≤ 4*(C+p+d)
  · have e := mul_le_mul_of_nonneg_right good (show 0 ≤ s-1 by linarith only [lo])
    nlinarith only [first,e]
  have c : 4*(C+p+d) ≤ B + 4*(p+d+s+d) := by linarith only [lo,hi,good]
  have e := mul_le_mul_of_nonneg_right c (show 0 ≤ p+d-s by linarith only [hi])
  nlinarith only [last,e]

theorem Rate.floor (r : Rate C p B) (eq : h=p+d) (pos : 0<h) (small : h+d ≤ C) :
    (B:ℚ) ≤ 4*C*bound C h d := by
  obtain ⟨s,l,u,e⟩ := minimiser C h d pos
  obtain ⟨a,aa,ab⟩ := r.square
  have v : 0 < (C:ℚ) := Nat.cast_pos.mpr r.pos
  have t : 0 < (s:ℚ)+d := by
    have a : 0 < ((s+d:ℕ):ℚ) := Nat.cast_pos.mpr (by omega)
    rwa [Nat.cast_add] at a
  have c := chord (C:=(C:ℚ)) (B:=(B:ℚ)) (s:=(s:ℚ)) (p:=(p:ℚ)) (a:=(a:ℚ))
    (h:=(h:ℚ)) (d:=(d:ℚ)) (by exact_mod_cast eq) (by exact_mod_cast l)
    (by exact_mod_cast u) (by exact_mod_cast small) (Nat.cast_nonneg d)
    (Nat.cast_nonneg p) (by exact_mod_cast r.edge) (by exact_mod_cast aa) (by exact_mod_cast ab)
  rw [e,cost,min_eq_right (show s+d ≤ C by omega),Nat.cast_sub u,Nat.cast_add,
    mul_add,← mul_div_assoc,mul_assoc 4 (C:ℚ) ((_ - _) / _),mul_div_cancel₀ _ (ne_of_gt v)]
  rw [← sub_le_iff_le_add,le_div_iff₀ t]
  linarith only [c]

theorem no_charge (c : 0 < C) (pos : 0<h) (enough : C ≤ d) :
    (h:ℚ) ≤ C*bound C h d := by
  obtain ⟨s,l,u,e⟩ := minimiser C h d pos
  have v : 0 < (C:ℚ) := Nat.cast_pos.mpr c
  rw [e,cost,min_eq_left (show C ≤ s+d by omega),Nat.cast_sub u,
    mul_add,mul_div_cancel₀ _ (ne_of_gt v),mul_div_cancel₀ _ (ne_of_gt v)]
  linarith

end
end FanShort.Charge

