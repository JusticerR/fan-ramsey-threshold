import ShortLower
import ShortCost

/-! From forbidden blue extensions to a bound on the size of the paying side. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


open FanRevision.Weights FanShort.Charge
variable {b p c : ℕ}

omit [Fintype V] in
theorem incident_blue (hs : Sym E) (xz : x ∈ Z) :
    nb (co E) P x ⊆ incident P (nb (co E) Z) x := by
  intro u hu
  obtain ⟨up,e⟩ := mem_nb.mp hu
  exact mem_filter.mpr ⟨up,mem_nb.mpr ⟨xz,symblue hs e⟩⟩

omit [Fintype V] in
theorem can_cross (hs : Sym E) (dis : Disjoint P Z)
    (can : CanMatch P (nb (co E) Z) x k (nb E Z x)) :
    Cross (co E) (nb (co E) P x) (nb (co E) Z x) k := by
  obtain ⟨A,ai,ca,f,inj,edges⟩ := can
  have sub : A ⊆ nb (co E) P x := by
    intro v hv
    obtain ⟨vp,r⟩ := mem_filter.mp (ai hv)
    exact mem_nb.mpr ⟨vp,symblue hs (mem_nb.mp r).2⟩
  have d := Disjoint.mono (Subset.trans sub (nb_sub _ _ _)) (nb_sub (co E) Z x) dis
  have a (u : A) (_hu : u ∈ univ) : f u ∈ nb (co E) (nb (co E) Z x) u.val := by
    obtain ⟨p,q⟩ := mem_sdiff.mp (edges u)
    obtain ⟨fz,e⟩ := mem_nb.mp p
    have ne : f u ≠ x := fun h => q (mem_insert.mpr (Or.inl h))
    have b : ¬ E x (f u) := fun h => q (mem_insert.mpr (Or.inr (mem_nb.mpr ⟨fz,h⟩)))
    exact mem_nb.mpr ⟨mem_nb.mpr ⟨fz,ne.symm,b⟩,e⟩
  obtain ⟨U,ua,W,wq,cu,cw,m⟩ := inject_cross d f inj univ a
  rw [card_univ,Fintype.card_coe,ca] at cu cw m
  exact ⟨U,Subset.trans ua sub,W,wq,cu,cw,m⟩

omit [Fintype V] in
theorem basic_pay (cpos : 0<c) (kpos : 0<k)
    (cap : ∀ u ∈ P, (nb (co E) Z u).card ≤ c)
    (many : k ≤ (incident P (nb (co E) Z) x).card) :
    (k:ℚ) ≤ c * ∑ u ∈ P, pay (nb (co E) Z) x u := by
  have miss : ¬ CanMatch P (nb (co E) Z) x k Z := by
    rintro ⟨A,_,ca,f,_,edges⟩
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨p,q⟩ := mem_sdiff.mp (edges ⟨v,hv⟩)
    exact q (mem_insert.mpr (Or.inr (mem_nb.mp p).1))
  have a := local_bound cap many (show Z.card ≤ c+Z.card by omega) miss
  exact (no_charge cpos kpos (show c ≤ c+Z.card by omega)).trans
    (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))

omit [Fintype V] in
theorem scalar_sum (c : ℚ) (Z : Finset V) (f : V → ℚ) :
    (∑ i ∈ Z, c*f i) = c*∑ i ∈ Z, f i := by
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih => rw [sum_insert hx,sum_insert hx,ih,mul_add]

omit [Fintype V] in
theorem all_pay (hs : Sym E) (dis : Disjoint P Z)
    (r : Rate c p b) (pos : 0 < p) (cap : ∀ u ∈ P, (nb (co E) Z u).card ≤ c)
    (many : ∀ x ∈ Z, p+(nb E Z x).card ≤ (nb (co E) P x).card)
    (stop : ∀ x ∈ Z, p+2*(nb E Z x).card < c →
      ¬ Cross (co E) (nb (co E) P x) (nb (co E) Z x) (p+(nb E Z x).card)) :
    Z.card*b ≤ 4*c*P.card := by
  have nn : (0:ℚ) ≤ 4*c := mul_nonneg (by decide) (Nat.cast_nonneg _)
  have point (x : V) (hx : x ∈ Z) :
      (b:ℚ) ≤ 4*c*∑ u ∈ P, pay (nb (co E) Z) x u := by
    have rich := (many x hx).trans (card_le_card (incident_blue hs hx))
    let d := (nb E Z x).card
    have kp : 0 < p+d := by omega
    by_cases sm : p+2*d < c
    · have miss : ¬ CanMatch P (nb (co E) Z) x (p+d) (nb E Z x) :=
        fun t => stop x hx sm (can_cross hs dis t)
      have a := local_bound cap rich (le_refl _) miss
      exact (r.floor rfl kp (by omega)).trans (mul_le_mul_of_nonneg_left a nn)
    have e := basic_pay r.pos kp cap rich
    have le : b ≤ 4*(p+d) := by have := r.edge; omega
    have f : (b:ℚ) ≤ 4*((p+d : ℕ):ℚ) := by exact_mod_cast le
    rw [mul_assoc]
    exact f.trans (mul_le_mul_of_nonneg_left e (by decide))
  have q := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,scalar_sum] at q
  have e := q.trans (mul_le_mul_of_nonneg_left
    (total _ P Z (fun u _ => nb_sub (co E) Z u)) nn)
  exact_mod_cast e

omit [Fintype V] in
theorem clique_pay (hs : Sym E) (dis : Disjoint P Z)
    (lo : Low E Z 0) (pos : 0 < k)
    (many : ∀ x ∈ Z, k ≤ (nb (co E) P x).card)
    (stop : ∀ x ∈ Z, ¬ Cross (co E) (nb (co E) P x) (nb (co E) Z x) k) :
    Z.card ≤ P.card := by
  have point (x : V) (hx : x ∈ Z) :
      (1:ℚ) ≤ ∑ u ∈ P, pay (nb (co E) Z) x u := by
    have rich := (many x hx).trans (card_le_card (incident_blue hs hx))
    have miss : ¬ CanMatch P (nb (co E) Z) x k (nb E Z x) :=
      fun t => stop x hx (can_cross hs dis t)
    have a := local_bound (C:=Z.card) (fun u _ => card_le_card (nb_sub (co E) Z u))
      rich (lo x hx) miss
    obtain ⟨j,l,u,e⟩ := minimiser Z.card k 0 pos
    apply le_trans _ a
    have zp : 0 < (Z.card:ℚ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
    rw [e,cost,Nat.add_zero]
    have first : (1:ℚ) ≤ (j:ℚ) / ((min Z.card j:ℕ):ℚ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (lt_min (card_pos.mpr ⟨x,hx⟩) l)),one_mul]
      exact Nat.cast_le.mpr (min_le_right _ _)
    exact le_add_of_le_of_nonneg first (div_nonneg (Nat.cast_nonneg _) zp.le)
  have q := (sum_le_sum point).trans (total _ P Z (fun u _ => nb_sub (co E) Z u))
  rw [sum_const,nsmul_eq_mul,mul_one] at q
  exact Nat.cast_le.mp q

namespace Frame
variable (g : Frame E m n)
include g

theorem clique_limit (part : Parts X T) (cl : Sep E X X) (size : X.card+s=2*n)
    (fit : s+2 ≤ n) (mt : Mat E T (m+s)) : X.card ≤ 2*(m+s) := by
  obtain ⟨P,pt,cp,p⟩ := Exchange.Witness.pack mt
  have d := Disjoint.mono pt Subset.rfl part.apart.symm
  rw [← cp]
  apply clique_pay (k:=s+1) g.sym d (ind_low cl) (by omega)
  · intro x hx
    have := cross_misses g.red p (disjoint_left.mp d.symm hx)
    omega
  intro x hx r
  have c := colour_sum g.irr hx
  rw [sep_nb cl hx,card_empty] at c
  exact g.noB x (complete (ind_low cl) (nb_sub _ X x) (by omega)
    (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) d) r (nb_B _ _ _) (nb_B _ _ _) (by omega))
end Frame
end
end FanShort.Switch

