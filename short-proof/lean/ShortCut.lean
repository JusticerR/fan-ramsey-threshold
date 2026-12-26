import ShortPlenty

/-! Lower and upper estimates on the charge received at the smaller side. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


open FanShort.Charge
variable {p b c : ℕ}

def High (E : V → V → Prop) (m n : ℕ) :=
  ∀ x, 2*n+3 ≤ (R E x).card+m

namespace Large
variable (g : Large E m n)
include g

theorem demand (hi : High E m n) (part : Parts Y Z) (sz : Y.card=2*n+p)
    (lo : Low E Z (m-1)) (py : P ⊆ Y) (mt : Mat E P (m+p-1))
    (room : 5*m+p ≤ 2*n+7) (xz : x ∈ Z) :
    p+(nb E Z x).card ≤ (nb (co E) P x).card := by
  by_contra bad
  let d := (nb E Z x).card
  let Q := nb E Y x
  have d0 : d ≤ m-1 := lo _ xz
  have hm := g.blades
  have out : x ∉ Y := part.flip.other xz
  have qp : P \ Q ⊆ nb (co E) P x := by
    intro u hu
    obtain ⟨up,uq⟩ := mem_sdiff.mp hu
    exact mem_nb.mpr ⟨up,fun e => out (e.symm ▸ py up),
      fun h => uq (mem_nb.mpr ⟨py up,h⟩)⟩
  have cost := card_le_card qp
  have mQ : Mat E Q (m-d) := survive mt (by unfold d; omega)
  apply g.noR x
  conv => arg 3; rw [← Nat.sub_add_cancel (show d ≤ m by omega)]
  apply extend_by mQ (nb_R E Z x) (nb_R E Y x)
    (Disjoint.mono (nb_sub E Z x) (nb_sub E Y x) part.apart.symm) le_rfl
  intro u hu
  have uz := nb_sub E Z x hu
  have := part.split E x
  have := part.split E u
  have := hi x
  have := hi u
  have := lo u uz
  have := degree_drop (nb_sub E Y x) E u
  unfold Q d
  omega

theorem charge (hi : High E m n) (part : Parts Y Z) (sz : Y.card=2*n+p)
    (lo : Low E Z (m-1)) (mt : Mat E Y (m+p-1))
    (room : 5*m+p ≤ 2*n+7) (fit : 2*m+p+c ≤ 2*n+1)
    (rate : Rate c p b) (pos : 1 ≤ p)
    (cap : ∀ y ∈ Y, (nb (co E) Z y).card ≤ c) :
    Z.card*b ≤ 4*c*(2*(m+p-1)) := by
  obtain ⟨P,py,cp,mp⟩ := Exchange.Witness.pack mt
  rw [← cp]
  have d := Disjoint.mono py Subset.rfl part.apart
  apply all_pay g.sym d rate pos (fun y h => cap y (py h))
    (fun _ h => g.demand hi part sz lo py mp room h)
  intro x hx small cross
  have := part.count
  have := g.order
  have := g.blades
  have := colour_sum g.irr hx
  exact g.noB x (complete lo (nb_sub _ _ _) (by omega)
    (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) d) cross
    (nb_B _ _ _) (nb_B _ _ _) (by omega))

theorem cut_five (hi : High E 5 n) (eq : m=5) (part : Parts Y Z) (sz : Y.card=2*n+1)
    (lo : Low E Z 4) (mt : Mat E Y 5) (big : Low E Y 8) : False := by
  subst m
  have := g.linear
  have := part.count
  have := g.order
  have cap (y : V) (h : y ∈ Y) : (nb (co E) Z y).card ≤ 10 := by
    have := outside_sum E (part.other h)
    have := part.split E y
    have := hi y
    have := big y h
    omega
  have rate : Rate 10 1 21 := ⟨by decide,by decide,25,by decide,by decide⟩
  have := g.charge hi part sz lo mt (by omega) (by omega) rate le_rfl cap
  omega

theorem cut_large (hi : High E m n) (part : Parts Y Z) (sz : Y.card=2*n+p)
    (lo : Low E Z (m-1)) (ly : Low E Y (m-1)) (pos : 1 ≤ p) : False := by
  have hm := g.blades
  have hn := g.linear
  have := part.count
  have := g.order
  have hp := g.excess ly sz pos
  let c := 2*m-3-p
  have eq : c+p+3=2*m := by unfold c; omega
  have cap (y : V) (h : y ∈ Y) : (nb (co E) Z y).card ≤ c := by
    have := outside_sum E (part.other h)
    have := part.split E y
    have := hi y
    have := ly y h
    omega
  have mt := g.required ly sz pos
  by_cases h : m=5
  · by_cases p3 : 3 ≤ p
    · obtain ⟨P,py,cp,mp⟩ := Exchange.Witness.pack (g.at_five ly sz h p3)
      have := across_bound (b:=4) g.sym g.red mp
        (Disjoint.mono py Subset.rfl part.apart) (fun u hu => cap u (py hu)) (by omega)
      rw [cp] at this
      omega
    have rate : Rate c p 14 := by
      refine ⟨by omega,by omega,?_⟩
      by_cases l : p=1
      · exact ⟨18,by omega,by omega⟩
      exact ⟨14,by omega,by omega⟩
    have q := g.charge hi part sz lo mt (by omega) (by omega) rate pos cap
    rcases (show p=1 ∨ p=2 by omega) with e|e
    · rw [show c=6 by omega] at q
      omega
    rw [show c=5 by omega] at q
    omega
  have a := g.line8
  have rate : Rate c p 18 := by
    refine ⟨by omega,by omega,?_⟩
    by_cases l : p=1
    · exact ⟨22,by omega,by omega⟩
    by_cases t : p=2
    · exact ⟨18,by omega,by omega⟩
    exact ⟨14,by omega,by omega⟩
  have q := g.charge hi part sz lo mt (by omega) (by omega) rate pos cap
  let r := m+p-1
  have e : (r+c)+4=3*m := by unfold r; omega
  have sq : 4*c*r+24*m ≤ 9*(m*m)+16 := by
    have s : 2*c*r ≤ r*r+c*c := square_nat c r
    have t := congrArg (fun x : ℕ => x*x) e
    have l := congrArg (fun x : ℕ => x*8) e
    nlinarith only [s,t,l]
  have u := g.scale
  have k : m*(m-1)+m=m*m := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  change Z.card*18 ≤ 4*c*(2*r) at q
  rw [show 4*c*(2*r)=2*(4*c*r) by ring] at q
  omega

theorem cut (hi : High E m n) (part : Parts Y Z) (ly : Low E Y (m-1))
    (lz : Low E Z (m-1)) : False := by
  have := part.count
  have := g.order
  by_cases h : 2*n < Y.card
  · exact g.cut_large (p:=Y.card-2*n) hi part (by omega) lz ly (by omega)
  exact g.cut_large (p:=Z.card-2*n) hi part.flip (by omega) ly lz (by omega)
end Large
end
end FanShort.Switch

