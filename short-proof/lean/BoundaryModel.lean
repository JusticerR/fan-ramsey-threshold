import FiniteFan
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
An infinite family where the direct common-neighbour test at 2m-1 fails.
Class labels: x,y,X-leaves,Y-leaves,rest,I,p,P-leaves,p',q,Q-leaves,q'.
The parameter r is m - 5. All checks on class indices are kernel reductions.
-/
namespace FanShort.Boundary
open Finset Fan FanRevision

abbrev C := Fin 12
def base (i : C) : ℕ :=
  if i = 2 ∨ i = 3 then 4 else if i = 4 then 7 else if i = 5 then 8
  else if i = 7 ∨ i = 10 then 3 else 1

def slope (i : C) : ℕ :=
  if i = 4 ∨ i = 5 then 2 else if i = 2 ∨ i = 3 ∨ i = 7 ∨ i = 10 then 1 else 0

def wt (r : ℕ) (i : C) := base i + slope i * r
abbrev V (r : ℕ) := Σ i : C, Fin (wt r i)

def arc (i j : C) : Bool := decide (
  (i < 5 ∧ 5 ≤ j ∧ ¬ (i = 0 ∧ 9 ≤ j) ∧ ¬ (i = 1 ∧ 6 ≤ j ∧ j ≤ 8)) ∨
  (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
  (i = 6 ∧ j = 10) ∨ (i = 7 ∧ j = 9) ∨ (i = 8 ∧ j = 11))
def adj (i j : C) : Bool := arc i j || arc j i

def cover (i j : C) : Bool :=
  if i = 0 then decide (j = 2)
  else if i = 1 then decide (j = 3)
  else if i ≤ 4 then decide ((i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) ∨
    j = 6 ∨ j = 8 ∨ j = 9)
  else if i = 5 then decide (j = 0 ∨ j = 1)
  else decide ((i ≤ 8 ∧ j = 0) ∨ (9 ≤ i ∧ j = 1) ∨ (5 ≤ j ∧ adj i j = true))

def mass (f : C → ℕ) (q : C → Bool) := ∑ i ∈ univ.filter (fun i => q i = true), f i
def both (i j l : C) := adj i l && adj j l

theorem irr : ∀ i, adj i i ≠ true := by decide

set_option maxHeartbeats 1500000 in
theorem triangles : ∀ i j l, adj i j = true → adj i l = true → adj j l = true →
    cover i j = true ∨ cover i l = true := by decide

theorem orders : mass base (fun _ => true) = 35 ∧ mass slope (fun _ => true) = 8 :=
  by decide

theorem degrees : ∀ i, 17 ≤ mass base (adj i) ∧ 4 ≤ mass slope (adj i) := by decide
theorem covers : ∀ i, mass base (cover i) ≤ 4 ∧ mass slope (cover i) ≤ 1 := by decide
theorem equal : mass base (both 0 1) = 8 ∧ mass slope (both 0 1) = 2 := by decide
theorem through : mass base (both 0 4) = 13 ∧ mass slope (both 0 4) = 3 ∧
    mass base (both 1 4) = 13 ∧ mass slope (both 1 4) = 3 := by decide

def graph (r : ℕ) : SimpleGraph (V r) where
  Adj x y := adj x.1 y.1 = true
  symm := ⟨by intro x y h; simpa [adj,Bool.or_comm] using h⟩
  loopless := ⟨fun x => irr x.1⟩

def part (r : ℕ) (q : C → Bool) := (univ : Finset (V r)).filter (fun v => q v.1 = true)

theorem size (r : ℕ) (q : C → Bool) :
    (part r q).card = mass base q + mass slope q * r := by
  have s : part r q = (univ.filter (fun i => q i = true)).sigma
      (fun i => (univ : Finset (Fin (wt r i)))) := by ext x; simp [part]
  rw [s,card_sigma]
  unfold mass
  rw [sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [card_univ,Fintype.card_fin]
  rfl

theorem order (r : ℕ) : Fintype.card (V r) = 8*r+35 := by
  have h := size r (fun _ => true)
  rw [orders.1,orders.2] at h
  have z : part r (fun _ => true) = univ := by ext; simp [part]
  rw [z,card_univ] at h
  exact h.trans (Nat.add_comm _ _)

theorem degree (r : ℕ) (x : V r) : 4*r+17 ≤ (ng (graph r).Adj x).card := by
  have eq : ng (graph r).Adj x = part r (adj x.1) := by ext; simp [ng,graph,part]
  rw [eq,size]
  obtain ⟨a,b⟩ := degrees x.1
  have := Nat.mul_le_mul_right r b
  omega

theorem common_count (r : ℕ) (x y : V r) :
    common (graph r).Adj x y =
      mass base (both x.1 y.1) + mass slope (both x.1 y.1) * r := by
  have eq : ng (graph r).Adj x ∩ ng (graph r).Adj y = part r (both x.1 y.1) := by
    ext; simp [ng,graph,part,both]
  unfold common
  rw [eq,size]

theorem meeting_bound {U : Type} [DecidableEq U] {E : U → U → Prop}
    {s T : Finset U} {j : ℕ} (mat : Mat E s j)
    (hit : ∀ a ∈ s, ∀ b ∈ s, E a b → a ∈ T ∨ b ∈ T) : j ≤ T.card := by
  induction j generalizing s T with
  | zero => omega
  | succ j ih =>
    obtain ⟨x,hx,y,hy,_,e,n⟩ := mat
    have sm : j ≤ (T \ {x,y}).card := by
      apply ih n
      intro a ha b hb g
      obtain ⟨sa,na⟩ := mem_sdiff.mp ha
      obtain ⟨sb,nb'⟩ := mem_sdiff.mp hb
      exact (hit a sa b sb g).imp (fun h => mem_sdiff.mpr ⟨h,na⟩)
        (fun h => mem_sdiff.mpr ⟨h,nb'⟩)
    have sub : T \ {x,y} ⊂ T := by
      refine ⟨sdiff_subset,?_⟩
      intro bad
      rcases hit x hx y hy e with b|b
      · exact (mem_sdiff.mp (bad b)).2 (by simp)
      · exact (mem_sdiff.mp (bad b)).2 (by simp)
    have := card_lt_card sub
    omega

theorem free (r : ℕ) :
    ¬ SimpleGraph.IsContained (WindmillAudit.windmill (r+5)) (graph r) := by
  intro ex
  obtain ⟨x,_,mt⟩ := (WindmillAudit.graph_iff _).mp ex
  have low : r+5 ≤ (part r (cover x.1)).card := by
    apply meeting_bound mt
    intro a ha b hb h
    have e := triangles x.1 a.1 b.1 (mem_nb.mp ha).2 (mem_nb.mp hb).2 h
    simpa [part] using e
  rw [size] at low
  obtain ⟨u,v⟩ := covers x.1
  have := Nat.mul_le_mul_right r v
  omega

end FanShort.Boundary

namespace FanShort.Boundary
open Finset Fan FanRevision

/-- The two distinguished star centres are on the same side for every
admissible partition, but have exactly 2m-2 common neighbours. -/
theorem equality_pair (r : ℕ) :
    ∃ x y : V r, x ≠ y ∧ common (graph r).Adj x y = 2*(r+5)-2 ∧
      Related (graph r).Adj (r+5) x y := by
  let x : V r := ⟨0,⟨0,by simp [wt,base]⟩⟩
  let y : V r := ⟨1,⟨0,by simp [wt,base]⟩⟩
  let z : V r := ⟨4,⟨0,by simp [wt,base]⟩⟩
  refine ⟨x,y,fun e => ?_,?_,z,?_,?_⟩
  · exact (by decide : (0 : C) ≠ 1) (congrArg Sigma.fst e)
  · rw [common_count]
    change mass base (both 0 1) + mass slope (both 0 1) * r = _
    rw [equal.1,equal.2]
    omega
  · rw [common_count]
    change _ ≤ mass base (both 0 4) + mass slope (both 0 4) * r
    rw [through.1,through.2.1]
    omega
  · rw [common_count]
    change _ ≤ mass base (both 1 4) + mass slope (both 1 4) * r
    rw [through.2.2.1,through.2.2.2]
    omega

theorem no_direct (r : ℕ) : ¬ Canonical (graph r).Adj (r+5) := by
  rintro ⟨f,ad,test,_⟩
  obtain ⟨x,y,_,eq,middle⟩ := equality_pair r
  have h := (test x y).mp (force (k := r+4) f ad x y middle)
  omega

theorem double_test (r : ℕ) : TwoStepPartition (graph r).Adj (r+5) := by
  have := order r
  exact two_step_fan (graph r) (by omega) (by omega) (degree r)
    (by omega) (by omega) (free r)

/-- Each m≥5 has a finite graph exactly on 3D − N = 4(m−1)
where the two-step theorem applies and the direct test fails. -/
theorem sharp_example (m : ℕ) (hm : 5 ≤ m) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : SimpleGraph U),
    Fintype.card U = 8*m-5 ∧
    (∀ v, 4*m-3 ≤ (ng G.Adj v).card) ∧
    ¬ SimpleGraph.IsContained (WindmillAudit.windmill m) G ∧
    TwoStepPartition G.Adj m ∧ ¬ Canonical G.Adj m ∧
    ∃ x y : U, x ≠ y ∧ common G.Adj x y = 2*m-2 ∧
      ∀ f, Admissible G.Adj m f → f x = f y := by
  obtain ⟨r,rfl⟩ : ∃ r, m = r+5 := ⟨m-5,by omega⟩
  refine ⟨V r,inferInstance,inferInstance,graph r,?_,?_,free r,double_test r,no_direct r,?_⟩
  · rw [order]
    omega
  · intro v
    have := degree r v
    omega
  obtain ⟨x,y,ne,eq,mid⟩ := equality_pair r
  exact ⟨x,y,ne,eq,fun f ad => force (k := r+4) f ad x y mid⟩
end FanShort.Boundary
