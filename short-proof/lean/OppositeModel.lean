import BoundaryModel

/-!
Two graphs on the same vertex set. The same specified nonadjacent
vertices have the same degrees and the same codegree, and the minimum
degrees agree. Their forced same-side relations are opposite.
-/
namespace FanShort.Boundary
open Finset Fan FanRevision

def x (r : ℕ) : V r := ⟨0,⟨0,by simp [wt,base]⟩⟩
def y (r : ℕ) : V r := ⟨1,⟨0,by simp [wt,base]⟩⟩

def left (i : C) : Bool := decide (i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 6 ∨ i = 7)

def arc' (i j : C) : Bool := decide (
  (left i = true ∧ left j = false ∧ ¬ (i = 0 ∧ (j = 1 ∨ j = 9 ∨ j = 10))
      ∧ ¬ (i = 7 ∧ j = 1)) ∨
  (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 9 ∧ j = 10))

def adj' (i j : C) : Bool := arc' i j || arc' j i
def cover' (i j : C) : Bool :=
  if i = 0 then decide (j = 2)
  else if i = 1 then decide (j = 3)
  else if i = 9 then decide (j = 10)
  else decide (j = 0 ∨ j = 1 ∨ j = 9)

def internal' (i j : C) : Bool := adj' i j && (left j == left i)

theorem irr' : ∀ i, adj' i i ≠ true := by decide

set_option maxHeartbeats 1500000 in
theorem triangles' : ∀ i j l, adj' i j = true → adj' i l = true → adj' j l = true →
    cover' i j = true ∨ cover' i l = true := by decide

theorem degrees' : ∀ i, 17 ≤ mass base (adj' i) ∧ 4 ≤ mass slope (adj' i) := by decide
theorem covers' : ∀ i, mass base (cover' i) ≤ 4 ∧ mass slope (cover' i) ≤ 1 := by decide
theorem sides' : ∀ i, mass base (internal' i) ≤ 4 ∧ mass slope (internal' i) ≤ 1 :=
  by decide
theorem equal' :
    mass base (fun j => adj' 0 j && adj' 1 j) = 8 ∧
    mass slope (fun j => adj' 0 j && adj' 1 j) = 2 := by decide

def graph' (r : ℕ) : SimpleGraph (V r) where
  Adj x y := adj' x.1 y.1 = true
  symm := ⟨by intro x y h; simpa [adj',Bool.or_comm] using h⟩
  loopless := ⟨fun x => irr' x.1⟩

theorem degree' (r : ℕ) (u : V r) : 4*r+17 ≤ (ng (graph' r).Adj u).card := by
  have eq : ng (graph' r).Adj u = part r (adj' u.1) := by ext; simp [ng,graph',part]
  rw [eq,size]
  obtain ⟨a,b⟩ := degrees' u.1
  have := Nat.mul_le_mul_right r b
  omega

theorem free' (r : ℕ) :
    ¬ SimpleGraph.IsContained (WindmillAudit.windmill (r+5)) (graph' r) := by
  intro ex
  obtain ⟨v,_,mt⟩ := (WindmillAudit.graph_iff _).mp ex
  have low : r+5 ≤ (part r (cover' v.1)).card := by
    apply meeting_bound mt
    intro a ha b hb h
    have e := triangles' v.1 a.1 b.1 (mem_nb.mp ha).2 (mem_nb.mp hb).2 h
    simpa [part] using e
  rw [size] at low
  obtain ⟨u,v'⟩ := covers' v.1
  have := Nat.mul_le_mul_right r v'
  omega

theorem ad' (r : ℕ) : Admissible (graph' r).Adj (r+5) (fun u => left u.1) := by
  refine ⟨⟨x r,y r,by exact (by decide : left 0 ≠ left 1)⟩,?_⟩
  intro v
  have eq : inside (graph' r).Adj (fun u => left u.1) v = part r (internal' v.1) := by
    ext; simp [inside,ng,graph',part,internal']
  rw [eq,size]
  obtain ⟨h,j⟩ := sides' v.1
  have := Nat.mul_le_mul_right r j
  omega

theorem double_test' (r : ℕ) : TwoStepPartition (graph' r).Adj (r+5) := by
  have := order r
  exact two_step_fan (graph' r) (by omega) (by omega) (degree' r)
    (by omega) (by omega) (free' r)

theorem opposite (r : ℕ) (f : V r → Bool) (ad : Admissible (graph' r).Adj (r+5) f) :
    f (x r) ≠ f (y r) := by
  obtain ⟨g,_,_,uniq⟩ := double_test' r
  intro h
  have e := (uniq _ (ad' r) (x r) (y r)).mpr ((uniq f ad _ _).mp h)
  exact (by decide : left 0 ≠ left 1) e

theorem centers (r : ℕ) :
    (ng (graph r).Adj (x r)).card = 4*r+17 ∧
    (ng (graph r).Adj (y r)).card = 4*r+17 ∧
    (ng (graph' r).Adj (x r)).card = 4*r+17 ∧
    (ng (graph' r).Adj (y r)).card = 4*r+17 := by
  have a : ng (graph r).Adj (x r) = part r (adj 0) := by ext; simp [x,ng,graph,part]
  have b : ng (graph r).Adj (y r) = part r (adj 1) := by ext; simp [y,ng,graph,part]
  have c : ng (graph' r).Adj (x r) = part r (adj' 0) := by ext; simp [x,ng,graph',part]
  have d : ng (graph' r).Adj (y r) = part r (adj' 1) := by ext; simp [y,ng,graph',part]
  rw [a,b,c,d,size,size,size,size]
  have h : mass base (adj 0) = 17 ∧ mass slope (adj 0) = 4 ∧
    mass base (adj 1) = 17 ∧ mass slope (adj 1) = 4 ∧
    mass base (adj' 0) = 17 ∧ mass slope (adj' 0) = 4 ∧
    mass base (adj' 1) = 17 ∧ mass slope (adj' 1) = 4 := by decide
  rcases h with ⟨u,v,w,l,g,t,q,f⟩
  rw [u,v,w,l,g,t,q,f]
  omega

def Model {U : Type} [Fintype U] [DecidableEq U] (m : ℕ) (G : SimpleGraph U) (u v : U) : Prop :=
  ¬ G.Adj u v ∧ (∀ w, 4*m-3 ≤ (ng G.Adj w).card) ∧
  (ng G.Adj u).card = 4*m-3 ∧ (ng G.Adj v).card = 4*m-3 ∧
  common G.Adj u v = 2*m-2 ∧
  ¬ SimpleGraph.IsContained (WindmillAudit.windmill m) G ∧ TwoStepPartition G.Adj m

theorem counts_insufficient (m : ℕ) (hm : 5 ≤ m) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G H : SimpleGraph U) (u v : U),
    Fintype.card U = 8*m-5 ∧ u ≠ v ∧ Model m G u v ∧ Model m H u v ∧
      (∀ f, Admissible G.Adj m f → f u = f v) ∧
      (∀ f, Admissible H.Adj m f → f u ≠ f v) := by
  obtain ⟨r,rfl⟩ : ∃ r, m = r+5 := ⟨m-5,by omega⟩
  have d : 4*(r+5)-3 = 4*r+17 := by omega
  obtain ⟨a,b,c,e⟩ := centers r
  have ne : x r ≠ y r := fun h => (by decide : (0 : C) ≠ 1) (congrArg Sigma.fst h)
  refine ⟨V r,inferInstance,inferInstance,graph r,graph' r,x r,y r,
    by rw [order];omega,ne,?_,?_,?_,opposite r⟩
  · refine ⟨(by decide : adj 0 1 ≠ true),?_,a.trans d.symm,b.trans d.symm,?_,free r,double_test r⟩
    · rw [d]
      exact degree r
    · rw [common_count]
      change mass base (both 0 1) + mass slope (both 0 1) * r = _
      rw [equal.1,equal.2]
      omega
  · refine ⟨(by decide : adj' 0 1 ≠ true),?_,c.trans d.symm,e.trans d.symm,?_,free' r,double_test' r⟩
    · rw [d]
      exact degree' r
    · have eq : ng (graph' r).Adj (x r) ∩ ng (graph' r).Adj (y r) =
          part r (fun j => adj' 0 j && adj' 1 j) := by
        ext; simp [x,y,ng,graph',part]
      unfold common
      rw [eq,size,equal'.1,equal'.2]
      omega
  intro f ad
  let z : V r := ⟨4,⟨0,by simp [wt,base]⟩⟩
  apply force (k := r+4) f ad
  refine ⟨z,?_,?_⟩
  · rw [common_count]
    change _ ≤ mass base (both 0 4) + mass slope (both 0 4) * r
    rw [through.1,through.2.1]
    omega
  · rw [common_count]
    change _ ≤ mass base (both 1 4) + mass slope (both 1 4) * r
    rw [through.2.2.1,through.2.2.2]
    omega

end FanShort.Boundary
