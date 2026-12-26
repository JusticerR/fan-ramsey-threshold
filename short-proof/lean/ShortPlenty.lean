import ShortPay

/-! How many disjoint red edges are forced inside a sparse set? -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


variable {p b : ℕ}
structure Large (E : V → V → Prop) (m n : ℕ) extends Frame E m n where
  blades : 5 ≤ m
  scale : m*(m-1) ≤ 2*n

theorem estimate_sparse (h : 5 ≤ m) (l : 1 ≤ p) (u : p < m) :
    (m+p-2)*(m-2+2*p) < p*(m*(m-1)+p) := by
  obtain _|_|a := m
  · omega
  · omega
  obtain _|q := p
  · omega
  rw [show a+1+1+(q+1)-2 = a+q+1 by omega,show a+1+1-2=a by omega,
    show a+1+1-1 = a+1 by omega]
  have b : q ≤ a*a := le_trans (show q ≤ a by omega)
    (by simpa using Nat.mul_le_mul_left a (show 1 ≤ a by omega))
  nlinarith only [Nat.mul_le_mul_left q b]

namespace Large
variable (g : Large E m n)
include g

theorem linear : 2*m ≤ n := by
  have := g.blades
  have := (Nat.mul_le_mul_left m (show 4 ≤ m-1 by omega)).trans g.scale
  omega

theorem line8 : 8*m ≤ 2*n+20 := by
  have := g.blades
  have := g.scale
  have t : m*(m-1)+m = m*m := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have h := Nat.mul_le_mul_left (m-4) (show 5 ≤ m by omega)
  have q : m-4+4=m := by omega
  nlinarith only [g.scale,t,h,q,Nat.mul_le_mul_right m q.le]

theorem weak (x : V) : 2*n+2 ≤ (R E x).card+m :=
  g.weak_floor (by have := g.blades; omega) g.scale x

theorem excess (lo : Low E Y (m-1)) (sz : Y.card=2*n+p) (pos : 1 ≤ p) : p < m := by
  have := g.blades
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < Y.card by omega)
  have := g.sparse_min lo hu
  have := lo u hu
  omega

theorem plenty (lo : Low E Y (m-1)) (sz : Y.card=2*n+p)
    (bound : b*(m-2+2*p) < p*Y.card) : Mat E Y (b+1) := by
  by_contra bad
  obtain ⟨k,lt,mk,no⟩ := LocalDegree.getMax bad
  obtain ⟨U,uy,c,mt⟩ := LocalDegree.unused mk
  have h := g.blades
  have d : ∀ y ∈ Y, (nb E Y y).card < m := fun y hy => by have := lo y hy; omega
  have cap := exposed_incidence_bound g.sym g.irr (by omega) d uy mt no
  rw [degree_switch g.sym] at cap
  have l : U.card*p ≤ (m-2)*k := by
    rw [show U.card*p = ∑ _ ∈ U, p by simp]
    exact le_trans (sum_le_sum fun u hu => show p ≤ (nb E Y u).card by
      have := g.sparse_min lo (uy hu); omega) cap
  have a := Nat.mul_le_mul_right (m-2+2*p) (show k ≤ b by omega)
  have e := congrArg (fun z : ℕ => z*p) c
  nlinarith only [l,a,e,bound]

theorem required (lo : Low E Y (m-1)) (sz : Y.card=2*n+p) (pos : 1 ≤ p) :
    Mat E Y (m+p-1) := by
  have l := estimate_sparse g.blades pos (g.excess lo sz pos)
  have k : m*(m-1)+p ≤ Y.card := by have := g.scale; omega
  have h := l.trans_le (Nat.mul_le_mul_left p k)
  have a := g.plenty lo sz h
  rwa [show m+p-2+1=m+p-1 by have := g.blades; omega] at a

theorem six_more (lo : Low E Y (m-1)) (sz : Y.card=2*n+2) :
    Mat E Y (m+2) := by
  have := g.blades
  apply g.plenty (p:=2) (b:=m+1) lo sz
  have q : m*(m-1)+m=m*m := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have t : m*m+2 > 5*m := by nlinarith [Nat.mul_le_mul_left m (show 5 ≤ m by omega)]
  rw [show m-2+2*2=m+2 by omega]
  nlinarith only [g.scale,sz,q,t]

theorem at_five (lo : Low E Y (m-1)) (sz : Y.card=2*n+p)
    (h : m=5) (big : 3 ≤ p) : Mat E Y 8 := by
  subst m
  have := g.linear
  apply g.plenty (b:=7) lo sz
  have t : 23 ≤ Y.card := by omega
  have a := Nat.mul_le_mul_left p t
  omega
end Large
end
end FanShort.Switch

