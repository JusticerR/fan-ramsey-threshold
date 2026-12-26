import ShortCut

/-! When the minimum degree is small, take a largest blue clique. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


variable {b p : ℕ}
structure Wide (E : V → V → Prop) (m n s b : ℕ) (X T L H : Finset V)
    extends Near E m n s X T L H where
  blades : 5 ≤ m
  scale : m*(m-1) ≤ 2*n
  first : 2 ≤ b
  last : b ≤ 3
  positive : 1 ≤ s
  limitS : s+2 ≤ 2*b
  floor : ∀ v, 2*n+b ≤ (R E v).card+m
  reaches : ∀ y ∈ T, 1 ≤ (nb E X y).card

namespace Large
variable (g : Large E m n)
include g

theorem critical (h : (R E x).card + m ≤ 2*n+3)
    (min : ∀ v, (R E x).card ≤ (R E v).card) :
    ∃ s b X T L H, Wide E m n s b X T L H := by
  let b := (R E x).card + m - 2*n
  have hm := g.blades
  have a := g.linear
  have big := g.line8
  have d := g.weak x
  have bl : 2 ≤ b := by unfold b; omega
  have bu : b ≤ 3 := by unfold b; omega
  have eq : 2*n+b=(R E x).card+m := by unfold b; omega
  obtain ⟨A,ax,ac⟩ := g.barrier (x:=x) (j:=m-b) (by omega) g.scale
    (by omega) (by omega) (by omega)
  let F := (univ : Finset V).powerset.filter fun S => Sep E S S
  have mem (S : Finset V) (sep : Sep E S S) : S ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),sep⟩
  obtain ⟨X,hx,best⟩ := exists_max_image F Finset.card ⟨A,mem A ax⟩
  have ind : Sep E X X := (mem_filter.mp hx).2
  have lt := g.small_blue g.scale ind
  have ca := best A (mem A ax)
  let s := 2*n-X.card
  have lim : s+2 ≤ 2*b := by unfold s; omega
  have sz : X.card+s=2*n := by unfold s; omega
  obtain ⟨T,L,H,t⟩ := g.near ind sz (by omega) (by omega)
  refine ⟨s,b,X,T,L,H,t,hm,g.scale,bl,bu,by omega,lim,
    fun v => by have := min v; omega,?_⟩
  intro y hy
  by_contra bad
  have e := insert_indep ind g.sym g.irr (no_of_zero (x:=y) (by omega))
  have u := best _ (mem _ e)
  rw [card_insert_of_notMem (t.part.flip.other hy)] at u
  omega
end Large

namespace Wide
variable (g : Wide E m n s b X T L H)
include g

theorem graph : Large E m n := ⟨g.toFrame,g.blades,g.scale⟩

theorem small : s ≤ 4 := by have := g.limitS; have := g.last; omega

theorem rangeL : L.card ≤ s ∨ m=5 ∧ s=4 ∧ L.card=5 := by
  by_cases e : L.card ≤ s
  · exact Or.inl e
  right
  have hm := g.blades
  have ht := g.scale
  have hn := g.graph.linear
  have c := g.size
  have t := g.small
  have z := g.limit
  have h := (Nat.mul_le_mul_right _ (show s+1 ≤ L.card by omega)).trans z
  have j : X.card+1-m + m = X.card+1 := by omega
  have j' := congrArg (fun a : ℕ => s*a) j
  have p : 2*n+1 ≤ (s+1)*m := by nlinarith only [c,h,j,j']
  have m5 : m=5 := by
    by_contra u
    have w := Nat.mul_le_mul_right m (show s+1 ≤ m-1 by omega)
    rw [Nat.mul_comm (m-1) m] at w
    omega
  have s4 : s=4 := by rw [m5] at p; omega
  have a : L.card ≤ 5 := by
    by_contra bad
    have w := (Nat.mul_le_mul_right _ (show 6 ≤ L.card by omega)).trans z
    rw [s4] at w
    omega
  exact ⟨m5,s4,by omega⟩

theorem narrowD (ap : A ⊆ nb E X z) (dq : D ⊆ nb E T z) (blue : Sep E A D)
    (an : A.Nonempty) (sum : (R E z).card+1 ≤ A.card+D.card+m) : D.card ≤ s := by
  by_contra bad
  have ax := Subset.trans ap (nb_sub E X z)
  have dt := Subset.trans dq (nb_sub E T z)
  obtain ⟨x,xa⟩ := an
  have ex := ax xa
  have h := card_le_card (miss_sub (Disjoint.mono ax dt g.part.apart) blue xa dt)
  have eq := g.part.split E x
  rw [sep_nb g.ind ex,card_empty] at eq
  have := g.floor x
  have := g.floor z
  have := outside_sum E (g.part.other ex)
  have := g.ct
  have := g.limitS
  have := g.graph.line8
  have := g.blades
  have := g.last
  obtain ⟨U,ud,_,_,_,cu,_⟩ := g.reverse_rectangle ax dt blue xa (by omega)
  have := card_le_card ud
  omega

theorem sparseH : Low E H (m-1) := by
  let p := 2*n+b+1-2*m-s
  have := g.size
  have := g.limitS
  have := g.last
  have := g.graph.line8
  have := g.blades
  exact (g.dense_side (d:=s) (p:=p) (by unfold p; omega)
    (fun z => by unfold p; have := g.floor z; omega)
    (fun _ _ _ a _ d => g.narrowD a d)).2

theorem light_degree (hl : l ∈ L) : (nb E X l).card ≤ m-1 := by
  have := g.light l hl
  omega
end Wide
end
end FanShort.Switch

