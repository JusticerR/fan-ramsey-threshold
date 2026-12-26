import ShortRaise
import FiniteFan

/-!
The short proof of the exact threshold. This file does not import the former
proof of the four-blade upper bound or the five-and-up Ramsey theorem.
The change of vertex labels is adapted from UniversalAudit.
-/
namespace FanShort
open Finset Fan FanRevision WindmillAudit Switch
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {m n : ℕ}

theorem high_end (G : SimpleGraph V) (h : Large G.Adj m n) : False := by
  have deg (v : V) : 2*n+4-m ≤ (ng G.Adj v).card := by
    have a := h.strong_floor v
    change 2*n+4 ≤ (ng G.Adj v).card+m at a
    omega
  obtain ⟨f,ad,_,_⟩ := ramsey_split G h.blades h.scale h.order deg
    (fun p => h.red ((graph_iff G).mp p))
  let side (b : Bool) := (univ : Finset V).filter fun v => f v=b
  have p : Parts (side true) (side false) := by
    constructor
    · apply disjoint_left.mpr
      intro v hv hu
      have := (mem_filter.mp hv).2
      have := (mem_filter.mp hu).2
      grind
    ext v
    simp [side]
  have thin (b : Bool) : Low G.Adj (side b) (m-1) := by
    intro x hx
    have sub : nb G.Adj (side b) x ⊆ inside G.Adj f x := by
      intro y hy
      have yb : f y = b := (mem_filter.mp (mem_nb.mp hy).1).2
      have xb : f x = b := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨nb_R _ _ _ hy,yb.trans xb.symm⟩
    have e := (card_le_card sub).trans_lt (ad.2 x)
    omega
  exact h.cut (fun x => by have := h.strong_floor x; omega) p (thin true) (thin false)

/-- A single upper bound, including the initial pair (4,6). -/
theorem short_upper (G : SimpleGraph V) (hm : 4 ≤ m)
    (scale : m*(m-1) ≤ 2*n) (order : Fintype.card V = 4*n+1) :
    SimpleGraph.IsContained (windmill m) G ∨ SimpleGraph.IsContained (windmill n) Gᶜ := by
  by_cases a : m=4
  · subst m
    exact four_upper G (by omega) order
  have e := Nat.mul_le_mul_left m (show 4 ≤ m-1 by omega)
  by_contra bad
  have frame : Frame G.Adj m n := ⟨fun {_ _} e => e.symm,fun v => G.loopless.irrefl v,
    by omega,order,fun r => bad (Or.inl ((graph_iff G).mpr r)),
    fun b => bad (Or.inr ((graph_iff Gᶜ).mpr b))⟩
  exact high_end G (m:=m) (n:=n) ⟨frame,by omega,scale⟩

theorem triangular (m n : ℕ) : Nat.choose m 2 ≤ n ↔ m*(m-1) ≤ 2*n := by
  rw [Nat.choose_two_right]
  have even : ∃ k, m*(m-1) = 2*k := by
    obtain ⟨a,h⟩ : ∃ a : ℕ, m=2*a ∨ m-1=2*a := ⟨m/2,by omega⟩
    rcases h with h|h
    · refine ⟨a*(m-1),?_⟩
      rw [h]; ring
    exact ⟨m*a,by rw [h]; ring⟩
  obtain ⟨k,e⟩ := even
  omega

theorem exact_threshold (m n : ℕ) (hm : 4 ≤ m) (hn : m ≤ n) :
    RamseyEq m n (4*n+1) ↔ Nat.choose m 2 ≤ n := by
  rw [least_order_iff,triangular]
  constructor
  · intro p
    by_contra bad
    exact star_barrier hm hn (by omega) p.1
  intro q
  apply exact_general (by omega)
  apply all_graphs_iff.mp
  intro G
  exact short_upper G hm q (Fintype.card_fin _)

theorem least_threshold (m : ℕ) (hm : 4 ≤ m) :
    IsLeast (GoodTail m) (Nat.choose m 2) := by
  have u : m < Nat.choose m 2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_left m (show 3 ≤ m-1 by omega)
    omega
  refine ⟨fun n hn => (exact_threshold m n hm (by omega)).mpr hn,?_⟩
  intro b hb
  by_contra bad
  have := (exact_threshold m (Nat.choose m 2-1) hm (by omega)).mp (hb _ (by omega))
  omega


def ForEveryGraph (m n N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V], Fintype.card V = N → ∀ G : SimpleGraph V,
    SimpleGraph.IsContained (windmill m) G ∨
    SimpleGraph.IsContained (windmill n) Gᶜ

theorem relabel_iff {m n N : ℕ} : ForEveryGraph m n N ↔ AtOrder m n N := by
  constructor
  · intro h
    exact h (Fin N) (Fintype.card_fin N)
  intro h V inst size G
  let e := (Fintype.equivFinOfCardEq size).symm
  have r : SimpleGraph.IsContained (G.comap e) G :=
    ⟨⟨⟨e,fun h => h⟩,e.injective⟩⟩
  have b : SimpleGraph.IsContained (G.comap e)ᶜ Gᶜ :=
    ⟨⟨⟨e,fun h => ⟨e.injective.ne h.1,h.2⟩⟩,e.injective⟩⟩
  exact (h (G.comap e)).imp (fun g => g.trans r) (fun g => g.trans b)

theorem all_types_iff {m n N : ℕ} :
    IsLeast {v : ℕ | ForEveryGraph m n v} N ↔ RamseyEq m n N := by
  have h : {v : ℕ | ForEveryGraph m n v} = {v : ℕ | AtOrder m n v} :=
    Set.ext fun _ => relabel_iff
  rw [h]
  rfl

theorem four_six_all :
    IsLeast {N : ℕ | ∀ (V : Type) [Fintype V], Fintype.card V = N →
      ∀ G : SimpleGraph V,
      SimpleGraph.IsContained (windmill 4) G ∨
      SimpleGraph.IsContained (windmill 6) Gᶜ} 25 :=
  all_types_iff.mpr four_six


/-- The usual least-order statement, over all finite simple graphs. -/
theorem main (m n : ℕ) (hm : 4 ≤ m) (hn : m ≤ n) :
    IsLeast {N : ℕ | ∀ (V : Type) [Fintype V], Fintype.card V = N →
      ∀ G : SimpleGraph V,
      SimpleGraph.IsContained (windmill m) G ∨
      SimpleGraph.IsContained (windmill n) Gᶜ} (4*n+1) ↔ Nat.choose m 2 ≤ n :=
  all_types_iff.trans (exact_threshold m n hm hn)

end FanShort
