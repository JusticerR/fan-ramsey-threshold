import N25FiveEnd
import N25Structure
import TinyLocked
import TinyEightHeavy

/-! A high-degree vertex forced by the exact eight-clique reduction. -/
namespace Fan
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X : Finset V}

theorem eight_obstruction (g : TinyEight.Board E s X) :
    ∃ L ⊆ s \ X, (∀ u ∈ L, (nb E X u).card ≤ 3) ∧
      (∀ y ∈ s \ (X ∪ L), 5 ≤ (nb E X y).card) ∧
      ∃ z ∈ s \ (X ∪ L), 4 ≤ (nb E (s \ (X ∪ L)) z).card ∧
        (nb E X z).card = 5 ∧ (nb E (s \ X) z).card = 6 := by
  let L := (s \ X).filter (fun a => (nb E X a).card ≤ 3)
  let H := s \ (X ∪ L)
  have ls : L ⊆ s \ X := filter_subset _ _
  have hs : H ⊆ s := sdiff_subset
  have ht : H ⊆ s \ X := fun _ h => mem_sdiff.mpr
    ⟨hs h,fun t => (mem_sdiff.mp h).2 (mem_union_left _ t)⟩
  have nt (u) (hu : u ∈ L) : (nb E X u).card ≤ 3 := (mem_filter.mp hu).2
  have up (u) (hu : u ∈ H) : 4 ≤ (nb E X u).card := by
    by_contra bad
    exact (mem_sdiff.mp hu).2 (mem_union_right _ (mem_filter.mpr ⟨ht hu,by omega⟩))
  have high (u) (hu : u ∈ H) := (g.floor (ht hu) (up u hu)).1
  refine ⟨L,ls,nt,high,?_⟩
  by_contra bad
  have other (v) (hv : v ∈ s \ X) (n : v ∉ H) : (nb E X v).card ≤ 3 := by
    apply nt
    by_contra k
    exact n (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,fun m =>
      (mem_union.mp m).elim (mem_sdiff.mp hv).2 k⟩)
  have smallfive (z) (hz : z ∈ H) (p : (nb E X z).card = 5) : (nb E H z).card < 4 := by
    by_contra! q
    exact bad ⟨z,hz,q,p,(g.floor (ht hz) (up z hz)).2 p⟩
  have low (z) (hz : z ∈ H) : (nb E H z).card < 4 := by
    by_cases p : (nb E X z).card = 5
    · exact smallfive z hz p
    exact g.six ht high other smallfive hz (by have := high z hz; omega)
  have small : H.card < 13 := Nat.lt_of_not_ge fun h => g.no.larger hs h low
  have c : H.card + (X ∪ L).card = s.card :=
    card_sdiff_add_card_eq_card (union_subset g.sub (Subset.trans ls sdiff_subset))
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ h j => (mem_sdiff.mp (ls j)).2 h),
    g.size,g.card] at c
  exact five_low8 g.sym g.irr g.size g.red g.blue g.deg g.no g.sub g.card g.cl ls
    (by omega) nt high (fun u hu => Nat.lt_succ_of_lt (low u hu))

theorem forced_eight_obstruction (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6) :
    ∃ X ⊆ s, X.card = 8 ∧ (∀ a ∈ X, ∀ b ∈ X, ¬ E a b) ∧
    ∃ L ⊆ s \ X, (∀ u ∈ L, (nb E X u).card ≤ 3) ∧
      (∀ y ∈ s \ (X ∪ L), 5 ≤ (nb E X y).card) ∧
      ∃ z ∈ s \ (X ∪ L), 4 ≤ (nb E (s \ (X ∪ L)) z).card ∧
        (nb E X z).card = 5 ∧ (nb E (s \ X) z).card = 6 := by
  obtain ⟨dg,no,_,X,xs,cx,cl⟩ := four_six_structure hs hi size red blue
  exact ⟨X,xs,cx,cl,eight_obstruction (eight_board hs hi size red blue
    (fun x hx => (dg x hx).1) no xs cx cl)⟩

#print axioms eight_obstruction
#print axioms forced_eight_obstruction
end Fan
