import TinyEightBig

namespace Fan.TinyEight.Board
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s X H U : Finset V} {z : V}

theorem link (g : Board E s X) (zt : z ∈ s \ X) (p : (nb E X z).card = 5)
    (hq : H ⊆ nb E (s \ X) z) (ch : H.card = 4)
    (high : ∀ i ∈ H, 5 ≤ (nb E X i).card)
    (uq : U ⊆ nb E (s \ X) z) (sep : Disjoint H U)
    (a b u v : V) (ha : a ∈ H) (hb : b ∈ H) (hu : u ∈ U) (hv : v ∈ U)
    (ab : a ≠ b) (uv : u ≠ v) (au : E a u) (bv : E b v) : False := by
  let P := nb E X z
  let B := H \ {a,b}
  let M := (nb E s z \ {a,u}) \ {b,v}
  have ht := Subset.trans hq (nb_sub E (s \ X) z)
  have ut := Subset.trans uq (nb_sub E (s \ X) z)
  have hz := Subset.trans hq (nb_mono E (show s \ X ⊆ s from sdiff_subset) z)
  have uz := Subset.trans uq (nb_mono E (show s \ X ⊆ s from sdiff_subset) z)
  have pn := nb_mono E g.sub z
  have bn : B ⊆ M := by
    intro t h
    obtain ⟨th,n⟩ := mem_sdiff.mp h
    have tn := disjoint_left.mp sep th
    have tz := hz th
    simp only [M,mem_sdiff,mem_insert,mem_singleton] at n ⊢
    grind
  have pm : P ⊆ M := by
    intro t h
    have tx := (mem_nb.mp h).1
    have nz : t ∉ H := fun k => (mem_sdiff.mp (ht k)).2 tx
    have nu : t ∉ U := fun k => (mem_sdiff.mp (ut k)).2 tx
    have tz := pn h
    simp only [M,mem_sdiff,mem_insert,mem_singleton]
    grind
  have cut : Disjoint B P := disjoint_left.mpr (fun _ h k =>
    (mem_sdiff.mp (ht (mem_sdiff.mp h).1)).2 (mem_nb.mp k).1)
  have count : 2 ≤ B.card := by
    have := NineCeiling.del2 ha hb ab
    unfold B; omega
  have mat : Mat E M 2 := by
    apply across bn pm cut count
    intro i ih
    have := high _ (mem_sdiff.mp ih).1
    have := inter_est (nb_sub E X z) (nb_sub E X i)
    have := g.card
    unfold P
    rw [codeg]
    omega
  have ar := disjoint_left.mp sep ha
  have br := disjoint_left.mp sep hb
  apply g.red
  refine ⟨z,(mem_sdiff.mp zt).1,a,hz ha,u,uz hu,by grind,au,
    b,mem_sdiff.mpr ⟨hz hb,?_⟩,v,mem_sdiff.mpr ⟨uz hv,?_⟩,by grind,bv,mat⟩ <;>
      simp only [mem_insert,mem_singleton] <;> grind

#print axioms link
end Fan.TinyEight.Board
