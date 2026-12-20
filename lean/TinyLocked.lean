import TinyEightGap

namespace Fan.TinyEight.Board
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X A B : Finset V} {v : V}
variable (g : Board E s X)
include g

theorem cross_lock (ax : A ⊆ X) (bt : B ⊆ s \ X) (ac : A.card = 3)
    (bc : 4 ≤ B.card) (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) (m1 : Mat (co E) B 1)
    (vt : v ∈ s \ X) (vb : v ∉ B) (deg : (nb E X v).card ≤ 3) : nb E X v = A := by
  symm
  apply eq_of_subset_of_card_le _ (by omega)
  intro x hx
  refine mem_nb.mpr ⟨ax hx,?_⟩
  by_contra bad
  obtain ⟨b,hb,c,hc,ne,e,_⟩ := m1
  obtain ⟨w,hw,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (nb E X v).card < (X \ A).card by rw [card_sdiff_of_subset ax,g.card,ac]; omega)
  obtain ⟨wx,wa⟩ := mem_sdiff.mp hw
  obtain ⟨vs,vx⟩ := mem_sdiff.mp vt
  have xw : x ≠ w := fun h => wa (h ▸ hx)
  have xs := g.sub (ax hx)
  have sep : Disjoint X B := disjoint_left.mpr fun _ h j => (mem_sdiff.mp (bt j)).2 h
  have bs : B ⊆ nb (co E) s x := fun i h => mem_nb.mpr ⟨(mem_sdiff.mp (bt h)).1,
    fun r => disjoint_left.mp sep (ax hx) (r.symm ▸ h),off x hx i h⟩
  have xv : v ∈ nb (co E) s x := mem_nb.mpr ⟨vs,fun h => vx (h ▸ ax hx),fun h => bad (g.sym h)⟩
  have xw' : w ∈ nb (co E) s x := mem_nb.mpr ⟨g.sub wx,xw,g.cl x (ax hx) w wx⟩
  have vw : co E v w := ⟨fun h => vx (h.symm ▸ wx),fun h => n (mem_nb.mpr ⟨wx,h⟩)⟩
  have wb := disjoint_left.mp sep wx
  apply g.blue
  refine ⟨x,xs,b,bs hb,c,bs hc,ne,e,v,mem_sdiff.mpr ⟨xv,?_⟩,w,mem_sdiff.mpr ⟨xw',?_⟩,vw.1,vw,?_⟩
  · simp only [mem_insert,mem_singleton]; grind
  · simp only [mem_insert,mem_singleton]; grind
  refine g.cross (A:=A.erase x) (P:=X \ {x,w}) (Q:=B \ {b,c}) (m:=2) (r:=2)
    sdiff_subset (Subset.trans sdiff_subset bt)
    (fun a ha u hu => off a (mem_erase.mp ha).2 u (mem_sdiff.mp hu).1) ?_
    (by decide) ?_ (by rw [card_erase_of_mem hx,ac]) ?_ ?_ ?_
  · intro a ha
    obtain ⟨n,aa⟩ := mem_erase.mp ha
    exact mem_sdiff.mpr ⟨ax aa,by simp only [mem_insert,mem_singleton]; grind⟩
  · have t := NineCeiling.del2 (ax hx) wx xw
    have := g.card
    omega
  · have := NineCeiling.del2 hb hc ne
    omega
  · intro i hi
    obtain ⟨ix,o⟩ := mem_sdiff.mp hi
    have ib := disjoint_left.mp sep ix
    simp only [mem_insert,mem_singleton] at o
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_nb.mpr ⟨g.sub ix,by grind,g.cl x (ax hx) i ix⟩,?_⟩,?_⟩ <;>
      simp only [mem_insert,mem_singleton] <;> grind
  · intro i hi
    obtain ⟨ib,o⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨bs ib,o⟩,?_⟩
    simp only [mem_insert,mem_singleton]; grind

#print axioms cross_lock
end Fan.TinyEight.Board
