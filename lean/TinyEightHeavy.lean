import DeepPentPath
import TinyEightFew
import TinyLocked
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X H L A B : Finset V}
  {x y z : V}
namespace TinyEight.Board
variable (g : Board E s X)
include g

/-- If every vertex with five neighbours in X has at most three
    internal neighbours, the same holds at larger degrees. -/
theorem six (ht : H ⊆ s \ X) (high : ∀ v ∈ H, 5 ≤ (nb E X v).card)
    (other : ∀ v ∈ s \ X, v ∉ H → (nb E X v).card ≤ 3)
    (five' : ∀ a ∈ H, (nb E X a).card = 5 → (nb E H a).card < 4)
    (hz : z ∈ H) (p : 6 ≤ (nb E X z).card) : (nb E H z).card < 4 := by
  by_contra bad
  have zt := ht hz
  have sep : Disjoint (nb E X z) (nb E H z) :=
    disjoint_left.mpr fun _ h j => (mem_sdiff.mp (ht (mem_nb.mp j).1)).2 (mem_nb.mp h).1
  obtain ⟨A,ap,B,bq,off,sz⟩ := absent_cross (nb_mono E g.sub z)
      (nb_mono E (Subset.trans ht sdiff_subset) z) sep (m:=4)
      (fun m => g.red ⟨z,(mem_sdiff.mp zt).1,m⟩)
  have ax := Subset.trans ap (nb_sub E X z)
  have bh := Subset.trans bq (nb_sub E H z)
  have bt := Subset.trans bh ht
  have ac := card_le_card ap
  have bc := card_le_card bq
  have sub (b) (hb : b ∈ B) : nb E X b ⊆ X \ A := by
    intro i h
    exact mem_sdiff.mpr ⟨(mem_nb.mp h).1,fun u => off _ u b hb (g.sym (mem_nb.mp h).2)⟩
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have t := card_le_card (sub b hb)
  rw [card_sdiff_of_subset ax,g.card] at t
  have low := high b (bh hb)
  have ca : A.card = 3 := by omega
  have cb : 4 ≤ B.card := by omega
  have ec : (X \ A).card = 5 := by rw [card_sdiff_of_subset ax,g.card,ca]
  have full (u) (hu : u ∈ B) : nb E X u = X \ A :=
    eq_of_subset_of_card_le (sub u hu) (by rw [ec]; exact high u (bh hu))
  have m1 : Mat (co E) B 1 := by
    by_contra no
    have zn : z ∉ B := fun h => g.irr z (mem_nb.mp (bq h)).2
    have s1 : insert z (B.erase b) ⊆ nb E H b := by
      apply insert_subset (mem_nb.mpr ⟨hz,g.sym (mem_nb.mp (bq hb)).2⟩)
      intro i h
      obtain ⟨ne,h⟩ := mem_erase.mp h
      exact mem_nb.mpr ⟨bh h,Classical.byContradiction fun u =>
        no ⟨b,hb,i,h,ne.symm,⟨ne.symm,u⟩,trivial⟩⟩
    have r := card_le_card s1
    rw [card_insert_of_notMem (by simp [zn]),card_erase_of_mem hb] at r
    have := five' b (bh hb) (by rw [full b hb,ec])
    omega
  let R := nb E X z \ A
  have rc : R.card = 3 := by unfold R; rw [card_sdiff_of_subset ap]; omega
  have rx : R ⊆ X := Subset.trans sdiff_subset (nb_sub _ _ _)
  have rp : R ⊆ nb E s z := Subset.trans sdiff_subset (nb_mono E g.sub z)
  have bs := Subset.trans bq (nb_mono E (Subset.trans ht sdiff_subset) z)
  have match3 (D : Finset V) (db : D ⊆ B) (dc : 3 ≤ D.card) :
      Mat E (R ∪ D) 3 := by
    apply Deep.complete_match (P:=D) (Q:=R) subset_union_right subset_union_left
      (disjoint_left.mpr (fun _ h j => (mem_sdiff.mp (bt (db h))).2 (rx j))) dc rc.ge
    intro u hu v hv
    have r : v ∈ nb E X u := by
      rw [full u (db hu)]
      exact mem_sdiff.mpr ⟨rx hv,(mem_sdiff.mp hv).2⟩
    exact (mem_nb.mp r).2
  suffices many : 5 ≤ B.card by
    by_cases cl : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → co E u v
    · exact g.blue (rectangle_fan (r:=3) (l:=1) (k:=2) g.sym g.sub g.cl ax bt off
        (Uniform.clique_matching (by omega) cl) (by decide) (by rw [g.card]) (by omega) many)
    push Not at cl
    obtain ⟨u,hu,v,hv,ne,k⟩ := cl
    have uv : E u v := Classical.byContradiction fun e => k ⟨ne,e⟩
    let D := B \ {u,v}
    have dc : 3 ≤ D.card := by have := NineCeiling.del2 hu hv ne; unfold D; omega
    apply g.red
    refine ⟨z,(mem_sdiff.mp zt).1,u,bs hu,v,bs hv,ne,uv,
      mat_mono (match3 D sdiff_subset dc) ?_⟩
    intro i h
    rcases mem_union.mp h with r|r
    · have iX := rx r
      have ux := (mem_sdiff.mp (bt hu)).2
      have vx := (mem_sdiff.mp (bt hv)).2
      exact mem_sdiff.mpr ⟨rp r,by simp only [mem_insert,mem_singleton]; grind⟩
    exact mem_sdiff.mpr ⟨bs (mem_sdiff.mp r).1,(mem_sdiff.mp r).2⟩
  by_contra sm
  have eq := eq_of_subset_of_card_le bq (by omega)
  have d := g.deg z (mem_sdiff.mp zt).1
  have out := outside_count E s X z
  obtain ⟨v,hv,vb⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (nb E (s \ X) z).card by omega)
  obtain ⟨vt,zv⟩ := mem_nb.mp hv
  have nv : v ∉ H := fun h => vb (eq.symm ▸ mem_nb.mpr ⟨h,zv⟩)
  have ve := g.cross_lock ax bt ca cb off m1 vt vb (other v vt nv)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have va : E v a := (mem_nb.mp (show a ∈ nb E X v by rw [ve]; exact ha)).2
  have vX := (mem_sdiff.mp vt).2
  have aX := ax ha
  apply g.red
  refine ⟨z,(mem_sdiff.mp zt).1,v,mem_nb.mpr ⟨(mem_sdiff.mp vt).1,zv⟩,a,nb_mono E g.sub _ (ap ha),
    fun e => vX (e.symm ▸ aX),va,mat_mono (match3 B (Subset.refl _) (by omega)) ?_⟩
  intro i h
  rcases mem_union.mp h with r|r
  · have iX := rx r
    have n := (mem_sdiff.mp r).2
    exact mem_sdiff.mpr ⟨rp r,by simp only [mem_insert,mem_singleton]; grind⟩
  have iX := (mem_sdiff.mp (bt r)).2
  exact mem_sdiff.mpr ⟨bs r,by simp only [mem_insert,mem_singleton]; grind⟩

#print axioms six
end TinyEight.Board
end Fan
