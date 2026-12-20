import TinyFloorEnd
import N25NoRed7
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z I A B P Q M : Finset V}
  {x y z : V}
namespace TinyEight

structure Board (E : V → V → Prop) (s X : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 25
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 6
  deg : ∀ v ∈ s, 11 ≤ (nb E s v).card
  sub : X ⊆ s
  card : X.card = 8
  cl : ∀ v ∈ X, ∀ w ∈ X, ¬ E v w
  no : Sev.NoSide E s 13

  twelve : ∀ Z ⊆ s, Z.card = 12 → ∀ I ⊆ Z, 4 ≤ I.card →
    (∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) →
    (∀ y ∈ s \ Z, I ⊆ nb E Z y ∨ 11 ≤ (nb E Z y).card) → False

namespace Board
variable (g : Board E s X)
include g


theorem cross (px : P ⊆ X) (qt : Q ⊆ s \ X)
    (off : ∀ a ∈ A, ∀ b ∈ Q, ¬ E a b)
    (ap : A ⊆ P) {m r : ℕ} (r1 : 1 ≤ r) (pq : 2*r+m ≤ P.card)
    (ac : m ≤ A.card) (qc : m ≤ Q.card)
    (ps : P ⊆ M) (qs : Q ⊆ M) : Mat (co E) M (r+m) := by
  apply blue_mixed_match (m:=1) qs ps
    (disjoint_left.mpr (fun _ h j => (mem_sdiff.mp (qt h)).2 (px j))) r1 pq _ qc
  · intro v hv
    apply le_trans ac
    apply card_le_card
    exact fun a ha => mem_nb.mpr ⟨ap ha,fun e => (mem_sdiff.mp (qt hv)).2 (e.symm ▸ px (ap ha)),
      fun e => off a ha v hv (g.sym e)⟩
  intro v hv
  have nil : nb E P v = ∅ := eq_empty_of_forall_notMem fun w hw =>
    g.cl v (px hv) w (px (mem_nb.mp hw).1) (mem_nb.mp hw).2
  simp [nil]

theorem four (ax : A ⊆ X) (bt : B ⊆ s \ X)
    (off : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b)
    (ca : 4 ≤ A.card) (cb : 4 ≤ B.card) :
    ∀ a ∈ B, ∀ b ∈ B, a ≠ b → E a b := by
  intro u hu v hv ne
  by_contra bad
  obtain ⟨F,fb,cf⟩ := exists_subset_card_eq (show 2 ≤ (B \ {u,v}).card by
    have := NineCeiling.del2 hu hv ne; omega)
  let W := F ∪ {u,v}
  have wb : W ⊆ B := union_subset (Subset.trans fb sdiff_subset)
    (insert_subset hu (singleton_subset_iff.mpr hv))
  have wc : W.card = 4 := by
    unfold W
    rw [card_union_of_disjoint (disjoint_left.mpr (fun _ h => (mem_sdiff.mp (fb h)).2)),
      card_insert_of_notMem (by simp [ne]),card_singleton,cf]
  let Z := X ∪ W
  have wt := Subset.trans wb bt
  have sep : Disjoint X W := disjoint_left.mpr fun _ h j => (mem_sdiff.mp (wt j)).2 h
  have zs : Z ⊆ s := union_subset g.sub (Subset.trans wt sdiff_subset)
  have cz : Z.card = 12 := by unfold Z; rw [card_union_of_disjoint sep,g.card,wc]
  have az : A ⊆ Z := Subset.trans ax subset_union_left
  have iso (i) (hi : i ∈ A) (j) (hj : j ∈ Z) : ¬ E i j := by
    rcases mem_union.mp hj with h|h
    · exact g.cl i (ax hi) j h
    exact off i hi j (wb h)
  apply g.twelve Z zs cz A az ca iso
  intro y hy
  by_cases t : A ⊆ nb E Z y
  · exact Or.inl t
  right
  obtain ⟨i,hi,ni⟩ := not_subset.mp t
  obtain ⟨ys,ny⟩ := mem_sdiff.mp hy
  by_contra lo
  obtain ⟨j,jh,ji⟩ := exists_mem_ne (show 1 < (Z \ nb E Z y).card by
    have := le_card_sdiff (nb E Z y) Z; omega) i
  obtain ⟨jz,nj⟩ := mem_sdiff.mp jh
  have iy : co E i y := ⟨fun e => ny (e ▸ az hi),fun e => ni (mem_nb.mpr ⟨az hi,g.sym e⟩)⟩
  have yj : co E y j := ⟨fun e => ny (e.symm ▸ jz),fun e => nj (mem_nb.mpr ⟨jz,e⟩)⟩
  have mat : Mat (co E) (Z \ {i,j}) 5 := by
    have xc := g.card
    rcases mem_union.mp jz with jx|jw
    · have wp : W ⊆ Z \ {i,j} := by
        intro w h
        have ia := ax hi
        have nw := disjoint_right.mp sep h
        exact mem_sdiff.mpr ⟨mem_union_right _ h,by simp only [mem_insert,mem_singleton]; grind⟩
      have wu : u ∈ W := by simp [W]
      have wv : v ∈ W := by simp [W]
      refine ⟨u,wp wu,v,wp wv,ne,⟨ne,bad⟩,?_⟩
      apply g.cross (A:=A \ {i,j}) (P:=X \ {i,j}) (Q:=F) (r:=2) (m:=2) sdiff_subset
        (Subset.trans fb (Subset.trans sdiff_subset bt))
        (fun a ha b hb => off a (mem_sdiff.mp ha).1 b (mem_sdiff.mp (fb hb)).1)
        (sdiff_subset_sdiff ax (Subset.refl _)) (by decide)
        (by have := NineCeiling.del2 (ax hi) jx ji.symm; omega) _ cf.ge
      · intro w h
        have nw := disjoint_left.mp sep (mem_sdiff.mp h).1
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩,
          by simp only [mem_insert,mem_singleton]; grind⟩
      · exact fun _ h => mem_sdiff.mpr ⟨wp (mem_union_left _ h),(mem_sdiff.mp (fb h)).2⟩
      have := le_card_sdiff ({i,j} : Finset V) A
      have q : ({i,j} : Finset V).card ≤ 2 := card_le_two
      omega
    · apply g.cross (A:=A.erase i) (P:=X.erase i) (Q:=W.erase j)
        (r:=2) (m:=3) (erase_subset _ _) (Subset.trans (erase_subset _ _) wt)
        (fun a ha b hb => off a (mem_erase.mp ha).2 b (wb (mem_erase.mp hb).2))
        (fun a ha => mem_erase.mpr ⟨(mem_erase.mp ha).1,ax (mem_erase.mp ha).2⟩)
        (by decide) (by rw [card_erase_of_mem (ax hi)]; omega)
        (by rw [card_erase_of_mem hi]; omega) (by rw [card_erase_of_mem jw]; omega)
      · intro w h
        obtain ⟨wi,wx⟩ := mem_erase.mp h
        have nj := disjoint_right.mp sep jw
        exact mem_sdiff.mpr ⟨mem_union_left _ wx,by simp only [mem_insert,mem_singleton]; grind⟩
      intro w h
      obtain ⟨wj,wh⟩ := mem_erase.mp h
      have nw := disjoint_right.mp sep wh
      have ix := ax hi
      exact mem_sdiff.mpr ⟨mem_union_right _ wh,by simp only [mem_insert,mem_singleton]; grind⟩
  apply g.blue
  refine ⟨i,zs (az hi),y,mem_nb.mpr ⟨ys,iy⟩,j,mem_nb.mpr ⟨zs jz,ji.symm,iso _ hi _ jz⟩,
    yj.1,yj,mat_mono mat ?_⟩
  intro w hw
  obtain ⟨wz,nw⟩ := mem_sdiff.mp hw
  have wy : w ≠ y := fun e => ny (e ▸ wz)
  simp only [mem_insert,mem_singleton] at nw
  exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨zs wz,by grind,iso _ hi _ wz⟩,
    by simp only [mem_insert,mem_singleton]; grind⟩
