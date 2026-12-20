import TinyFiveClique
import TinyEightBig
import N25Twelve
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z I A B P Q M L : Finset V}
  {x y z : V}
namespace TinyEight.Board
variable (g : Board E s X)
include g
theorem pack_extra {D Q : Finset V} {k : ℕ}
    (ds : Q ⊆ D) (qx : Q ⊆ X) (c : 2+k ≤ Q.card)
    (mt : Mat (fun v w => v ∉ X ∧ co E v w) D k) : Mat (co E) D (1+k) := by
  induction k generalizing D Q with
  | zero =>
    exact mat_mono (Uniform.clique_matching (m:=1) c
      (fun a ha b hb ne => ⟨ne,g.cl a (qx ha) b (qx hb)⟩)) ds
  | succ k ih =>
    obtain ⟨a,ha,b,hb,ne,⟨ax,e⟩,m⟩ := mt
    have sub : Q.erase b ⊆ D \ {a,b} := by
      intro v hv
      obtain ⟨ne,hv⟩ := mem_erase.mp hv
      have va : v ≠ a := fun h => ax (h ▸ qx hv)
      exact mem_sdiff.mpr ⟨ds hv,by simp [va,ne]⟩
    have f := card_le_card (show Q ⊆ insert b (Q.erase b) by
      intro v hv; by_cases h : v = b <;> simp [h,hv])
    have := card_insert_le b (Q.erase b)
    exact ⟨a,ha,b,hb,ne,e,ih sub (Subset.trans (erase_subset _ _) qx) (by omega) m⟩


theorem few_aux (ls : L ⊆ s \ X) (nt : ∀ i ∈ L, (nb E X i).card ≤ 3)
    (hx : x ∈ X)
    (ban : ∀ {A B : Finset V}, A ⊆ X → B ⊆ s \ X → A.card = 5 → B.card = 5 →
      (∀ b ∈ B, nb E X b = X \ A) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → E a b) → False) :
    (nb (co E) L x).card ≤ 4 := by
  by_contra bad
  obtain ⟨B,bn,bc⟩ := exists_subset_card_eq (show 5 ≤ (nb (co E) L x).card by omega)
  let Q := X.erase x
  have qc : Q.card = 7 := by unfold Q; rw [card_erase_of_mem hx,g.card]
  have bl := Subset.trans bn (nb_sub _ _ _)
  have bt := Subset.trans bl ls
  have bs : B ⊆ nb (co E) s x := Subset.trans bn (nb_mono _ (Subset.trans ls sdiff_subset) x)
  have qs : Q ⊆ nb (co E) s x := by
    intro v hv
    obtain ⟨ne,h⟩ := mem_erase.mp hv
    exact mem_nb.mpr ⟨g.sub h,ne.symm,g.cl x hx v h⟩
  have sep : Disjoint B Q := disjoint_left.mpr fun _ h j =>
    (mem_sdiff.mp (bt h)).2 (mem_erase.mp j).2
  apply g.blue
  refine ⟨x,g.sub hx,g.pack_extra qs (erase_subset _ _) (by omega : 2+5 ≤ Q.card) ?_⟩
  apply cross_match bs qs sep
  intro C cc D dd nil
  have c := card_le_card cc
  have d := card_le_card dd
  by_contra fail
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < C.card by omega)
  have sub (v) (hv : v ∈ C) : D ⊆ nb E X v := by
    intro i h
    have ix := (mem_erase.mp (dd h)).2
    have nv := (mem_sdiff.mp (bt (cc hv))).2
    exact mem_nb.mpr ⟨ix,Classical.byContradiction fun f =>
      nil v hv i h ⟨nv,fun e => nv (e.symm ▸ ix),f⟩⟩
  have r := le_trans (card_le_card (sub b hb)) (nt _ (bl (cc hb)))
  have eq : C = B := eq_of_subset_of_card_le cc (by omega)
  have adj (v) (hv : v ∈ B) : nb E X v = D :=
    (eq_of_subset_of_card_le (sub v (eq.symm ▸ hv)) (by have := nt v (bl hv); omega)).symm
  have dx : D ⊆ X := Subset.trans dd (erase_subset _ _)
  have xa : X \ (X \ D) = D := by
    ext v
    simp only [mem_sdiff]
    grind
  have ca : (X \ D).card = 5 := by rw [card_sdiff_of_subset dx,g.card]; omega
  apply ban sdiff_subset bt ca bc (fun i h => by rw [adj i h,xa])
  apply g.four (A:=X \ D) sdiff_subset bt _ (by omega) (by omega)
  intro a ha y hy e
  have p := mem_nb.mpr (show a ∈ X ∧ E y a from ⟨(mem_sdiff.mp ha).1,g.sym e⟩)
  rw [adj y hy] at p
  exact (mem_sdiff.mp ha).2 p
end TinyEight.Board

theorem eight_board (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (no : Sev.NoSide E s 13)
    (xs : X ⊆ s) (xc : X.card = 8) (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) :
    TinyEight.Board E s X := by
  refine ⟨hs,hi,size,red,blue,dg,xs,xc,cl,no,?_⟩
  intro Z zs cz I iz ci isol sp
  exact n25_twelve hs hi size red blue dg no zs cz iz ci isol sp

theorem eight_few (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (no : Sev.NoSide E s 13)
    (xs : X ⊆ s) (xc : X.card = 8) (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b)
    (ls : L ⊆ s \ X) (nt : ∀ i ∈ L, (nb E X i).card ≤ 3)
    (hx : x ∈ X) : (nb (co E) L x).card ≤ 4 := by
  have g := eight_board hs hi size red blue dg no xs xc cl
  exact g.few_aux ls nt hx (fun a b c d e f => g.five_clique a b c d e f)

#print axioms eight_few
end Fan
