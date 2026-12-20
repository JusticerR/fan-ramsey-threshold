import FourTen
import Bill

/-! A blue clique of order 18 in the sparse side of a 21–20 split.
Ten red isolates exhaust all ten endpoints of a five-edge matching. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y : Finset V}

theorem ten_bal17 (hs : Sym E) (hi : Irr E) (size : s.card = 41)
    (red : ¬ Has E s 5) (blue : ¬ Has (co E) s 10)
    (ys : Y ⊆ s) (cy : Y.card = 21)
    (iy : ∀ y ∈ Y, (nb E Y y).card < 5)
    (iz : ∀ z ∈ s \ Y, (nb E (s \ Y) z).card < 5)
    (xs : X ⊆ s \ Y) (cx : X.card = 18)
    (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) : False := by
  let Z := s \ Y
  let A := Z \ X
  let I := X \ A.biUnion (nb E X)
  have zs : Z ⊆ s := sdiff_subset
  have az : A ⊆ Z := sdiff_subset
  have cz : Z.card = 20 := by unfold Z; rw [card_sdiff_of_subset ys,size,cy]
  have ca : A.card = 2 := by unfold A; rw [card_sdiff_of_subset xs,cx]; change Z.card - 18 = 2; omega
  have ci : 10 ≤ I.card := by
    have b : (A.biUnion (nb E X)).card ≤ A.card * 4 := by
      refine le_trans card_biUnion_le ?_
      rw [← sum_const_nat (s:=A) (m:=4) (f:=fun _ => 4) (by intros; rfl)]
      exact sum_le_sum (fun a ha => le_trans (card_le_card (nb_mono E xs a))
        (Nat.le_of_lt_succ (iz a (az ha))))
    have := le_card_sdiff (A.biUnion (nb E X)) X
    unfold I
    omega
  have iZ : I ⊆ Z := Subset.trans sdiff_subset xs
  have iso (a) (ha : a ∈ I) (b) (hb : b ∈ Z) : ¬ E a b := by
    obtain ⟨ha,off⟩ := mem_sdiff.mp ha
    intro e
    by_cases bx : b ∈ X
    · exact cl a ha b bx e
    exact off (mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hb,bx⟩,mem_nb.mpr ⟨ha,hs e⟩⟩)
  have mat := Witness.exists_match hs hi (by decide : 2 ≤ 5) (by decide) (by decide)
    blue ys (by omega) iy
  obtain ⟨T,ty,ct,mt⟩ := Witness.pack mat
  have missing (z) (hz : z ∈ Z) : 1 ≤ (nb (co E) T z).card :=
    (Witness.at_least_one red (zs hz) (Subset.trans ty ys) mt).resolve_right
      (fun h => (mem_sdiff.mp hz).2 (ty h))
  have sm (t) (ht : t ∈ T) :
      (nb (co E) Z t).card + 19 * (nb (co E) I t).card ≤ 20 := by
    have out : t ∉ Z := fun h => (mem_sdiff.mp h).2 (ty ht)
    have part := TenCase.near_clique hs (by decide) blue zs cz iz iZ iso
      (mem_sdiff.mpr ⟨ys (ty ht),out⟩)
    have c := Witness.loss (E:=E) out
    rcases part with p|p
    · have nil : nb (co E) I t = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi,_,ne⟩ := mem_nb.mp hi
        exact ne (mem_nb.mp (p hi)).2
      rw [nil,card_empty]
      omega
    have b := card_le_card (nb_mono (co E) iZ t)
    omega
  have lowZ := Witness.bill_lower Z Z (fun z => (nb (co E) T z).card)
    (Subset.refl _) missing
  have lowI := Witness.bill_lower I I (fun z => (nb (co E) T z).card)
    (Subset.refl _) (fun z hz => missing _ (iZ hz))
  have cs : Sym (co E) := fun _ _ h => ⟨h.1.symm,fun e => h.2 (hs e)⟩
  rw [degree_switch cs] at lowZ lowI
  have high : (∑ t ∈ T, ((nb (co E) Z t).card + 19 * (nb (co E) I t).card))
      ≤ T.card * 20 := by
    rw [← sum_const_nat (s:=T) (m:=20) (f:=fun _ => 20) (by intros; rfl)]
    exact sum_le_sum sm
  have dist (R : Finset V) : (∑ t ∈ R, 19 * (nb (co E) I t).card) =
      19 * (∑ t ∈ R, (nb (co E) I t).card) := by
    induction R using Finset.induction_on with
    | empty => simp
    | insert a R h ih =>
      rw [sum_insert h,sum_insert h,ih,Nat.mul_add]
  rw [sum_add_distrib,dist] at high
  omega

#print axioms ten_bal17
end Fan
