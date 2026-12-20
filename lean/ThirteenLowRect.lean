import ThirteenLowFinish

namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z A B T Q P : Finset V} {y u z v w : V}

private theorem last_three (ps : P ⊆ s) (qs : Q ⊆ s) (sep : Disjoint P Q)
    (cp : 3 ≤ P.card) (h : ∀ x ∈ P, 2 ≤ (nb E Q x).card)
    (hw : w ∈ P) (fw : 3 ≤ (nb E Q w).card) : Mat E s 3 := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (P.erase w).card by
    have := card_erase_add_one hw; omega)
  obtain ⟨aw,ap⟩ := mem_erase.mp ha
  obtain ⟨bw,bp⟩ := mem_erase.mp hb
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (nb E Q a).card by have := h a ap; omega)
  obtain ⟨j,hj,ji⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset V).card < (nb E Q b).card by rw [card_singleton]; have := h b bp; omega)
  obtain ⟨k,hk,kij⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset V).card < (nb E Q w).card from lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨iq,ai⟩ := mem_nb.mp hi
  obtain ⟨jq,bj⟩ := mem_nb.mp hj
  obtain ⟨kq,wk⟩ := mem_nb.mp hk
  have ia := disjoint_left.mp sep ap
  have ib := disjoint_left.mp sep bp
  have iw := disjoint_left.mp sep hw
  have b' := ps bp
  have j' := qs jq
  have w' := ps hw
  have k' := qs kq
  simp only [mem_insert,mem_singleton] at ji kij
  refine ⟨a,ps ap,i,qs iq,by grind,ai,b,?_,j,?_,by grind,bj,w,?_,k,?_,by grind,wk,trivial⟩ <;>
    simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind

theorem four_four (hs : Sym E) (hi : Irr E) (size : s.card = 25) (red : ¬ Has E s 4)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (ys : Y ⊆ s) (cy : Y.card = 13)
    (low : ∀ y ∈ Y, (nb E Y y).card < 4)
    (hz : z ∈ s \ Y) (dz : (nb E Y z).card ≤ 6)
    (az : A ⊆ nb E Y z) (bz : B ⊆ nb E (s \ Y) z)
    (ca : 4 ≤ A.card) (cb : 4 ≤ B.card)
    (off : ∀ y ∈ A, ∀ p ∈ B, ¬ E y p) : False := by
  let Z := s \ Y
  have cz : Z.card = 12 := by unfold Z; rw [card_sdiff_of_subset ys,size,cy]
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint Y Z := disjoint_sdiff_self_right
  have bs : B ⊆ Z := Subset.trans bz (nb_sub _ _ _)
  have dense (w) (hw : w ∈ Y) : 8 ≤ (nb E Z w).card := by
    have := low w hw
    have := dg w (ys hw)
    have u := outside_count E s Y w
    unfold Z
    omega
  have full (y) (hy : y ∈ A) : nb E Z y = Z \ B ∧ (nb E Y y).card = 3 := by
    have sub : nb E Z y ⊆ Z \ B := by
      intro i hi
      exact mem_sdiff.mpr ⟨(mem_nb.mp hi).1,fun h => off y hy i h (mem_nb.mp hi).2⟩
    have c := card_le_card sub
    have yy := (mem_nb.mp (az hy)).1
    have d := dense y yy
    have a := dg y (ys yy)
    have b := low y yy
    have t : (nb E s y).card ≤ (nb E Z y).card + (nb E Y y).card := outside_count E s Y y
    have r := card_sdiff_add_card_eq_card bs
    exact ⟨eq_of_subset_of_card_le sub (by omega),by omega⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨yy,zy⟩ := mem_nb.mp (az hy)
  obtain ⟨ny,dy⟩ := full y hy
  have h := dense y yy
  have r := card_sdiff_add_card_eq_card bs
  have t : (nb E s z).card ≤ (nb E Z z).card + (nb E Y z).card := outside_count E s Y z
  have dz' := dg z (zs hz)
  obtain ⟨p,pz,pb⟩ := exists_mem_notMem_of_card_lt_card (show B.card < (nb E Z z).card by have hx := h; rw [ny] at hx; omega)
  obtain ⟨pz',zp⟩ := mem_nb.mp pz
  have py : p ∈ nb E Z y := by rw [ny]; exact mem_sdiff.mpr ⟨pz',pb⟩
  have zy' : z ∈ nb E Z y := mem_nb.mpr ⟨hz,hs zy⟩
  let Q := nb E Z y \ {z,p}
  have qz : Q ⊆ Z := Subset.trans sdiff_subset (nb_sub _ _ _)
  have cq : 6 ≤ Q.card := by
    have r' := le_card_sdiff ({z,p} : Finset V) (nb E Z y)
    have e : ({z,p} : Finset V).card ≤ 2 := card_le_two
    unfold Q
    omega
  have qs : Q ⊆ nb E s y \ {z,p} := sdiff_subset_sdiff (nb_mono _ zs _) (Subset.refl _)
  have ps : nb E Y y ⊆ nb E s y \ {z,p} := by
    intro u hu
    have hn := disjoint_left.mp sep (mem_nb.mp hu).1
    refine mem_sdiff.mpr ⟨nb_mono _ ys _ hu,?_⟩
    simp only [mem_insert,mem_singleton]; grind
  have small (w) (hw : w ∈ nb E Y y) : (nb E Q w).card < 3 := by
    by_contra! bad
    apply red
    refine ⟨y,ys yy,z,nb_mono _ zs _ zy',p,nb_mono _ zs _ py,fun e => hi z (e ▸ zp),zp,
      last_three ps qs (Disjoint.mono (nb_sub _ _ _) qz sep) (by omega) ?_ hw bad⟩
    intro u hu
    have a := dense u (mem_nb.mp hu).1
    have b := inter_est qz (nb_sub E Z u)
    have eq : nb E Q u = Q ∩ nb E Z u := by
      ext i
      simp only [mem_nb,mem_inter]
      grind
    rw [eq]
    omega
  have sub : nb E Y y ⊆ nb E Y z \ A := by
    intro w hw
    have wy := (mem_nb.mp hw).1
    have b := small w hw
    have wz : E z w := by
      by_contra n
      have q : Q ⊆ Z.erase z := by
        intro i hi'
        exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hi').2 (mem_insert.mpr (Or.inl e)),qz hi'⟩
      have b' : nb E Z w ⊆ Z.erase z := by
        intro i hi'
        obtain ⟨iz,wi⟩ := mem_nb.mp hi'
        refine mem_erase.mpr ⟨?_,iz⟩
        rintro rfl
        exact n (hs wi)
      have a := inter_est q b'
      have r' := card_erase_add_one hz
      have eq : nb E Q w = Q ∩ nb E Z w := by
        ext i
        simp only [mem_nb,mem_inter]
        grind
      have d := dense w wy
      change (Z.erase z).card + 1 = Z.card at r'
      rw [eq] at b
      omega
    refine mem_sdiff.mpr ⟨mem_nb.mpr ⟨wy,wz⟩,?_⟩
    intro aw
    have sub' : Q ⊆ nb E Q w := by
      intro i hi'
      have e : i ∈ nb E Z w := by rw [(full _ aw).1,← ny]; exact (mem_sdiff.mp hi').1
      exact mem_nb.mpr ⟨hi',(mem_nb.mp e).2⟩
    have := card_le_card sub'
    omega
  have := card_le_card sub
  have := card_sdiff_add_card_eq_card az
  omega

#print axioms four_four
end Fan
