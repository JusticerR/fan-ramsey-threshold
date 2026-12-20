import DeepPentPath

namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s W T R : Finset V}

private theorem fourteen_three (hs : Sym E) (rc : R.card = 14) (red : ¬ Has E R 5) :
    Mat (co E) R 3 := by
  by_contra h
  obtain ⟨k,hk,mk,no⟩ := LocalDegree.getMax h
  obtain ⟨u,hu,cu,mu⟩ := LocalDegree.unused mk
  have cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b :=
    fun _ ha _ hb hne => LocalDegree.red hu mu no ha hb hne
  have sm : u.card < 11 := by
    by_contra bad
    exact red (Uniform.clique_fan hu (by omega) cl)
  obtain ⟨v,hv,cv,f⟩ := Uniform.selected hu (card_pos.mp (by omega)) mu no
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < v.card by omega)
  obtain ⟨r,hr,pr⟩ := f p hp
  have pn := (mem_sdiff.mp (hv hp)).2
  have pup := (mem_sdiff.mp (hv hp)).1
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (u.erase r).card by
    rw [card_erase_of_mem hr]; omega)
  obtain ⟨xr,xu⟩ := mem_erase.mp hx
  obtain ⟨yr,yu⟩ := mem_erase.mp hy
  have py : p ≠ y := fun e => pn (e ▸ yu)
  apply red
  refine ⟨x,hu xu,p,mem_nb.mpr ⟨pup,hs (pr x xu xr)⟩,y,mem_nb.mpr ⟨hu yu,cl x xu y yu xy⟩,
    py,pr y yu yr,?_⟩
  have sub : u \ {x,y} ⊆ nb E R x \ {p,y} := by
    intro a ha
    obtain ⟨au,ne⟩ := mem_sdiff.mp ha
    simp only [mem_insert,mem_singleton,not_or] at ne
    have ap : a ≠ p := fun e => pn (e ▸ au)
    exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨hu au,cl _ xu _ au (Ne.symm ne.1)⟩,by simp [ap,ne.2]⟩
  apply mat_mono _ sub
  apply Uniform.clique_matching
  · have := le_card_sdiff ({x,y} : Finset V) u
    have c : ({x,y} : Finset V).card ≤ 2 := card_le_two
    change 8 ≤ (u \ {x,y}).card
    omega
  exact fun _ ha _ hb => cl _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hb).1

theorem no_twins (hs : Sym E) (hi : Irr E) (size : s.card = 41) (red : ¬ Has E s 5)
    (blue : ¬ Has (co E) s 10) (ws : W ⊆ s) (cw : W.card = 8)
    (ts : T ⊆ s) (ct : T.card = 19) (all : ∀ w ∈ W, nb E s w = T) : False := by
  have sub : W ⊆ s \ T := by
    intro w hw
    refine mem_sdiff.mpr ⟨ws hw,?_⟩
    rw [← all w hw]
    exact fun h => hi w (mem_nb.mp h).2
  let R := (s \ T) \ W
  have rc : R.card = 14 := by
    unfold R
    rw [card_sdiff_of_subset sub, card_sdiff_of_subset ts, size, ct, cw]
  have rs : R ⊆ s := Subset.trans sdiff_subset sdiff_subset
  have mt := fourteen_three hs rc (fun h => red (has_mono h rs))
  obtain ⟨P,ps,pc,mp⟩ := Witness.pack mt
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < W.card by omega)
  have edge (w) (hw : w ∈ W) (a) (ha : a ∈ s \ T) (ne : w ≠ a) : co E w a := by
    refine ⟨ne,fun h => (mem_sdiff.mp ha).2 ?_⟩
    rw [← all w hw]
    exact mem_nb.mpr ⟨(mem_sdiff.mp ha).1,h⟩
  have wa : W.erase z ⊆ nb (co E) s z := by
    intro a ha
    obtain ⟨ne,hw⟩ := mem_erase.mp ha
    exact mem_nb.mpr ⟨ws hw,edge z hz a (sub hw) ne.symm⟩
  have ra : R ⊆ nb (co E) s z := by
    intro a ha
    obtain ⟨h,na⟩ := mem_sdiff.mp ha
    exact mem_nb.mpr ⟨(mem_sdiff.mp h).1,edge z hz a h (fun e => na (e ▸ hz))⟩
  have sp : Disjoint (W.erase z) (R \ P) := by
    exact disjoint_left.mpr fun _ ha hb =>
      (mem_sdiff.mp (mem_sdiff.mp hb).1).2 (mem_erase.mp ha).2
  have rest : Mat (co E) (W.erase z ∪ (R \ P)) 7 := by
    apply Deep.complete_match subset_union_left subset_union_right sp
    · rw [card_erase_of_mem hz]; omega
    · rw [card_sdiff_of_subset ps]; omega
    intro w hw a ha
    exact edge w (mem_erase.mp hw).2 a (mem_sdiff.mp (mem_sdiff.mp ha).1).1
      (fun e => disjoint_left.mp sp hw (e.symm ▸ ha))
  have sep : Disjoint P (W.erase z ∪ (R \ P)) := by
    apply disjoint_left.mpr
    intro a ap h
    rcases mem_union.mp h with h|h
    · exact (mem_sdiff.mp (ps ap)).2 (mem_erase.mp h).2
    exact (mem_sdiff.mp h).2 ap
  exact blue ⟨z,ws hz,Witness.join mp rest (Subset.trans ps ra)
    (union_subset wa (Subset.trans sdiff_subset ra)) sep⟩

#print axioms no_twins
end Fan
