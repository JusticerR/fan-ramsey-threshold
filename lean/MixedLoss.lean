import BlueLoss

/-! A mixed degree obstruction. The first external edge can use a vertex
with only one possible partner, provided all later choices have enough slack. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y W P Q : Finset V}
  {m n k : ℕ}

private theorem one_first (sp : P ⊆ s) (sq : Q ⊆ s) (sep : Disjoint P Q)
    (nk : m + k + 1 ≤ n) (qc : 2*n ≤ Q.card + k + 1)
    (hd : ∀ z ∈ Q, (nb E Q z).card < m)
    (pc : k+1 ≤ P.card) {x : V} (hx : x ∈ P)
    (first : 1 ≤ (nb (co E) Q x).card)
    (strong : ∀ w ∈ P, w ≠ x → k+1 ≤ (nb (co E) Q w).card) :
    Mat (co E) s n := by
  obtain ⟨z,hz⟩ := card_pos.mp first
  obtain ⟨zq,blue⟩ := mem_nb.mp hz
  have diff (p) (hp : p ∈ P) (q) (hq : q ∈ Q) : p ≠ q := by
    rintro rfl
    exact disjoint_left.mp sep hp hq
  have vp : P.erase x ⊆ s \ ({x,z} : Finset V) := by
    intro w hw
    obtain ⟨ne,hw⟩ := mem_erase.mp hw
    exact mem_sdiff.mpr ⟨sp hw,by simpa using And.intro ne (diff w hw z zq)⟩
  have vq : Q.erase z ⊆ s \ ({x,z} : Finset V) := by
    intro w hw
    obtain ⟨ne,hw⟩ := mem_erase.mp hw
    exact mem_sdiff.mpr ⟨sq hw,by simpa using And.intro (diff x hx w hw).symm ne⟩
  have cut := Disjoint.mono (erase_subset x P) (erase_subset z Q) sep
  have small (w) (hw : w ∈ Q.erase z) : (nb E (Q.erase z) w).card < m :=
    lt_of_le_of_lt (card_le_card (nb_mono E (erase_subset _ _) w))
      (hd w (mem_erase.mp hw).2)
  have later (w) (hw : w ∈ P.erase x) : k ≤ (nb (co E) (Q.erase z) w).card := by
    obtain ⟨ne,hw⟩ := mem_erase.mp hw
    have old := strong w hw ne
    have sub : nb (co E) Q w ⊆ insert z (nb (co E) (Q.erase z) w) := by
      intro u hu
      obtain ⟨uq,e⟩ := mem_nb.mp hu
      by_cases uz : u = z
      · exact mem_insert.mpr (.inl uz)
      · exact mem_insert.mpr (.inr (mem_nb.mpr ⟨mem_erase.mpr ⟨uz,uq⟩,e⟩))
    have b := le_trans (card_le_card sub) (card_insert_le z _)
    omega
  have done := blue_mixed_match vp vq cut (by omega : m ≤ n-k-1)
    (by rw [card_erase_of_mem zq]; omega : 2*(n-k-1)+k ≤ (Q.erase z).card)
    small (by rw [card_erase_of_mem hx]; omega) later
  rw [show n-k-1+k = n-1 by omega] at done
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),Mat]
  exact ⟨x,sp hx,z,sq zq,blue.1,blue,done⟩

/-- For k+1 external neighbours, one may fall below the large threshold.
If every external neighbour has at least one usable partner, then a
counterexample must have at least two falling below that threshold. -/
theorem mixed_loss (blue : ¬ Has (co E) s n)
    (sub : Y ⊆ s) (hd : ∀ y ∈ Y, (nb E Y y).card < m)
    (ws : W ⊆ s \ Y) (y : V) (hy : y ∈ Y)
    (nk : m+k+1 ≤ n) (yc : 2*n + (nb E Y y).card ≤ Y.card + k)
    (gw : ∀ x ∈ nb (co E) W y, (nb E Y y).card+2 ≤ (nb (co E) Y x).card)
    (count : k+1 ≤ (nb (co E) W y).card) :
    2 ≤ ((nb (co E) W y).filter
      (fun x => (nb (co E) Y x).card ≤ (nb E Y y).card+k+1)).card := by
  let P := nb (co E) W y
  let Q := nb (co E) Y y
  let small (x : V) := (nb (co E) Y x).card ≤ (nb E Y y).card + k + 1
  by_contra bad
  have weak : (P.filter small).card ≤ 1 := by
    change ¬ 2 ≤ (P.filter small).card at bad
    omega
  have choice : ∃ x ∈ P, ∀ w ∈ P, w ≠ x → ¬ small w := by
    by_cases e : ∃ x ∈ P, small x
    · obtain ⟨x,hx,sx⟩ := e
      refine ⟨x,hx,?_⟩
      intro w hw ne sw
      exact Nat.not_lt_of_ge weak
        (one_lt_card.mpr ⟨w,mem_filter.mpr ⟨hw,sw⟩,x,mem_filter.mpr ⟨hx,sx⟩,ne⟩)
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by unfold P; omega)
      exact ⟨x,hx,fun w hw _ sw => e ⟨w,hw,sw⟩⟩
  obtain ⟨x,hx,unique⟩ := choice
  have balance := colour_balance E hy
  have lower (w : V) :
      (nb (co E) Y w).card ≤ (nb (co E) Q w).card + (nb E Y y).card + 1 := by
    have c := inter_est (nb_sub (co E) Y y) (nb_sub (co E) Y w)
    have eq : nb (co E) Q w = nb (co E) Y y ∩ nb (co E) Y w := by
      ext u
      simp only [Q,mem_nb,mem_inter]
      grind
    rw [eq]
    omega
  have sp : P ⊆ nb (co E) s y :=
    nb_mono (co E) (Subset.trans ws sdiff_subset) y
  have sq : Q ⊆ nb (co E) s y := nb_mono (co E) sub y
  have sep : Disjoint P Q :=
    disjoint_left.mpr (fun _ hp hq => (mem_sdiff.mp (ws (mem_nb.mp hp).1)).2 (mem_nb.mp hq).1)
  have low (z) (hz : z ∈ Q) : (nb E Q z).card < m :=
    lt_of_le_of_lt (card_le_card (nb_mono E (nb_sub (co E) Y y) z)) (hd z (mem_nb.mp hz).1)
  have first : 1 ≤ (nb (co E) Q x).card := by
    have a := gw x hx
    have b := lower x
    omega
  have strong (w) (hw : w ∈ P) (ne : w ≠ x) : k+1 ≤ (nb (co E) Q w).card := by
    have a := unique w hw ne
    have b := lower w
    unfold small at a
    omega
  apply blue
  exact ⟨y,sub hy,one_first sp sq sep nk (by unfold Q; omega) low count hx first strong⟩

theorem mixed_even (hn : 2*m ≤ n) (blue : ¬ Has (co E) s n)
    (sub : Y ⊆ s) (big : 2*n ≤ Y.card)
    (hd : ∀ y ∈ Y, (nb E Y y).card < m)
    (ws : W ⊆ s \ Y) (y : V) (hy : y ∈ Y)
    (gw : ∀ x ∈ nb (co E) W y, (nb E Y y).card+2 ≤ (nb (co E) Y x).card)
    (count : (nb E Y y).card+1 ≤ (nb (co E) W y).card) :
    2 ≤ ((nb (co E) W y).filter
      (fun x => (nb (co E) Y x).card ≤ 2*(nb E Y y).card+1)).card := by
  have dy := hd y hy
  have h := mixed_loss (k := (nb E Y y).card) blue sub hd ws y hy
    (by omega) (by omega) gw count
  rw [show 2*(nb E Y y).card = (nb E Y y).card + (nb E Y y).card by omega]
  exact h

#print axioms mixed_loss
#print axioms mixed_even
end Fan
