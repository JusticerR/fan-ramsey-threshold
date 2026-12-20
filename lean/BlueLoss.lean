import ActiveBound

/-!
A vertex in a large almost-blue set cannot have too many blue neighbours
which themselves have many blue neighbours in the set. First pair the
outside vertices into the set, then complete the matching inside it.
-/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y W P Q : Finset V}
  {m n k r : ℕ}

/-- Match k external vertices into Q and complete r more pairs inside Q. -/
theorem blue_mixed_match (sp : P ⊆ s) (sq : Q ⊆ s) (sep : Disjoint P Q)
    (rm : m ≤ r) (qc : 2*r+k ≤ Q.card)
    (hd : ∀ x ∈ Q, (nb E Q x).card < m)
    (pc : k ≤ P.card) (out : ∀ x ∈ P, k ≤ (nb (co E) Q x).card) :
    Mat (co E) s (r+k) := by
  induction k generalizing P Q s with
  | zero => exact mat_mono (blue_match_general rm (by omega) hd) sq
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) (out x hx))
    obtain ⟨hy,e⟩ := mem_nb.mp hy
    have diff (a) (ha : a ∈ P) (b) (hb : b ∈ Q) : a ≠ b := by
      rintro rfl
      exact disjoint_left.mp sep ha hb
    refine ⟨x,sp hx,y,sq hy,e.1,e,?_⟩
    apply ih (P := P.erase x) (Q := Q.erase y)
    · intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      exact mem_sdiff.mpr ⟨sp hz,by simpa using And.intro ne (diff z hz y hy)⟩
    · intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      exact mem_sdiff.mpr ⟨sq hz,by simpa using And.intro (diff x hx z hz).symm ne⟩
    · exact Disjoint.mono (erase_subset _ _) (erase_subset _ _) sep
    · rw [card_erase_of_mem hy]; omega
    · intro z hz
      exact lt_of_le_of_lt (card_le_card (nb_mono E (erase_subset _ _) z))
        (hd z (mem_erase.mp hz).2)
    · rw [card_erase_of_mem hx]; omega
    · intro z hz
      have b := out z (mem_erase.mp hz).2
      have cut : nb (co E) Q z ⊆ insert y (nb (co E) (Q.erase y) z) := by
        intro w hw
        obtain ⟨hw,e'⟩ := mem_nb.mp hw
        by_cases q : w = y
        · exact mem_insert.mpr (Or.inl q)
        · exact mem_insert.mpr (Or.inr (mem_nb.mpr ⟨mem_erase.mpr ⟨q,hw⟩,e'⟩))
      have a := le_trans (card_le_card cut) (card_insert_le y _)
      omega

theorem colour_balance (E : V → V → Prop) {y : V} (hy : y ∈ Y) :
    Y.card ≤ (nb (co E) Y y).card + (nb E Y y).card + 1 := by
  have sub : Y.erase y ⊆ nb (co E) Y y ∪ nb E Y y := by
    intro z hz
    obtain ⟨ne,hz⟩ := mem_erase.mp hz
    by_cases e : E y z
    · exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hz,e⟩))
    · exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hz,ne.symm,e⟩))
  have b := le_trans (card_le_card sub) (card_union_le _ _)
  rw [card_erase_of_mem hy] at b
  omega

/-- The sufficient outside degree can depend on y and the excess size of Y. -/
theorem blue_loss_variable (hn : 2*m ≤ n) (blue : ¬ Has (co E) s n)
    (sub : Y ⊆ s) (big : 2*n ≤ Y.card)
    (hd : ∀ y ∈ Y, (nb E Y y).card < m) (ws : W ⊆ s \ Y)
    (y : V) (hy : y ∈ Y)
    (gw : ∀ x ∈ nb (co E) W y, (nb E Y y).card + 1 +
      (2*n+1+(nb E Y y).card-Y.card) ≤ (nb (co E) Y x).card) :
    (nb (co E) W y).card + Y.card ≤ (nb E Y y).card + 2*n := by
  let k := 2*n+1+(nb E Y y).card-Y.card
  have d := hd y hy
  have need : k ≤ (nb E Y y).card + 1 := by unfold k; omega
  have c := colour_balance E hy
  have spare : m ≤ n-k := by omega
  by_contra bad
  have pc : k ≤ (nb (co E) W y).card := by unfold k; omega
  have qc : 2*(n-k)+k ≤ (nb (co E) Y y).card := by unfold k; omega
  have subW : W ⊆ s := Subset.trans ws sdiff_subset
  have sep : Disjoint (nb (co E) W y) (nb (co E) Y y) :=
    disjoint_left.mpr (fun _ hx hz => (mem_sdiff.mp (ws (mem_nb.mp hx).1)).2 (mem_nb.mp hz).1)
  have out (x) (hx : x ∈ nb (co E) W y) : k ≤ (nb (co E) (nb (co E) Y y) x).card := by
    have b := inter_est (nb_sub (co E) Y y) (nb_sub (co E) Y x)
    have eq : nb (co E) (nb (co E) Y y) x = nb (co E) Y y ∩ nb (co E) Y x := by
      ext w
      simp only [mem_nb,mem_inter]
      grind
    rw [eq]
    have h := gw x hx
    unfold k; omega
  have small (x) (hx : x ∈ nb (co E) Y y) : (nb E (nb (co E) Y y) x).card < m :=
    lt_of_le_of_lt (card_le_card (nb_mono E (nb_sub (co E) Y y) x)) (hd x (mem_nb.mp hx).1)
  have h := blue_mixed_match (nb_mono (co E) subW y) (nb_mono (co E) sub y)
    sep spare qc small pc out
  rw [Nat.sub_add_cancel (by omega : k ≤ n)] at h
  exact blue ⟨y,sub hy,h⟩

/-- A uniform bound, retaining the extra saving when Y is larger than 2n+1. -/
theorem blue_loss_strong (hs : Sym E) (hi : Irr E)
    (hn : 2*m ≤ n) (blue : ¬ Has (co E) s n)
    (sub : Y ⊆ s) (big : 2*n+1 ≤ Y.card)
    (hd : ∀ y ∈ Y, (nb E Y y).card < m) (ws : W ⊆ s \ Y)
    (gw : ∀ x ∈ W, 2*m ≤ (nb (co E) Y x).card)
    (y : V) (hy : y ∈ Y) :
    (nb (co E) W y).card + Y.card ≤ (nb E Y y).card + 2*n := by
  apply blue_loss_variable hn blue sub (by omega) hd ws y hy
  intro x hx
  obtain ⟨xw,yx⟩ := mem_nb.mp hx
  have xy : ¬ E x y := fun h => yx.2 (hs h)
  have xx := hi x
  have gx := gw x xw
  have dy := hd y hy
  omega

theorem blue_loss (hs : Sym E) (hi : Irr E)
    (hn : 2*m ≤ n) (blue : ¬ Has (co E) s n)
    (sub : Y ⊆ s) (big : 2*n+1 ≤ Y.card)
    (hd : ∀ y ∈ Y, (nb E Y y).card < m) (ws : W ⊆ s \ Y)
    (gw : ∀ x ∈ W, 2*m ≤ (nb (co E) Y x).card)
    (y : V) (hy : y ∈ Y) :
    (nb (co E) W y).card + 1 ≤ (nb E Y y).card := by
  have c := blue_loss_strong hs hi hn blue sub big hd ws gw y hy
  omega

/-- A set of 2n vertices still bounds the external blue degree by the
internal red degree of the proposed centre. -/
theorem blue_loss_even (hn : 2*m ≤ n) (blue : ¬ Has (co E) s n)
    (sub : Y ⊆ s) (big : 2*n ≤ Y.card)
    (hd : ∀ y ∈ Y, (nb E Y y).card < m) (ws : W ⊆ s \ Y)
    (y : V) (hy : y ∈ Y)
    (gw : ∀ x ∈ W, 2*(nb E Y y).card+2 ≤ (nb (co E) Y x).card) :
    (nb (co E) W y).card ≤ (nb E Y y).card := by
  have ins (x) (hx : x ∈ nb (co E) W y) : (nb E Y y).card + 1 +
      (2*n+1+(nb E Y y).card-Y.card) ≤ (nb (co E) Y x).card := by
    have hx' := gw x (mem_nb.mp hx).1
    omega
  have l := blue_loss_variable hn blue sub big hd ws y hy ins
  omega

#print axioms blue_loss_even
#print axioms blue_loss_variable
#print axioms blue_loss_strong
#print axioms blue_loss
end Fan
