import Sparse
import MinDeg
import Lower
import Blue

/-! The self-contained 49-vertex proof, with a matching lower bound at 48. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V} {n : ℕ}

def Forces (v m k : ℕ) : Prop :=
  ∀ E : Fin v → Fin v → Prop, Sym E → Irr E →
    Has E univ m ∨ Has (co E) univ k

/-- The two-colour fan Ramsey number equals v, expressed by its least-upper property. -/
def Exact (m k v : ℕ) : Prop :=
  Forces v m k ∧ ∀ w : ℕ, w < v → ¬ Forces w m k

theorem exact_of_upper (hu : Forces (4*n+1) 3 n) : Exact 3 n (4*n+1) := by
  refine ⟨hu, ?_⟩
  intro w hw h
  obtain ⟨R, hs, hi, hr, hb⟩ := lower (show w ≤ 4*n by omega)
  exact (h R hs hi).elim hr hb

theorem minimum_red (hs : Sym E) (hi : Irr E) (red : ¬ Has E s 3) (blue : ¬ Has (co E) s n)
    (hn : 4 ≤ n) (size : s.card = 4*n+1) (x : V) (hx : x ∈ s) :
    2*n ≤ (nb E s x).card + 2 := by
  have h : s.erase x ⊆ nb E s x ∪ nb (co E) s x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    by_cases e : E x y
    · exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hy,e⟩))
    · exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hy,Ne.symm hne,e⟩))
  have c := le_trans (card_le_card h) (card_union_le _ _)
  rw [card_erase_of_mem hx,size] at c
  by_contra bad
  have b : ¬ Mat (co E) (nb (co E) s x) n := fun m => blue ⟨x,hx,m⟩
  exact red (has_mono (force_red hs hi hn (by omega) b) (nb_sub (co E) s x))

theorem finish_blue (hs : Sym E) (hi : Irr E) (hn : 3 ≤ n)
    (sub : t ⊆ s) (big : 2*n+1 ≤ t.card) (hd : ∀ y ∈ t, (nb E t y).card ≤ 2)
    (isol : ∃ y ∈ t, (nb E t y).card = 0) : Has (co E) s n := by
  obtain ⟨y,hy,iso⟩ := isol
  have b : t.erase y ⊆ nb (co E) s y := by
    intro z hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    refine mem_nb.mpr ⟨sub hz,Ne.symm hne,?_⟩
    intro e
    have c := card_pos.mpr (show (nb E t y).Nonempty from ⟨z,mem_nb.mpr ⟨hz,e⟩⟩)
    omega
  have size : 2*n ≤ (t.erase y).card := by rw [card_erase_of_mem hy]; omega
  have low (z) (hz : z ∈ t.erase y) : (nb E (t.erase y) z).card ≤ 2 :=
    le_trans (card_le_card (nb_mono E (erase_subset _ _) z)) (hd z (mem_erase.mp hz).2)
  exact ⟨y,sub hy,mat_mono (blue_match hs hi hn size low) b⟩

theorem twelve_on (hs : Sym E) (hi : Irr E) (size : s.card = 49) :
    Has E s 3 ∨ Has (co E) s 12 := by
  by_cases red : Has E s 3
  · exact Or.inl red
  right
  by_contra blue
  have minred (x) (hx : x ∈ s) : 22 ≤ (nb E s x).card := by
    have := minimum_red hs hi red blue (by decide) size x hx
    omega
  have minlit (x) (hx : x ∈ s) : 17 ≤ (light E s x).card := by
    have f := few_high hs hi (s := nb E s x) (fun m => red ⟨x,hx,m⟩)
    have g := card_filter_add_card_filter_not (s := nb E s x)
      (fun y => 3 ≤ (nb E (nb E s x) y).card)
    have b : ((nb E s x).filter (fun y => ¬ 3 ≤ (nb E (nb E s x) y).card)) ⊆ light E s x := by
      intro y hy
      obtain ⟨h,e⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨h,by omega⟩
    have c := card_le_card b
    have l := minred x hx
    omega
  obtain ⟨t,sub,big,hd,isol⟩ := dense_centre ⟨size,hs,minred,minlit⟩ hi red
  exact blue (finish_blue hs hi (by decide) sub big hd isol)

theorem upper49 : Forces 49 3 12 :=
  fun _ hs hi => twelve_on hs hi (card_fin 49)

theorem R_3_12 : Exact 3 12 49 :=
  exact_of_upper (n := 12) upper49

#print axioms R_3_12
#print axioms has_iff
end Fan
