import Witness
import SharpRigid
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s t Y Z T : Finset V} {m n a b : ℕ}

namespace Witness
theorem cost (hs : Sym E)
    (row : ∀ z ∈ Z, a ≤ (nb (co E) T z).card)
    (col : ∀ y ∈ T, (nb (co E) Z y).card ≤ b) :
    Z.card * a ≤ T.card * b := by
  apply count_pairs_bound Z T (co E) row
  intro y hy
  refine le_trans (card_le_card ?_) (col y hy)
  intro z hz
  obtain ⟨hz,ne,blue⟩ := mem_filter.mp hz
  exact mem_nb.mpr ⟨hz,Ne.symm ne,fun e => blue (hs e)⟩

theorem loss {y : V} (hy : y ∉ Z) :
    (nb (co E) Z y).card + (nb E Z y).card = Z.card := by
  have eq : nb (co E) Z y = Z \ nb E Z y := by
    ext z
    simp only [mem_nb,co,mem_sdiff]
    grind
  rw [eq,card_sdiff_add_card_eq_card (nb_sub _ _ _)]

theorem at_least_one {z : V} (red : ¬ Has E s m) (hz : z ∈ s) (ts : T ⊆ s)
    (mt : Mat E T m) : 1 ≤ (nb (co E) T z).card ∨ z ∈ T := by
  by_cases h : z ∈ T
  · exact Or.inr h
  left
  by_contra bad
  apply red
  refine ⟨z,hz,mat_mono mt ?_⟩
  intro y hy
  refine mem_nb.mpr ⟨ts hy,?_⟩
  by_contra e
  have ne : z ≠ y := by intro he; exact h (he ▸ hy)
  exact bad (card_pos.mpr ⟨y,mem_nb.mpr ⟨hy,ne,e⟩⟩)

theorem tight_clique (hs : Sym E) (hi : Irr E) (hm : 3 ≤ m) (hn : 2*m ≤ n)
    (hq : m*(m-1) ≤ 2*n) (size : s.card = 4*n+1)
    (red : ¬ Has E s m) (blue : ¬ Has (co E) s n) (sub : t ⊆ s) (hc : 2*n ≤ t.card)
    (cl : ∀ a ∈ t, ∀ b ∈ t, ¬ E a b) : False := by
  obtain ⟨u,ut,cu⟩ := exists_subset_card_eq hc
  have us := Subset.trans ut sub
  have uq (a) (ha : a ∈ u) (b) (hb : b ∈ u) : ¬ E a b := cl a (ut ha) b (ut hb)
  have cross (x) (hx : x ∈ s \ u) : 2*n ≤ (nb E u x).card + 1 := by
    have miss := clique_miss hs hi (by omega) blue us (le_of_eq cu.symm) uq hx
    have add := card_sdiff_add_card_eq_card (nb_sub E u x)
    omega
  have us' : s \ (s \ u) = u := by
    ext x
    simp only [mem_sdiff]
    grind
  have hd := many_outside red (show s \ u ⊆ s from sdiff_subset) (by
    intro x hx y hy
    rw [us']
    have a := cross x hx
    have b := cross y hy
    have c := inter_est (nb_sub E u x) (nb_sub E u y)
    omega)
  have cy := card_sdiff_add_card_eq_card us
  obtain ⟨T,ty,ct,mt⟩ := pack (exists_match hs hi (by omega) hn hq blue
    sdiff_subset (by omega) hd)
  have hk := cost (a:=1) (b:=1) (T:=T) (Z:=u) hs (by
    intro z hz
    exact (at_least_one red (us hz) (Subset.trans ty sdiff_subset) mt).resolve_right
      (fun h => (mem_sdiff.mp (ty h)).2 hz)) (by
    intro y hy
    have l := loss (E:=E) (mem_sdiff.mp (ty hy)).2
    have r := cross y (ty hy)
    omega)
  omega

theorem critical_floor (hs : Sym E) (hi : Irr E) (hm : 3 ≤ m) (hn : 2*m ≤ n)
    (hq : m*(m-1) ≤ 2*n) (size : s.card = 4*n+1)
    (red : ¬ Has E s m) (blue : ¬ Has (co E) s n) (x : V) (hx : x ∈ s) :
    2*n+2 ≤ (nb E s x).card + m := by
  by_contra bad
  have h : s.erase x ⊆ nb E s x ∪ nb (co E) s x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    by_cases e : E x y
    · exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hy,e⟩))
    · exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hy,Ne.symm hne,e⟩))
  have c := le_trans (card_le_card h) (card_union_le _ _)
  rw [card_erase_of_mem hx,size] at c
  obtain ⟨u,sub,uc⟩ := exists_subset_card_eq
    (show 2*n+m-1 ≤ (nb (co E) s x).card by omega)
  have us : u ⊆ s := fun _ h => (mem_nb.mp (sub h)).1
  have nbm : ¬ Mat (co E) u n := fun mt => blue ⟨x,hx,mat_mono mt sub⟩
  obtain ⟨b,bu,hc,cl⟩ := sharp_rigid hs hi (by omega : 2 ≤ m) (by omega : m+1 ≤ n) uc nbm (fun h' => red (has_mono h' us))
  have xc (a) (ha : a ∈ b) : co E x a := (mem_nb.mp (sub (bu ha))).2
  have xt : x ∉ b := fun h' => (xc x h').1 rfl
  have sz : 2*n ≤ (insert x b).card := by rw [card_insert_of_notMem xt]; omega
  have ss : insert x b ⊆ s := insert_subset hx (fun _ h' => us (bu h'))
  apply tight_clique hs hi hm hn hq size red blue ss sz
  intro a ha w hw
  rcases mem_insert.mp ha with rfl | ma <;> rcases mem_insert.mp hw with rfl | mw
  · exact hi _
  · exact (xc _ mw).2
  · exact fun e => (xc _ ma).2 (hs e)
  · exact cl _ ma _ mw


#print axioms critical_floor
end Witness
end Fan
