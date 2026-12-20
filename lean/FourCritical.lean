import FourEight

/-! Degree floor in the range where m+1 ≤ n, including (4,6) and (4,7). -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s t Y : Finset V} {m n : ℕ}
namespace NarrowFloor
open Witness

theorem finish (hs : Sym E) (hi : Irr E) {m n : ℕ} (hm : 2 ≤ m)
    (hn : m ≤ n) (sub : t ⊆ s) (big : 2*n+1 ≤ t.card)
    (hd : ∀ y ∈ t, (nb E t y).card < m)
    (isol : ∃ y ∈ t, (nb E t y).card = 0) : Has (co E) s n := by
  clear hs hi hm
  obtain ⟨y,hy,iso⟩ := isol
  have b : t.erase y ⊆ nb (co E) s y := by
    intro z hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    refine mem_nb.mpr ⟨sub hz,Ne.symm hne,?_⟩
    intro e
    have c := card_pos.mpr (show (nb E t y).Nonempty from ⟨z,mem_nb.mpr ⟨hz,e⟩⟩)
    omega
  have size : 2*n ≤ (t.erase y).card := by rw [card_erase_of_mem hy]; omega
  have low (z) (hz : z ∈ t.erase y) : (nb E (t.erase y) z).card < m :=
    lt_of_le_of_lt (card_le_card (nb_mono E (erase_subset _ _) z)) (hd z (mem_erase.mp hz).2)
  exact ⟨y,sub hy,mat_mono (blue_match_general (by omega) size low) b⟩

theorem exists_edges (hs : Sym E) (hi : Irr E) (hm : 2 ≤ m) (hn : m ≤ n)
    (hq : m*(m-1) ≤ 2*n) (blue : ¬ Has (co E) s n) (ys : Y ⊆ s)
    (big : 2*n+1 ≤ Y.card) (hd : ∀ y ∈ Y, (nb E Y y).card < m) :
    Mat E Y m := by
  by_contra bad
  have h : ¬ Mat E Y (m-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have b := active_bound (d:=m-1) hs hi h (fun y hy => by have := hd y hy; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at b
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
    (show (active E Y).card < Y.card by omega)
  have e : (nb E Y y).card = 0 :=
    Nat.eq_zero_of_not_pos (fun p => ny (mem_active.mpr ⟨hy,p⟩))
  exact blue (finish hs hi hm hn ys big hd ⟨y,hy,e⟩)

theorem clique (hs : Sym E) (hi : Irr E) (hm : 3 ≤ m) (hn : m+1 ≤ n)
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
  obtain ⟨T,ty,ct,mt⟩ := pack (exists_edges hs hi (by omega) (by omega) hq blue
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

theorem bound (hs : Sym E) (hi : Irr E) (hm : 3 ≤ m) (hn : m+1 ≤ n)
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
  apply clique hs hi hm hn hq size red blue ss sz
  intro a ha w hw
  rcases mem_insert.mp ha with rfl | ma <;> rcases mem_insert.mp hw with rfl | mw
  · exact hi _
  · exact (xc _ mw).2
  · exact fun e => (xc _ ma).2 (hs e)
  · exact cl _ ma _ mw


theorem four_floor (hs : Sym E) (hi : Irr E) (hn : 6 ≤ n) (size : s.card = 4*n+1)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s n) (x : V) (hx : x ∈ s) :
    2*n-2 ≤ (nb E s x).card := by
  have := bound hs hi (by decide : 3 ≤ 4) (by omega) (by omega) size red blue x hx
  omega

#print axioms bound
#print axioms four_floor
end NarrowFloor
end Fan
