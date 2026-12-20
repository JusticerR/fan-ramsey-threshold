import N25Six
import N25Twelve

/-! A sparse eleven-set with at least five isolated vertices. -/
namespace Fan
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Z I A B : Finset V} {y v i : V}

namespace Eleven

structure Board (E : V → V → Prop) (s Z I : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 25
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 6
  deg : ∀ x ∈ s, 11 ≤ (nb E s x).card
  no : Sev.NoSide E s 13
  zs : Z ⊆ s
  cz : Z.card = 11
  low : ∀ z ∈ Z, (nb E Z z).card ≤ 4
  iz : I ⊆ Z
  ci : I.card = 5
  iso : ∀ i ∈ I, ∀ z ∈ Z, ¬ E i z
  miss : ∀ {y v i}, y ∈ s \ Z → v ∈ s \ Z → y ≠ v → i ∈ I →
    ¬ E y i → ¬ E v i → (nb E Z y).card ≤ 8 → 10 ≤ (nb E Z v).card

noncomputable def good (E : V → V → Prop) (s Z I : Finset V) : Finset V :=
  (s \ Z).filter (fun y => 3 ≤ (nb E I y).card)

namespace Board
variable (g : Board E s Z I)
include g

theorem large (h : y ∈ s \ Z) (dy : 9 ≤ (nb E Z y).card) : y ∈ good E s Z I := by
  have p := inter_est g.iz (nb_sub E Z y)
  have sub : I ∩ nb E Z y ⊆ nb E I y :=
    fun _ hx => mem_nb.mpr ⟨(mem_inter.mp hx).1,(mem_nb.mp (mem_inter.mp hx).2).2⟩
  have := card_le_card sub
  have := g.ci
  have := g.cz
  exact mem_filter.mpr ⟨h,by omega⟩

theorem count : 13 ≤ (good E s Z I).card := by
  let Y := s \ Z
  let T := good E s Z I
  have cy : Y.card = 14 := by unfold Y; rw [card_sdiff_of_subset g.zs,g.size,g.cz]
  have ty : T ⊆ Y := filter_subset _ _
  have r := card_sdiff_add_card_eq_card ty
  by_contra bad
  change ¬ 13 ≤ T.card at bad
  obtain ⟨y,a,v,b,ne⟩ := one_lt_card.mp (show 1 < (Y \ T).card by omega)
  obtain ⟨hy,yn⟩ := mem_sdiff.mp a
  obtain ⟨hv,vn⟩ := mem_sdiff.mp b
  have l : (nb E I y).card < 3 := Nat.lt_of_not_ge fun d => yn (mem_filter.mpr ⟨hy,d⟩)
  have m : (nb E I v).card < 3 := Nat.lt_of_not_ge fun d => vn (mem_filter.mpr ⟨hv,d⟩)
  obtain ⟨i,ii,im⟩ := exists_mem_notMem_of_card_lt_card
    (show (nb E I y ∪ nb E I v).card < I.card by
      have := card_union_le (nb E I y) (nb E I v)
      have := g.ci
      omega)
  have dy : (nb E Z y).card ≤ 8 := by
    by_contra! bad'
    exact yn (g.large hy bad')
  have dv := g.miss hy hv ne ii (fun e => im (mem_union_left _ (mem_nb.mpr ⟨ii,e⟩)))
    (fun e => im (mem_union_right _ (mem_nb.mpr ⟨ii,e⟩))) dy
  exact vn (g.large hv (by omega))

theorem partner (hy : y ∈ s \ Z) (ii : i ∈ I) (yi : ¬ E y i)
    (dy : (nb E Z y).card ≤ 8) :
    ∃ v ∈ nb E (good E s Z I) y, nb E Z y ⊆ nb E Z v := by
  have c := n25_ceiling g.sym g.irr g.size g.red g.blue g.deg g.no i (g.zs (g.iz ii))
  have cy : (s \ Z).card = 14 := by rw [card_sdiff_of_subset g.zs,g.size,g.cz]
  obtain ⟨v,hv,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert y (nb E s i)).card < (s \ Z).card by have := card_insert_le y (nb E s i); omega)
  have ne : y ≠ v := by intro e; subst v; exact n (mem_insert_self _ _)
  have vi : ¬ E v i := fun e => n (mem_insert_of_mem (mem_nb.mpr ⟨(mem_sdiff.mp hv).1,g.sym e⟩))
  have dv := g.miss hy hv ne ii yi vi dy
  have iz := g.iz ii
  have ys := (mem_sdiff.mp hy).1
  have vs := (mem_sdiff.mp hv).1
  have edge : E y v := by
    by_contra bad
    have pair (x) (hx : x ∈ s \ Z) (xi : ¬ E x i) : x ∈ nb (co E) s i :=
      mem_nb.mpr ⟨(mem_sdiff.mp hx).1,fun e => (mem_sdiff.mp hx).2 (e ▸ iz),fun e => xi (g.sym e)⟩
    apply g.blue
    refine ⟨i,g.zs iz,y,pair y hy yi,v,pair v hv vi,ne,⟨ne,bad⟩,
      mat_mono (blue_match_general (m:=5) (n:=5) le_rfl (t:=Z.erase i)
        (by rw [card_erase_of_mem iz,g.cz]) ?_) ?_⟩
    · intro z hz
      exact Nat.lt_succ_of_le (le_trans (card_le_card (nb_mono _ (erase_subset _ _) z))
        (g.low z (mem_erase.mp hz).2))
    intro z hz
    obtain ⟨zi,zz⟩ := mem_erase.mp hz
    refine mem_sdiff.mpr ⟨mem_nb.mpr ⟨g.zs zz,zi.symm,g.iso _ ii _ zz⟩,?_⟩
    have := (mem_sdiff.mp hy).2
    have := (mem_sdiff.mp hv).2
    simp only [mem_insert,mem_singleton]; grind
  refine ⟨v,mem_nb.mpr ⟨g.large hv (by omega),edge⟩,?_⟩
  have eq : nb E Z v = Z.erase i := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨zz,e⟩ := mem_nb.mp hz
      exact mem_erase.mpr ⟨fun h => vi (h ▸ e),zz⟩
    rw [card_erase_of_mem iz,g.cz]
    omega
  rw [eq]
  intro z hz
  obtain ⟨zz,e⟩ := mem_nb.mp hz
  exact mem_erase.mpr ⟨fun h => yi (h ▸ e),zz⟩

end Board
end Eleven
end Fan
