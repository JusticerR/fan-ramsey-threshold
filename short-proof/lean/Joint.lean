import SharpSplit
import SwitchCore

/-! A single set covers every retained neighbour involved in the same local edge. -/
namespace FanShort
open Finset Fan FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {A : V → V → Prop}
variable {k D : ℕ} {S : V → Finset V} {x y : V}

theorem one_cover (hs : Sym A) (hi : Irr A) (p : ∀ x, GoodPart A k x (S x))
    (hy : y ∈ S x) :
    ∃ U : Finset V, U.card ≤ 2*k+1 ∧ ng A x ∩ ng A y ⊆ U ∧
      ∀ z ∈ S x, A y z → ng A x ∩ ng A z ⊆ U := by
  obtain ⟨j,pr,ex⟩ := (p x).profile
  obtain ⟨T,t,ct,mt⟩ := Witness.pack (ex.avoid y hy)
  have ts := Subset.trans t (erase_subset y (S x))
  have yn : y ∉ T := fun h => (mem_erase.mp (t h)).1 rfl
  let U := (ng A x \ S x) ∪ insert y T
  have incl (z : V) (a : nb A (S x) z ⊆ insert y T) : ng A x ∩ ng A z ⊆ U := by
    intro u hu
    obtain ⟨ux,uz⟩ := mem_inter.mp hu
    by_cases h : u ∈ S x
    · exact mem_union_right _ (a (mem_nb.mpr ⟨h,(mem_nb.mp uz).2⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨ux,h⟩)
  refine ⟨U,?_,incl _ (Subset.trans (covered hi ex.top ts mt hy yn) (subset_insert _ _)),?_⟩
  · have := card_insert_le y T
    exact le_trans (card_union_le _ _) (by omega)
  intro z hz e
  have yz : y ≠ z := fun q => hi z (q ▸ e)
  obtain ⟨_,m⟩ := Switch.shift hs hi ex.top ex.avoid ts ct mt hy yn hz e
  have ins := insert_subset hy (Subset.trans (erase_subset z T) ts)
  have out : z ∉ insert y (T.erase z) := by simp [yz.symm]
  exact incl _ (Subset.trans (covered hi ex.top ins m hz out)
    (insert_subset_insert y (erase_subset _ _)))

theorem joint (hs : Sym A) (hi : Irr A) (p : ∀ x, GoodPart A k x (S x))
    (deg : ∀ x, D ≤ (ng A x).card)
    (xy : y ∈ S x) (yx : x ∈ S y) :
    ∃ J : Finset V, J.card+2*D ≤ Fintype.card V + 4*k+2 ∧ ∀ z ∈ S x ∩ S y, ng A z ⊆ J := by
  obtain ⟨U,cu,pu,hu⟩ := one_cover hs hi p xy
  obtain ⟨W,cw,wp,hw⟩ := one_cover hs hi p yx
  rw [inter_comm] at wp
  let T := ng A x ∪ ng A y
  refine ⟨(univ \ T) ∪ (U ∪ W),?_,?_⟩
  · have := card_le_card (subset_inter pu wp)
    have t := card_sdiff_add_card_eq_card (subset_univ T)
    rw [card_univ] at t
    have a : T.card+(ng A x ∩ ng A y).card=(ng A x).card+(ng A y).card :=
      card_union_add_card_inter _ _
    have q := card_union_add_card_inter U W
    have := deg x
    have := deg y
    have := card_union_le (univ \ T) (U ∪ W)
    omega
  intro z hz u uz
  obtain ⟨zx,zy⟩ := mem_inter.mp hz
  by_cases ut : u ∈ T
  · apply mem_union_right
    rcases mem_union.mp ut with ux|uy
    · exact mem_union_left _ (hu z zx (mem_nb.mp ((p y).sub zy)).2 (mem_inter.mpr ⟨ux,uz⟩))
    exact mem_union_right _ (hw z zy (mem_nb.mp ((p x).sub zx)).2 (mem_inter.mpr ⟨uy,uz⟩))
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,ut⟩)
end
end FanShort

