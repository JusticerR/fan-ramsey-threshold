import FanCores

/-!
A finite-order partition lemma.  Here k = m - 1.  The attachment
and overlap bounds are independent of a colouring of the complement.
-/
namespace FanShort
open Finset Fan FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : V → V → Prop}
variable {k D : ℕ} {S : V → Finset V}

def loss (A : V → V → Prop) (S : V → Finset V) (x : V) :=
    (ng A x \ S x).card

def footprint (A : V → V → Prop) (x y z : V) :=
    (ng A x ∩ (ng A y ∪ ng A z)).card

def Heavy (A : V → V → Prop) (k : ℕ) (S : V → Finset V) (x y : V) :=
    y ∈ S x ∧ 2*k ≤ common A x y + 1

theorem loss_bound (p : ∀ x, GoodPart A k x (S x)) (x : V) : loss A S x ≤ k := by
  obtain ⟨_,pr,_⟩ := (p x).profile
  unfold loss
  omega

theorem lost_vertices (A : V → V → Prop) (S : V → Finset V) (x y : V) :
    common A x y ≤ (S x ∩ S y).card + loss A S x + loss A S y := by
  have sub : ng A x ∩ ng A y ⊆ (S x ∩ S y ∪ (ng A x \ S x)) ∪ (ng A y \ S y) := by
    intro z h
    simp only [mem_inter,mem_union,mem_sdiff] at *
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem cap (hi : Irr A) (p : ∀ x, GoodPart A k x (S x))
    {x y : V} (xy : y ∈ S x) :
    common A x y + loss A S x ≤ 2*k := by
  obtain ⟨j,pr,ex⟩ := (p x).profile
  obtain ⟨U,us,cu,mu⟩ := Witness.pack (ex.avoid y xy)
  have c := covered hi ex.top (Subset.trans us (erase_subset y (S x))) mu xy
    (fun h => (mem_erase.mp (us h)).1 rfl)
  have sub : ng A x ∩ ng A y ⊆ (ng A x \ S x) ∪ U := by
    intro u hu
    obtain ⟨hx,hy⟩ := mem_inter.mp hu
    by_cases h : u ∈ S x
    · exact mem_union_right _ (c (mem_nb.mpr ⟨h,(mem_nb.mp hy).2⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have b := (card_le_card sub).trans (card_union_le _ _)
  unfold common loss
  omega

theorem footprint_cap (hs : Sym A) (hi : Irr A) (p : ∀ x, GoodPart A k x (S x))
    {x y z : V} (hy : y ∈ S x) (hz : z ∈ S x) (e : A y z) :
    footprint A x y z + loss A S x ≤ 2*k+1 := by
  obtain ⟨j,pr,ex⟩ := (p x).profile
  have lim := together hs hi ex.top ex.avoid hy hz e
  have sub : ng A x ∩ (ng A y ∪ ng A z) ⊆
      (ng A x \ S x) ∪ (nb A (S x) y ∪ nb A (S x) z) := by
    intro u hu
    simp only [ng,mem_inter,mem_union,mem_sdiff,mem_nb,mem_univ,true_and] at *
    tauto
  have b := (card_le_card sub).trans (card_union_le _ _)
  unfold footprint loss
  omega

theorem internal (hs : Sym A) (hi : Irr A) (p : ∀ x, GoodPart A k x (S x))
    (deg : ∀ x, D ≤ (ng A x).card)
    (t1 : Fintype.card V + 4*k ≤ 3*D)
    {x y z : V} (hy : y ∈ S x) (hz : z ∈ S x) (e : A y z) :
    2*k + loss A S x ≤ common A y z + 1 := by
  have b := footprint_cap hs hi p hy hz e
  have s := card_union_add_card_inter (ng A x) (ng A y ∪ ng A z)
  have r := card_union_add_card_inter (ng A y) (ng A z)
  have u := card_le_univ (ng A x ∪ (ng A y ∪ ng A z))
  have := deg x
  have := deg y
  have := deg z
  unfold footprint at b
  unfold common
  omega

def InternalBound (A : V → V → Prop) (k : ℕ) (S : V → Finset V) :=
  ∀ x y z, y ∈ S x → z ∈ S x → A y z → 2*k ≤ common A y z + 1

theorem next_arc (p : ∀ x, GoodPart A k x (S x))
    (lb : InternalBound A k S) {x y z : V} (e : Heavy A k S x y) (hz : z ∈ S x ∩ S y) :
    Heavy A k S y z :=
  ⟨(mem_inter.mp hz).2,lb x y z e.1 (mem_inter.mp hz).1
    (mem_nb.mp ((p y).sub (mem_inter.mp hz).2)).2⟩

theorem head_loss (hi : Irr A) (p : ∀ x, GoodPart A k x (S x))
    (hk : 3 ≤ k) (lb : InternalBound A k S) {x y : V} (e : Heavy A k S x y) :
    loss A S y ≤ 1 := by
  have := cap hi p e.1
  have := lost_vertices A S x y
  have := loss_bound p y
  have := e.2
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (S x ∩ S y).card by omega)
  have h := next_arc p lb e hz
  have := cap hi p h.1
  have := h.2
  omega

end
end FanShort
