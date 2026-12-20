import CorePeel
/-! A link without essential vertices at the five-fan threshold. -/
namespace Fan
open Finset FanSide
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {x y z w : V}

namespace ZeroLink

structure Frame (E : V → V → Prop) (s : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 49
  red : ¬ Has E s 5
  deg : ∀ x ∈ s, 22 ≤ (nb E s x).card

namespace Frame
variable (g : Frame E s)
include g

theorem arc (hx : x ∈ s) (hy : y ∈ nb E s x) (hw : w ∈ nb E s x) (e : E y w)
    (px : Core.Profile E (nb E s x) ∅ 4) :
    8 ≤ (nb E s y ∩ nb E s w).card ∧
    (nb E s x ∩ (nb E s y ∪ nb E s w)).card ≤ 9 := by
  have p := px.edge y hy (by simp) w hw (by simp) e
  rw [card_empty,codeg,codeg,← inter_union_distrib_left] at p
  have a := g.deg x hx
  have b := g.deg y (mem_nb.mp hy).1
  have c := g.deg w (mem_nb.mp hw).1
  have f := card_union_add_card_inter (nb E s y) (nb E s w)
  have j := inter_est (nb_sub E s x) (union_subset (nb_sub E s y) (nb_sub E s w))
  have sz := g.size
  omega

theorem other (hx : x ∈ s) (hy : y ∈ nb E s x)
    (px : Core.Profile E (nb E s x) ∅ 4)
    (big : 5 ≤ (nb E s x ∩ nb E s y).card) :
    Core.Profile E (nb E s y) ∅ 4 := by
  obtain ⟨A,pa⟩ := Core.profile g.sym g.irr
    (show ¬ Mat E (nb E s y) (4+1) from fun h => g.red ⟨y,(mem_nb.mp hy).1,h⟩)
  have c := pa.cap
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card (show A.card <
    (nb E s x ∩ nb E s y).card by omega)
  obtain ⟨wx,wy⟩ := mem_inter.mp hw
  have p := pa.degree w wy nw
  rw [codeg] at p
  have q := (g.arc hx hy wx (mem_nb.mp wy).2 px).1
  have eq := card_eq_zero.mp (show A.card = 0 by omega)
  rwa [eq] at pa

theorem common (hx : x ∈ s) (hy : y ∈ nb E s x)
    (px : Core.Profile E (nb E s x) ∅ 4) (py : Core.Profile E (nb E s y) ∅ 4)
    (big : 5 ≤ (nb E s x ∩ nb E s y).card) (hw : w ∈ nb E s x ∩ nb E s y) :
    (nb E s x ∩ nb E s w).card = 8 ∧
    (nb E s y ∩ nb E s w).card = 8 ∧
    s \ (nb E s x ∪ nb E s y) ⊆ nb E s w ∧
    9 ≤ (s \ (nb E s x ∪ nb E s y)).card ∧
    (nb E s x ∩ nb E s y).card ≤ ((nb E s x ∩ nb E s y) ∩ nb E s w).card + 1 := by
  obtain ⟨wx,wy⟩ := mem_inter.mp hw
  obtain ⟨ys,xy⟩ := mem_nb.mp hy
  have yx : x ∈ nb E s y := mem_nb.mpr ⟨hx,g.sym xy⟩
  have a := px.degree w wx (by simp)
  have b := py.degree w wy (by simp)
  rw [card_empty,codeg] at a b
  obtain ⟨c,p⟩ := g.arc hx hy wx (mem_nb.mp wy).2 px
  have f := (g.arc ys yx wy (mem_nb.mp wx).2 py).1
  have dx := g.deg x hx
  have dy := g.deg y ys
  have dw := g.deg w (mem_nb.mp wx).1
  have add := card_union_add_card_inter (nb E s y) (nb E s w)
  have union := card_union_add_card_inter (nb E s x) (nb E s y ∪ nb E s w)
  have ss : nb E s x ∪ (nb E s y ∪ nb E s w) ⊆ s :=
    union_subset (nb_sub _ _ _) (union_subset (nb_sub _ _ _) (nb_sub _ _ _))
  have up := card_le_card ss
  have sz := g.size
  have full := eq_of_subset_of_card_le ss (by omega)
  have ad := card_union_add_card_inter (nb E s x) (nb E s y)
  have cut := le_card_sdiff (nb E s x ∪ nb E s y) s
  have triple := card_union_add_card_inter (nb E s x ∩ nb E s y) (nb E s x ∩ nb E s w)
  rw [← inter_union_distrib_left] at triple
  have eq : (nb E s x ∩ nb E s y) ∩ (nb E s x ∩ nb E s w) =
      (nb E s x ∩ nb E s y) ∩ nb E s w := by
    ext i
    simp only [mem_inter]
    grind
  rw [eq] at triple
  refine ⟨by omega,by omega,?_,by omega,by omega⟩
  intro i hi
  obtain ⟨hi,ni⟩ := mem_sdiff.mp hi
  rw [← full] at hi
  simp only [mem_union] at hi ni
  grind

theorem bounded (hx : x ∈ s) (hy : y ∈ nb E s x)
    (px : Core.Profile E (nb E s x) ∅ 4) :
    (nb E s x ∩ nb E s y).card ≤ 5 := by
  by_contra bad
  have py := g.other hx hy px (by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nb E s x ∩ nb E s y).card by omega)
  obtain ⟨_,_,rw',size,deg⟩ := g.common hx hy px py (by omega) hw
  have ws := (mem_nb.mp (mem_inter.mp hw).1).1
  have sub : (nb E s x ∩ nb E s y) ∩ nb E s w ⊆ hubs 5 E s w := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    have rv := (g.common hx hy px py (by omega) hv).2.2.1
    have common := card_le_card (subset_inter rw' rv)
    apply mem_filter.mpr
    rw [codeg]
    exact ⟨hv',by omega⟩
  have c := lt_of_le_of_lt (card_le_card sub) (limit g.irr g.red ws)
  omega

theorem small (hx : x ∈ s) (hy : y ∈ nb E s x)
    (px : Core.Profile E (nb E s x) ∅ 4) :
    (nb E s x ∩ nb E s y).card ≤ 4 := by
  by_contra bad
  have py := g.other hx hy px (by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nb E s x ∩ nb E s y).card by omega)
  have c := (g.common hx hy px py (by omega) hw).1
  have b := g.bounded hx (mem_inter.mp hw).1 px
  omega

end Frame
end ZeroLink

theorem five_zero (hs : Sym E) (hi : Irr E) (size : s.card = 49)
    (red : ¬ Has E s 5) (hd : ∀ x ∈ s, 22 ≤ (nb E s x).card)
    (hx : x ∈ s) (hy : y ∈ keep 5 E s x) (hz : z ∈ keep 5 E s x)
    (hz' : z ∈ keep 5 E s y) (px : Core.Profile E (nb E s x) ∅ 4) : False := by
  have g : ZeroLink.Frame E s := ⟨hs,hi,size,red,hd⟩
  have a := g.small hx (mem_sdiff.mp hy).1 px
  have b := g.small hx (mem_sdiff.mp hz).1 px
  have c := (kept.mp hz').2.2
  have dx := hd x hx
  have dy := hd y (sub _ _ _ _ hy)
  have dz := hd z (sub _ _ _ _ hz)
  have u := card_union_add_card_inter (nb E s y) (nb E s z)
  have v := inter_est (nb_sub E s x) (union_subset (nb_sub E s y) (nb_sub E s z))
  rw [inter_union_distrib_left] at v
  have sum := card_union_le (nb E s x ∩ nb E s y) (nb E s x ∩ nb E s z)
  omega

#print axioms five_zero
end Fan
