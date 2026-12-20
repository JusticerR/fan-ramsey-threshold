import PentTen
import CoreBoost

namespace Fan.FanSide.TenRing
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s A B C W T : Finset V} {x y z w : V}
variable (g : TenRing 5 10 E s)
include g

theorem core (hx : x ∈ s) :
    ∃ A, Core.Profile E (nb E s x) A 4 ∧ ¬ Mat E (nb E s x \ A) (5-A.card) :=
  Core.boosted g.sym g.irr (fun h => g.red ⟨x,hx,h⟩)

theorem triple (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    16 ≤ (nb E s y ∩ nb E s z).card + (nb E (nb E s x) y ∪ nb E (nb E s x) z).card := by
  have a := g.bound x hx
  have b := g.bound y hy
  have c := g.bound z hz
  have d := g.size
  have est := inter_est (nb_sub E s x) (union_subset (nb_sub E s y) (nb_sub E s z))
  have eq := card_union_add_card_inter (nb E s y) (nb E s z)
  rw [inter_union_distrib_left] at est
  rw [codeg,codeg]
  omega

theorem arc (hx : x ∈ s) (p : Core.Profile E (nb E s x) A 4)
    (hy : y ∈ nb E s x) (ya : y ∉ A) (hz : z ∈ nb E s x) (za : z ∉ A) (yz : E y z) :
    7+A.card ≤ (nb E s y ∩ nb E s z).card := by
  have h := g.triple hx (mem_nb.mp hy).1 (mem_nb.mp hz).1
  have t := p.edge y hy ya z hz za yz
  omega

theorem thin (hx : x ∈ s) (p : Core.Profile E (nb E s x) A 4)
    (q : Core.Profile E (nb E s y) B 4)
    (hy : y ∈ nb E s x) (ya : y ∉ A)
    (big : 5 ≤ (nb E (nb E s x \ A) y).card) : A.card + B.card ≤ 1 := by
  have cb := q.cap
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (nb E (nb E s x \ A) y).card by omega)
  obtain ⟨hz,yz⟩ := mem_nb.mp hz
  obtain ⟨zx,za⟩ := mem_sdiff.mp hz
  have h := g.arc hx p hy ya zx za yz
  have d := q.degree z (mem_nb.mpr ⟨(mem_nb.mp zx).1,yz⟩) nz
  rw [codeg] at d
  omega

theorem thin_high (hx : x ∈ s) (p : Core.Profile E (nb E s x) A 4)
    (q : Core.Profile E (nb E s y) B 4)
    (hy : y ∈ nb E s x) (ya : y ∉ A)
    (big : 7 ≤ (nb E s x ∩ nb E s y).card) : A.card + B.card ≤ 1 := by
  apply g.thin hx p q hy ya
  have a := p.degree y hy ya
  have b := outside_count E (nb E s x) A y
  have c := card_le_card (nb_sub E A y)
  rw [← codeg] at big
  omega

theorem no_pair (hx : x ∈ s) (p : Core.Profile E (nb E s x) A 4)
    (q : Core.Profile E (nb E s y) B 4)
    (hy : y ∈ nb E s x) (ya : y ∉ A) (xb : x ∉ B)
    (big : 7 ≤ (nb E s x ∩ nb E s y).card) : False := by
  have sum := g.thin_high hx p q hy ya big
  let D := nb E s x ∩ nb E s y
  let R := D \ (A ∪ B)
  let H := s \ (nb E s x ∪ nb E s y)
  have ab := card_union_le A B
  have enough : 6 ≤ R.card := by
    have h := le_card_sdiff (A ∪ B) D
    unfold R D at *
    omega
  have ys := (mem_nb.mp hy).1
  have xy := (mem_nb.mp hy).2
  have yx : x ∈ nb E s y := mem_nb.mpr ⟨hx,g.sym xy⟩
  have core (u) (hu : u ∈ R) :
      5 ≤ (nb E R u).card ∧ 9 ≤ H.card ∧ H.card ≤ (nb E H u).card + 1 := by
    obtain ⟨uc,nu⟩ := mem_sdiff.mp hu
    obtain ⟨ux,uy⟩ := mem_inter.mp uc
    have ua : u ∉ A := fun h => nu (mem_union_left _ h)
    have ub : u ∉ B := fun h => nu (mem_union_right _ h)
    have us := (mem_nb.mp ux).1
    have aa := p.edge y hy ya u ux ua (mem_nb.mp uy).2
    have bb := g.arc ys q yx xb uy ub (mem_nb.mp ux).2
    have cc := q.degree u uy ub
    have sz := g.size
    have dx := g.bound x hx
    have dy := g.bound y ys
    have du := g.bound u us
    rw [codeg,codeg] at aa
    rw [codeg] at cc
    have tr := card_union_add_card_inter (nb E s x ∩ nb E s y) (nb E s x ∩ nb E s u)
    have eq : (nb E s x ∩ nb E s y) ∩ (nb E s x ∩ nb E s u) = nb E D u := by
      ext i
      simp only [D,mem_nb,mem_inter]
      grind
    rw [eq] at tr
    have cost := outside_count E D (A ∪ B) u
    have cap := card_le_card (nb_sub E (A ∪ B) u)
    have un := card_union_add_card_inter (nb E s x) (nb E s y)
    have hh : H.card + (nb E s x ∪ nb E s y).card = s.card :=
      card_sdiff_add_card_eq_card (union_subset (nb_sub _ _ _) (nb_sub _ _ _))
    have split := outside_count E s (nb E s x ∪ nb E s y) u
    have up := card_le_card (nb_sub E H u)
    have de : nb E (nb E s x ∪ nb E s y) u ⊆
        ((nb E s x ∩ nb E s u) \ D) ∪ (nb E s y ∩ nb E s u) := by
      intro i hi
      simp only [D,mem_nb,mem_inter,mem_sdiff,mem_union] at hi ⊢; grind
    have l := le_trans (card_le_card de) (card_union_le _ _)
    rw [card_sdiff,show D ∩ (nb E s x ∩ nb E s u) = nb E D u from eq] at l
    change (nb E s u).card ≤ (nb E H u).card + _ at split
    have sk : (nb E D u).card ≤ (nb E s x ∩ nb E s u).card := by rw [← eq]; exact card_le_card inter_subset_right
    unfold R
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
  have zs := (mem_nb.mp (mem_inter.mp (mem_sdiff.mp hz).1).1).1
  have sub : nb E R z ⊆ hubs 5 E s z := by
    intro v hv
    obtain ⟨vr,e⟩ := mem_nb.mp hv
    obtain ⟨zx,zy⟩ := mem_inter.mp (mem_sdiff.mp hz).1
    obtain ⟨vx,vy⟩ := mem_inter.mp (mem_sdiff.mp vr).1
    apply mem_filter.mpr
    refine ⟨mem_nb.mpr ⟨(mem_nb.mp vx).1,e⟩,?_⟩
    rw [codeg]
    have sub' : insert x (insert y (nb E H z ∩ nb E H v)) ⊆ nb E s z ∩ nb E s v := by
      intro i h
      rcases mem_insert.mp h with rfl|h
      · exact mem_inter.mpr ⟨mem_nb.mpr ⟨hx,g.sym (mem_nb.mp zx).2⟩,
          mem_nb.mpr ⟨hx,g.sym (mem_nb.mp vx).2⟩⟩
      rcases mem_insert.mp h with rfl|h
      · exact mem_inter.mpr ⟨mem_nb.mpr ⟨ys,g.sym (mem_nb.mp zy).2⟩,
          mem_nb.mpr ⟨ys,g.sym (mem_nb.mp vy).2⟩⟩
      exact inter_subset_inter (nb_mono E sdiff_subset z) (nb_mono E sdiff_subset v) h
    have nx : x ∉ H := fun h => (mem_sdiff.mp h).2 (mem_union_right _ yx)
    have ny : y ∉ H := fun h => (mem_sdiff.mp h).2 (mem_union_left _ hy)
    have ne : x ≠ y := by intro r; exact g.irr _ (r ▸ xy)
    have up := card_le_card sub'
    have notH (i) (ni : i ∉ H) : i ∉ nb E H z ∩ nb E H v :=
      fun k => ni (mem_nb.mp (mem_inter.mp k).1).1
    rw [card_insert_of_notMem (by simp [ne,notH x nx]),card_insert_of_notMem (notH y ny)] at up
    have a := inter_est (nb_sub E H z) (nb_sub E H v)
    have b := core v vr
    have c := core z hz
    omega
  have lim := lt_of_le_of_lt (card_le_card sub) (g.cap zs)
  have := core z hz
  omega


theorem residual (hx : x ∈ s) (p : Core.Profile E (nb E s x) A 4)
    (y) (hy : y ∈ nb E s x \ A) : (nb E (nb E s x \ A) y).card ≤ 4 := by
  by_contra bad
  obtain ⟨hy,ya⟩ := mem_sdiff.mp hy
  have ys := (mem_nb.mp hy).1
  obtain ⟨B,q,_⟩ := g.core ys
  have sum := g.thin hx p q hy ya (by omega)
  obtain ⟨z,hz,zb⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (nb E (nb E s x \ A) y).card by omega)
  obtain ⟨hz,yz⟩ := mem_nb.mp hz
  obtain ⟨zx,za⟩ := mem_sdiff.mp hz
  have zs := (mem_nb.mp zx).1
  have zy : z ∈ nb E s y := mem_nb.mpr ⟨zs,yz⟩
  obtain ⟨C,r,_⟩ := g.core zs
  have d := g.arc hx p hy ya zx za yz
  have s' := g.thin_high ys q r zy zb (by omega)
  by_cases yc : y ∈ C
  case neg => exact g.no_pair ys q r zy zb yc (by omega)
  have pos := card_pos.mpr (show C.Nonempty from ⟨y,yc⟩)
  have xb : x ∉ B := by
    intro h
    have := card_pos.mpr (show B.Nonempty from ⟨x,h⟩)
    omega
  have xc : x ∉ C := by
    intro h
    have ne : x ≠ y := fun e => g.irr _ (e ▸ (mem_nb.mp hy).2)
    have := one_lt_card.mpr (show ∃ u ∈ C, ∃ v ∈ C, u ≠ v from ⟨x,h,y,yc,ne⟩)
    omega
  have d' := g.arc ys q (mem_nb.mpr ⟨hx,g.sym (mem_nb.mp hy).2⟩) xb zy zb (mem_nb.mp zx).2
  exact g.no_pair hx p r zx za xc (by omega)

theorem marked_high (hx : x ∈ s) (p : Core.Profile E (nb E s x) A 4)
    (hy : y ∈ nb E s x) (large : 7 ≤ (nb E s x ∩ nb E s y).card) : y ∈ A := by
  by_contra na
  have d := p.degree y hy na
  have q := g.residual hx p y (mem_sdiff.mpr ⟨hy,na⟩)
  have f := outside_count E (nb E s x) A y
  have c := card_le_card (nb_sub E A y)
  rw [← codeg] at large
  omega

#print axioms residual
end Fan.FanSide.TenRing
