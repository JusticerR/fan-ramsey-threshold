import CorePeel
import ShortPent

/-! The residual matching profile forces a vertex cover in every link. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s A B : Finset V} {x y z : V}
namespace FanSide.ShortDense
variable (g : ShortDense 6 16 E s)
include g

theorem get_core (hx : x ∈ s) : ∃ A, Core.Profile E (nb E s x) A 5 :=
  Core.profile g.sym g.irr (fun h => g.red ⟨x,hx,h⟩)

theorem triangle_sum (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    22 ≤ (nb E s y ∩ nb E s z).card + (nb E (nb E s x) y ∪ nb E (nb E s x) z).card := by
  have a := g.bound x hx
  have b := g.bound y hy
  have c := g.bound z hz
  have d := g.size
  have est := inter_est (nb_sub E s x) (union_subset (nb_sub E s y) (nb_sub E s z))
  have eq := card_union_add_card_inter (nb E s y) (nb E s z)
  rw [inter_union_distrib_left] at est
  rw [codeg,codeg]
  omega

theorem weak_cover (hx : x ∈ s) (p : Core.Profile E (nb E s x) A 5)
    (hz : z ∈ nb E s x) (nz : z ∉ A) :
    nb E (nb E s x) z ⊆ A ∪ hubs 6 E s z := by
  intro w hw
  obtain ⟨wx,zw⟩ := mem_nb.mp hw
  by_cases wa : w ∈ A
  · exact mem_union_left _ wa
  apply mem_union_right
  have h := p.edge z hz nz w wx wa zw
  have ws := (mem_nb.mp wx).1
  have tot := g.triangle_sum hx (mem_nb.mp hz).1 ws
  exact mem_filter.mpr ⟨mem_nb.mpr ⟨ws,zw⟩,by rw [codeg]; omega⟩

theorem small_hubs (hx : x ∈ s) (hy : y ∈ keep 6 E s x)
    (hz : z ∈ keep 6 E s x) (hz' : z ∈ keep 6 E s y) :
    (hubs 6 E s z).card ≤ 4 := by
  by_contra bad
  exact covered g.irr g.red (by decide) (sub _ _ _ _ hz) (by omega)
    (flip g.sym hx hz) (flip g.sym (sub _ _ _ _ hy) hz') (kept.mp hy).2.1

theorem forced_cover (hx : x ∈ s) (hy : y ∈ keep 6 E s x)
    (p : Core.Profile E (nb E s x) A 5) (q : Core.Profile E (nb E s y) B 5) :
    nb E s x ∩ nb E s y ⊆ A ∪ B := by
  intro z hz
  obtain ⟨zx,zy⟩ := mem_inter.mp hz
  by_contra bad
  have za : z ∉ A := fun h => bad (mem_union_left _ h)
  have zb : z ∉ B := fun h => bad (mem_union_right _ h)
  have ys := sub _ _ _ _ hy
  have zs := (mem_nb.mp zx).1
  have d₁ := p.degree z zx za
  have d₂ := q.degree z zy zb
  have ck : z ∈ keep 6 E s x := mem_sdiff.mpr ⟨zx,fun h => by have := (mem_filter.mp h).2; omega⟩
  have ck' : z ∈ keep 6 E s y := mem_sdiff.mpr ⟨zy,fun h => by have := (mem_filter.mp h).2; omega⟩
  have sh := g.small_hubs hx hy ck ck'
  have full := g.triangle_sum zs hx ys
  have low := (kept.mp hy).2.2
  have e₁ : nb E (nb E s z) x = nb E (nb E s x) z := by rw [codeg,codeg,inter_comm]
  have e₂ : nb E (nb E s z) y = nb E (nb E s y) z := by rw [codeg,codeg,inter_comm]
  rw [e₁,e₂] at full
  have bx := g.weak_cover hx p zx za
  have by' := g.weak_cover ys q zy zb
  have cover : nb E (nb E s x) z ∪ nb E (nb E s y) z ⊆ (A ∪ B) ∪ hubs 6 E s z := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · have := bx h
      simp only [mem_union] at this ⊢; grind
    have := by' h
    simp only [mem_union] at this ⊢; grind
  have cnt := le_trans (card_le_card cover) (card_union_le _ _)
  have ab := card_union_le A B
  have up := card_union_le (nb E (nb E s x) z) (nb E (nb E s y) z)
  have ca := p.cap
  have cb := q.cap
  have ink (v : V) (u : V) (W : Finset V) (uw : nb E (nb E s u) z ⊆ W ∪ hubs 6 E s z)
      (cw : W.card ≤ 5) (rev : nb E (nb E s z) v = nb E (nb E s v) z)
      (lo : 12 ≤ (nb E (nb E s v) z ∪ nb E (nb E s u) z).card) :
      3 ≤ (nb E (keep 6 E s z) v).card := by
    have cut : nb E (nb E s v) z ∪ nb E (nb E s u) z ⊆
        nb E (keep 6 E s z) v ∪ (W ∪ hubs 6 E s z) := by
      intro i hi
      rcases mem_union.mp hi with h|h
      · rw [← rev] at h
        by_cases ih : i ∈ hubs 6 E s z
        · exact mem_union_right _ (mem_union_right _ ih)
        exact mem_union_left _ (mem_nb.mpr ⟨mem_sdiff.mpr ⟨(mem_nb.mp h).1,ih⟩,(mem_nb.mp h).2⟩)
      exact mem_union_right _ (uw h)
    have c₁ := le_trans (card_le_card cut) (card_union_le _ _)
    have c₂ := card_union_le W (hubs 6 E s z)
    omega
  have ix := ink x y B by' cb e₁ (by omega)
  have iy := ink y x A bx ca e₂ (by rw [union_comm]; omega)
  have xy : x ≠ y := by
    intro e
    have f := (kept.mp hy).2.1
    exact g.irr _ (e ▸ f)
  apply g.spare zs (k:=2) (by omega)
  refine marked g.irr (t:={x,y}) (insert_subset (flip g.sym hx ck)
    (singleton_subset_iff.mpr (flip g.sym ys ck'))) (by simp [xy]) ?_
  intro v hv
  rcases mem_insert.mp hv with rfl|h
  · omega
  obtain rfl := mem_singleton.mp h
  omega


theorem force_high (hx : x ∈ s) (hy : y ∈ keep 6 E s x)
    (hz : z ∈ keep 6 E s x) (hz' : z ∈ keep 6 E s y)
    (p : Core.Profile E (nb E s x) A 5)
    (c : 8 ≤ (nb E s x ∩ nb E s y).card) : y ∈ A := by
  by_contra ya
  have yn := (mem_sdiff.mp hy).1
  have cap := g.small_hubs hx hz hy (flip g.sym (sub _ _ _ _ hy) hz')
  have h := le_trans (card_le_card (g.weak_cover hx p yn ya)) (card_union_le _ _)
  have d := p.degree y yn ya
  rw [← codeg] at c
  omega

theorem high_card (hx : x ∈ s) (hy : y ∈ keep 6 E s x)
    (hz : z ∈ keep 6 E s x) (hz' : z ∈ keep 6 E s y)
    (p : Core.Profile E (nb E s x) A 5) (q : Core.Profile E (nb E s y) B 5)
    (c : 8 ≤ (nb E s x ∩ nb E s y).card) :
    A.card = 5 ∧ B.card = 5 ∧ (nb E s x ∩ nb E s y).card = 8 := by
  have ys := sub _ _ _ _ hy
  have ya := g.force_high hx hy hz hz' p c
  have xb := g.force_high ys (flip g.sym hx hy) hz' hz q (by rw [inter_comm]; exact c)
  have h := g.forced_cover hx hy p q
  have w : nb E s x ∩ nb E s y ⊆ A.erase y ∪ B.erase x := by
    intro v hv
    have ex := (mem_nb.mp (mem_inter.mp hv).1).2
    have ey := (mem_nb.mp (mem_inter.mp hv).2).2
    rcases mem_union.mp (h hv) with r|r
    · exact mem_union_left _ (mem_erase.mpr ⟨fun e => g.irr _ (e ▸ ey),r⟩)
    exact mem_union_right _ (mem_erase.mpr ⟨fun e => g.irr _ (e ▸ ex),r⟩)
  have u := le_trans (card_le_card w) (card_union_le _ _)
  have ca := card_erase_add_one ya
  have cb := card_erase_add_one xb
  have aa := p.cap
  have bb := q.cap
  omega

theorem no_eight (hx : x ∈ s) (hy : y ∈ keep 6 E s x)
    (hz : z ∈ keep 6 E s x) (hz' : z ∈ keep 6 E s y) :
    (nb E s x ∩ nb E s y).card ≤ 7 := by
  by_contra bad
  have ys := sub _ _ _ _ hy
  have zs := sub _ _ _ _ hz
  have zx := flip g.sym hx hz
  have zy := flip g.sym ys hz'
  have yx := flip g.sym hx hy
  obtain ⟨A,p⟩ := g.get_core hx
  obtain ⟨B,q⟩ := g.get_core ys
  obtain ⟨C,r⟩ := g.get_core zs
  obtain ⟨ca,cb,c⟩ := g.high_card hx hy hz hz' p q (by omega)
  have use := g.triangle_sum zs hx ys
  have u := card_union_le (nb E (nb E s z) x) (nb E (nb E s z) y)
  rw [codeg,codeg,inter_comm (nb E s z),inter_comm (nb E s z)] at u use
  have low : (nb E s x ∩ nb E s z).card ≤ 8 := by
    by_contra e
    have := g.high_card hx hz hy zy p r (by omega)
    omega
  have low' : (nb E s y ∩ nb E s z).card ≤ 8 := by
    by_contra e
    have := g.high_card ys hz' yx zx q r (by omega)
    omega
  have za : z ∈ A := by
    by_contra nz
    have d := p.degree z (mem_sdiff.mp hz).1 nz
    rw [codeg] at d
    omega
  have zb : z ∈ B := by
    by_contra nz
    have d := q.degree z (mem_sdiff.mp hz').1 nz
    rw [codeg] at d
    omega
  have full := g.forced_cover hx hy p q
  have h : nb E s x ∩ nb E s y ⊆ (A ∪ B) \ {x,y} := by
    intro v hv
    refine mem_sdiff.mpr ⟨full hv,?_⟩
    have ex := (mem_nb.mp (mem_inter.mp hv).1).2
    have ey := (mem_nb.mp (mem_inter.mp hv).2).2
    simp only [mem_insert,mem_singleton]
    exact fun e => Or.elim e (fun w => g.irr _ (w ▸ ex)) (fun w => g.irr _ (w ▸ ey))
  have i := g.force_high hx hy hz hz' p (by omega)
  have j := g.force_high ys yx hz' hz q (by rw [inter_comm]; omega)
  have sub : ({x,y} : Finset V) ⊆ A ∪ B :=
    insert_subset (mem_union_right _ j) (singleton_subset_iff.mpr (mem_union_left _ i))
  have xy : x ≠ y := by intro h; exact g.irr _ (h ▸ (kept.mp hy).2.1)
  have up := card_le_card h
  rw [card_sdiff_of_subset sub,card_insert_of_notMem (by simp [xy]),card_singleton] at up
  have pos : 0 < (A ∩ B).card := card_pos.mpr ⟨z,mem_inter.mpr ⟨za,zb⟩⟩
  have eq := card_union_add_card_inter A B
  omega

end FanSide.ShortDense
open FanSide

theorem six_triangle (hs : Sym E) (hi : Irr E) (size : s.card = 65)
    (red : ¬ Has E s 6) (hd : ∀ x ∈ s, 29 ≤ (nb E s x).card)
    (hx : x ∈ s) (hy : y ∈ keep 6 E s x) :
    Disjoint (keep 6 E s x) (keep 6 E s y) := by
  have g : ShortDense 6 16 E s := ⟨hs,hi,by omega,size,red,fun v hv => by have := hd v hv; omega⟩
  apply disjoint_left.mpr
  intro z hz hz'
  have ys := sub _ _ _ _ hy
  have zs := sub _ _ _ _ hz
  have a := g.no_eight hx hy hz hz'
  have b := g.no_eight hx hz hy (flip hs ys hz')
  have c := g.no_eight ys hz' (flip hs hx hy) (flip hs hx hz)
  have tot := g.triangle_sum hx ys zs
  have up := card_union_le (nb E (nb E s x) y) (nb E (nb E s x) z)
  rw [codeg,codeg] at up tot
  omega

#print axioms six_triangle
end Fan
