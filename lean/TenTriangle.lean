import TenCharge
import NoTwins

/-! At order 41, the matching profile and its common-neighbour count
exclude all triangles formed by edges of codegree at most eight. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s A B C : Finset V} {x y z : V}
namespace FanSide.TenRing
variable (g : TenRing 5 10 E s) (blue : ¬ Has (co E) s 10)
include g blue

theorem covering (hx : x ∈ s) (hy : y ∈ keep 5 E s x)
    (p : Core.Profile E (nb E s x) A 4) (pa : ¬ Mat E (nb E s x \ A) (5-A.card))
    (q : Core.Profile E (nb E s y) B 4) (qb : ¬ Mat E (nb E s y \ B) (5-B.card)) :
    nb E s x ∩ nb E s y ⊆ A ∪ B := by
  by_contra bad
  obtain ⟨W,ws,cw,T,ts,ct,all⟩ := g.dichotomy hx hy p pa q qb bad
  exact no_twins g.sym g.irr g.size g.red blue ws cw ts ct all

theorem both_marked (hx : x ∈ s) (hy : y ∈ keep 5 E s x)
    (p : Core.Profile E (nb E s x) A 4) (pa : ¬ Mat E (nb E s x \ A) (5-A.card))
    (q : Core.Profile E (nb E s y) B 4) (qb : ¬ Mat E (nb E s y \ B) (5-B.card))
    (ya : y ∈ A) (xb : x ∈ B) :
    (nb E s x ∩ nb E s y).card + 2 + (A ∩ B).card ≤ A.card + B.card := by
  have h := g.covering blue hx hy p pa q qb
  have f : nb E s x ∩ nb E s y ⊆ (A ∪ B) \ {x,y} := by
    intro v hv
    refine mem_sdiff.mpr ⟨h hv,?_⟩
    have ex := (mem_nb.mp (mem_inter.mp hv).1).2
    have ey := (mem_nb.mp (mem_inter.mp hv).2).2
    simp only [mem_insert,mem_singleton]
    exact fun e => Or.elim e (fun w => g.irr _ (w ▸ ex)) (fun w => g.irr _ (w ▸ ey))
  have sub : ({x,y} : Finset V) ⊆ A ∪ B :=
    insert_subset (mem_union_right _ xb) (singleton_subset_iff.mpr (mem_union_left _ ya))
  have xy : x ≠ y := by intro h; exact g.irr _ (h ▸ (kept.mp hy).2.1)
  have up := card_le_card f
  rw [card_sdiff_of_subset sub,card_insert_of_notMem (by simp [xy]),card_singleton] at up
  have eq := card_union_add_card_inter A B
  have l := card_le_card sub
  rw [card_insert_of_notMem (by simp [xy]),card_singleton] at l
  omega

theorem six_cap (hx : x ∈ s) (hy : y ∈ keep 5 E s x) :
    (nb E s x ∩ nb E s y).card ≤ 6 := by
  by_contra bad
  have ys := sub _ _ _ _ hy
  obtain ⟨A,p,pa⟩ := g.core hx
  obtain ⟨B,q,qb⟩ := g.core ys
  have a := g.marked_high hx p (mem_sdiff.mp hy).1 (by omega)
  have b := g.marked_high ys q (mem_sdiff.mp (flip g.sym hx hy)).1 (by rw [inter_comm]; omega)
  have c := g.both_marked blue hx hy p pa q qb a b
  have m := p.cap
  have n := q.cap
  omega

theorem mark_six (hx : x ∈ s) (hy : y ∈ keep 5 E s x)
    (hz : z ∈ keep 5 E s x) (hz' : z ∈ keep 5 E s y)
    (p : Core.Profile E (nb E s x) A 4)
    (c : 6 ≤ (nb E s x ∩ nb E s y).card) : y ∈ A := by
  by_contra na
  have ys := sub _ _ _ _ hy
  have hb : (hubs 5 E s y).card ≤ 3 := by
    by_contra bad
    exact covered g.irr g.red (by decide) ys (by omega) (flip g.sym hx hy) hz' (kept.mp hz).2.1
  have d := p.degree y (mem_sdiff.mp hy).1 na
  have cover : nb E (nb E s x) y ⊆ A ∪ hubs 5 E s y := by
    intro w hw
    obtain ⟨wx,yw⟩ := mem_nb.mp hw
    by_cases wa : w ∈ A
    · exact mem_union_left _ wa
    have h := g.arc hx p (mem_sdiff.mp hy).1 na wx wa yw
    have wy : w ∈ nb E s y := mem_nb.mpr ⟨(mem_nb.mp wx).1,yw⟩
    apply mem_union_right
    by_contra bad
    have := g.six_cap blue ys (show w ∈ keep 5 E s y from mem_sdiff.mpr ⟨wy,bad⟩)
    omega
  have f := le_trans (card_le_card cover) (card_union_le _ _)
  rw [← codeg] at c
  omega

theorem no_weak_six (hx : x ∈ s) (hy : y ∈ keep 5 E s x)
    (hz : z ∈ keep 5 E s x) (hz' : z ∈ keep 5 E s y)
    (p : Core.Profile E (nb E s x) A 4) (pa : ¬ Mat E (nb E s x \ A) (5-A.card))
    (q : Core.Profile E (nb E s y) B 4) (qb : ¬ Mat E (nb E s y \ B) (5-B.card))
    (full : B.card = 4) (zb : z ∉ B) : False := by
  have h := g.covering blue hx hy p pa q qb
  have ys := sub _ _ _ _ hy
  have zs := sub _ _ _ _ hz
  have inn : nb E (nb E s y) z ⊆ B := by
    intro i hi
    obtain ⟨iy,e⟩ := mem_nb.mp hi
    by_contra ib
    rw [full] at qb
    apply qb
    exact ⟨z,mem_sdiff.mpr ⟨(mem_sdiff.mp hz').1,zb⟩,i,mem_sdiff.mpr ⟨iy,ib⟩,
      fun k => g.irr _ (k ▸ e),e,trivial⟩
  have f : nb E (nb E s y) x ∪ nb E (nb E s y) z ⊆ A ∪ B := by
    apply union_subset _ (Subset.trans inn subset_union_right)
    rw [codeg,inter_comm]
    exact h
  have a := le_trans (card_le_card f) (card_union_le _ _)
  have b := g.triple ys hx zs
  have c := g.six_cap blue hx hz
  have l := p.cap
  omega

theorem five_cap (hx : x ∈ s) (hy : y ∈ keep 5 E s x)
    (hz : z ∈ keep 5 E s x) (hz' : z ∈ keep 5 E s y) :
    (nb E s x ∩ nb E s y).card ≤ 5 := by
  by_contra bad
  have ys := sub _ _ _ _ hy
  have yx := flip g.sym hx hy
  obtain ⟨A,p,pa⟩ := g.core hx
  obtain ⟨B,q,qb⟩ := g.core ys
  have a := g.mark_six blue hx hy hz hz' p (by omega)
  have b := g.mark_six blue ys yx hz' hz q (by rw [inter_comm]; omega)
  have d := g.both_marked blue hx hy p pa q qb a b
  have m := p.cap
  have n := q.cap
  by_cases za : z ∈ A
  · have zb : z ∉ B := by
      intro zb
      have h := card_pos.mpr (show (A ∩ B).Nonempty from ⟨z,mem_inter.mpr ⟨za,zb⟩⟩)
      omega
    exact g.no_weak_six blue hx hy hz hz' p pa q qb (by omega) zb
  exact g.no_weak_six blue ys yx hz' hz q qb p pa (by omega) za

end FanSide.TenRing
open FanSide

theorem ten_triangle (hs : Sym E) (hi : Irr E) (size : s.card = 41)
    (red : ¬ Has E s 5) (blue : ¬ Has (co E) s 10) (hd : ∀ x ∈ s, 19 ≤ (nb E s x).card)
    (hx : x ∈ s) (hy : y ∈ keep 5 E s x) :
    Disjoint (keep 5 E s x) (keep 5 E s y) := by
  have g : TenRing 5 10 E s := ⟨hs,hi,by omega,size,red,fun v hv => by have := hd v hv; omega⟩
  apply disjoint_left.mpr
  intro z hz hz'
  have ys := sub _ _ _ _ hy
  have zs := sub _ _ _ _ hz
  have a := g.five_cap blue hx hy hz hz'
  have b := g.five_cap blue hx hz hy (flip hs ys hz')
  have c := g.five_cap blue ys hz' (flip hs hx hy) (flip hs hx hz)
  have tot := g.triple hx ys zs
  have up := card_union_le (nb E (nb E s x) y) (nb E (nb E s x) z)
  rw [codeg,codeg] at up tot
  omega

#print axioms ten_triangle
end Fan
