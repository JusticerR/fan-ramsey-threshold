import CoreBoost
import FiveZero
import ShortPent

/-! The residual matching profile forces a vertex cover in every link. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s A B : Finset V} {x y z : V}
namespace LowCore
open FanSide
variable (g : ShortDense 5 12 E s)
include g


theorem two (hx : x ∈ A) (hy : y ∈ A) (xy : x ≠ y)
    (dx : 2 ≤ (nb E A x).card) (dy : 3 ≤ (nb E A y).card) : Mat E A 2 := by
  obtain ⟨a,ha,ay⟩ := exists_mem_ne dx y
  obtain ⟨b,hb,nb'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,a} : Finset V).card < (nb E A y).card by
      have : ({x,a} : Finset V).card ≤ 2 := card_le_two
      omega)
  obtain ⟨ha,xa⟩ := mem_nb.mp ha
  obtain ⟨hb,yb⟩ := mem_nb.mp hb
  refine ⟨x,hx,a,ha,fun h => g.irr _ (h ▸ xa),xa,y,?_,b,mem_sdiff.mpr ⟨hb,nb'⟩,
    fun h => g.irr _ (h ▸ yb),yb,trivial⟩
  simp only [mem_sdiff,mem_insert,mem_singleton]; grind

theorem pos (hx : x ∈ s) (hy : y ∈ keep 5 E s x) (hz : z ∈ keep 5 E s x)
    (hz' : z ∈ keep 5 E s y) (p : Core.Profile E (nb E s x) A 4) : 0 < A.card := by
  by_contra h
  have e := card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
  subst A
  exact five_zero g.sym g.irr g.size g.red (fun v hv => by have := g.bound v hv; omega) hx hy hz hz' p

theorem get_core (hx : x ∈ s) : ∃ A, Core.Profile E (nb E s x) A 4 :=
  Core.profile g.sym g.irr (fun h => g.red ⟨x,hx,h⟩)

theorem triangle_sum (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    17 ≤ (nb E s y ∩ nb E s z).card + (nb E (nb E s x) y ∪ nb E (nb E s x) z).card := by
  have a := g.bound x hx
  have b := g.bound y hy
  have c := g.bound z hz
  have d := g.size
  have est := inter_est (nb_sub E s x) (union_subset (nb_sub E s y) (nb_sub E s z))
  have eq := card_union_add_card_inter (nb E s y) (nb E s z)
  rw [inter_union_distrib_left] at est
  rw [codeg,codeg]
  omega

theorem weak_cover (hx : x ∈ s) (p : Core.Profile E (nb E s x) A 4)
    (pa : 0 < A.card) (hz : z ∈ nb E s x) (nz : z ∉ A) :
    nb E (nb E s x) z ⊆ A ∪ hubs 5 E s z := by
  intro w hw
  obtain ⟨wx,zw⟩ := mem_nb.mp hw
  by_cases wa : w ∈ A
  · exact mem_union_left _ wa
  apply mem_union_right
  have h := p.edge z hz nz w wx wa zw
  have ws := (mem_nb.mp wx).1
  have tot := triangle_sum g hx (mem_nb.mp hz).1 ws
  exact mem_filter.mpr ⟨mem_nb.mpr ⟨ws,zw⟩,by rw [codeg]; omega⟩

theorem small_hubs (hx : x ∈ s) (hy : y ∈ keep 5 E s x)
    (hz : z ∈ keep 5 E s x) (hz' : z ∈ keep 5 E s y) :
    (hubs 5 E s z).card ≤ 3 := by
  by_contra bad
  exact covered g.irr g.red (by decide) (sub _ _ _ _ hz) (by omega)
    (flip g.sym hx hz) (flip g.sym (sub _ _ _ _ hy) hz') (kept.mp hy).2.1

theorem uncovered (hx : x ∈ s) (hy : y ∈ keep 5 E s x)
    (p : Core.Profile E (nb E s x) A 4) (q : Core.Profile E (nb E s y) B 4) :
    z ∈ nb E s x ∩ nb E s y → z ∉ A ∪ B →
      A.card + B.card = 7 ∧ (nb E s x ∩ nb E s y).card = 8 ∧
      (nb E (nb E s x) z).card + A.card = 8 ∧
      (nb E (nb E s x) z ∩ nb E (nb E s y) z).card = 0 := by
  intro hz bad
  obtain ⟨zx,zy⟩ := mem_inter.mp hz
  have za : z ∉ A := fun h => bad (mem_union_left _ h)
  have zb : z ∉ B := fun h => bad (mem_union_right _ h)
  have ys := sub _ _ _ _ hy
  have zs := (mem_nb.mp zx).1
  have d₁ := p.degree z zx za
  have d₂ := q.degree z zy zb
  have ck : z ∈ keep 5 E s x := mem_sdiff.mpr ⟨zx,fun h => by have := (mem_filter.mp h).2; omega⟩
  have ck' : z ∈ keep 5 E s y := mem_sdiff.mpr ⟨zy,fun h => by have := (mem_filter.mp h).2; omega⟩
  have sh := small_hubs g hx hy ck ck'
  have full := triangle_sum g zs hx ys
  have low := (kept.mp hy).2.2
  have e₁ : nb E (nb E s z) x = nb E (nb E s x) z := by rw [codeg,codeg,inter_comm]
  have e₂ : nb E (nb E s z) y = nb E (nb E s y) z := by rw [codeg,codeg,inter_comm]
  rw [e₁,e₂] at full
  have bx := weak_cover g hx p (pos g hx hy ck ck' p) zx za
  have by' := weak_cover g ys q (pos g ys (flip g.sym hx hy) ck' ck q) zy zb
  have cover : nb E (nb E s x) z ∪ nb E (nb E s y) z ⊆ (A ∪ B) ∪ hubs 5 E s z := by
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
  have ink (v : V) (u : V) (W : Finset V) (uw : nb E (nb E s u) z ⊆ W ∪ hubs 5 E s z)
      (cw : W.card ≤ 4) (rev : nb E (nb E s z) v = nb E (nb E s v) z)
      (lo : 9 ≤ (nb E (nb E s v) z ∪ nb E (nb E s u) z).card) :
      2 ≤ (nb E (keep 5 E s z) v).card := by
    have cut : nb E (nb E s v) z ∪ nb E (nb E s u) z ⊆
        nb E (keep 5 E s z) v ∪ (W ∪ hubs 5 E s z) := by
      intro i hi
      rcases mem_union.mp hi with h|h
      · rw [← rev] at h
        by_cases ih : i ∈ hubs 5 E s z
        · exact mem_union_right _ (mem_union_right _ ih)
        exact mem_union_left _ (mem_nb.mpr ⟨mem_sdiff.mpr ⟨(mem_nb.mp h).1,ih⟩,(mem_nb.mp h).2⟩)
      exact mem_union_right _ (uw h)
    have c₁ := le_trans (card_le_card cut) (card_union_le _ _)
    have c₂ := card_union_le W (hubs 5 E s z)
    omega
  have ix := ink x y B by' cb e₁ (by omega)
  have iy := ink y x A bx ca e₂ (by rw [union_comm]; omega)
  have xy : x ≠ y := by
    intro e
    have f := (kept.mp hy).2.1
    exact g.irr _ (e ▸ f)

  have thin : (hubs 5 E s z).card ≤ 2 := by
    by_contra big
    have inf : nb E (nb E s x) z ∪ nb E (nb E s y) z ⊆
        (nb E (keep 5 E s z) x ∪ nb E (keep 5 E s z) y) ∪ hubs 5 E s z := by
      rw [← e₁,← e₂]
      intro v hv
      simp only [keep,mem_nb,mem_union,mem_sdiff] at hv ⊢; grind
    have u := le_trans (card_le_card inf) (card_union_le _ _)
    have b := card_union_le (nb E (keep 5 E s z) x) (nb E (keep 5 E s z) y)
    apply g.spare zs (k:=2) (by omega)
    by_cases d : 3 ≤ (nb E (keep 5 E s z) y).card
    · exact two g (flip g.sym hx ck) (flip g.sym ys ck') xy ix d
    exact two g (flip g.sym ys ck') (flip g.sym hx ck) xy.symm iy (by omega)
  have eq := card_union_add_card_inter (nb E (nb E s x) z) (nb E (nb E s y) z)
  omega

theorem force_high (hx : x ∈ s) (hy : y ∈ keep 5 E s x)
    (hz : z ∈ keep 5 E s x) (hz' : z ∈ keep 5 E s y)
    (p : Core.Profile E (nb E s x) A 4)
    (c : 6 ≤ (nb E s x ∩ nb E s y).card) : y ∈ A := by
  by_contra ya
  have yn := (mem_sdiff.mp hy).1
  have cap := small_hubs g hx hz hy (flip g.sym (sub _ _ _ _ hy) hz')
  have h := le_trans (card_le_card (weak_cover g hx p (pos g hx hy hz hz' p) yn ya)) (card_union_le _ _)
  have d := p.degree y yn ya
  rw [← codeg] at c
  omega


theorem bad_three (hx : x ∈ s) (hy : y ∈ keep 5 E s x)
    (p : Core.Profile E (nb E s x) A 4) (q : Core.Profile E (nb E s y) B 4)
    (pa : ¬ Mat E (nb E s x \ A) (5-A.card))
    (ca : A.card = 3) (large : 2 ≤ ((nb E s x ∩ nb E s y) \ (A ∪ B)).card) : False := by
  let U := (nb E s x ∩ nb E s y) \ (A ∪ B)
  let T := nb E s x \ A
  have ut : U ⊆ T := by
    intro i hi
    simp only [U,T,mem_sdiff,mem_inter,mem_union] at hi ⊢; grind
  rw [ca] at pa
  apply pa
  refine across ut (show T \ U ⊆ T from sdiff_subset)
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h) large ?_
  intro v hv
  obtain ⟨vc,no⟩ := mem_sdiff.mp hv
  obtain ⟨_,_,deg,empty⟩ := uncovered g hx hy p q vc no
  have sub : nb E (nb E s x) v \ A ⊆ nb E (T \ U) v := by
    intro i hi
    obtain ⟨hi,na⟩ := mem_sdiff.mp hi
    obtain ⟨hi,e⟩ := mem_nb.mp hi
    refine mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,na⟩,?_⟩,e⟩
    intro iu
    have bad := card_pos.mpr (show (nb E (nb E s x) v ∩ nb E (nb E s y) v).Nonempty from
      ⟨i,mem_inter.mpr ⟨mem_nb.mpr ⟨hi,e⟩,mem_nb.mpr ⟨(mem_inter.mp (mem_sdiff.mp iu).1).2,e⟩⟩⟩)
    omega
  have h := card_le_card sub
  have d := le_card_sdiff A (nb E (nb E s x) v)
  omega

theorem high_card (hx : x ∈ s) (hy : y ∈ keep 5 E s x)
    (hz : z ∈ keep 5 E s x) (hz' : z ∈ keep 5 E s y)
    (p : Core.Profile E (nb E s x) A 4) (q : Core.Profile E (nb E s y) B 4)
    (pa : ¬ Mat E (nb E s x \ A) (5-A.card)) (qb : ¬ Mat E (nb E s y \ B) (5-B.card))
    (c : 6 ≤ (nb E s x ∩ nb E s y).card) :
    A.card = 4 ∧ B.card = 4 ∧ (nb E s x ∩ nb E s y).card = 6 := by
  have ys := sub _ _ _ _ hy
  have ya := force_high g hx hy hz hz' p c
  have xb := force_high g ys (flip g.sym hx hy) hz' hz q (by rw [inter_comm]; exact c)
  have h : nb E s x ∩ nb E s y ⊆ A ∪ B := by
    intro z h
    by_contra bad
    obtain ⟨e,d,_,_⟩ := uncovered g hx hy p q h bad
    have big : 2 ≤ ((nb E s x ∩ nb E s y) \ (A ∪ B)).card := by
      have hh := le_card_sdiff (A ∪ B) (nb E s x ∩ nb E s y)
      have drop : (A ∪ B) ∩ (nb E s x ∩ nb E s y) ⊆ (A ∪ B).erase x := by
        intro i hi
        obtain ⟨a,b⟩ := mem_inter.mp hi
        exact mem_erase.mpr ⟨fun eq => g.irr _ (eq ▸ (mem_nb.mp (mem_inter.mp b).1).2),a⟩
      have c₁ := card_le_card drop
      have c₂ := card_erase_add_one (mem_union_right A xb)
      have c₃ := card_union_le A B
      rw [card_sdiff]
      omega
    have h₁ := p.cap
    have h₂ := q.cap
    by_cases small : A.card = 3
    · exact bad_three g hx hy p q pa small big
    exact bad_three g ys (flip g.sym hx hy) q p qb (by omega)
      (by rw [inter_comm,union_comm]; exact big)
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

theorem no_six (hx : x ∈ s) (hy : y ∈ keep 5 E s x)
    (hz : z ∈ keep 5 E s x) (hz' : z ∈ keep 5 E s y) :
    (nb E s x ∩ nb E s y).card ≤ 5 := by
  by_contra bad
  have ys := sub _ _ _ _ hy
  have zs := sub _ _ _ _ hz
  have zx := flip g.sym hx hz
  have zy := flip g.sym ys hz'
  have yx := flip g.sym hx hy
  obtain ⟨A,p,pa⟩ := Core.boosted (k:=4) g.sym g.irr (fun h => g.red ⟨_,hx,h⟩)
  obtain ⟨B,q,qb⟩ := Core.boosted (k:=4) g.sym g.irr (fun h => g.red ⟨_,ys,h⟩)
  obtain ⟨C,r,rc⟩ := Core.boosted (k:=4) g.sym g.irr (fun h => g.red ⟨_,zs,h⟩)
  obtain ⟨ca,cb,c⟩ := high_card g hx hy hz hz' p q pa qb (by omega)
  have use := triangle_sum g zs hx ys
  have u := card_union_le (nb E (nb E s z) x) (nb E (nb E s z) y)
  rw [codeg,codeg,inter_comm (nb E s z),inter_comm (nb E s z)] at u use
  have low : (nb E s x ∩ nb E s z).card ≤ 6 := by
    by_contra e
    have := high_card g hx hz hy zy p r pa rc (by omega)
    omega
  have low' : (nb E s y ∩ nb E s z).card ≤ 6 := by
    by_contra e
    have := high_card g ys hz' yx zx q r qb rc (by omega)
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
  have full : nb E s x ∩ nb E s y ⊆ A ∪ B := by
    intro v hv
    by_contra bad
    have := uncovered g hx hy p q hv bad
    omega
  have h : nb E s x ∩ nb E s y ⊆ (A ∪ B) \ {x,y} := by
    intro v hv
    refine mem_sdiff.mpr ⟨full hv,?_⟩
    have ex := (mem_nb.mp (mem_inter.mp hv).1).2
    have ey := (mem_nb.mp (mem_inter.mp hv).2).2
    simp only [mem_insert,mem_singleton]
    exact fun e => Or.elim e (fun w => g.irr _ (w ▸ ex)) (fun w => g.irr _ (w ▸ ey))
  have i := force_high g hx hy hz hz' p (by omega)
  have j := force_high g ys yx hz' hz q (by rw [inter_comm]; omega)
  have sub : ({x,y} : Finset V) ⊆ A ∪ B :=
    insert_subset (mem_union_right _ j) (singleton_subset_iff.mpr (mem_union_left _ i))
  have xy : x ≠ y := by intro h; exact g.irr _ (h ▸ (kept.mp hy).2.1)
  have up := card_le_card h
  rw [card_sdiff_of_subset sub,card_insert_of_notMem (by simp [xy]),card_singleton] at up
  have pos : 0 < (A ∩ B).card := card_pos.mpr ⟨z,mem_inter.mpr ⟨za,zb⟩⟩
  have eq := card_union_add_card_inter A B
  omega

end LowCore
open FanSide

theorem five_short_triangle (hs : Sym E) (hi : Irr E) (size : s.card = 49)
    (red : ¬ Has E s 5) (hd : ∀ x ∈ s, 22 ≤ (nb E s x).card)
    (hx : x ∈ s) (hy : y ∈ keep 5 E s x) :
    Disjoint (keep 5 E s x) (keep 5 E s y) := by
  have g : ShortDense 5 12 E s := ⟨hs,hi,by omega,size,red,fun v hv => by have := hd v hv; omega⟩
  apply disjoint_left.mpr
  intro z hz hz'
  have ys := sub _ _ _ _ hy
  have zs := sub _ _ _ _ hz
  have a := LowCore.no_six g hx hy hz hz'
  have b := LowCore.no_six g hx hz hy (flip hs ys hz')
  have c := LowCore.no_six g ys hz' (flip hs hx hy) (flip hs hx hz)
  have tot := LowCore.triangle_sum g hx ys zs
  have up := card_union_le (nb E (nb E s x) y) (nb E (nb E s x) z)
  rw [codeg,codeg] at up tot
  omega

#print axioms five_short_triangle
end Fan
