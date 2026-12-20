import TenResidual
namespace Fan.FanSide.TenRing
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s A B R S W T : Finset V} {x y z w : V} {k : ℕ}

theorem remove_deg (hs : Sym E) (hx : x ∈ R) :
    ∑ v ∈ R, (nb E R v).card ≤
    (∑ v ∈ R.erase x, (nb E (R.erase x) v).card) + 2*(nb E R x).card := by
  have h : ∑ v ∈ R.erase x, (nb E R v).card ≤
      ∑ v ∈ R.erase x, ((nb E (R.erase x) v).card + (nb E {x} v).card) := by
    apply sum_le_sum
    intro v _
    have q := outside_count E R {x} v
    rwa [sdiff_singleton_eq_erase] at q
  rw [sum_add_distrib,degree_switch hs (R.erase x) {x},sum_singleton] at h
  have t := card_le_card (nb_mono E (erase_subset x R) x)
  rw [← add_sum_erase R _ hx]
  omega

theorem edges (hs : Sym E) (hi : Irr E) (no : ¬ Mat E R (k+1))
    (low : ∀ v ∈ R, (nb E R v).card ≤ 4) : ∑ v ∈ R, (nb E R v).card ≤ 14*k := by
  induction k generalizing R with
  | zero =>
    have nil (v) (hv : v ∈ R) : (nb E R v).card = 0 := by
      by_contra bad
      obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
      obtain ⟨hw,e⟩ := mem_nb.mp hw
      exact no ⟨v,hv,w,hw,fun h => hi _ (h ▸ e),e,trivial⟩
    rw [sum_eq_zero nil]
    omega
  | succ k ih =>
    by_cases smaller : ¬ Mat E R (k+1)
    · have := ih smaller low; omega
    obtain ⟨x,hx,y,hy,ne,e,_⟩ := Classical.byContradiction smaller
    have yr := mem_erase.mpr ⟨ne.symm,hy⟩
    have a := remove_deg hs hx
    have b := remove_deg hs yr
    have sub : (R.erase x).erase y ⊆ R \ {x,y} := by
      intro i h
      simp only [mem_erase,mem_sdiff,mem_insert,mem_singleton] at h ⊢; grind
    have c := ih (R:=(R.erase x).erase y) (fun h => no ⟨x,hx,y,hy,ne,e,mat_mono h sub⟩)
      (fun i h => le_trans (card_le_card (nb_mono E (Subset.trans sub sdiff_subset) i))
        (low i (mem_sdiff.mp (sub h)).1))
    have ix := low x hx
    have jx := low y hy
    have eq : nb E (R.erase x) y = (nb E R y).erase x := by
      ext i
      simp only [mem_nb,mem_erase]; grind
    rw [eq] at b
    have f := card_erase_add_one (show x ∈ nb E R y from mem_nb.mpr ⟨hx,hs e⟩)
    omega

theorem half (hs : Sym E) (eq : W = R ∩ S) :
    ∑ v ∈ W, (nb E (R ∪ S) v).card ≤
      (∑ v ∈ W, (nb E R v).card) + ∑ v ∈ S \ W, (nb E S v).card := by
  have e : ∑ v ∈ W, (nb E (R ∪ S) v).card ≤
      ∑ v ∈ W, ((nb E R v).card + (nb E (S \ W) v).card) := by
    apply sum_le_sum
    intro v _
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro i h
    simp only [eq,mem_nb,mem_inter,mem_union,mem_sdiff] at h ⊢; grind
  rw [sum_add_distrib,degree_switch hs W (S \ W)] at e
  exact le_trans e (Nat.add_le_add_left (sum_le_sum fun i _ =>
    card_le_card (nb_mono E (show W ⊆ S by rw [eq]; exact inter_subset_right) i)) _)

theorem account (hs : Sym E) (eq : W = R ∩ S) :
    2*(∑ v ∈ W, (nb E (R ∪ S) v).card) ≤
      (∑ v ∈ R, (nb E R v).card) + ∑ v ∈ S, (nb E S v).card := by
  have a := half hs eq
  have b := half hs (show W = S ∩ R by rw [eq,inter_comm])
  rw [union_comm] at b
  have wr : W ⊆ R := by rw [eq]; exact inter_subset_left
  have ws : W ⊆ S := by rw [eq]; exact inter_subset_right
  have d := sum_sdiff wr (f:=fun v => (nb E R v).card)
  have f := sum_sdiff ws (f:=fun v => (nb E S v).card)
  omega


variable (g : TenRing 5 10 E s)
include g

theorem residual_high (hx : x ∈ s) (p : Core.Profile E (nb E s x) A 4)
    (hz : z ∈ nb E s x \ A) (r : Core.Profile E (nb E s z) B 4) :
    nb E (nb E s x \ A) z ⊆ B := by
  intro w hw
  obtain ⟨zw,e⟩ := mem_nb.mp hw
  obtain ⟨wx,wa⟩ := mem_sdiff.mp zw
  obtain ⟨zx,za⟩ := mem_sdiff.mp hz
  have d := g.arc hx p zx za wx wa e
  exact g.marked_high (mem_nb.mp zx).1 r (mem_nb.mpr ⟨(mem_nb.mp wx).1,e⟩) (by omega)

theorem dichotomy (hx : x ∈ s) (hy : y ∈ keep 5 E s x)
    (p : Core.Profile E (nb E s x) A 4) (pa : ¬ Mat E (nb E s x \ A) (5-A.card))
    (q : Core.Profile E (nb E s y) B 4) (qb : ¬ Mat E (nb E s y \ B) (5-B.card))
    (h : ¬ nb E s x ∩ nb E s y ⊆ A ∪ B) :
    ∃ W ⊆ s, W.card = 8 ∧ ∃ T ⊆ s, T.card = 19 ∧ ∀ w ∈ W, nb E s w = T := by
  let R := nb E s x \ A
  let S := nb E s y \ B
  let W := R ∩ S
  let T := s \ (R ∪ S)
  let k := 4 - A.card + (4 - B.card)
  have a := p.cap
  have b := q.cap
  have ek : k + A.card + B.card = 8 := by unfold k; omega
  have ys := sub _ _ _ _ hy
  have ca : R.card + A.card = (nb E s x).card := card_sdiff_add_card_eq_card p.sub
  have cb : S.card + B.card = (nb E s y).card := card_sdiff_add_card_eq_card q.sub
  have ax := g.bound x hx
  have by' := g.bound y ys
  have rs : R ⊆ s := Subset.trans sdiff_subset (nb_sub E s x)
  have ss : S ⊆ s := Subset.trans sdiff_subset (nb_sub E s y)
  have ct : T.card + (R ∪ S).card = s.card := card_sdiff_add_card_eq_card (union_subset rs ss)
  have u : (R ∪ S).card + W.card = R.card + S.card := card_union_add_card_inter R S
  have wc : W.card ≤ 8 := by
    have n := (kept.mp hy).2.2
    have m := card_le_card (show W ⊆ nb E s x ∩ nb E s y from inter_subset_inter sdiff_subset sdiff_subset)
    omega
  have sz := g.size
  obtain ⟨v,hv,nv⟩ := not_subset.mp h
  have vw : v ∈ W := by
    simp only [W,R,S,mem_inter,mem_union,mem_sdiff] at hv nv ⊢
    grind
  have ws : W ⊆ s := Subset.trans inter_subset_left rs
  have ws' (z) (hz : z ∈ W) : 19 ≤ (nb E (R ∪ S) z).card + T.card := by
    have dg := g.bound z (ws hz)
    have e := outside_count E s (R ∪ S) z
    have t := card_le_card (nb_sub E T z)
    change (nb E s z).card ≤ (nb E T z).card + _ at e
    omega
  have wk : k ≤ W.card := by
    obtain ⟨C,r,_⟩ := g.core (ws vw)
    obtain ⟨vr,vs⟩ := mem_inter.mp vw
    have cr := g.residual_high hx p vr r
    have cs := g.residual_high ys q vs r
    have bound : nb E (R ∪ S) v ⊆ C := by
      intro w hw
      obtain ⟨h,e⟩ := mem_nb.mp hw
      rcases mem_union.mp h with hr | hh
      · exact cr (mem_nb.mpr ⟨hr,e⟩)
      exact cs (mem_nb.mpr ⟨hh,e⟩)
    have ub := le_trans (card_le_card bound) r.cap
    have lw := ws' v vw
    omega
  have ae := edges g.sym g.irr (k:=4-A.card)
    (show ¬ Mat E R (4-A.card+1) by rw [show 4-A.card+1 = 5-A.card by omega]; exact pa)
    (g.residual hx p)
  have be := edges g.sym g.irr (k:=4-B.card)
    (show ¬ Mat E S (4-B.card+1) by rw [show 4-B.card+1 = 5-B.card by omega]; exact qb)
    (g.residual ys q)
  have bill := account g.sym (show W = R ∩ S from rfl)
  have lower : W.card * (8 - W.card + k) ≤ ∑ z ∈ W, (nb E (R ∪ S) z).card := by
    rw [← sum_const_nat (s:=W) (f:=fun _ => 8-W.card+k) (m:=8-W.card+k) (by intros; rfl)]
    exact sum_le_sum fun z hz => by have := ws' z hz; omega
  have kk : 8*k ≤ W.card * (8-W.card+k) := by
    have t := Nat.mul_le_mul_right (8-W.card) wk
    rw [Nat.mul_add W.card,Nat.mul_comm W.card k]
    rw [Nat.mul_sub k,Nat.mul_comm k 8] at t
    omega
  have empty (z) (hz : z ∈ W) : (nb E (R ∪ S) z).card = 0 := by
    have one := single_le_sum (f:=fun z => (nb E (R ∪ S) z).card)
      (fun _ _ => Nat.zero_le _) hz
    omega
  have e := empty v vw
  have d := ws' v vw
  refine ⟨W,ws,by omega,T,sdiff_subset,by omega,?_⟩
  intro z hz
  have dg := g.bound z (ws hz)
  apply eq_of_subset_of_card_le _ (by omega)
  intro i hi
  refine mem_sdiff.mpr ⟨(mem_nb.mp hi).1,?_⟩
  intro ii
  have h' := card_pos.mpr (show (nb E (R ∪ S) z).Nonempty from
    ⟨i,mem_nb.mpr ⟨ii,(mem_nb.mp hi).2⟩⟩)
  have := empty z hz
  omega

#print axioms dichotomy
end Fan.FanSide.TenRing
