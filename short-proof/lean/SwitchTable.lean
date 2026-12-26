import SwitchRegions

/-! The three rows of the table in Lemma 7, obtained for every n ≥ 6. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}


/-- We retain the degree and matching information common to the three rows.
The last two rows both have k = 0, so no test of their order is needed below. -/
structure Row (E : V → V → Prop) (n : ℕ) (x : V) (W U : Finset V) (k : ℕ) : Prop where
  wb : W ⊆ B E x
  ub : U ⊆ B E x
  cross : Joined E W U
  type : (k = 1 ∧ W.card = 3) ∨ (k = 0 ∧ (W.card = 4 ∨ W.card = 6))
  size : U.card+5 = 2*n+2*k
  cost : Exposable E U k
  deg : ∀ z ∈ W, (nb E W z).card+k=3

namespace Data
variable (h : Data E n)
include h

theorem independent_bound (ub : U ⊆ B E x) (no : ¬ Mat E U (k+1)) :
    U.card+5 ≤ 2*n+2*k := by
  obtain ⟨j,lt,m,no'⟩ := LocalDegree.getMax no
  obtain ⟨I,iu,c,rest⟩ := LocalDegree.unused m
  have := h.inside_bound ub iu (free_missing h.irr rest iu no')
  omega

theorem equality_case (ub : U ⊆ B E x) (no : ¬ Mat E U (k+1))
    (eq : U.card+5 = 2*n+2*k) : Exposable E U k := by
  refine ⟨no,?_⟩
  intro z zu
  cases k with
  | zero => trivial
  | succ j =>
    by_contra bad
    have := h.independent_bound (Subset.trans (erase_subset z U) ub) bad
    have := card_erase_add_one zu
    omega

theorem cost_two (ub : U ⊆ B E x) (sz : U.card+1=2*n) (free : Exposable E U 2) :
    False := by
  have d : Disjoint U {x} := by
    apply disjoint_singleton_right.mpr
    exact fun a => (mem_B.mp (ub a)).1 rfl
  have sep : Sep E U {x} := by
    intro v hv u hu e
    have := mem_singleton.mp hu
    subst u
    exact (mem_B.mp (ub hv)).2 (h.sym e)
  have := support_le h.sym h.irr free
  have := h.large
  exact h.forbid d sep (by simpa) (by simp) (fun _ hx => exposed_deg h.irr free hx) (by omega)

theorem cost_zero (hr : r ∈ S) (hv : v ∈ S \ region E S r)
    (cr : (region E S r).card = 3) (j3 : ((S \ region E S v) \ region E S r).card = 3)
    (large : 4 ≤ (region E S v).card) :
    ∀ z ∈ S \ region E S v, (nb E (S \ region E S v) z).card=3 := by
  let W := S \ region E S v
  let C := region E S r
  let J := W \ C
  obtain ⟨vs,vc⟩ := mem_sdiff.mp hv
  have cw : C ⊆ W := fun u hu =>
    mem_sdiff.mpr ⟨reg_sub E S r hu,disjoint_left.mp (off h.sym hr vs vc) hu⟩
  have cross : Joined E C J := fun a ha b hb => inside_block h.sym hr a ha b
    (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hb).1).1,(mem_sdiff.mp hb).2⟩)
  have full : Joined E W (region E S v) := (inside_block h.sym vs).flip h.sym
  intro z zw
  have lower : 3 ≤ (nb E W z).card := by
    by_cases zc : z ∈ C
    · have sub : J ⊆ nb E W z :=
        fun u hu => mem_nb.mpr ⟨(mem_sdiff.mp hu).1,cross z zc u hu⟩
      exact j3 ▸ card_le_card sub
    have sub : C ⊆ nb E W z :=
      fun u hu => mem_nb.mpr ⟨cw hu,h.sym (cross u hu z (mem_sdiff.mpr ⟨zw,zc⟩))⟩
    exact cr ▸ card_le_card sub
  change (nb E W z).card=3
  by_contra ne
  apply h.nomat z
  exact join_only h.irr (nb_mono E (subset_univ W) z)
    (show region E S v ⊆ R E z from fun u hu => mem_R.mpr (full z zw u hu))
    (fun u hu => full u (mem_nb.mp hu).1) (by omega) large

theorem classify (cx : (R E x).card+1=2*n) : ∃ W U k, Row E n x W U k := by
  obtain ⟨S,sb,T,p,f,sum,big⟩ := h.residual cx
  obtain ⟨r,rt,cs,mi⟩ := h.small_region f sb cx sum big
  have rs := f.us rt
  obtain ⟨v,hv,lu,j3,no⟩ := h.big_region rs cs
  let U := region E S v
  let W := S \ U
  let C := region E S r
  let J := W \ C
  have vs := (mem_sdiff.mp hv).1
  have us : U ⊆ S := reg_sub E S v
  have ws : W ⊆ S := sdiff_subset
  have cw : C ⊆ W := fun u hu =>
    mem_sdiff.mpr ⟨reg_sub E S r hu,disjoint_left.mp (off h.sym rs vs (mem_sdiff.mp hv).2) hu⟩
  have jsize : J.card + C.card = W.card := card_sdiff_add_card_eq_card cw
  have wsize : W.card + U.card = S.card := card_sdiff_add_card_eq_card us
  have wb := Subset.trans ws sb
  have ub := Subset.trans us sb
  have cross : Joined E W U := (inside_block h.sym vs).flip h.sym
  have tx : T \ U ⊆ W := fun y hy =>
    mem_sdiff.mpr ⟨f.us (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩
  have count : T.card ≤ (T \ U).card+1 := f.out_count vs
  have cnt := card_le_card tx
  have size : T.card ≥ 3 := by
    have := h.degree x
    have := card_le_card sb
    omega
  change J.card ≤ 3 at j3
  change 4 ≤ U.card at lu
  change ¬ Mat E U (4-J.card) at no
  have short : ¬ Mat E U ((3-J.card)+1) := by
    rwa [show 3-J.card+1 = 4-J.card by omega]
  have bound := h.independent_bound ub short
  by_cases sc : C = {r}
  · have c1 : C.card = 1 := by simp [sc]
    have eq : U.card+5=2*n+2*(3-J.card) := by omega
    have e := h.equality_case ub short eq
    have two : J.card ≠ 1 := by
      intro z
      rw [z] at e
      exact h.cost_two ub (by omega) e
    have tw : T \ U = W := eq_of_subset_of_card_le tx (by omega)
    have wt : W ⊆ T := fun u hu => (mem_sdiff.mp (show u ∈ T \ U by rwa [tw])).1
    refine ⟨W,U,3-J.card,wb,ub,cross,by omega,eq,e,?_⟩
    intro z zw
    have same : nb E W z = W.erase z := by
      ext y
      constructor
      · intro a
        obtain ⟨yw,zy⟩ := mem_nb.mp a
        exact mem_erase.mpr ⟨fun u => h.irr z (u ▸ zy),yw⟩
      intro a
      obtain ⟨yz,yw⟩ := mem_erase.mp a
      exact mem_nb.mpr ⟨yw,LocalDegree.red f.us f.mt f.no (wt zw) (wt yw) yz.symm⟩
    rw [same]
    have := card_erase_add_one zw
    omega
  have ec : 3 ≤ C.card := by
    have ex : 2 ≤ (C \ T).card := f.extra rt sc
    have inc : C \ T ⊆ C.erase r := fun y hy => mem_erase.mpr
      ⟨fun d => (mem_sdiff.mp hy).2 (d.symm ▸ rt),(mem_sdiff.mp hy).1⟩
    have := card_le_card inc
    have := card_erase_add_one (show r ∈ C from in_region rs)
    omega
  have more : 1 < (T \ U).card := by omega
  obtain ⟨y,hy,yr⟩ : ∃ y ∈ T \ U, y ≠ r := by
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp more
    by_cases ar : a = r
    · exact ⟨b,hb,ar ▸ ne.symm⟩
    exact ⟨a,ha,ar⟩
  obtain ⟨yt,yu⟩ := mem_sdiff.mp hy
  have ys := f.us yt
  have dj : region E S y ⊆ J := by
    intro u hu
    have a := disjoint_left.mp (off h.sym vs ys yu).symm hu
    have b := disjoint_left.mp (f.dis yt rt yr) hu
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨reg_sub E S y hu,a⟩,b⟩
  have cj : C.card ≤ J.card := (mi y yt).trans (card_le_card dj)
  have c3 : C.card=3 := by omega
  have d3 : J.card=3 := by omega
  have ry : region E S y = J :=
    eq_of_subset_of_card_le dj (le_trans (show J.card ≤ C.card by omega) (mi y yt))
  have ou : T \ U ⊆ {r,y} := by
    intro u hu
    have ut := (mem_sdiff.mp hu).1
    by_cases uc : u ∈ C
    · exact mem_insert.mpr (Or.inl (f.lone rt ut uc))
    have uj : u ∈ region E S y := ry.symm ▸ (show u ∈ J from mem_sdiff.mpr ⟨tx hu,uc⟩)
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (f.lone yt ut uj)))
  have small := (card_le_card ou).trans (show ({r,y} : Finset V).card ≤ 2 from card_le_two)
  have eq : U.card+5=2*n := by
    have := h.degree x
    have := card_le_card sb
    omega
  rw [d3] at short
  refine ⟨W,U,0,wb,ub,cross,by omega,eq,h.equality_case ub short eq,?_⟩
  exact h.cost_zero rs hv c3 d3 lu

end Data
end
end FanShort.Switch

