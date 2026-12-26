import SwitchBase

/-! Choose two blue components inside a neighbourhood by matching exchange. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}


omit [Fintype V] in
theorem clique_match (hi : Irr E) (cl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y)
    (hj : 0 < j) (sz : 2*j ≤ S.card) : Mat E S j := by
  rw [← double_co hi]
  apply blue_match_general (m:=1) hj sz
  intro x hx
  have eq : nb (co E) S x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨vs,d,e⟩ := mem_nb.mp hv
    exact e (cl x hx v vs d)
  simp [eq]

omit [Fintype V] in
theorem inside_block (hs : Sym E) (hx : x ∈ S) :
    Joined E (region E S x) (S \ region E S x) := by
  intro u hu v hv
  obtain ⟨vs,vo⟩ := mem_sdiff.mp hv
  apply outgoing (reg_sub E S x hu) vs
  rwa [connected hs hx hu]

namespace Data
variable (h : Data E n)
include h

theorem clique_cap (cl : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → E x y) :
    U.card ≤ 7 := by
  by_contra bad
  obtain ⟨X,su,cx⟩ := exists_subset_card_eq (show 8 ≤ U.card by omega)
  let Y := univ \ X
  have cy : Y.card + 8 = 4*n+1 := by
    have e := card_sdiff_add_card_eq_card (subset_univ X)
    rw [card_univ,h.order,cx] at e
    exact e
  have lower (u) (_hu : u ∈ X) : 2*n-9 ≤ (nb E Y u).card := by
    have := card_le_card (nb_sub E X u)
    have := outside_count E univ X u
    have := h.floor u
    unfold R at *
    unfold Y
    omega
  have upper (v) (hv : v ∈ Y) : (nb E X v).card ≤ 1 := by
    by_contra b
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge b)
    obtain ⟨xx,vx⟩ := mem_nb.mp hx
    obtain ⟨yx,vy⟩ := mem_nb.mp hy
    have vn := (mem_sdiff.mp hv).2
    apply h.nomat x
    refine ⟨v,mem_R.mpr (h.sym vx), y,mem_R.mpr (cl _ (su xx) _ (su yx) ne),
      fun e => vn (e.symm ▸ yx),vy,?_⟩
    have sa : X \ {x,y} ⊆ R E x \ {v,y} := by
      intro u hu
      obtain ⟨ux,hu⟩ := mem_sdiff.mp hu
      simp only [mem_insert,mem_singleton,not_or] at hu
      have uv : u ≠ v := fun e => vn (e ▸ ux)
      exact mem_sdiff.mpr ⟨mem_R.mpr (cl _ (su xx) _ (su ux) (Ne.symm hu.1)),by simp [uv,hu.2]⟩
    apply mat_mono _ sa
    apply clique_match (j:=3) h.irr (fun _ a _ b => cl _ (su (mem_sdiff.mp a).1) _ (su (mem_sdiff.mp b).1))
      (by decide)
    change 6 ≤ (X \ {x,y}).card
    have := le_card_sdiff ({x,y} : Finset V) X
    have : ({x,y} : Finset V).card ≤ 2 := card_le_two
    omega
  have d : X.card*(2*n-9) ≤ Y.card := by
    calc
      _ = ∑ _ ∈ X, (2*n-9) := by simp
      _ ≤ ∑ u ∈ X, (nb E Y u).card := sum_le_sum lower
      _ = ∑ v ∈ Y, (nb E X v).card := degree_switch h.sym X Y
      _ ≤ ∑ _ ∈ Y, (1:ℕ) := sum_le_sum upper
      _ = _ := by simp
  rw [cx] at d
  have := h.large
  omega

theorem residual (cx : (R E x).card+1=2*n) :
    ∃ S ⊆ B E x, ∃ T k, Free E S T k ∧
      2*n+4 ≤ S.card + T.card ∧ 9 ≤ S.card := by
  have b := h.degree x
  have nbm : ¬ Mat (co E) (B E x) n := fun m => h.blue ⟨x,mem_univ _,m⟩
  have hh : ¬ Mat (co E) (B E x) (n-1+1) := by
    rw [Nat.sub_add_cancel (show 1 ≤ n by have := h.large; omega)]
    exact nbm
  obtain ⟨S,ss,k,c,free⟩ := peel_all hh
  rw [card_sdiff_of_subset ss] at c
  have := card_le_card ss
  have sn := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨T,ts,e,m⟩ := LocalDegree.unused (maximum free sn)
  have cl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → E x y :=
    fun _ hx _ hy => LocalDegree.red ts m free.top hx hy
  have := h.clique_cap cl
  have ct := card_sdiff_add_card_eq_card ts
  exact ⟨S,ss,T,k,⟨h.sym,ts,by omega,m,free.top,free.avoid⟩,by omega,by have := h.large; omega⟩

theorem small_region (f : Free E S T k) (ss : S ⊆ B E x)
    (cx : (R E x).card+1=2*n) (sum : 2*n+4 ≤ S.card + T.card) (cs : 9 ≤ S.card) :
    ∃ r ∈ T, 8 ≤ (S \ region E S r).card ∧
      ∀ y ∈ T, (region E S r).card ≤ (region E S y).card := by
  have := card_le_card ss
  have := h.degree x
  have nt : 3 ≤ T.card := by omega
  obtain ⟨r,rt,mi⟩ := exists_min_image T (fun u => (region E S u).card)
    (card_pos.mp (show 0 < T.card by omega))
  have lc : T.card*(region E S r).card ≤ S.card := by
    calc
      _ = ∑ _ ∈ T, (region E S r).card := by simp
      _ ≤ ∑ v ∈ T, (region E S v).card := sum_le_sum mi
      _ = (T.biUnion (region E S)).card := (card_biUnion (by
        intro u hu v hv ne
        exact f.dis hu hv ne)).symm
      _ ≤ _ := card_le_card (by
        intro v hv
        obtain ⟨u,_,vu⟩ := mem_biUnion.mp hv
        exact reg_sub E S u vu)
  refine ⟨r,rt,?_,mi⟩
  have cc := card_sdiff_add_card_eq_card (reg_sub E S r)
  have h3 := (Nat.mul_le_mul_right (region E S r).card nt).trans lc
  have := h.large
  by_cases u : T.card ≤ 4
  · omega
  have h5 := (Nat.mul_le_mul_right (region E S r).card (show 5 ≤ T.card by omega)).trans lc
  omega


/-- A vertex in the least component sees all the others. On eight
or more vertices a complete multipartite graph without four disjoint
edges has a part leaving at most three vertices outside. -/
theorem big_region (hr : r ∈ S) (cs : 8 ≤ (S \ region E S r).card) :
    ∃ v ∈ S \ region E S r, 4 ≤ (region E S v).card ∧
      ((S \ region E S v) \ region E S r).card ≤ 3 ∧
      ¬ Mat E (region E S v) (4-((S \ region E S v) \ region E S r).card) := by
  let C := region E S r
  have sub : S \ C ⊆ R E r := fun u hu => mem_R.mpr
    (outgoing hr (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2)
  obtain ⟨v,hv,big⟩ : ∃ v ∈ S \ C, 4 ≤ (region E S v).card := by
    by_contra bad
    apply h.nomat r
    apply mat_mono _ sub
    rw [← double_co h.irr]
    apply blue_match_general (m:=4) (by decide) cs
    intro u hu
    have us := (mem_sdiff.mp hu).1
    have d : nb (co E) (S \ C) u ⊆ region E S u := by
      intro v hv
      obtain ⟨vy,e⟩ := mem_nb.mp hv
      have vs := (mem_sdiff.mp vy).1
      exact mem_filter.mpr ⟨vs,Relation.ReflTransGen.single ⟨us,vs,e⟩⟩
    exact lt_of_le_of_lt (card_le_card d) (Nat.lt_of_not_ge fun a => bad ⟨u,hu,a⟩)
  let L := region E S v
  let J := (S \ L) \ C
  obtain ⟨vs,vc⟩ := mem_sdiff.mp hv
  have cd : Disjoint C L := off h.sym hr vs vc
  have ly : L ⊆ S \ C := fun u hu =>
    mem_sdiff.mpr ⟨reg_sub E S v hu,fun g => disjoint_left.mp cd g hu⟩
  have jy : J ⊆ S \ C := fun u hu => mem_sdiff.mpr
    ⟨(mem_sdiff.mp (mem_sdiff.mp hu).1).1,(mem_sdiff.mp hu).2⟩
  have join : Joined E J L := fun a ha b hb =>
    h.sym (inside_block h.sym vs b hb a (mem_sdiff.mp ha).1)
  have lp := Subset.trans ly sub
  have jp := Subset.trans jy sub
  have j3 : J.card ≤ 3 := by
    by_contra b
    exact h.nomat r (join_only h.irr jp lp join (by omega) big)
  refine ⟨v,mem_sdiff.mpr ⟨vs,vc⟩,big,j3,?_⟩
  change ¬ Mat E L (4-J.card)
  have cnt : L.card + J.card = (S \ C).card := by
    have eq : J = (S \ C) \ L := by ext; simp [J]; tauto
    rw [eq,Nat.add_comm,card_sdiff_add_card_eq_card ly]
  intro m
  apply h.nomat r
  have c : 8 ≤ (S \ C).card := cs
  have z := join_match (j:=J.card) h.irr jp lp join le_rfl (by omega) m
  rwa [Nat.sub_add_cancel (show J.card ≤ 4 by omega)] at z

end Data
end
end FanShort.Switch
