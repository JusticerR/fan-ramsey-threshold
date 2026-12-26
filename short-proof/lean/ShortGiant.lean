import ShortShared

/-! Giant blue cliques and a large component in the residual blue neighbourhood. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


namespace Frame
variable (h : Frame E m n)
include h

theorem small_blue (hq : m*(m-1) ≤ 2*n) (sep : Sep E X X) : X.card < 2*n := by
  by_contra bad
  obtain ⟨Z,zx,c⟩ := exists_subset_card_eq (Nat.le_of_not_gt bad)
  let Y := univ \ Z
  have p : Parts Z Y := halves Z
  have cz := p.count
  have hn := h.large
  have := h.order
  have a := sep.weaken zx zx
  have lo : Low E Z (m-1) := fun _ hv => le_trans (ind_low a _ hv) (Nat.zero_le _)
  have one := h.sole_low c Subset.rfl a lo
  have cap (y : V) (hy : y ∈ Y) := one.bound Subset.rfl (p.flip.other hy)
  have big (y : V) (hy : y ∈ Y) : 2*n ≤ (nb E Z y).card+1 := by
    have := outside_sum E (p.flip.other hy)
    have := cap y hy
    omega
  have low : Low E Y (m-1) := by
    intro y hy
    by_contra b
    apply h.noR y
    have d := Disjoint.mono (nb_sub E Y y) (nb_sub E Z y) p.apart.symm
    apply Cross.into (P:=nb E Y y) (Q:=nb E Z y) _ (nb_R _ _ _) (nb_R _ _ _)
    apply greedy d (by omega)
    intro v hv
    have := big _ (nb_sub E Y y hv)
    have := big y hy
    have := degree_drop (nb_sub E Z y) E v
    omega
  obtain ⟨P,py,cp,mp⟩ := Exchange.Witness.pack (h.enough low (by omega) hq)
  have b := across_bound (b:=1) h.sym h.red mp
    (Disjoint.mono py Subset.rfl p.apart.symm) (fun y hy => cap y (py hy)) (by omega)
  omega

theorem residual' (hx : (R E x).card+j ≤ 2*n) :
    ∃ S ⊆ B E x, ∃ T k, Free E S T k ∧
      2*n+2*j+2 ≤ S.card+T.card ∧ S.card ≤ 2*n+j ∧ n+j+1 ≤ S.card ∧ T.card ≤ 2*m := by
  have hn := h.large
  have := degree_sum h.irr h.order x
  obtain ⟨Y,yb,cy⟩ := exists_subset_card_eq (show 2*n+j ≤ (B E x).card by omega)
  have hh : ¬ Mat (co E) Y (n-1+1) := by
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]
    exact fun mt => h.noB x (mat_mono mt yb)
  obtain ⟨S,ss,k,c,free⟩ := peel_all hh
  rw [card_sdiff_of_subset ss] at c
  have := card_le_card ss
  have sn := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨T,ts,e,p⟩ := LocalDegree.unused (maximum free sn)
  have cl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → E u v :=
    fun _ hu _ hv => LocalDegree.red ts p free.top hu hv
  have ct := card_sdiff_add_card_eq_card ts
  refine ⟨S,Subset.trans ss yb,T,k,⟨h.sym,ts,by omega,p,free.top,free.avoid⟩,by omega,
    by omega,by omega,?_⟩
  by_contra b
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
  have sub : T.erase v ⊆ R E v := toR fun a ha =>
    cl _ hv _ (mem_erase.mp ha).2 (mem_erase.mp ha).1.symm
  apply h.noR v
  cases m with
  | zero => trivial
  | succ i =>
    apply mat_mono _ sub
    exact clique_match h.irr (fun _ a _ b =>
      cl _ (mem_erase.mp a).2 _ (mem_erase.mp b).2) (by omega)
        (by have := card_erase_add_one hv; omega)


theorem large_component (hr : r ∈ S) (cs : 2*m ≤ (S \ region E S r).card) :
    ∃ v ∈ S \ region E S r, m ≤ (region E S v).card ∧
      ((S \ region E S v) \ region E S r).card < m ∧
      ¬ Mat E (region E S v) (m-((S \ region E S v) \ region E S r).card) := by
  let C := region E S r
  have sub : S \ C ⊆ R E r := fun u hu => mem_R.mpr
    (outgoing hr (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2)
  obtain ⟨v,hv,big⟩ : ∃ v ∈ S \ C, m ≤ (region E S v).card := by
    by_contra bad
    apply h.noR r
    apply mat_mono _ sub
    rw [← double_co h.irr]
    apply blue_match_general (m:=m) le_rfl cs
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
  have j3 : J.card < m := by
    by_contra b
    exact h.noR r (join_only h.irr jp lp join (by omega) big)
  refine ⟨v,mem_sdiff.mpr ⟨vs,vc⟩,big,j3,?_⟩
  change ¬ Mat E L (m-J.card)
  have cnt : L.card + J.card = (S \ C).card := by
    have eq : J = (S \ C) \ L := by ext; simp [J]; tauto
    rw [eq,Nat.add_comm,card_sdiff_add_card_eq_card ly]
  intro matching
  apply h.noR r
  have c : 2*m ≤ (S \ C).card := cs
  have z := join_match (j:=J.card) h.irr jp lp join le_rfl (by omega) matching
  rwa [Nat.sub_add_cancel (show J.card ≤ m by omega)] at z

end Frame
end
end FanShort.Switch
