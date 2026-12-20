import TightBalance
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s Y Z t T : Finset V} {k b m n : ℕ}
namespace Witness

theorem clique_cost (hs : Sym E)
    (pm : (m=5 ∧ n=11) ∨ (m=6 ∧ n=15))
    (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (ys : Y ⊆ s) (sub : t ⊆ s) (ct : t.card = 2*n-2)
    (cl : ∀ x ∈ t, ∀ y ∈ t, ¬ E x y) (sep : Disjoint Y t)
    (out : ∀ y ∈ Y, (nb (co E) t y).card ≤ 2*m-4)
    (mt : Mat E Y (m+2)) : False := by
  obtain ⟨T,ty,ct',mat⟩ := pack mt
  have ts : T ⊆ s \ t := fun _ h => mem_sdiff.mpr ⟨ys (ty h),disjoint_left.mp sep (ty h)⟩
  let w := fun y => if (nb (co E) t y).card ≤ 1 then 6 else
    if (nb (co E) t y).card ≤ 3 then 4 else 2
  have null (z) (hz : z ∈ t) : (nb E t z).card = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun i hi => cl z hz i (mem_nb.mp hi).1 (mem_nb.mp hi).2
  have cost : t.card * 10 ≤ T.card * (2*(2*m-4)) := by
    apply bill hs w
    · intro z hz
      let P := nb (co E) T z
      have ctP : 3 ≤ P.card := by
        have h := basic_need ys sub sep hz red ty mat
        unfold P
        omega
      have bas (x) : 2 ≤ w x := by unfold w; split_ifs <;> omega
      change 10 ≤ ∑ y ∈ P, w y
      by_cases good : ∀ y ∈ P, (nb E t z).card+2 ≤ (nb (co E) t y).card
      · have d := null z hz
        have h := mixed_loss (m:=1) (k:=2) blue sub
          (fun x hx => by have := null x hx; omega) ts z hz (by omega) (by omega) good ctP
        obtain ⟨U,up,cu⟩ := exists_subset_card_eq h
        have su : U ⊆ P := Subset.trans up (filter_subset _ _)
        have a := bonus (k:=2) w su bas (by
          intro x hx
          have l : (nb (co E) t x).card ≤ (nb E t z).card+2+1 := (mem_filter.mp (up hx)).2
          unfold w; split_ifs <;> omega)
        omega
      push Not at good
      obtain ⟨x,hx,low⟩ := good
      have d := null z hz
      have a := bonus (k:=4) w (singleton_subset_iff.mpr hx) bas (by
        intro u hu
        obtain rfl := mem_singleton.mp hu
        unfold w; split_ifs <;> omega)
      rw [card_singleton] at a
      omega
    intro y hy
    have b := out y (ty hy)
    unfold w
    split_ifs <;> omega
  rcases pm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

end Witness
open Witness
namespace FanSide
theorem ban_short (hs : Sym E) (hi : Irr E) (pm : (m=5 ∧ n=11) ∨ (m=6 ∧ n=15))
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (dg : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m)
    (sub : t ⊆ s) (ct : t.card = 2*n-2)
    (cl : ∀ x ∈ t, ∀ y ∈ t, ¬ E x y) :
    False := by

  have hm : 4 ≤ m := by omega
  have hn : 5*m ≤ 2*n+3 := by omega
  let T := s \ t
  let H := T.filter (fun x => m ≤ (nb E t x).card)
  let L := T \ H
  have ht : H ⊆ T := filter_subset _ _
  have hsub : H ⊆ s := Subset.trans ht sdiff_subset
  have cT : T.card = 2*n+3 := by
    have := card_sdiff_add_card_eq_card sub
    unfold T; omega
  have ll (x) (hx : x ∈ L) : (nb E t x).card < m := by
    obtain ⟨hx,r⟩ := mem_sdiff.mp hx
    exact Nat.lt_of_not_ge fun k => r (mem_filter.mpr ⟨hx,k⟩)
  have cL : L.card ≤ 2 := few_low_open hs hm (by omega) blue sub ct cl sdiff_subset ll
  have cH : 2*n+1 ≤ H.card := by
    have v : L.card + H.card = T.card := card_sdiff_add_card_eq_card ht
    omega
  have hy (x) (hx : x ∈ H) : 2*n+2 ≤ (nb E t x).card + 3*m := by
    have xs := (mem_sdiff.mp (ht hx)).1
    have d := dg x xs
    have part := outside_count E s t x
    by_contra bad
    let P := nb E t x
    let Q := nb E T x
    have cnt : 2*m + 1 ≤ Q.card := by unfold Q T; omega
    apply red
    refine ⟨x,xs,across (nb_mono E sub x) (nb_mono E (sdiff_subset (s := s) (t := t)) x)
       ?_ (mem_filter.mp hx).2 ?_⟩
    · exact disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (mem_nb.mp h').1).2 (mem_nb.mp h).1)
    · intro y hy
      have yt := (mem_nb.mp hy).1
      have dy := dg y (sub yt)
      have ry : nb E s y ⊆ T := by
        intro z hz
        obtain ⟨zs,yz⟩ := mem_nb.mp hz
        exact mem_sdiff.mpr ⟨zs,fun zt => cl y yt z zt yz⟩
      have k := inter_est ry (nb_sub E T x)
      have f : nb E s y ∩ Q ⊆ nb E Q y := by
        intro z hz
        obtain ⟨yz,qz⟩ := mem_inter.mp hz
        exact mem_nb.mpr ⟨qz,(mem_nb.mp yz).2⟩
      have c := card_le_card f
      change m ≤ (nb E Q y).card
      unfold Q at *
      omega
  have better (x) (hx : x ∈ H) : 2*n+1 ≤ (nb E t x).card + 2*m := by
    have xs := (mem_sdiff.mp (ht hx)).1
    have d := dg x xs
    have part := outside_count E s t x
    have a := hy x hx
    by_contra bad
    apply red
    refine ⟨x,xs,take_rect hs hi (by omega) blue sub ct cl (nb_sub E t x)
      (nb_sub E (s \ t) x) (nb_mono E sub x) (nb_mono E sdiff_subset x)
      (by omega) (by omega)⟩
  have th : t ⊆ s \ H := fun _ hx =>
    mem_sdiff.mpr ⟨sub hx,fun h => (mem_sdiff.mp (ht h)).2 hx⟩
  have lowH := many_outside red hsub (by
    intro x hx z hz
    refine le_trans ?_ (card_le_card (inter_subset_inter (nb_mono E th x) (nb_mono E th z)))
    have dx := better x hx
    have dz := better z hz
    have c := inter_est (nb_sub E t x) (nb_sub E t z)
    omega)
  have rect : s \ (s \ H) = H := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => Classical.byContradiction fun no => h.2 ⟨h.1,no⟩,
      fun h => ⟨hsub h,fun v => v.2 h⟩⟩
  have out (x) (hx : x ∈ s \ H) : 2*n+4 ≤ (nb E H x).card + 2*m + L.card := by
    have inner : (nb E t x).card < m := by
      by_cases k : x ∈ t
      · have h0 : nb E t x = ∅ := by
          apply eq_empty_of_forall_notMem
          intro z hz
          exact cl x k z (mem_nb.mp hz).1 (mem_nb.mp hz).2
        rw [h0,card_empty]; omega
      exact ll _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,k⟩,(mem_sdiff.mp hx).2⟩)
    have r : nb E (s \ H) x ⊆ nb E t x ∪ L.erase x := by
      intro z hz
      obtain ⟨hz,e⟩ := mem_nb.mp hz
      by_cases k : z ∈ t
      · exact mem_union_left _ (mem_nb.mpr ⟨k,e⟩)
      have ne : z ≠ x := by rintro rfl; exact hi _ e
      exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,k⟩,(mem_sdiff.mp hz).2⟩⟩)
    have q := le_trans (card_le_card r) (card_union_le _ _)
    have d := dg x (mem_sdiff.mp hx).1
    have p := outside_count E s H x
    by_cases k : x ∈ t
    · have u : nb E t x = ∅ := eq_empty_of_forall_notMem (fun y hy => cl x k y (mem_nb.mp hy).1 (mem_nb.mp hy).2)
      have v := card_le_card (erase_subset x L)
      rw [u,card_empty] at q
      omega
    have xL : x ∈ L := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,k⟩,(mem_sdiff.mp hx).2⟩
    have := card_erase_add_one xL
    omega
  have lowZ := many_outside red (sdiff_subset (s:=s) (t:=H)) (by
    intro u hu v hv
    rw [rect]
    have du := out u hu
    have dv := out v hv
    have c := inter_est (nb_sub E H u) (nb_sub E H v)
    have g : L.card + H.card = T.card := card_sdiff_add_card_eq_card ht
    omega)

  by_cases bal : H.card = 2*n+1
  · exact near_balanced hs hi pm size red blue dg hsub bal lowH lowZ
  have mt : Mat E H (m+2) := matching_from_degrees (k:=m+1) hs hi hm lowH
    (degree_two (by omega) hsub blue lowH (by omega)) (by
      rcases pm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega)
  have sep : Disjoint H t := disjoint_left.mpr (fun _ h ht' => (mem_sdiff.mp (ht h)).2 ht')
  apply clique_cost hs pm red blue hsub sub ct cl sep _ mt
  intro y hy
  have loss' := loss (E:=E) (disjoint_left.mp sep hy)
  have v := dg y (hsub hy)
  have u := lowH y hy
  have q := outside_count E s H y
  have count : nb E (s \ H) y ⊆ nb E t y ∪ L := by
    intro z hz
    obtain ⟨hz,e⟩ := mem_nb.mp hz
    by_cases a : z ∈ t
    · exact mem_union_left _ (mem_nb.mpr ⟨a,e⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,a⟩,(mem_sdiff.mp hz).2⟩)
  have num := le_trans (card_le_card count) (card_union_le _ _)
  have g : L.card + H.card = T.card := card_sdiff_add_card_eq_card ht
  omega
end FanSide

theorem tight_floor (hs : Sym E) (hi : Irr E) (pm : (m=5 ∧ n=11) ∨ (m=6 ∧ n=15))
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (hd : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m)
    : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m := by
  by_contra high
  push Not at high
  obtain ⟨x,hx,bad⟩ := high
  have h : s.erase x ⊆ nb E s x ∪ nb (co E) s x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    by_cases e : E x y
    · exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hy,e⟩))
    · exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hy,Ne.symm hne,e⟩))
  have c := le_trans (card_le_card h) (card_union_le _ _)
  rw [card_erase_of_mem hx,size] at c
  obtain ⟨u,sub,uc⟩ := exists_subset_card_eq
    (show 2*n+m-2 ≤ (nb (co E) s x).card by omega)
  have us : u ⊆ s := fun _ h => (mem_nb.mp (sub h)).1
  have nbm : ¬ Mat (co E) u n := fun mt => blue ⟨x,hx,mat_mono mt sub⟩
  obtain ⟨b,bu,hc,cl⟩ := second_rigid hs hi (by omega : 3 ≤ m) (by omega) (by omega : u.card = 2*n+m-2) (fun h' => red (has_mono h' us)) nbm
  have xc (a) (ha : a ∈ b) : co E x a := (mem_nb.mp (sub (bu ha))).2
  have xt : x ∉ b := fun h' => (xc x h').1 rfl
  have sz : 2*n-2 ≤ (insert x b).card := by rw [card_insert_of_notMem xt]; omega
  have ss : insert x b ⊆ s := insert_subset hx (fun _ h' => us (bu h'))
  have cl' : ∀ a ∈ insert x b, ∀ w ∈ insert x b, ¬ E a w := by
    intro a ha w hw
    rcases mem_insert.mp ha with rfl | ma <;> rcases mem_insert.mp hw with rfl | mw
    · exact hi _
    · exact (xc _ mw).2
    · exact fun e => (xc _ ma).2 (hs e)
    · exact cl _ ma _ mw
  obtain ⟨v,vt,cv⟩ := exists_subset_card_eq sz
  exact FanSide.ban_short hs hi pm size red blue hd (Subset.trans vt ss) cv
    (fun z hz w hw => cl' z (vt hz) w (vt hw))





#print axioms tight_floor
end Fan
