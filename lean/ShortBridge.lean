import FirstNear
import ShortPent
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {s t Y Z : Finset V} {m n : ℕ}
namespace FanSide
theorem cut_short (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m) (hn : 5*m ≤ 2*n+3)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (dg : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m)
    (sub : t ⊆ s) (ct : t.card = 2*n-2)
    (cl : ∀ x ∈ t, ∀ y ∈ t, ¬ E x y) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧
      (∀ y ∈ Y, 2*n+3 ≤ (nb E (s \ Y) y).card + 2*m) ∧
      ∀ z ∈ s \ Y, 2*n+3 ≤ (nb E Y z).card + 2*m := by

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
  refine ⟨H,hsub,cH,?_,?_⟩
  · intro x hx
    have d := dg x (hsub hx)
    have l := lowH x hx
    have q := outside_count E s H x
    omega
  · intro x hx
    have d := dg x (mem_sdiff.mp hx).1
    have l := lowZ x hx
    have q := outside_count E s H x
    omega



end FanSide

theorem short_low_side (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m) (hn : 5*m ≤ 2*n+3)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (hd : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m)
    (high : ¬ ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧
      (∀ y ∈ Y, 2*n+3 ≤ (nb E (s \ Y) y).card + 2*m) ∧
      ∀ z ∈ s \ Y, 2*n+3 ≤ (nb E Y z).card + 2*m := by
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
  exact FanSide.cut_short hs hi (by omega : 4 ≤ m) (by omega : 5*m ≤ 2*n+3) size red blue hd (Subset.trans vt ss) cv
    (fun z hz w hw => cl' z (vt hz) w (vt hw))




open Witness
theorem short_on (hs : Sym E) (hi : Irr E)
    (pm : (m=5 ∧ n=12) ∨ (m=6 ∧ n=16)) (size : s.card = 4*n+1)
    (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (tri : (∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m) →
      ∀ {x y : V}, x ∈ s → y ∈ FanSide.keep m E s x →
      Disjoint (FanSide.keep m E s x) (FanSide.keep m E s y)) : False := by
  have hq : m*(m-1) ≤ 2*n := by rcases pm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hd := critical_floor hs hi (by omega) (by omega) hq size red blue
  by_cases high : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m
  · obtain ⟨Y,ys,big,out,back⟩ := short_side hs hi pm size red high (tri high)
    exact basic_cut hs hi (by omega) (by omega) (by omega) hq (by omega) (by omega)
      (by omega) size red blue ys big
      (fun y hy => by have := out y hy; omega) (fun z hz => by have := back z hz; omega)
  obtain ⟨Y,ys,big,out,back⟩ := short_low_side hs hi (by omega) (by omega) size red blue hd high
  exact basic_cut hs hi (by omega) (by omega) (by omega) hq (by omega) (by omega)
    (by omega) size red blue ys big out back

#print axioms short_on
end Fan
