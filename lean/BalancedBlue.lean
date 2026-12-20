import BalancedSide
import FourTen

/-! The blue-clique branch of a two-sided red cut. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V} {m n : ℕ}
namespace FanSide

/-- Any three points having fewer than m red neighbours in the clique
    would extend it to 2n+1 vertices, still with a red isolate. -/
theorem few_low (hs : Sym E) (hm : 4 ≤ m) (hn : 5*m ≤ n+10)
    (blue : ¬ Has (co E) s n) (sub : t ⊆ s) (ct : t.card = 2*n-2)
    (cl : ∀ x ∈ t, ∀ y ∈ t, ¬ E x y)
    {L : Finset V} (ls : L ⊆ s \ t) (small : ∀ x ∈ L, (nb E t x).card < m) :
    L.card ≤ 2 := by
  by_contra bad
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (Nat.lt_of_not_ge bad)
  let A := ({a,b,c} : Finset V)
  have al : A ⊆ L := by
    intro v hv
    simp only [A,mem_insert,mem_singleton] at hv
    grind
  have ca : A.card = 3 := by simp [A,ab,ac,bc]
  have dis : Disjoint t A := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (ls (al h'))).2 h
  have us : t ∪ A ⊆ s := union_subset sub (Subset.trans al (Subset.trans ls sdiff_subset))
  have cu : (t ∪ A).card = 2*n+1 := by rw [card_union_of_disjoint dis]; omega
  obtain ⟨x,hx,free⟩ := exists_mem_notMem_of_card_lt_card
    (show (nb E t a ∪ nb E t b ∪ nb E t c).card < t.card by
      have h1 := card_union_le (nb E t a) (nb E t b)
      have h2 := card_union_le (nb E t a ∪ nb E t b) (nb E t c)
      have da := small a ha
      have db := small b hb
      have dc := small c hc
      omega)
  have isolated (y) (hy : y ∈ t ∪ A) : ¬ E x y := by
    rcases mem_union.mp hy with h|h
    · exact cl x hx y h
    intro e
    have r := hs e
    simp only [A,mem_insert,mem_singleton] at h
    simp only [mem_union,mem_nb] at free
    grind
  have large : 2*n ≤ ((t ∪ A).erase x).card := by
    rw [card_erase_of_mem (mem_union_left _ hx)]; omega
  have inn : (t ∪ A).erase x ⊆ nb (co E) s x := by
    intro y hy
    obtain ⟨yx,hy⟩ := mem_erase.mp hy
    exact mem_nb.mpr ⟨us hy,yx.symm,isolated y hy⟩
  apply blue
  refine ⟨x,sub hx,mat_mono (blue_match_general (m := m+3) (by omega) large ?_) inn⟩
  intro y hy
  have tLow : (nb E t y).card < m := by
    rcases mem_union.mp (mem_erase.mp hy).2 with h|h
    · have h0 : nb E t y = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        exact cl y h z (mem_nb.mp hz).1 (mem_nb.mp hz).2
      rw [h0,card_empty]
      omega
    exact small y (al h)
  have r : nb E ((t ∪ A).erase x) y ⊆ nb E t y ∪ A := by
    intro z hz
    obtain ⟨hz,e⟩ := mem_nb.mp hz
    rcases mem_union.mp (mem_erase.mp hz).2 with h|h
    · exact mem_union_left _ (mem_nb.mpr ⟨h,e⟩)
    exact mem_union_right _ h
  have q := le_trans (card_le_card r) (card_union_le _ _)
  omega

theorem cut_clique (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m) (hn : 5*m ≤ n+10)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (dg : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m)
    (sub : t ⊆ s) (ct : t.card = 2*n-2)
    (cl : ∀ x ∈ t, ∀ y ∈ t, ¬ E x y) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧
      (∀ y ∈ Y, 2*n+3 ≤ (nb E (s \ Y) y).card + 2*m) ∧
      ∀ z ∈ s \ Y, 2*n+3 ≤ (nb E Y z).card + 2*m := by
  have bound : 7*m ≤ 2*n+6 := by
    by_contra h
    have eq : m = 4 := by omega
    subst m
    exact blue ((four_ten_on hs hi (by omega) size).resolve_left red)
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
  have cL : L.card ≤ 2 := few_low hs hm hn blue sub ct cl sdiff_subset ll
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
  have th : t ⊆ s \ H := fun _ hx =>
    mem_sdiff.mpr ⟨sub hx,fun h => (mem_sdiff.mp (ht h)).2 hx⟩
  have lowH := many_outside red hsub (by
    intro x hx z hz
    refine le_trans ?_ (card_le_card (inter_subset_inter (nb_mono E th x) (nb_mono E th z)))
    have dx := hy x hx
    have dz := hy z hz
    have c := inter_est (nb_sub E t x) (nb_sub E t z)
    omega)
  have rect : s \ (s \ H) = H := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => Classical.byContradiction fun no => h.2 ⟨h.1,no⟩,
      fun h => ⟨hsub h,fun v => v.2 h⟩⟩
  have out (x) (hx : x ∈ s \ H) : 2*n+1 ≤ (nb E H x).card + 2*m := by
    have inner : (nb E t x).card < m := by
      by_cases k : x ∈ t
      · have h0 : nb E t x = ∅ := by
          apply eq_empty_of_forall_notMem
          intro z hz
          exact cl x k z (mem_nb.mp hz).1 (mem_nb.mp hz).2
        rw [h0,card_empty]; omega
      exact ll _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,k⟩,(mem_sdiff.mp hx).2⟩)
    have r : nb E (s \ H) x ⊆ nb E t x ∪ L := by
      intro z hz
      obtain ⟨hz,e⟩ := mem_nb.mp hz
      by_cases k : z ∈ t
      · exact mem_union_left _ (mem_nb.mpr ⟨k,e⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,k⟩,(mem_sdiff.mp hz).2⟩)
    have q := le_trans (card_le_card r) (card_union_le _ _)
    have d := dg x (mem_sdiff.mp hx).1
    have p := outside_count E s H x
    omega
  have lowZ := many_outside red (sdiff_subset (s:=s) (t:=H)) (by
    intro u hu v hv
    rw [rect]
    have du := out u hu
    have dv := out v hv
    have c := inter_est (nb_sub E H u) (nb_sub E H v)
    have g := card_le_card ht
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

theorem balanced_blue (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m) (hn : 5*m ≤ n+10)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (hd : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧
      (∀ y ∈ Y, 2*n+3 ≤ (nb E (s \ Y) y).card + 2*m) ∧
      ∀ z ∈ s \ Y, 2*n+3 ≤ (nb E Y z).card + 2*m := by
  by_cases high : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m
  · obtain ⟨Y,ys,cy,a,b⟩ := balanced_ten hs hi hm hn size red high
    exact ⟨Y,ys,cy,fun x hx => by have := a x hx; omega,fun x hx => by have := b x hx; omega⟩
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
  exact FanSide.cut_clique hs hi hm hn size red blue hd (Subset.trans vt ss) cv
    (fun z hz w hw => cl' z (vt hz) w (vt hw))

#print axioms balanced_blue
end Fan
