import Balanced12
import Resolution
import ExcessSharp
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V} {m n : ℕ}
namespace FanSide

theorem rect_open (hs : Sym E) (hi : Irr E) (hn : 6 ≤ n)
    (blue : ¬ Has (co E) s n) (sub : t ⊆ s) (ct : t.card = 2*n-2)
    (cl : ∀ a ∈ t, ∀ b ∈ t, ¬ E a b)
    {P Q : Finset V} (hp : P ⊆ t) (hq : Q ⊆ s \ t)
    (pc : 4 ≤ P.card) (qc : 3 ≤ Q.card) :
    ∃ x ∈ P, ∃ y ∈ Q, E x y := by
  by_contra bad
  have hxy (x) (hx : x ∈ P) (y) (hy : y ∈ Q) : co E x y := by
    refine ⟨?_, fun h => bad ⟨x,hx,y,hy,h⟩⟩
    intro h
    exact (mem_sdiff.mp (hq hy)).2 (h ▸ hp hx)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
  have size := card_erase_of_mem hx
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < (P.erase x).card by omega)
  obtain ⟨p,pQ,q,qQ,r,rQ,pq,pr,qr⟩ := two_lt_card.mp qc
  have hp0 := hq pQ
  have hq0 := hq qQ
  have hr0 := hq rQ
  have inQ (v) (hv : v ∈ Q) : v ∈ nb (co E) s x :=
    mem_nb.mpr ⟨(mem_sdiff.mp (hq hv)).1, hxy x hx v hv⟩
  have inT (v) (hv : v ∈ t) (ne : v ≠ x) : v ∈ nb (co E) s x :=
    mem_nb.mpr ⟨sub hv,ne.symm,cl _ (hp hx) _ hv⟩
  obtain ⟨ax,ap⟩ := mem_erase.mp ha
  obtain ⟨bx,bp⟩ := mem_erase.mp hb
  obtain ⟨cx,cp⟩ := mem_erase.mp hc
  have at' := hp ap
  have bt := hp bp
  have ct := hp cp
  have an := inT a at' ax
  have bn := inT b bt bx
  have cn := inT c ct cx
  have pn := inQ p pQ
  have qn := inQ q qQ
  have rn := inQ r rQ
  have a_p := hxy a ap p pQ
  have b_q := hxy b bp q qQ
  have c_r := hxy c cp r rQ
  let rest := t \ {x,a,b,c}

  have big : 2*(n-3) ≤ rest.card := by
    have l := le_card_sdiff ({x,a,b,c} : Finset V) t
    have k : ({x,a,b,c} : Finset V).card ≤ 4 := card_le_four
    have eq := ct
    unfold rest
    omega
  have sparse (y) (hy : y ∈ rest) : (nb E rest y).card ≤ 2 := by
    have no : nb E rest y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hz,e⟩ := mem_nb.mp hz
      exact cl y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1 e
    simp [no]
  have m := blue_match hs hi (by omega : 3 ≤ n-3) big sparse
  have inside : rest ⊆ ((nb (co E) s x \ {a,p}) \ {b,q}) \ {c,r} := by
    intro z hz
    obtain ⟨zt,zn⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton] at zn
    have k := inT z zt (by grind)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hp0 hq0 hr0 ⊢
    grind
  apply blue
  refine ⟨x,sub (hp hx),?_⟩
  rw [← Nat.sub_add_cancel (show 3 ≤ n by omega)]
  refine ⟨a,an,p,pn,a_p.1,a_p,b,?_,q,?_,b_q.1,b_q,c,?_,r,?_,c_r.1,c_r,mat_mono m inside⟩ <;>
    simp only [mem_sdiff,mem_insert,mem_singleton] at hp0 hq0 hr0 ⊢ <;> grind



theorem take_rect {u P Q : Finset V} (hs : Sym E) (hi : Irr E) (hn : 6 ≤ n)
    (blue : ¬ Has (co E) s n) (sub : t ⊆ s) (ct : t.card = 2*n-2)
    (cl : ∀ a ∈ t, ∀ b ∈ t, ¬ E a b)
    (hp : P ⊆ t) (hq : Q ⊆ s \ t) (pu : P ⊆ u) (qu : Q ⊆ u)
    (pc : m+3 ≤ P.card) (qc : m+2 ≤ Q.card) : Mat E u m := by
  induction m generalizing P Q u with
  | zero => trivial
  | succ m ih =>
    obtain ⟨x,hx,y,hy,e⟩ := rect_open hs hi hn blue sub ct cl hp hq (by omega) (by omega)
    have sep (a) (ha : a ∈ P) (b) (hb : b ∈ Q) : a ≠ b := by
      rintro rfl
      exact (mem_sdiff.mp (hq hb)).2 (hp ha)
    refine ⟨x,pu hx,y,qu hy,sep x hx y hy,e,ih (P:=P.erase x) (Q:=Q.erase y)
      (Subset.trans (erase_subset _ _) hp) (Subset.trans (erase_subset _ _) hq) ?_ ?_ ?_ ?_⟩
    · intro v hv
      obtain ⟨ne,hv⟩ := mem_erase.mp hv
      exact mem_sdiff.mpr ⟨pu hv,by simp [ne,sep v hv y hy]⟩
    · intro v hv
      obtain ⟨ne,hv⟩ := mem_erase.mp hv
      exact mem_sdiff.mpr ⟨qu hv,by simp [ne,(sep x hx v hv).symm]⟩
    · rw [card_erase_of_mem hx]; omega
    · rw [card_erase_of_mem hy]; omega
theorem few_low_open (hs : Sym E) (hm : 4 ≤ m) (hn : 2*m+1 ≤ n)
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

theorem cut_open (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m) (hn : 5*m+1 ≤ 2*n)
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
#print axioms FanSide.cut_open
end Fan
