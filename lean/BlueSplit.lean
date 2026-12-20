import FanLower
/-! A near-clique in blue forces a large set with small induced red degrees. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}
  {m n r b : ℕ}

/-- Split the vertices outside the independent set by the number of neighbours
in it. In the low case, extend the independent set by just enough vertices. -/
theorem large_side_of_clique (hI : Irr E) (hm : 2 ≤ m) (size : s.card = 4*n+1)
    (red : ¬ Has E s m) (dg : ∀ x ∈ s, 2*n ≤ (nb E s x).card + r)
    (sub : t ⊆ s) (ct : t.card+b = 2*n)
    (cl : ∀ x ∈ t, ∀ y ∈ t, ¬ E x y)
    (hb : b+3*m+4*r ≤ 2*n) (hc : 2*b+3*m+2*r ≤ 2*n+2) :
    ∃ Y ⊆ s, Y.card = 2*n+1 ∧ ∀ x ∈ Y, (nb E Y x).card < m := by
  let T := s \ t
  let H := T.filter (fun x => m ≤ (nb E t x).card)
  have ht : H ⊆ T := filter_subset _ _
  have cT : T.card = 2*n+b+1 := by
    have := card_sdiff_add_card_eq_card sub
    unfold T; omega
  have hy (x) (hx : x ∈ H) : 2*n ≤ (nb E t x).card + b + m + 2*r := by
    have xs := (mem_sdiff.mp (ht hx)).1
    have d := dg x xs
    have part := outside_count E s t x
    by_contra bad
    let P := nb E t x
    let Q := nb E T x
    have cnt : b + m + r + 1 ≤ Q.card := by unfold Q T; omega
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
  by_cases enough : 2*n+1 ≤ H.card
  · obtain ⟨Y,yh,cy⟩ := exists_subset_card_eq enough
    have ys : Y ⊆ s := Subset.trans (Subset.trans yh ht) sdiff_subset
    have ts : t ⊆ s \ Y := fun _ hx =>
      mem_sdiff.mpr ⟨sub hx,fun h => (mem_sdiff.mp (ht (yh h))).2 hx⟩
    refine ⟨Y,ys,cy,many_outside red ys ?_⟩
    intro x hx z hz
    refine le_trans ?_ (card_le_card (inter_subset_inter (nb_mono E ts x) (nb_mono E ts z)))
    have dx := hy x (yh hx)
    have dz := hy z (yh hz)
    have c := inter_est (nb_sub E t x) (nb_sub E t z)
    omega
  have k := le_card_sdiff H T
  obtain ⟨L,ls,lc⟩ := exists_subset_card_eq (show b+1 ≤ (T \ H).card by omega)
  have sep : Disjoint t L :=
    disjoint_left.mpr (fun x hx hl => (mem_sdiff.mp (mem_sdiff.mp (ls hl)).1).2 hx)
  have ys : t ∪ L ⊆ s := union_subset sub
    (fun _ hx => (mem_sdiff.mp (mem_sdiff.mp (ls hx)).1).1)
  have cy : (t ∪ L).card = 2*n+1 := by
    rw [card_union_of_disjoint sep]; omega
  have limit (x) (hx : x ∈ t ∪ L) : (nb E (t ∪ L) x).card + 1 ≤ m+b := by
    have part := outside_count E (t ∪ L) L x
    have bl := card_le_card (nb_sub E L x)
    have ct' : (t ∪ L) \ L ⊆ t := by
      intro y hy'
      obtain ⟨hy',n⟩ := mem_sdiff.mp hy'
      exact (mem_union.mp hy').resolve_right n
    have tt := card_le_card (nb_mono E ct' x)
    rcases mem_union.mp hx with xt | xl
    · have mt : nb E t x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy'
        exact cl x xt y (mem_nb.mp hy').1 (mem_nb.mp hy').2
      rw [mt,card_empty] at tt
      omega
    · obtain ⟨xt,nh⟩ := mem_sdiff.mp (ls xl)
      have low : ¬ m ≤ (nb E t x).card := fun g => nh (mem_filter.mpr ⟨xt,g⟩)
      have cut : nb E L x ⊆ L.erase x := by
        intro y hy'
        have yl := (mem_nb.mp hy').1
        by_cases eq : x = y
        · exact False.elim (hI x (by simpa [eq] using (mem_nb.mp hy').2))
        exact mem_erase.mpr ⟨Ne.symm eq,yl⟩
      have c := card_le_card cut
      rw [card_erase_of_mem xl] at c
      omega
  have cross (x) (hx : x ∈ t ∪ L) :
      2*n+1 ≤ (nb E (s \ (t ∪ L)) x).card + r + m + b := by
    have d := dg x (ys hx)
    have p := outside_count E s (t ∪ L) x
    have l := limit x hx
    omega
  refine ⟨t ∪ L,ys,cy,many_outside red ys ?_⟩
  intro x hx z hz
  have ax := cross x hx
  have az := cross z hz
  have c := inter_est (nb_sub E (s \ (t ∪ L)) x) (nb_sub E (s \ (t ∪ L)) z)
  have b' := card_sdiff_add_card_eq_card ys
  omega

/-- The unmatched vertices of a maximum red matching inside any red link
form an independent set. -/
theorem clique_from_degree {x : V} (hs : Sym E) (hi : Irr E)
    (red : ¬ Has E s m) (hx : x ∈ s)
    (hd : 2*n+2*m ≤ (nb E s x).card + b + 2) (cap : b ≤ 2*n) :
    ∃ t ⊆ s, t.card+b = 2*n ∧ ∀ y ∈ t, ∀ z ∈ t, ¬ E y z := by
  obtain ⟨k,hk,mt,no⟩ := LocalDegree.getMax
    (show ¬ Mat E (nb E s x) m from fun h => red ⟨x,hx,h⟩)
  obtain ⟨u,hu,sz,um⟩ := LocalDegree.unused mt
  obtain ⟨t,tu,ct⟩ := exists_subset_card_eq (show 2*n-b ≤ u.card by omega)
  refine ⟨t,Subset.trans tu (Subset.trans hu (nb_sub E s x)),by omega,?_⟩
  intro y hy z hz yz
  have yu := tu hy
  have zu := tu hz
  have ne : z ≠ y := by intro eq; subst z; exact hi y yz
  apply no
  refine ⟨z,hu zu,y,hu yu,ne,hs yz,mat_mono um ?_⟩
  intro v hv
  simp only [mem_sdiff,mem_insert,mem_singleton] at hv ⊢
  grind

/-- A conditional upper bound from a single sufficiently high degree. -/
theorem high_degree_forces {x : V} (hs : Sym E) (hi : Irr E) (hm : 2 ≤ m)
    (hn : 2*m ≤ n) (size : s.card = 4*n+1)
    (red : ¬ Has E s m) (dg : ∀ x ∈ s, 2*n ≤ (nb E s x).card + r)
    (hx : x ∈ s) (hd : 2*n+2*m ≤ (nb E s x).card + b + 2)
    (hb : b+3*m+4*r ≤ 2*n) (hc : 2*b+3*m+2*r ≤ 2*n+2)
    (hQ : m*(m-1)+2*r+2*m ≤ 2*n+2) :
    Has (co E) s n := by
  obtain ⟨t,sub,ct,cl⟩ := clique_from_degree (n := n) (b := b) hs hi red hx hd (by omega)
  obtain ⟨Y,ys,cy,low⟩ := large_side_of_clique hi hm size red dg sub ct cl hb hc
  have q := card_sdiff_add_card_eq_card ys
  have cover (y) (hy : y ∈ Y) : 2*n+1 ≤ (nb E (s \ Y) y).card + m + r := by
    have t1 := dg y (ys hy)
    have t2 := low y hy
    have t3 := outside_count E s Y y
    omega
  have outside (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) :
      m*(m-1) ≤ (nb E (s \ Y) y ∩ nb E (s \ Y) z).card := by
    have fy := cover y hy
    have fz := cover z hz
    have c := inter_est (nb_sub E (s \ Y) y) (nb_sub E (s \ Y) z)
    omega
  exact finish_blue_general hs hi hm hn ys (by omega) low
    (centre_general hs hi hm red ys (by omega) outside low)

#print axioms large_side_of_clique
#print axioms high_degree_forces
end Fan
