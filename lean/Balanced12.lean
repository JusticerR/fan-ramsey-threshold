import BalancedBlue
import Witness
import Parity

/-! Replacing one vertex of a retained pentagon by a common neighbour
    of its two adjacent vertices improves the density threshold. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}
variable {x y z a b c d e : V} {m n : ℕ}
namespace FanSide

private theorem lossTwelve (E : V → V → Prop) (s : Finset V) (x y z : V) :
    (nb E s z).card ≤ (nb E (s \ {x,y}) z).card + 2 := by
  have eq : nb E (s \ {x,y}) z = nb E s z \ {x,y} := by
    ext a
    simp only [mem_nb,mem_sdiff]
    grind
  rw [eq]
  have p := le_card_sdiff ({x,y} : Finset V) (nb E s z)
  have b : ({x,y} : Finset V).card ≤ 2 := card_le_two
  omega

/-- First match those points with many neighbours outside the marked set.
The remaining high-degree points can be matched greedily. -/
private theorem flexibleTwelve (hi : Irr E) {k : ℕ} (st : t ⊆ s) (ct : t.card = k)
    (hd : ∀ a ∈ t, 2*k ≤ (nb E s a).card+1 ∨ k ≤ (nb E s a \ t).card) : Mat E s k := by
  induction k generalizing s t with
  | zero => simp [Mat]
  | succ k ih =>
    by_cases done : ∀ a ∈ t, 2*(k+1) ≤ (nb E s a).card+1
    · exact marked hi st ct done
    obtain ⟨a,ha,low⟩ : ∃ a ∈ t, ¬ 2*(k+1) ≤ (nb E s a).card+1 := by
      by_contra nope
      exact done (fun v hv => Classical.byContradiction (fun e => nope ⟨v,hv,e⟩))
    have da := (hd a ha).resolve_left low
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (nb E s a \ t).card by omega)
    obtain ⟨hb,nt⟩ := mem_sdiff.mp hb
    obtain ⟨hb,e⟩ := mem_nb.mp hb
    have ne : a ≠ b := by intro he; exact hi _ (he ▸ e)
    have ca := card_erase_add_one ha
    refine ⟨a,st ha,b,hb,ne,e,ih (t := t.erase a) ?_ (by omega) ?_⟩
    · intro v hv
      obtain ⟨na,ht⟩ := mem_erase.mp hv
      refine mem_sdiff.mpr ⟨st ht,?_⟩
      simp only [mem_insert,mem_singleton]
      grind
    · intro v hv
      rcases hd v (mem_erase.mp hv).2 with l|r
      · left
        have := lossTwelve E s a b v
        omega
      right
      have sub' : (nb E s v \ t) \ {b} ⊆ nb E (s \ {a,b}) v \ t.erase a := by
        intro w hw
        simp only [mem_sdiff,mem_nb,mem_insert,mem_singleton,mem_erase] at hw ⊢
        grind
      have t1 := card_le_card sub'
      have t2 := le_card_sdiff ({b} : Finset V) (nb E s v \ t)
      rw [card_singleton] at t2
      omega

structure TwelveDense (m n : ℕ) (E : V → V → Prop) (s : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  large : 7 ≤ m
  threshold : 5*m ≤ n+12
  size : s.card = 4*n+1
  red : ¬ Has E s m
  bound : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m

namespace TwelveDense
variable (g : TwelveDense m n E s)
include g

theorem floor_degree (hx : x ∈ s) : 2*n+4 ≤ (keep m E s x).card + 2*m := by
  have a := g.bound x hx
  have b := limit g.irr g.red hx
  have c := counts m E s x
  omega

theorem triangle_bound (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (hz : z ∈ keep m E s x) (hz' : z ∈ keep m E s y) :
    7*m ≤ (nb E s x ∩ nb E s y).card + (nb E s x ∩ nb E s z).card +
      (nb E s y ∩ nb E s z).card + 16 ∧
    m ≤ ((nb E s x ∩ nb E s z) \ (nb E s x ∩ nb E s y)).card := by
  have a := g.bound x hx
  have b := g.bound y (sub m E s x hy)
  have c := g.bound z (sub m E s x hz)
  have u := (kept.mp hy).2.2
  have w := (kept.mp hz').2.2
  have eq := card_union_add_card_inter (nb E s x) (nb E s y)
  have r := inter_est (union_subset (nb_sub E s x) (nb_sub E s y)) (nb_sub E s z)
  rw [union_inter_distrib_right] at r
  have k := card_union_add_card_inter (nb E s x ∩ nb E s z) (nb E s y ∩ nb E s z)
  have sz := g.size
  have hn := g.threshold
  have hm := g.large
  rw [card_sdiff]
  have rwInt : (nb E s x ∩ nb E s y) ∩ (nb E s x ∩ nb E s z) =
      (nb E s x ∩ nb E s z) ∩ (nb E s y ∩ nb E s z) := by
    ext i
    simp only [mem_inter]
    grind
  rw [rwInt]
  omega

theorem short_edge (hx : x ∈ s) (hy : y ∈ keep m E s x) :
    ((nb E s x ∩ nb E s y) \ hubs m E s y).card < m := by
  by_contra bad
  obtain ⟨t,ht,tc⟩ := exists_subset_card_eq (Nat.le_of_not_lt bad)
  have ts : t ⊆ nb E s x := fun _ h => (mem_inter.mp (mem_sdiff.mp (ht h)).1).1
  apply g.red
  refine ⟨x,hx,flexibleTwelve g.irr ts tc ?_⟩
  intro a ha
  obtain ⟨hA,nH⟩ := mem_sdiff.mp (ht ha)
  obtain ⟨ax,ay⟩ := mem_inter.mp hA
  by_cases h : 2*m ≤ (nb E (nb E s x) a).card+1
  · exact Or.inl h
  right
  have xw : a ∈ keep m E s x := mem_sdiff.mpr ⟨ax, fun hh => h (mem_filter.mp hh).2⟩
  have yw : a ∈ keep m E s y := mem_sdiff.mpr ⟨ay,nH⟩
  rw [codeg]
  refine le_trans (g.triangle_bound hx hy xw yw).2 (card_le_card ?_)
  intro p hp
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨h1, fun hh => h2 (mem_sdiff.mp (ht hh)).1⟩

theorem triangle (hx : x ∈ s) (hy : y ∈ keep m E s x) :
    Disjoint (keep m E s x) (keep m E s y) := by
  apply disjoint_left.mpr
  intro z hz hz'
  have hy' := sub m E s x hy
  have hz0 := sub m E s x hz
  have first := g.short_edge hx hy
  have next := g.short_edge hz0 (flip g.sym hy' hz')
  have cap := limit g.irr g.red hy'
  have cover : nb E s y ∩ (nb E s x ∪ nb E s z) ⊆
      ((nb E s x ∩ nb E s y) \ hubs m E s y) ∪
      ((nb E s z ∩ nb E s y) \ hubs m E s y) ∪ hubs m E s y := by
    intro i hi
    simp only [mem_inter,mem_union,mem_sdiff] at hi ⊢
    grind
  have up := le_trans (card_le_card cover) (card_union_le _ _)
  have add := card_union_le ((nb E s x ∩ nb E s y) \ hubs m E s y)
    ((nb E s z ∩ nb E s y) \ hubs m E s y)
  have inter := inter_est (nb_sub E s y) (union_subset (nb_sub E s x) (nb_sub E s z))
  have un := card_union_add_card_inter (nb E s x) (nb E s z)
  have tx := g.bound x hx
  have ty := g.bound y hy'
  have tz := g.bound z hz0
  have f := (kept.mp hz).2.2
  have hm := g.large
  have hn := g.threshold
  have sz := g.size
  omega

theorem cap (hx : x ∈ s) : (hubs m E s x).card < m := limit g.irr g.red hx

theorem spare (hx : x ∈ s) {k : ℕ} (eq : (hubs m E s x).card + k = m) :
    ¬ Mat E (keep m E s x) k := by
  intro mt
  obtain ⟨T,tk,ct,mt⟩ := Witness.pack mt
  have ts : T ⊆ nb E s x := fun _ h => (mem_sdiff.mp (tk h)).1
  have ht : hubs m E s x ⊆ nb E s x \ T := fun _ h =>
    mem_sdiff.mpr ⟨hub_sub m E s x h,fun r => (mem_sdiff.mp (tk r)).2 h⟩
  have mat := marked g.irr ht rfl (by
    intro v hv
    have h := (mem_filter.mp hv).2
    have q := outside_count E (nb E s x) T v
    have c := card_le_card (nb_sub E T v)
    omega)
  apply g.red
  refine ⟨x,hx,?_⟩
  rw [← eq]
  exact Witness.join mt mat ts sdiff_subset (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)

theorem high_bound (hx : x ∈ s) {k : ℕ} (eq : (hubs m E s x).card + (k+1) = m) :
    ((keep m E s x).filter (fun i => k < (nb E (keep m E s x) i).card)).card ≤ 3*k := by
  let A := keep m E s x
  let B := A.filter (fun i => k < (nb E A i).card)
  have no := g.spare hx eq
  obtain ⟨j,hj,jm,jno⟩ := LocalDegree.getMax no
  obtain ⟨U,us,cu,um⟩ := LocalDegree.unused jm
  by_contra bad
  change ¬ B.card ≤ 3*k at bad
  have uu : U ⊆ A := us
  have card : k+1 ≤ (B ∩ U).card := by
    have h := inter_est (show B ⊆ A from filter_subset _ _) uu
    change U.card + 2*j = A.card at cu
    omega
  apply no
  refine across (Subset.trans inter_subset_right uu) sdiff_subset
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2) card ?_
  intro a ha
  obtain ⟨ha,au⟩ := mem_inter.mp ha
  have pa := (mem_filter.mp ha).2
  refine le_trans pa (card_le_card ?_)
  intro v hv
  obtain ⟨hv,e⟩ := mem_nb.mp hv
  refine mem_nb.mpr ⟨mem_sdiff.mpr ⟨hv,?_⟩,e⟩
  intro vu
  have av : a ≠ v := by intro h; exact g.irr _ (h ▸ e)
  apply jno
  refine ⟨a,us au,v,us vu,av,e,mat_mono um ?_⟩
  intro b hb
  simp only [mem_sdiff,mem_insert,mem_singleton] at hb ⊢
  grind

theorem budget (hx : x ∈ s) :
    2*n+3 ≤ (keep m E s x).card + (hubs m E s x).card + m := by
  rw [counts]
  exact g.bound x hx

theorem total (r : Ring m E s a b c d e) :
    5*m+(holes m E s a b c d e).card ≤ 11+(hubs m E s a).card +
      (hubs m E s b).card + (hubs m E s c).card + (hubs m E s d).card +
      (hubs m E s e).card := by
  have f := deficit_bound (sub m E s a) (sub m E s b) (sub m E s c)
    (sub m E s d) (sub m E s e) (g.triangle r.ha r.ab) (g.triangle r.rot.ha r.bc)
    (g.triangle r.rot.rot.ha r.cd) (g.triangle r.rot.rot.rot.ha r.de)
    (g.triangle r.rot.rot.rot.rot.ha r.ea)
  have f1 := g.budget r.ha
  have f2 := g.budget r.rot.ha
  have f3 := g.budget r.rot.rot.ha
  have f4 := g.budget r.rot.rot.rot.ha
  have f5 := g.budget r.rot.rot.rot.rot.ha
  have sz := g.size
  have hn := g.threshold
  unfold holes
  omega


theorem common (r : Ring m E s a b c d e) :
    3*m+6 ≤ (keep m E s b ∩ keep m E s e).card + (hubs m E s b).card +
      (hubs m E s e).card := by
  have sep : ¬ (keep m E s a ∩ (keep m E s b ∪ keep m E s e)).Nonempty := by
    rintro ⟨i,hi⟩
    obtain ⟨ia,h⟩ := mem_inter.mp hi
    rcases mem_union.mp h with ib | ie
    · exact disjoint_left.mp (g.triangle r.ha r.ab) ia ib
    · exact disjoint_left.mp (g.triangle r.rot.rot.rot.rot.ha r.ea) ie ia
  have u := inter_out (sub m E s a) (union_subset (sub m E s b) (sub m E s e)) sep
  have be := card_union_add_card_inter (keep m E s b) (keep m E s e)
  have ba := g.floor_degree r.ha
  have bb := g.budget r.rot.ha
  have bb' := g.budget r.rot.rot.rot.rot.ha
  have hm := g.large
  have sz := g.size
  have hn := g.threshold
  omega

theorem away (r : Ring m E s a b c d e) : m ≤ (hubs m E s c).card + 1 := by
  let k := m-1-(hubs m E s b).card
  let l := m-1-(hubs m E s e).card
  have be : (hubs m E s b).card + (k+1) = m := by
    have := g.cap r.rot.ha
    unfold k
    omega
  have ee : (hubs m E s e).card + (l+1) = m := by
    have := g.cap r.rot.rot.rot.rot.ha
    unfold l
    omega
  let B := (keep m E s b).filter (fun i => k < (nb E (keep m E s b) i).card)
  let F := (keep m E s e).filter (fun i => l < (nb E (keep m E s e) i).card)
  have cb : B.card ≤ 3*k := g.high_bound r.rot.ha be
  have ce : F.card ≤ 3*l := g.high_bound r.rot.rot.rot.rot.ha ee
  have hb := g.cap r.rot.ha
  have hc := g.cap r.rot.rot.ha
  have hd := g.cap r.rot.rot.rot.ha
  have he := g.cap r.rot.rot.rot.rot.ha
  have hm := g.large
  obtain ⟨u,hu,nu⟩ := exists_mem_notMem_of_card_lt_card
    (show (B ∪ F).card < (keep m E s b ∩ keep m E s e).card by
      have ha := g.cap r.ha
      have tot := g.total r
      have b := card_union_le B F
      have c := g.common r
      omega)
  obtain ⟨ub,ue⟩ := mem_inter.mp hu
  have rb : (nb E (keep m E s b) u).card ≤ k := Nat.le_of_not_lt
    (fun h => nu (mem_union_left _ (mem_filter.mpr ⟨ub,h⟩)))
  have re : (nb E (keep m E s e) u).card ≤ l := Nat.le_of_not_lt
    (fun h => nu (mem_union_right _ (mem_filter.mpr ⟨ue,h⟩)))
  have f : Ring m E s u b c d e :=
    ⟨sub m E s b ub,flip g.sym r.rot.ha ub,r.bc,r.cd,r.de,ue⟩
  let U := holes m E s u b c d e
  have cover : hubs m E s u ⊆ nb E (keep m E s b) u ∪ nb E (keep m E s e) u ∪ U := by
    intro i hi
    obtain ⟨hs,ei⟩ := mem_nb.mp (hub_sub m E s u hi)
    have ni : i ∉ keep m E s u := fun h => (mem_sdiff.mp h).2 hi
    by_cases v : i ∈ keep m E s b
    · exact mem_union_left _ (mem_union_left _ (mem_nb.mpr ⟨v,ei⟩))
    by_cases w : i ∈ keep m E s e
    · exact mem_union_left _ (mem_union_right _ (mem_nb.mpr ⟨w,ei⟩))
    exact mem_union_right _ (by simp [U,holes,deficit,hs,ni,v,w])
  have card := le_trans (card_le_card cover) (card_union_le _ _)
  have sum := card_union_le (nb E (keep m E s b) u) (nb E (keep m E s e) u)
  have tot := g.total f
  unfold U at *
  omega

theorem full (r : Ring m E s a b c d e) : m ≤ (hubs m E s a).card + 1 :=
  g.away r.rot.rot.rot

theorem hole_eq (r : Ring m E s a b c d e) : hubs m E s a = holes m E s a b c d e := by
  apply eq_of_subset_of_card_le
  · intro i hi
    have ni : i ∉ keep m E s a := fun h => (mem_sdiff.mp h).2 hi
    obtain ⟨hs,eai⟩ := mem_nb.mp (hub_sub m E s a hi)
    have hm := g.large
    have h1 : i ∉ keep m E s b := fun h =>
      covered g.irr g.red (by omega) r.rot.ha (g.full r.rot) (flip g.sym r.ha r.ab) h eai
    have h2 : i ∉ keep m E s e := fun h =>
      covered g.irr g.red (by omega) r.rot.rot.rot.rot.ha (g.full r.rot.rot.rot.rot) r.ea h eai
    simp [holes,deficit,hs,ni,h1,h2]
  · have hb := g.cap r.rot.ha
    have hc := g.cap r.rot.rot.ha
    have hd := g.cap r.rot.rot.rot.ha
    have he := g.cap r.rot.rot.rot.rot.ha
    have hm := g.large
    have tot := g.total r
    omega

theorem pentagon (r : Ring m E s a b c d e) : False := by
  have hm := g.large
  have hb := g.full r.rot
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (hubs m E s b).card by omega)
  have hy' := (mem_nb.mp (hub_sub m E s b hy)).1
  have ob : keep m E s b ∩ keep m E s e ⊆ hubs m E s y := by
    intro i hi
    obtain ⟨ib,ie⟩ := mem_inter.mp hi
    have f : Ring m E s i b c d e :=
      ⟨sub m E s b ib,flip g.sym r.rot.ha ib,r.bc,r.cd,r.de,ie⟩
    apply hub_flip g.sym f.ha
    rwa [g.hole_eq f,roll,← g.hole_eq f.rot]
  have t := g.common r
  have u := card_le_card ob
  have cb := g.cap r.rot.ha
  have ce := g.cap r.rot.rot.rot.rot.ha
  have cy := g.cap hy'
  omega

end TwelveDense

/-- Any three points having fewer than m red neighbours in the clique
    would extend it to 2n+1 vertices, still with a red isolate. -/
theorem few_low12 (hs : Sym E) (hm : 7 ≤ m) (hn : 5*m ≤ n+12)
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

theorem cut_clique12 (hs : Sym E) (hm : 7 ≤ m) (hn : 5*m ≤ n+12)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (dg : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m)
    (sub : t ⊆ s) (ct : t.card = 2*n-2)
    (cl : ∀ x ∈ t, ∀ y ∈ t, ¬ E x y) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧
      (∀ y ∈ Y, 2*n+3 ≤ (nb E (s \ Y) y).card + 2*m) ∧
      ∀ z ∈ s \ Y, 2*n+3 ≤ (nb E Y z).card + 2*m := by
  have bound : 7*m ≤ 2*n+6 := by omega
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
  have cL : L.card ≤ 2 := few_low12 hs hm hn blue sub ct cl sdiff_subset ll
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

theorem balanced_twelve (hs : Sym E) (hi : Irr E) (hm : 7 ≤ m) (hn : 5*m ≤ n+12)
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (hd : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧
      (∀ y ∈ Y, 2*n+3 ≤ (nb E (s \ Y) y).card + 2*m) ∧
      ∀ z ∈ s \ Y, 2*n+3 ≤ (nb E Y z).card + 2*m := by
  by_cases high : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m
  · have g : FanSide.TwelveDense m n E s := ⟨hs,hi,hm,hn,size,red,high⟩
    obtain ⟨Y,ys,cy,a,b⟩ := FanSide.two_sides (m := m) (r := 4) hs size (by omega)
      (fun _ hx => g.floor_degree hx) (fun _ hx _ hy => g.triangle hx hy)
      (fun a b c d e f => g.pentagon ⟨a,b,c,d,e,f⟩)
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
  exact FanSide.cut_clique12 hs hm hn size red blue hd (Subset.trans vt ss) cv
    (fun z hz w hw => cl' z (vt hz) w (vt hw))

#print axioms balanced_twelve
end Fan
