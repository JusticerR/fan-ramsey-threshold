import OpenCut
import Balanced12
import Unbalanced

/-! In a retained pentagon, account for every red incidence inside
    the two links adjacent to a given position. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}
variable {x y z a b c d e : V} {m n : ℕ}
namespace FanSide

structure ShortDense (m n : ℕ) (E : V → V → Prop) (s : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  large : (m=5 ∧ n=12) ∨ (m=6 ∧ n=16)
  size : s.card = 4*n+1
  red : ¬ Has E s m
  bound : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m

namespace ShortDense
variable (g : ShortDense m n E s)
include g

theorem floor_degree (hx : x ∈ s) : 2*n+4 ≤ (keep m E s x).card + 2*m := by
  have a := g.bound x hx
  have b := limit g.irr g.red hx
  have c := counts m E s x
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

variable (tri : ∀ {x y : V}, x ∈ s → y ∈ keep m E s x → Disjoint (keep m E s x) (keep m E s y))

theorem budget (hx : x ∈ s) :
    2*n+3 ≤ (keep m E s x).card + (hubs m E s x).card + m := by
  rw [counts]
  exact g.bound x hx

include tri
theorem common (r : Ring m E s a b c d e) :
    2*n ≤ (keep m E s b ∩ keep m E s e).card + (hubs m E s b).card +
      (hubs m E s e).card + 4*m-9 := by
  have sep : ¬ (keep m E s a ∩ (keep m E s b ∪ keep m E s e)).Nonempty := by
    rintro ⟨i,hi⟩
    obtain ⟨ia,h⟩ := mem_inter.mp hi
    rcases mem_union.mp h with ib | ie
    · exact disjoint_left.mp (tri r.ha r.ab) ia ib
    · exact disjoint_left.mp (tri r.rot.rot.rot.rot.ha r.ea) ie ia
  have u := inter_out (sub m E s a) (union_subset (sub m E s b) (sub m E s e)) sep
  have be := card_union_add_card_inter (keep m E s b) (keep m E s e)
  have ba := g.floor_degree r.ha
  have bb := g.budget r.rot.ha
  have bb' := g.budget r.rot.rot.rot.rot.ha
  have hm := g.large
  have sz := g.size

  omega

theorem away (r : Ring m E s a b c d e) : 2*n+9 ≤ (keep m E s b ∩ keep m E s e).card + 5*m := by
  by_contra bad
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
      have b := card_union_le B F
      have c := g.common tri r
      omega)
  obtain ⟨ub,ue⟩ := mem_inter.mp hu
  have rb : (nb E (keep m E s b) u).card ≤ k := Nat.le_of_not_lt
    (fun h => nu (mem_union_left _ (mem_filter.mpr ⟨ub,h⟩)))
  have re : (nb E (keep m E s e) u).card ≤ l := Nat.le_of_not_lt
    (fun h => nu (mem_union_right _ (mem_filter.mpr ⟨ue,h⟩)))

  have f := g.bound u (sub m E s b ub)
  have rr := inter_est (nb_sub E s u) (union_subset (sub m E s b) (sub m E s e))
  have rem : nb E s u ∩ (keep m E s b ∪ keep m E s e) ⊆
      nb E (keep m E s b) u ∪ nb E (keep m E s e) u := by
    intro v hv
    simp only [mem_inter,mem_union,mem_nb] at hv ⊢
    grind
  have h := le_trans (card_le_card rem) (card_union_le _ _)
  have add := card_union_add_card_inter (keep m E s b) (keep m E s e)
  have sb := g.budget r.rot.ha
  have se := g.budget r.rot.rot.rot.rot.ha
  have sz := g.size
  omega


theorem inner (hx : x ∈ s) :
    ∀ z ∈ keep m E s x, (nb E (keep m E s x) z).card < m := by
  intro z hz
  apply lt_of_le_of_lt _ (g.cap (sub m E s x hz))
  apply card_le_card
  intro v hv
  obtain ⟨hv,ev⟩ := mem_nb.mp hv
  by_contra nh
  exact disjoint_left.mp (tri hx hz) hv
    (show v ∈ keep m E s z from mem_sdiff.mpr ⟨mem_nb.mpr ⟨sub m E s x hv,ev⟩,nh⟩)

theorem bill (hx : x ∈ s) :
    let A := keep m E s x
    5 * (∑ z ∈ A, (nb E A z).card) + 14*((n+1-m)*(n+2-m)) ≤ 7*((n+1-m)*A.card) := by
  let A := keep m E s x
  have hm := g.large
  have cap := g.cap hx
  have low := g.inner tri hx
  have bud := g.budget hx
  obtain ⟨k,hk,mt,no⟩ := LocalDegree.getMax
    (g.spare hx (show (hubs m E s x).card + (m - (hubs m E s x).card) = m by omega))
  obtain ⟨U,hu,cu,mu⟩ := LocalDegree.unused mt
  have b := exposed_incidence_bound g.sym g.irr (by omega : 4 ≤ m) low hu mu no
  rw [degree_switch g.sym] at b
  have d : (∑ v ∈ A \ U, (nb E A v).card) ≤ (A \ U).card * (m-1) := by
    rw [← sum_const_nat (s:=A \ U) (f:=fun _ => m-1) (m:=m-1) (by intros; rfl)]
    exact sum_le_sum fun z hz => by have := low z (mem_sdiff.mp hz).1; unfold A; omega
  change 5 * (∑ z ∈ A, (nb E A z).card) + 14*((n+1-m)*(n+2-m)) ≤ 7*((n+1-m)*A.card)
  have c : (A \ U).card = 2*k := by rw [card_sdiff_of_subset hu]; omega
  rw [c] at d
  rw [← sum_sdiff (show U ⊆ A from hu)]
  unfold A at *
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

omit tri in
theorem price (_hx : x ∈ s) (_hy : y ∈ s) (z) (hz : z ∈ keep m E s x ∩ keep m E s y) :
    (keep m E s x).card + (keep m E s y).card ≤
      (keep m E s x ∩ keep m E s y).card + 3*(n+2-m) +
      ((nb E (keep m E s x) z).card + (nb E (keep m E s y) z).card) := by
  have f := g.bound z (sub m E s x (mem_inter.mp hz).1)
  have rr := inter_est (nb_sub E s z) (union_subset (sub m E s x) (sub m E s y))
  have rem : nb E s z ∩ (keep m E s x ∪ keep m E s y) ⊆
      nb E (keep m E s x) z ∪ nb E (keep m E s y) z := by
    intro v hv
    simp only [mem_inter,mem_union,mem_nb] at hv ⊢
    grind
  have h := le_trans (card_le_card rem) (card_union_le _ _)
  have add := card_union_add_card_inter (keep m E s x) (keep m E s y)
  have sz := g.size
  have hm := g.large
  omega

theorem charge (r : Ring m E s a b c d e) :
    let B := keep m E s b
    let F := keep m E s e
    let I := B ∩ F
    let w := n+1-m
    w*B.card + w*F.card ≤ w*I.card + 3*(w*(n+2-m)) +
      (∑ z ∈ I, (nb E B z).card) + (∑ z ∈ I, (nb E F z).card) := by
  let B := keep m E s b
  let F := keep m E s e
  let I := B ∩ F
  let w := n+1-m
  let p := B.card + F.card - (I.card + 3*(n+2-m))
  have ci : w ≤ I.card := by
    have h := g.away tri r
    have h' := g.large
    unfold I B F w
    omega
  have low (z) (hz : z ∈ I) : p ≤ (nb E B z).card + (nb E F z).card :=
    Nat.sub_le_iff_le_add'.mpr (g.price r.rot.ha r.rot.rot.rot.rot.ha z hz)
  have l := sum_le_sum low
  rw [sum_const_nat (m:=p) (by intros; rfl),sum_add_distrib] at l
  have c := le_trans (Nat.mul_le_mul_right p ci) l
  have a : B.card + F.card ≤ I.card + 3*(n+2-m) + p := by unfold p; omega
  have b := Nat.mul_le_mul_left w a
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm w 3] at b
  change w*B.card + w*F.card ≤ w*I.card + 3*(w*(n+2-m)) +
      (∑ z ∈ I, (nb E B z).card) + (∑ z ∈ I, (nb E F z).card)
  omega

theorem share (r : Ring m E s a b c d e) :
    let A := keep m E s a
    let I := keep m E s c ∩ A
    let J := A ∩ keep m E s d
    let w := n+1-m
    w*I.card + w*J.card ≤ w*A.card ∧
    5*((∑ z ∈ I, (nb E A z).card) + (∑ z ∈ J, (nb E A z).card)) +
      14*(w*(n+2-m)) ≤ 7*(w*A.card) := by
  let A := keep m E s a
  let I := keep m E s c ∩ A
  let J := A ∩ keep m E s d
  have dis : Disjoint I J := Disjoint.mono inter_subset_left inter_subset_right
    (tri r.rot.rot.ha r.cd)
  have ia : I ∪ J ⊆ A := union_subset inter_subset_right inter_subset_left
  constructor
  · rw [← Nat.mul_add,← card_union_of_disjoint dis]
    exact Nat.mul_le_mul_left _ (card_le_card ia)
  · rw [← sum_union dis]
    have c : (∑ z ∈ I ∪ J, (nb E A z).card) ≤ ∑ z ∈ A, (nb E A z).card :=
      sum_le_sum_of_subset_of_nonneg ia (by intros; exact Nat.zero_le _)
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 c) _) (g.bill tri r.ha)

set_option maxHeartbeats 500000 in
theorem rigid (r : Ring m E s a b c d e) : (keep m E s a).card = 2*(n+2-m) := by
  have pos : 0 < n+1-m := by have := g.large; omega
  have min (x) (hx : x ∈ s) : 2*((n+1-m)*(n+2-m)) ≤ (n+1-m)*(keep m E s x).card := by
    rw [Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    have := g.floor_degree hx
    have hm := g.large
    omega
  have ma := min a r.ha
  have mb := min b r.rot.ha
  have mc := min c r.rot.rot.ha
  have md := min d r.rot.rot.rot.ha
  have me := min e r.rot.rot.rot.rot.ha
  have c1 := g.charge tri r
  have c2 := g.charge tri r.rot
  have c3 := g.charge tri r.rot.rot
  have c4 := g.charge tri r.rot.rot.rot
  have c5 := g.charge tri r.rot.rot.rot.rot
  have h1 := g.share tri r
  have h2 := g.share tri r.rot
  have h3 := g.share tri r.rot.rot
  have h4 := g.share tri r.rot.rot.rot
  have h5 := g.share tri r.rot.rot.rot.rot
  have eq : (n+1-m) * (keep m E s a).card = 2*((n+1-m)*(n+2-m)) := by
    dsimp only at c1 c2 c3 c4 c5 h1 h2 h3 h4 h5
    have bill := Nat.add_le_add (Nat.add_le_add c1 c2) (Nat.add_le_add (Nat.add_le_add c3 c4) c5)
    have cost := Nat.add_le_add (Nat.add_le_add h1.2 h2.2) (Nat.add_le_add (Nat.add_le_add h3.2 h4.2) h5.2)
    have cover := Nat.add_le_add (Nat.add_le_add h1.1 h2.1) (Nat.add_le_add (Nat.add_le_add h3.1 h4.1) h5.1)
    have low := Nat.add_le_add (Nat.add_le_add mb mc) (Nat.add_le_add md me)
    clear c1 c2 c3 c4 c5 h1 h2 h3 h4 h5 mb mc md me
    omega
  rw [Nat.mul_left_comm 2] at eq
  exact Nat.eq_of_mul_eq_mul_left pos eq

theorem full (r : Ring m E s a b c d e) : (hubs m E s a).card+1 = m := by
  have h := g.rigid tri r
  have l := g.cap r.ha
  have u := g.budget r.ha
  have f := g.large
  omega

theorem common_big (r : Ring m E s a b c d e) :
    n+2-m ≤ (keep m E s b ∩ keep m E s e).card := by
  have pb := g.full tri r.rot
  have pe := g.full tri r.rot.rot.rot.rot
  have f := g.large
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (keep m E s b ∩ keep m E s e).card by
    have := g.away tri r
    omega)
  have empty {z} (hz : z ∈ s) (h : (hubs m E s z).card+1=m)
      (k : u ∈ keep m E s z) : (nb E (keep m E s z) u).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro w hw
    exact covered g.irr g.red (by omega) hz h.ge k (mem_nb.mp hw).1 (mem_nb.mp hw).2
  have q := g.price r.rot.ha r.rot.rot.rot.rot.ha u hu
  rw [empty r.rot.ha pb (mem_inter.mp hu).1, empty r.rot.rot.rot.rot.ha pe (mem_inter.mp hu).2,
      g.rigid tri r.rot, g.rigid tri r.rot.rot.rot.rot] at q
  omega

theorem part (r : Ring m E s a b c d e) :
    keep m E s a = (keep m E s c ∩ keep m E s a) ∪ (keep m E s a ∩ keep m E s d) := by
  symm
  apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_left)
  have dis : Disjoint (keep m E s c ∩ keep m E s a) (keep m E s a ∩ keep m E s d) :=
    Disjoint.mono inter_subset_left inter_subset_right (tri r.rot.rot.ha r.cd)
  rw [card_union_of_disjoint dis,g.rigid tri r]
  have l := g.common_big tri r.rot
  have k := g.common_big tri r.rot.rot.rot.rot
  omega

theorem stable (r : Ring m E s a b c d e) (p : Ring m E s x b c d e) :
    keep m E s a ⊆ keep m E s x := by
  intro u hu
  have h := hu
  rw [g.part tri r] at h
  rcases mem_union.mp h with h|h
  · have hc := (mem_inter.mp h).1
    rw [g.part tri p.rot.rot] at hc
    rcases mem_union.mp hc with h'|h'
    · exact False.elim (disjoint_left.mp (tri r.rot.rot.rot.rot.ha r.ea) (mem_inter.mp h').1 hu)
    exact (mem_inter.mp h').2
  · have hd := (mem_inter.mp h).2
    rw [g.part tri p.rot.rot.rot] at hd
    rcases mem_union.mp hd with h'|h'
    · exact (mem_inter.mp h').1
    exact False.elim (disjoint_left.mp (tri r.ha r.ab) hu (mem_inter.mp h').2)

theorem pentagon (r : Ring m E s a b c d e) : False := by
  let A := keep m E s a
  let B := keep m E s b
  let F := keep m E s e
  let U := s \ (A ∪ (B ∪ F))
  have hm := g.large
  have sizeB := g.rigid tri r.rot
  have sizeF := g.rigid tri r.rot.rot.rot.rot
  have i : (B ∩ F).card ≤ n+2-m := by
    have h := g.part tri r.rot.rot.rot.rot
    have d : Disjoint (keep m E s b ∩ keep m E s e) (keep m E s e ∩ keep m E s c) :=
      Disjoint.mono inter_subset_left inter_subset_right (tri r.rot.ha r.bc)
    have c := congrArg Finset.card h
    rw [card_union_of_disjoint d] at c
    have r1 := g.common_big tri r.rot.rot.rot
    unfold B F
    omega
  have u : U.card+1 ≤ m := by
    have d : Disjoint A (B ∪ F) := disjoint_left.mpr (by
      intro v hv hv'
      rcases mem_union.mp hv' with hb|he
      · exact disjoint_left.mp (tri r.ha r.ab) hv hb
      exact disjoint_left.mp (tri r.rot.rot.rot.rot.ha r.ea) he hv)
    have sz := g.size
    have count := card_union_add_card_inter B F
    have sub' : A ∪ (B ∪ F) ⊆ s :=
      union_subset (sub _ _ _ _) (union_subset (sub _ _ _ _) (sub _ _ _ _))
    have q := card_sdiff_add_card_eq_card sub'
    rw [card_union_of_disjoint d] at q
    have ca := g.rigid tri r
    unfold U A B F at *
    omega
  have hb := g.full tri r.rot
  have he := g.full tri r.rot.rot.rot.rot
  have eq {v} (h : v ∈ B ∩ F) : hubs m E s v = U := by
    obtain ⟨vb,vf⟩ := mem_inter.mp h
    have p : Ring m E s v b c d e :=
      ⟨sub m E s b vb, flip g.sym r.rot.ha vb,r.bc,r.cd,r.de,vf⟩
    have fv := g.full tri p
    apply eq_of_subset_of_card_le _ (by omega)
    intro w hw
    obtain ⟨ws,t⟩ := mem_nb.mp (hub_sub _ _ _ _ hw)
    refine mem_sdiff.mpr ⟨ws,?_⟩
    intro k
    rcases mem_union.mp k with wa|k
    · exact (mem_sdiff.mp (g.stable tri r p wa)).2 hw
    rcases mem_union.mp k with wb|wf
    · exact covered g.irr g.red (by omega) r.rot.ha hb.ge vb wb t
    exact covered g.irr g.red (by omega) r.rot.rot.rot.rot.ha he.ge vf wf t
  have ea := eq (mem_inter.mpr ⟨flip g.sym r.ha r.ab,r.ea⟩)
  have fa := g.full tri r
  rw [ea] at fa
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < U.card by omega)
  have large : B ∩ F ⊆ hubs m E s w := by
    intro v hv
    apply hub_flip g.sym (sub m E s b (mem_inter.mp hv).1)
    rwa [eq hv]
  have big : n+2-m ≤ (B ∩ F).card := g.common_big tri r
  have lim := lt_of_le_of_lt (card_le_card large) (g.cap (mem_sdiff.mp hw).1)
  omega

end ShortDense
end FanSide

theorem short_side (hs : Sym E) (hi : Irr E) (pm : (m=5 ∧ n=12) ∨ (m=6 ∧ n=16))
    (size : s.card = 4*n+1) (red : ¬ Has E s m)
    (hd : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m)
    (tri : ∀ {x y : V}, x ∈ s → y ∈ FanSide.keep m E s x →
      Disjoint (FanSide.keep m E s x) (FanSide.keep m E s y)) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧
      (∀ y ∈ Y, 2*n+4 ≤ (nb E (s \ Y) y).card + 2*m) ∧
      ∀ z ∈ s \ Y, 2*n+4 ≤ (nb E Y z).card + 2*m := by
  have g : FanSide.ShortDense m n E s := ⟨hs,hi,pm,size,red,hd⟩
  exact FanSide.two_sides (m := m) (r := 4) hs size (by omega)
    (fun _ hx => g.floor_degree hx) (fun _ hx _ hy => tri hx hy)
    (fun a b c d e f => g.pentagon tri ⟨a,b,c,d,e,f⟩)

#print axioms short_side
end Fan
