import OpenCut
import Balanced12
import Unbalanced
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}
variable {x y z a b c d e : V} {m n : ℕ}
namespace FanSide

structure NearDense (m n : ℕ) (E : V → V → Prop) (s : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  large : (m=5 ∧ n=13) ∨ (m=6 ∧ n=17)
  size : s.card = 4*n+1
  red : ¬ Has E s m
  bound : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m

namespace NearDense
variable (g : NearDense m n E s)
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

theorem away (r : Ring m E s a b c d e) : 2*n+10 ≤ (keep m E s b ∩ keep m E s e).card + 5*m := by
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

theorem pentagon (r : Ring m E s a b c d e) : False := by
  have lb (i j k l p : V) (r : Ring m E s i j k l p) :
      (keep m E s j ∩ keep m E s p).card + (keep m E s k ∩ keep m E s p).card ≤
      (keep m E s p).card := by
    have d : Disjoint (keep m E s j ∩ keep m E s p) (keep m E s k ∩ keep m E s p) :=
      Disjoint.mono inter_subset_left inter_subset_left (tri r.rot.ha r.bc)
    rw [← card_union_of_disjoint d]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hm := g.large
  have a0 := g.away tri r
  have b0 := g.away tri r.rot
  have c0 := g.away tri r.rot.rot
  have d0 := g.away tri r.rot.rot.rot
  have e0 := g.away tri r.rot.rot.rot.rot

  have l1 := lb _ _ _ _ _ r
  have l2 := lb _ _ _ _ _ r.rot
  have l3 := lb _ _ _ _ _ r.rot.rot
  have l4 := lb _ _ _ _ _ r.rot.rot.rot
  have l5 := lb _ _ _ _ _ r.rot.rot.rot.rot
  have tot := deficit_bound (sub m E s a) (sub m E s b) (sub m E s c)
    (sub m E s d) (sub m E s e) (tri r.ha r.ab) (tri r.rot.ha r.bc)
    (tri r.rot.rot.ha r.cd) (tri r.rot.rot.rot.ha r.de)
    (tri r.rot.rot.rot.rot.ha r.ea)

  have sz := g.size
  rw [inter_comm (keep m E s c) (keep m E s e)] at l1
  rw [inter_comm (keep m E s d) (keep m E s a)] at l2
  rw [inter_comm (keep m E s e) (keep m E s b)] at l3
  rw [inter_comm (keep m E s a) (keep m E s c)] at l4
  rw [inter_comm (keep m E s b) (keep m E s d)] at l5
  omega

end NearDense
end FanSide
theorem balanced_near (hs : Sym E) (hi : Irr E) (pm : (m=5 ∧ n=13) ∨ (m=6 ∧ n=17))
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (hd : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m)
    (noTri : (∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m) →
      ∀ {x y : V}, x ∈ s → y ∈ FanSide.keep m E s x →
      Disjoint (FanSide.keep m E s x) (FanSide.keep m E s y)) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧
      (∀ y ∈ Y, 2*n+3 ≤ (nb E (s \ Y) y).card + 2*m) ∧
      ∀ z ∈ s \ Y, 2*n+3 ≤ (nb E Y z).card + 2*m := by
  by_cases high : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m
  · have g : FanSide.NearDense m n E s := ⟨hs,hi,pm,size,red,high⟩
    have tri : ∀ {x y : V}, x ∈ s → y ∈ FanSide.keep m E s x →
        Disjoint (FanSide.keep m E s x) (FanSide.keep m E s y) := by
      intro x y hx hy
      exact noTri high hx hy
    obtain ⟨Y,ys,cy,a,b⟩ := FanSide.two_sides (m := m) (r := 4) hs size (by omega)
      (fun _ hx => g.floor_degree hx) (fun _ hx _ hy => tri hx hy)
      (fun a b c d e f => g.pentagon tri ⟨a,b,c,d,e,f⟩)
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
  exact FanSide.cut_open hs hi (by omega : 4 ≤ m) (by omega : 5*m+1 ≤ 2*n) size red blue hd (Subset.trans vt ss) cv
    (fun z hz w hw => cl' z (vt hz) w (vt hw))


#print axioms balanced_near
end Fan
