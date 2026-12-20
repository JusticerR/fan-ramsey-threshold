import FourUnified

/-! The four-fan against the ten-fan. An independent set of order 18 in
red is enough to trigger a refined two-case argument. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z P Q I : Finset V}
  {x y z : V} {n : ℕ}
namespace TenCase

/-- In a 2n-set Z of small internal red degree, a point outside Z missing
a red isolate of Z must see every other point in Z in red. -/
theorem near_clique (hs : Sym E) (hn : 6 ≤ n) (blue : ¬ Has (co E) s n)
    (zs : Z ⊆ s) (cz : Z.card = 2*n) (low : ∀ u ∈ Z, (nb E Z u).card < 5)
    (iss : I ⊆ Z) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v)
    (hx : x ∈ s \ Z) :
    I ⊆ nb E Z x ∨ 2*n ≤ (nb E Z x).card + 1 := by
  by_cases k : I ⊆ nb E Z x
  · exact Or.inl k
  right
  obtain ⟨a,ha,na⟩ := not_subset.mp k
  have az := iss ha
  obtain ⟨hx,nx⟩ := mem_sdiff.mp hx
  have ax : co E a x :=
    ⟨fun h => nx (h ▸ az),fun e => na (mem_nb.mpr ⟨az,hs e⟩)⟩
  by_contra bad
  have ineq := le_card_sdiff (nb E Z x) Z
  obtain ⟨b,hb,ba⟩ := exists_mem_ne (show 1 < (Z \ nb E Z x).card by omega) a
  obtain ⟨hb,nb'⟩ := mem_sdiff.mp hb
  have xb : co E x b :=
    ⟨fun h => nx (h.symm ▸ hb),fun e => nb' (mem_nb.mpr ⟨hb,e⟩)⟩
  have left : 2*(n-1) ≤ (Z \ {a,b}).card := by
    have hd := le_card_sdiff ({a,b} : Finset V) Z
    have hp : ({a,b} : Finset V).card ≤ 2 := card_le_two
    omega
  have small (u) (hu : u ∈ Z \ {a,b}) : (nb E (Z \ {a,b}) u).card < 5 :=
    lt_of_le_of_lt (card_le_card (nb_mono E sdiff_subset u)) (low u (mem_sdiff.mp hu).1)
  have mat := blue_match_general (by omega : 5 ≤ n-1) left small
  have rem : Z \ {a,b} ⊆ nb (co E) s a \ {x,b} := by
    intro u hu
    obtain ⟨hu,hout⟩ := mem_sdiff.mp hu
    have hu' := zs hu
    have ne := isol a ha u hu
    simp only [mem_insert,mem_singleton] at hout
    simp only [mem_sdiff,mem_nb,mem_insert,mem_singleton,co]
    grind
  apply blue
  refine ⟨a,zs az,?_⟩
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),Mat]
  exact ⟨x,mem_nb.mpr ⟨hx,ax⟩,b,mem_nb.mpr ⟨zs hb,ba.symm,isol a ha b hb⟩,
    xb.1,xb,mat_mono mat rem⟩

structure Board (E : V → V → Prop) (s X : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 41
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 10
  deg : ∀ v ∈ s, 18 ≤ (nb E s v).card
  sub : X ⊆ s
  card : X.card = 18
  cl : ∀ v ∈ X, ∀ w ∈ X, ¬ E v w

namespace Board
variable (g : Board E s X)
include g

theorem two_low {a b : V} (ha : a ∈ s \ X) (hb : b ∈ s \ X) (ab : a ≠ b)
    (la : (nb E X a).card ≤ 3) (lb : (nb E X b).card ≤ 3) : False := by
  let Z := insert a (insert b X)
  let I := X \ (nb E X a ∪ nb E X b)
  obtain ⟨ha,na⟩ := mem_sdiff.mp ha
  obtain ⟨hb,nB⟩ := mem_sdiff.mp hb
  have xcard := g.card
  have zs : Z ⊆ s := insert_subset ha (insert_subset hb g.sub)
  have cz : Z.card = 20 := by
    unfold Z
    rw [card_insert_of_notMem (by simp [ab,na]),card_insert_of_notMem nB,xcard]
  have ci : 12 ≤ I.card := by
    have f := le_card_sdiff (nb E X a ∪ nb E X b) X
    have u := card_union_le (nb E X a) (nb E X b)
    unfold I
    omega
  have iz : I ⊆ Z := by
    intro u hu
    exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp hu).1)
  have isol (u) (hu : u ∈ I) (v) (hv : v ∈ Z) : ¬ E u v := by
    obtain ⟨hu,nu⟩ := mem_sdiff.mp hu
    intro e
    rcases mem_insert.mp hv with rfl|hv
    · exact nu (mem_union_left _ (mem_nb.mpr ⟨(mem_sdiff.mp hu).1,g.sym e⟩))
    rcases mem_insert.mp hv with rfl|hv
    · exact nu (mem_union_right _ (mem_nb.mpr ⟨(mem_sdiff.mp hu).1,g.sym e⟩))
    exact g.cl u hu v hv e
  have low (u) (hu : u ∈ Z) : (nb E Z u).card < 5 := by
    have basic : nb E Z u ⊆ insert a (insert b (nb E X u)) := by
      intro v hv
      simp only [Z,mem_nb,mem_insert] at hv ⊢
      grind
    have loop : u ∉ nb E Z u := fun h => g.irr u (mem_nb.mp h).2
    rcases mem_insert.mp hu with rfl|hu
    · have r : nb E Z u ⊆ insert b (nb E X u) := by
        intro v hv
        exact (mem_insert.mp (basic hv)).resolve_left (by grind)
      have f := le_trans (card_le_card r) (card_insert_le _ _)
      omega
    rcases mem_insert.mp hu with rfl|hu
    · have r : nb E Z u ⊆ insert a (nb E X u) := by
        intro v hv
        have v1 := basic hv
        simp only [mem_insert] at v1 ⊢
        grind
      have f := le_trans (card_le_card r) (card_insert_le _ _)
      omega
    have empty : nb E X u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      exact g.cl u hu v (mem_nb.mp hv).1 (mem_nb.mp hv).2
    have f := card_le_card basic
    rw [empty] at f
    exact lt_of_le_of_lt (le_trans f card_le_two) (by decide)
  let Y := s \ Z
  have ys : Y ⊆ s := sdiff_subset
  have ysize : Y.card = 21 := by
    have h := card_sdiff_add_card_eq_card zs
    have f := g.size
    unfold Y
    omega
  have yz : s \ Y = Z := by
    ext u
    simp only [Y,mem_sdiff]
    exact ⟨fun h => by by_contra no; exact h.2 ⟨h.1,no⟩, fun h => ⟨zs h,fun h' => h'.2 h⟩⟩
  have split (u) (hu : u ∈ Y) := near_clique g.sym (by decide) g.blue zs cz low iz isol hu
  have cross (u) (hu : u ∈ Y) (v) (hv : v ∈ Y) :
      4 ≤ (nb E (s \ Y) u ∩ nb E (s \ Y) v).card := by
    rw [yz]
    have p := inter_est (nb_sub E Z u) (nb_sub E Z v)
    have out (w) (hw : w ∈ Y) : 12 ≤ (nb E Z w).card := by
      rcases split w hw with h|h
      · exact le_trans ci (card_le_card h)
      · omega
    have a1 := out u hu
    have a2 := out v hv
    omega
  have lowY := many_outside g.red ys cross
  apply g.blue
  apply cross_finish g.sym g.irr (by decide) (by decide) g.size g.red ys ysize.ge
  intro u hu v hv
  have leg (w) (hw : w ∈ Y) : 15 ≤ (nb E Z w).card := by
    have d := g.deg w (ys hw)
    have t := lowY w hw
    have q := outside_count E s Y w
    rw [yz] at q
    omega
  rw [yz]
  have p := inter_est (nb_sub E Z u) (nb_sub E Z v)
  have u1 := leg u hu
  have v1 := leg v hv
  rcases split u hu with su|su
  · rcases split v hv with sv|sv
    · exact le_trans ci (card_le_card (subset_inter su sv))
    omega
  omega

end Board

/-- If every left vertex sees at least three right vertices, and at least
four right vertices are seen, there is a matching of size four. -/
theorem improve (sp : P ⊆ s) (sq : Q ⊆ s) (sep : Disjoint P Q)
    (pc : 4 ≤ P.card) (deg : ∀ a ∈ P, 3 ≤ (nb E Q a).card)
    (many : ∀ a ∈ P, (nb E Q a).card ≤ 3 →
      ∃ b ∈ Q, b ∉ nb E Q a ∧ ∃ c ∈ P, E c b) : Mat E s 4 := by
  by_cases rich : ∀ a ∈ P, 4 ≤ (nb E Q a).card
  · exact across sp sq sep pc rich
  push Not at rich
  obtain ⟨p,hp,dp⟩ := rich
  obtain ⟨q,hq,nq,u,hu,euq⟩ := many p hp (by omega)
  have up : u ≠ p := by intro e; subst u; exact nq (mem_nb.mpr ⟨hq,euq⟩)
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (P \ {p,u}).card by
    have := le_card_sdiff ({p,u} : Finset V) P
    have c : ({p,u} : Finset V).card ≤ 2 := card_le_two
    omega)
  obtain ⟨ha,na⟩ := mem_sdiff.mp ha
  obtain ⟨hb,nB⟩ := mem_sdiff.mp hb
  obtain ⟨f,hf,nf⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_lt_of_le (by simp : ({q} : Finset V).card < 3) (deg a ha))
  obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_le_two (a := q) (b := f)) (deg b hb))
  obtain ⟨k,hk,nk⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_le_two (a := f) (b := j)) (deg p hp))
  have kq : k ≠ q := by intro h; exact nq (h ▸ hk)
  obtain ⟨hf,eaf⟩ := mem_nb.mp hf
  obtain ⟨hj,ebj⟩ := mem_nb.mp hj
  obtain ⟨hk,epk⟩ := mem_nb.mp hk
  have nu := disjoint_left.mp sep hu
  have nx := disjoint_left.mp sep ha
  have ny := disjoint_left.mp sep hb
  have nz := disjoint_left.mp sep hp
  have sa := sp ha
  have sf := sq hf
  have sb := sp hb
  have sj := sq hj
  have sr := sp hp
  have sk := sq hk
  simp only [mem_insert,mem_singleton] at na nB nf nj nk
  refine ⟨u,sp hu,q,sq hq,?_,euq,a,?_,f,?_,?_,eaf,b,?_,j,?_,?_,ebj,p,?_,k,?_,?_,epk,True.intro⟩ <;>
    (try simp only [mem_sdiff,mem_insert,mem_singleton]) <;> grind

namespace Board
variable (g : Board E s X)
include g

theorem full : False := by
  let T := s \ X
  let H := T.filter (fun u => 4 ≤ (nb E X u).card)
  let L := T \ H
  have ts : T ⊆ s := sdiff_subset
  have ht : H ⊆ T := filter_subset _ _
  have hs := Subset.trans ht ts
  have nt (a) (ha : a ∈ L) : (nb E X a).card ≤ 3 := by
    obtain ⟨ha,n⟩ := mem_sdiff.mp ha
    have neq : ¬ 4 ≤ (nb E X a).card := fun h => n (mem_filter.mpr ⟨ha,h⟩)
    omega
  have lc : L.card ≤ 1 := by
    by_contra h
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (Nat.lt_of_not_ge h)
    exact g.two_low (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ab (nt _ ha) (nt _ hb)
  have tc : T.card = 23 := by
    have h := card_sdiff_add_card_eq_card g.sub
    have s0 := g.size
    have x0 := g.card
    unfold T
    omega
  have hc : 22 ≤ H.card := by
    have h : L.card + H.card = T.card := card_sdiff_add_card_eq_card ht
    omega
  have dX (a) (ha : a ∈ X) : nb E s a ⊆ T := by
    intro b hb
    obtain ⟨hb,e⟩ := mem_nb.mp hb
    exact mem_sdiff.mpr ⟨hb,fun h => g.cl a ha b h e⟩
  have arms (P Q : Finset V) (px : P ⊆ X) (qt : Q ⊆ T) (a) (ha : a ∈ P) :
      Q.card ≤ (nb E Q a).card + 5 := by
    have b := g.deg a (g.sub (px ha))
    have r := inter_est (dX a (px ha)) qt
    have w : nb E s a ∩ Q ⊆ nb E Q a :=
      fun _ h => mem_nb.mpr ⟨(mem_inter.mp h).2,(mem_nb.mp (mem_inter.mp h).1).2⟩
    have f := card_le_card w
    omega
  have floor (a) (ha : a ∈ H) : 10 ≤ (nb E X a).card := by
    by_contra bad
    have c := g.deg a (hs ha)
    have d := outside_count E s X a
    have size : 9 ≤ (nb E T a).card := by unfold T; omega
    apply g.red
    refine ⟨a,hs ha,across (nb_mono E g.sub a) (nb_mono E ts a) ?_ (mem_filter.mp ha).2 ?_⟩
    · exact disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (mem_nb.mp h').1).2 (mem_nb.mp h).1)
    · intro u hu
      have := arms (nb E X a) (nb E T a) (nb_sub _ _ _) (nb_sub _ _ _) u hu
      omega
  have xc := g.card
  have floor' (a) (ha : a ∈ H) : 11 ≤ (nb E X a).card := by
    by_contra bad
    have c := g.deg a (hs ha)
    have d := outside_count E s X a
    have size : 8 ≤ (nb E T a).card := by unfold T; omega
    apply g.red
    refine ⟨a,hs ha,improve (nb_mono E g.sub a) (nb_mono E ts a) ?_ (mem_filter.mp ha).2 ?_ ?_⟩
    · exact disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (mem_nb.mp h').1).2 (mem_nb.mp h).1)
    · intro u hu
      have := arms (nb E X a) (nb E T a) (nb_sub _ _ _) (nb_sub _ _ _) u hu
      omega
    · intro u hu sm
      obtain ⟨b,hb,no⟩ := exists_mem_notMem_of_card_lt_card
        (show (L ∪ nb E (nb E T a) u).card < (nb E T a).card by
          have := card_union_le L (nb E (nb E T a) u)
          omega)
      have bh : b ∈ H := by
        by_contra e
        exact no (mem_union_left _ (mem_sdiff.mpr ⟨(mem_nb.mp hb).1,e⟩))
      have f := inter_est (nb_sub E X a) (nb_sub E X b)
      have da := floor a ha
      have db := floor b bh
      obtain ⟨v,hv⟩ := card_pos.mp
        (show 0 < (nb E X a ∩ nb E X b).card by omega)
      exact ⟨b,hb,fun h => no (mem_union_right _ h),v,(mem_inter.mp hv).1,
        g.sym (mem_nb.mp (mem_inter.mp hv).2).2⟩
  have rest : X ⊆ s \ H := fun _ h =>
    mem_sdiff.mpr ⟨g.sub h, fun h' => (mem_sdiff.mp (ht h')).2 h⟩
  have low := many_outside g.red hs (by
    intro u hu v hv
    refine le_trans ?_ (card_le_card (inter_subset_inter (nb_mono E rest u) (nb_mono E rest v)))
    have a := floor' u hu
    have b := floor' v hv
    have f := inter_est (nb_sub E X u) (nb_sub E X v)
    omega)
  have ss := g.size
  have ch := card_sdiff_add_card_eq_card hs
  have cross (u) (hu : u ∈ H) : 15 ≤ (nb E (s \ H) u).card := by
    have a := g.deg u (hs hu)
    have b := low u hu
    have f := outside_count E s H u
    omega
  have iso := centre_bound (m := 3) (d := 3) (a := 11) g.sym g.irr g.red hs
    (by omega) (by
      intro u hu v hv _
      have a := cross u hu
      have b := cross v hv
      have f := inter_est (nb_sub E (s \ H) u) (nb_sub E (s \ H) v)
      omega) (fun u hu => Nat.le_of_lt_succ (low u hu))
  exact g.blue (finish_blue_general g.sym g.irr (by decide : 2 ≤ 4) (by decide) hs (by omega) low iso)

end Board
end TenCase
theorem four_ten_on (hs : Sym E) (hi : Irr E) (hn : n = 10)
    (size : s.card = 4*n+1) : Has E s 4 ∨ Has (co E) s n := by
  by_cases red : Has E s 4
  · exact Or.inl red
  right
  by_contra blue
  have hd := red_floor hs hi (by decide : 3 ≤ 4) (by omega) (by omega) size red blue
  by_cases high : ∀ x ∈ s, 2*n ≤ (nb E s x).card + 1
  · obtain ⟨t,st,big,out⟩ := wide_side_ten hs hi (by omega) size red high
    apply blue
    apply cross_finish hs hi (by decide) (by omega) size red st big
    intro x hx y hy
    have := card_sdiff_add_card_eq_card st
    have ax := out x hx
    have ay := out y hy
    have c := inter_est (nb_sub E (s \ t) x) (nb_sub E (s \ t) y)
    omega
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
    (show 2*n+2 ≤ (nb (co E) s x).card by omega)
  have us : u ⊆ s := fun _ h => (mem_nb.mp (sub h)).1
  have nbm : ¬ Mat (co E) u n := fun mt => blue ⟨x,hx,mat_mono mt sub⟩
  obtain ⟨b,bu,hc,cl⟩ := second_rigid hs hi (by decide : 3 ≤ 4) (by omega) (by omega : u.card = 2*n+4-2) (fun h' => red (has_mono h' us)) nbm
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
  have localBoard : TenCase.Board E s v := by
    subst n
    exact ⟨hs,hi,size,red,blue,fun w hw => by have := hd w hw; omega,
      Subset.trans vt ss,cv,fun p hp q hq => cl' p (vt hp) q (vt hq)⟩
  exact localBoard.full

theorem four_ten : Exact 4 10 41 :=
  exact_general (n := 10) (by decide) (fun _ hs hi => four_ten_on hs hi rfl (card_fin _))

theorem four_from_ten (hn : 10 ≤ n) : Exact 4 n (4*n+1) := by
  by_cases k : n = 10
  · subst n; exact four_ten
  exact four_eleven (by omega)

#print axioms four_ten
#print axioms four_from_ten
end Fan
