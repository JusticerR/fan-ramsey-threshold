import FourTen
import Bill

/-! A blue 16-clique blocks the four-fan versus nine-fan problem. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z P Q I : Finset V}
  {x y z : V}
namespace Nine
open TenCase

/-- In a set of order at least 20 with internal red degree at most
three, no outside vertex can send sixteen red edges into the set. -/
theorem limit16 (hs : Sym E) (hi : Irr E) (red : ¬ Has E s 4)
    (blue : ¬ Has (co E) s 9) (ys : Y ⊆ s) (size : 20 ≤ Y.card)
    (hd : ∀ y ∈ Y, (nb E Y y).card < 4) (hx : x ∈ s)
    (big : 16 ≤ (nb E Y x).card) : False := by
  obtain ⟨W,wn,cw⟩ := exists_subset_card_eq big
  obtain ⟨T,wT,ty,ct⟩ := exists_subsuperset_card_eq (Subset.trans wn (nb_sub E Y x))
    (show W.card ≤ 20 by omega) size
  have wt4 : ¬ Mat E W 4 := fun p => red ⟨x,hx,mat_mono p (Subset.trans wn (nb_mono E ys x))⟩
  have tw (a) (ha : a ∈ T) : (nb E T a).card < 4 :=
    lt_of_le_of_lt (card_le_card (nb_mono E ty a)) (hd a (ty ha))
  have ww (a) (ha : a ∈ W) : (nb E W a).card < 4 :=
    lt_of_le_of_lt (card_le_card (nb_mono E wT a)) (tw _ (wT ha))
  have tw2 := Witness.degree_two (by decide) (Subset.trans ty ys) blue tw ct.ge
  obtain ⟨k,hk,mk,no⟩ := LocalDegree.getMax wt4
  obtain ⟨U,uw,cu,mt⟩ := LocalDegree.unused mk
  have inc := exposed_incidence_bound hs hi (by decide : 4 ≤ 4) ww uw mt no
  have low : U.card * 2 ≤ ∑ i ∈ T, (nb E U i).card := by
    rw [degree_switch hs]
    exact Witness.bill_lower _ _ _ (Subset.refl _) (fun u hu => tw2 u (wT (uw hu)))
  have extra : (∑ i ∈ T \ W, (nb E U i).card) ≤ (T \ W).card * 3 := by
    rw [← sum_const_nat (s:=T \ W) (m:=3) (f:=fun _ => 3) (by intros; rfl)]
    exact sum_le_sum (fun a ha => Nat.le_of_lt_succ (lt_of_le_of_lt
      (card_le_card (nb_mono E (Subset.trans uw wT) a)) (tw a (mem_sdiff.mp ha).1)))
  rw [← sum_sdiff wT] at low
  rw [card_sdiff_of_subset wT] at extra
  omega

structure Board (E : V → V → Prop) (s X : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 37
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 9
  deg : ∀ v ∈ s, 16 ≤ (nb E s v).card
  sub : X ⊆ s
  card : X.card = 16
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
  have cz : Z.card = 18 := by
    unfold Z
    rw [card_insert_of_notMem (by simp [ab,na]),card_insert_of_notMem nB,xcard]
  have ci : 10 ≤ I.card := by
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
  have ysize : Y.card = 19 := by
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
    have out (w) (hw : w ∈ Y) : 10 ≤ (nb E Z w).card := by
      rcases split w hw with h|h
      · exact le_trans ci (card_le_card h)
      · omega
    have u1 := out u hu
    have v1 := out v hv
    rcases split u hu with su|su
    · rcases split v hv with sv|sv
      · exact le_trans (by decide : 4 ≤ 10) (le_trans ci (card_le_card (subset_inter su sv)))
      omega
    omega
  have lowY := many_outside g.red ys cross
  obtain ⟨R,ry,cr,mr⟩ := Witness.pack
    (Witness.exists_match g.sym g.irr (by decide : 2 ≤ 4) (by decide) (by decide)
      g.blue ys (by omega) lowY)
  have cost := Witness.cost (a := 1) (b := 1) (T := R) (Z := I) g.sym (by
    intro u hu
    exact (Witness.at_least_one g.red (zs (iz hu)) (Subset.trans ry ys) mr).resolve_right
      (fun h => (mem_sdiff.mp (ry h)).2 (iz hu))) (by
    intro u hu
    rcases split u (ry hu) with h|h
    · have empty : nb (co E) I u = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨hv,_,ne⟩ := mem_nb.mp hv
        exact ne (mem_nb.mp (h hv)).2
      simp [empty]
    have f := Witness.loss (E:=E) (mem_sdiff.mp (ry hu)).2
    have z := card_le_card (nb_mono (co E) iz u)
    omega)
  omega

end Board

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
  have tc : T.card = 21 := by
    have h := card_sdiff_add_card_eq_card g.sub
    have s0 := g.size
    have x0 := g.card
    unfold T
    omega
  have hc : 20 ≤ H.card := by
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
  have floor (a) (ha : a ∈ H) : 8 ≤ (nb E X a).card := by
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
  let P := T.filter (fun z => (nb E X z).card ≤ 12)
  let D := T.filter (fun z => (nb E X z).card ≤ 9)
  have pt : P ⊆ T := filter_subset _ _
  have miss (u) (hu : u ∈ X) : (nb (co E) P u).card ≤ 2 := by
    by_contra bad
    have nq : X.erase u ⊆ nb (co E) s u := by
      intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      exact mem_nb.mpr ⟨g.sub hz,ne.symm,g.cl u hu z hz⟩
    have se : Disjoint (nb (co E) P u) (X.erase u) := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp (pt (mem_nb.mp h).1)).2 (mem_erase.mp h').2)
    apply g.blue
    refine ⟨u,g.sub hu,blue_mixed_match (m:=1) (r:=6) (k:=3)
      (nb_mono (co E) (Subset.trans pt ts) u) nq se (by decide)
      (by rw [card_erase_of_mem hu]; omega) ?_ (by omega) ?_⟩
    · intro v hv
      have nil : nb E (X.erase u) v = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        exact g.cl v (mem_erase.mp hv).2 w (mem_erase.mp (mem_nb.mp hw).1).2 (mem_nb.mp hw).2
      simp [nil]
    · intro v hv
      have vp := (mem_nb.mp hv).1
      have h := (mem_filter.mp vp).2
      have q := Witness.loss (E:=E) (mem_sdiff.mp (pt vp)).2
      have b : nb (co E) X v ⊆ insert u (nb (co E) (X.erase u) v) := by
        intro w hw
        simp only [mem_nb,mem_insert,mem_erase] at hw ⊢
        grind
      have p := le_trans (card_le_card b) (card_insert_le _ _)
      omega
  have dc : D.card ≤ 4 := by
    have dp : D ⊆ P := fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,
      le_trans (mem_filter.mp h).2 (by decide)⟩
    have m := Witness.cost (a:=7) (b:=2) (Z:=D) (T:=X) g.sym (by
      intro u hu
      have q := Witness.loss (E:=E) (mem_sdiff.mp (pt (dp hu))).2
      have b := (mem_filter.mp hu).2
      omega) (fun u hu => le_trans (card_le_card (nb_mono (co E) dp u)) (miss u hu))
    omega
  have floor' (a) (ha : a ∈ H) : 10 ≤ (nb E X a).card := by
    by_contra bad
    have c := g.deg a (hs ha)
    have d := outside_count E s X a
    have size : 7 ≤ (nb E T a).card := by unfold T; omega
    have da := floor a ha
    let R := nb E X a
    let Q := nb E T a
    have sep : Disjoint R Q := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp (mem_nb.mp h').1).2 (mem_nb.mp h).1)
    have rr : R ⊆ nb E s a := nb_mono E g.sub a
    have qq : Q ⊆ nb E s a := nb_mono E ts a
    have q2 (v) (hv : v ∈ Q \ D) : 10 ≤ (nb E X v).card := by
      obtain ⟨hv,no⟩ := mem_sdiff.mp hv
      have f : ¬ (nb E X v).card ≤ 9 := fun h => no (mem_filter.mpr ⟨(mem_nb.mp hv).1,h⟩)
      omega
    apply g.red
    refine ⟨a,hs ha,?_⟩
    by_cases low : R.card ≤ 8
    · have sz : 8 ≤ Q.card := by unfold Q T; unfold R at low; omega
      apply improve rr qq sep (by unfold R; omega)
      · intro u hu
        have q := arms R Q (nb_sub _ _ _) (nb_sub _ _ _) u hu
        omega
      · intro u hu sm
        obtain ⟨b,hb,no⟩ := exists_mem_notMem_of_card_lt_card
          (show (D ∪ nb E Q u).card < Q.card by
            have := card_union_le D (nb E Q u)
            omega)
        have bh : b ∈ Q \ D := mem_sdiff.mpr ⟨hb,fun h => no (mem_union_left _ h)⟩
        have f := inter_est (nb_sub E X a) (nb_sub E X b)
        have db := q2 b bh
        obtain ⟨v,hv⟩ := card_pos.mp
          (show 0 < (nb E X a ∩ nb E X b).card by omega)
        exact ⟨b,hb,fun h => no (mem_union_right _ h),v,(mem_inter.mp hv).1,
          g.sym (mem_nb.mp (mem_inter.mp hv).2).2⟩
    have qc : 4 ≤ (Q \ D).card := by
      have ad : a ∈ D := mem_filter.mpr ⟨ht ha,by omega⟩
      have aq : a ∉ Q := fun h => g.irr a (mem_nb.mp h).2
      have q : Q \ D = Q \ D.erase a := by
        ext i
        simp only [mem_sdiff,mem_erase]
        grind
      rw [q]
      have l := le_card_sdiff (D.erase a) Q
      have hh := card_erase_of_mem ad
      change 7 ≤ Q.card at size
      omega
    apply improve (Subset.trans sdiff_subset qq) rr (Disjoint.mono_left sdiff_subset sep.symm) qc
    · intro v hv
      have b := q2 v hv
      have f := inter_est (nb_sub E X a) (nb_sub E X v)
      unfold R at *
      rw [codeg]
      omega
    · intro v hv dv
      by_contra h
      have cover (u) (hu : u ∈ Q \ D) : nb E R u ⊆ nb E R v := by
        intro w hw
        obtain ⟨hw,e⟩ := mem_nb.mp hw
        by_contra bad'
        exact h ⟨w,hw,bad',u,hu,e⟩
      obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
        (show (nb E R v).card < R.card by omega)
      have hh : Q \ D ⊆ nb (co E) P w := by
        intro u hu
        have ut := (mem_nb.mp (mem_sdiff.mp hu).1).1
        have wx := (mem_nb.mp hw).1
        have wu : w ≠ u := by intro e; exact (mem_sdiff.mp ut).2 (e ▸ wx)
        have bor := le_trans (card_le_card (cover u hu)) dv
        have t := inter_est (nb_sub E X a) (nb_sub E X u)
        have up : u ∈ P := by
          have lim : R.card + (nb E X u).card ≤ X.card + (nb E R u).card := by
            unfold R
            rw [codeg]
            exact t
          exact mem_filter.mpr ⟨ut,by omega⟩
        exact mem_nb.mpr ⟨up,wu,fun e => nw (cover u hu (mem_nb.mpr ⟨hw,g.sym e⟩))⟩
      have le := le_trans (card_le_card hh) (miss w (mem_nb.mp hw).1)
      omega
  have rest : X ⊆ s \ H := fun _ h =>
    mem_sdiff.mpr ⟨g.sub h, fun h' => (mem_sdiff.mp (ht h')).2 h⟩
  have low := many_outside g.red hs (by
    intro u hu v hv
    refine le_trans ?_ (card_le_card (inter_subset_inter (nb_mono E rest u) (nb_mono E rest v)))
    have a := floor' u hu
    have b := floor' v hv
    have f := inter_est (nb_sub E X u) (nb_sub E X v)
    omega)
  have witness : ∃ u ∈ X, ∀ b ∈ L, ¬ E u b := by
    by_cases empty : L = ∅
    · obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < X.card)
      exact ⟨u,hu,by simp [empty]⟩
    obtain ⟨v,hv⟩ := ne_empty_iff_nonempty.mp empty
    obtain ⟨u,hu,off⟩ := exists_mem_notMem_of_card_lt_card
      (show (nb E X v).card < X.card by have := nt v hv; omega)
    refine ⟨u,hu,?_⟩
    intro b hb e
    have be := card_le_one.mp lc b hb v hv
    subst b
    exact off (mem_nb.mpr ⟨hu,g.sym e⟩)
  obtain ⟨u,hu,off⟩ := witness
  have pass : nb E s u ⊆ nb E H u := by
    intro b hb
    refine mem_nb.mpr ⟨?_,(mem_nb.mp hb).2⟩
    by_contra bad
    exact off b (mem_sdiff.mpr ⟨dX _ hu hb,bad⟩) (mem_nb.mp hb).2
  exact limit16 g.sym g.irr g.red g.blue hs hc low (g.sub hu)
    (le_trans (g.deg u (g.sub hu)) (card_le_card pass))

end Board

theorem nine_floor (hs : Sym E) (hi : Irr E)
    (size : s.card = 37) (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 9) :
    ∀ x ∈ s, 17 ≤ (nb E s x).card := by
  let n := 9
  have hd := Witness.critical_floor hs hi (by decide : 3 ≤ 4) (by decide)
    (by decide) size red blue
  by_contra badfloor
  push Not at badfloor
  obtain ⟨x,hx,bad⟩ := badfloor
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
  have localBoard : Board E s v := by
    exact ⟨hs,hi,size,red,blue,fun w hw => by have := hd w hw; omega,
      Subset.trans vt ss,cv,fun p hp q hq => cl' p (vt hp) q (vt hq)⟩
  exact localBoard.full

#print axioms nine_floor
end Nine
end Fan
