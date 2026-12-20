import SevHall
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s X Y Z P Q I : Finset V} {m : ℕ}
namespace Sev
open TenCase

def NoSide (E : V → V → Prop) (s : Finset V) (k : ℕ) : Prop :=
  ∀ Y ⊆ s, Y.card = k → (∀ y ∈ Y, (nb E Y y).card < 4) → False

def NoNear (E : V → V → Prop) (s : Finset V) : Prop :=
  ∀ Z ⊆ s, Z.card = 14 → (∀ z ∈ Z, (nb E Z z).card < 5) →
    ∀ I ⊆ Z, 6 ≤ I.card → (∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) → False

theorem NoSide.larger {k : ℕ} (h : NoSide E s k) (ys : Y ⊆ s) (yc : k ≤ Y.card)
    (low : ∀ y ∈ Y, (nb E Y y).card < 4) : False := by
  obtain ⟨T,ty,ct⟩ := exists_subset_card_eq yc
  exact h T (Subset.trans ty ys) ct
    (fun y hy => lt_of_le_of_lt (card_le_card (nb_mono _ ty y)) (low y (ty hy)))

theorem noNear (hs : Sym E) (size : s.card = 29) (red : ¬ Has E s 4)
    (blue : ¬ Has (co E) s 7) (no : NoSide E s 15) : NoNear E s := by
  intro Z zs cz low I iz ci isol
  let Y := s \ Z
  have ys : Y ⊆ s := sdiff_subset
  have ysize : Y.card = 15 := by
    have h := card_sdiff_add_card_eq_card zs
    have f := size
    unfold Y
    omega
  have yz : s \ Y = Z := by
    ext u
    simp only [Y,mem_sdiff]
    exact ⟨fun h => by by_contra no; exact h.2 ⟨h.1,no⟩, fun h => ⟨zs h,fun h' => h'.2 h⟩⟩
  have split (u) (hu : u ∈ Y) := near_clique hs (by decide) blue zs cz low iz isol hu
  have cross (u) (hu : u ∈ Y) (v) (hv : v ∈ Y) :
      4 ≤ (nb E (s \ Y) u ∩ nb E (s \ Y) v).card := by
    rw [yz]
    have p := inter_est (nb_sub E Z u) (nb_sub E Z v)
    have out (w) (hw : w ∈ Y) : 6 ≤ (nb E Z w).card := by
      rcases split w hw with h|h
      · exact le_trans ci (card_le_card h)
      · omega
    have u1 := out u hu
    have v1 := out v hv
    rcases split u hu with su|su
    · rcases split v hv with sv|sv
      · exact le_trans (by decide : 4 ≤ 6) (le_trans ci (card_le_card (subset_inter su sv)))
      omega
    omega
  have lowY := many_outside red ys cross
  exact no Y ys ysize lowY

structure Board (E : V → V → Prop) (s X : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 29
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 7
  deg : ∀ v ∈ s, 12 ≤ (nb E s v).card
  sub : X ⊆ s
  card : X.card = 12
  cl : ∀ v ∈ X, ∀ w ∈ X, ¬ E v w

namespace Board
variable (g : Board E s X)
include g

theorem two_low (no : NoNear E s) {a b : V} (ha : a ∈ s \ X) (hb : b ∈ s \ X) (ab : a ≠ b)
    (la : (nb E X a).card ≤ 3) (lb : (nb E X b).card ≤ 3) : False := by
  let Z := insert a (insert b X)
  let I := X \ (nb E X a ∪ nb E X b)
  obtain ⟨ha,na⟩ := mem_sdiff.mp ha
  obtain ⟨hb,nB⟩ := mem_sdiff.mp hb
  have xcard := g.card
  have zs : Z ⊆ s := insert_subset ha (insert_subset hb g.sub)
  have cz : Z.card = 14 := by
    unfold Z
    rw [card_insert_of_notMem (by simp [ab,na]),card_insert_of_notMem nB,xcard]
  have ci : 6 ≤ I.card := by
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
  exact no Z zs cz low I iz ci isol

/-- A cross-matching may be extended whenever at least five neighbours
lie in the clique and six outside. If extension stops, use a blue pair
outside the clique or a small red clique. -/
theorem rectangle {D : Finset V} (hp : P ⊆ X) (hq : Q ⊆ s \ X)
    (pd : P ⊆ D) (qd : Q ⊆ D) (cp : m+1 ≤ P.card) (cq : m+2 ≤ Q.card) :
    Mat E D m := by
  induction m generalizing P Q D with
  | zero => trivial
  | succ m ih =>
    by_cases e : ∃ a ∈ P, ∃ b ∈ Q, E a b
    · obtain ⟨a,ha,b,hb,ab⟩ := e
      have sep (u) (hu : u ∈ P) (v) (hv : v ∈ Q) : u ≠ v := by
        rintro rfl
        exact (mem_sdiff.mp (hq hv)).2 (hp hu)
      refine ⟨a,pd ha,b,qd hb,sep _ ha _ hb,ab,ih
        (Subset.trans (erase_subset a _) hp) (Subset.trans (erase_subset b _) hq) ?_ ?_ ?_ ?_⟩
      · intro u hu
        obtain ⟨ne,hu⟩ := mem_erase.mp hu
        exact mem_sdiff.mpr ⟨pd hu,by simp [ne,sep u hu b hb]⟩
      · intro u hu
        obtain ⟨ne,hu⟩ := mem_erase.mp hu
        exact mem_sdiff.mpr ⟨qd hu,by simp [ne,(sep a ha u hu).symm]⟩
      · rw [card_erase_of_mem ha]; omega
      · rw [card_erase_of_mem hb]; omega
    have off (a) (ha : a ∈ P) (b) (hb : b ∈ Q) : ¬ E a b := fun f => e ⟨a,ha,b,hb,f⟩
    by_cases big : 4 ≤ P.card
    · exact (g.blue (rectangle_fan (r:=4) (l:=3) (k:=0) g.sym g.sub g.cl hp hq off
        True.intro (by decide) (by rw [g.card]) big (by omega))).elim
    by_cases cl : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → E a b
    · exact mat_mono (Uniform.clique_matching (by omega) cl) qd
    push Not at cl
    obtain ⟨a,ha,b,hb,ab,n⟩ := cl
    have m1 : Mat (co E) Q 1 := ⟨a,ha,b,hb,ab,⟨ab,n⟩,True.intro⟩
    exact (g.blue (rectangle_fan (r:=5) (l:=1) g.sym g.sub g.cl hp hq off
      m1 (by decide) (by rw [g.card]) (by omega) (by omega))).elim
theorem full (no : NoNear E s) (no16 : NoSide E s 16) : False := by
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
    exact g.two_low no (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ab (nt _ ha) (nt _ hb)
  have tc : T.card = 17 := by
    have h := card_sdiff_add_card_eq_card g.sub
    have s0 := g.size
    have x0 := g.card
    unfold T
    omega
  have hc : 16 ≤ H.card := by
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
  have xc := g.card
  let P := T.filter (fun z => (nb E X z).card ≤ 8)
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
    refine ⟨u,g.sub hu,blue_mixed_match (m:=1) (r:=4) (k:=3)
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
  have floor' (a) (ha : a ∈ H) : 7 ≤ (nb E X a).card := by
    by_contra bad
    have c := g.deg a (hs ha)
    have d := outside_count E s X a
    have size : 6 ≤ (nb E T a).card := by unfold T; omega
    let R := nb E X a
    let Q := nb E T a
    have sep : Disjoint R Q := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp (mem_nb.mp h').1).2 (mem_nb.mp h).1)
    have rr : R ⊆ nb E s a := nb_mono E g.sub a
    have qq : Q ⊆ nb E s a := nb_mono E ts a
    have r4 : 4 ≤ R.card := (mem_filter.mp ha).2
    apply g.red
    refine ⟨a,hs ha,?_⟩
    by_cases large : 5 ≤ R.card
    · exact g.rectangle (nb_sub _ _ _) (nb_sub _ _ _) rr qq large size
    have q8 : 8 ≤ Q.card := by unfold Q T; unfold R at large; omega
    apply improve rr qq sep r4
    · intro u hu
      have q := arms R Q (nb_sub _ _ _) (nb_sub _ _ _) u hu
      change 6 ≤ Q.card at size
      omega
    intro u hu sm
    by_contra no
    have r9 : 4 ≤ R.card := by
      have q := arms R Q (nb_sub _ _ _) (nb_sub _ _ _) u hu
      unfold R Q T at *
      omega
    have h : Q \ nb E Q u ⊆ nb (co E) P u := by
      intro b hb
      obtain ⟨hb,off⟩ := mem_sdiff.mp hb
      have bt := (mem_nb.mp hb).1
      have nil : nb E X a ∩ nb E X b = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        obtain ⟨hw,hb'⟩ := mem_inter.mp hw
        exact no ⟨b,hb,off,w,hw,g.sym (mem_nb.mp hb').2⟩
      have f := inter_est (nb_sub E X a) (nb_sub E X b)
      rw [nil,card_empty] at f
      have bp : b ∈ P := mem_filter.mpr ⟨bt,by unfold R at r9; omega⟩
      have ux := (mem_nb.mp hu).1
      exact mem_nb.mpr ⟨bp,fun e => (mem_sdiff.mp bt).2 (e ▸ ux),
        fun e => off (mem_nb.mpr ⟨hb,e⟩)⟩
    have b := le_trans (card_le_card h) (miss u (mem_nb.mp hu).1)
    have t := le_card_sdiff (nb E Q u) Q
    change 6 ≤ Q.card at size
    omega
  apply no16.larger hs hc
  intro a ha
  by_contra bad
  have da := floor' _ ha
  have sep : Disjoint H X := disjoint_left.mpr
    (fun _ h h' => (mem_sdiff.mp (ht h)).2 h')
  apply g.red
  refine ⟨a,hs ha,cross_match (nb_mono E hs a) (nb_mono E g.sub a)
    (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) sep) ?_⟩
  intro A aA B bB off
  have ac := card_le_card aA
  have bc := card_le_card bB
  by_contra d
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
  have ua := (mem_nb.mp (aA hu)).1
  have low : ∀ v ∈ A, B.card + (nb E X v).card ≤ X.card := by
    intro v hv
    rw [← card_union_of_disjoint (show Disjoint B (nb E X v) from
      disjoint_left.mpr (fun _ h h' => off v hv _ h (mem_nb.mp h').2))]
    exact card_le_card (union_subset (Subset.trans bB (nb_sub _ _ _)) (nb_sub _ _ _))
  have q := low u hu
  have l := floor' u ua
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < B.card by omega)
  have wx := (mem_nb.mp (bB hw)).1
  have su : A ⊆ nb (co E) P w := by
    intro v hv
    have vt := ht (mem_nb.mp (aA hv)).1
    have small := low v hv
    exact mem_nb.mpr ⟨mem_filter.mpr ⟨vt,by omega⟩,
      fun e => (mem_sdiff.mp vt).2 (e ▸ wx),fun e => off v hv w hw (g.sym e)⟩
  have sn := le_trans (card_le_card su) (miss _ wx)
  omega
end Board

theorem floor13 (hs : Sym E) (hi : Irr E)
    (size : s.card = 29) (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 7)
    (no : NoNear E s) (no16 : NoSide E s 16) :
    ∀ x ∈ s, 13 ≤ (nb E s x).card := by
  let n := 7
  have hd := NarrowFloor.four_floor hs hi (by decide) size red blue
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
  exact localBoard.full no no16

#print axioms floor13
end Sev
end Fan
