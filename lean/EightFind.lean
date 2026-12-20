import EightFloor
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z P Q I : Finset V}
  {x y z : V}
namespace EightFind
open TenCase

def Goal (E : V → V → Prop) (s : Finset V) : Prop :=
  ∃ Y ⊆ s, 17 ≤ Y.card ∧ ∀ y ∈ Y, (nb E Y y).card < 4

def Five (E : V → V → Prop) (s : Finset V) : Prop :=
  ∀ X ⊆ s, X.card = 12 → (∀ a ∈ X, ∀ b ∈ X, ¬ E a b) →
    ∀ L ⊆ s \ X, L.card = 5 → (∀ a ∈ L, (nb E X a).card ≤ 3) → False

structure Board (E : V → V → Prop) (s X : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 33
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 8
  deg : ∀ v ∈ s, 15 ≤ (nb E s v).card
  sub : X ⊆ s
  card : X.card = 12
  cl : ∀ v ∈ X, ∀ w ∈ X, ¬ E v w

namespace Board
variable (g : Board E s X)
include g

/-- If no further cross-edge is available, a single blue edge in
the unused part plus three cross-edges gives a blue fan. -/
theorem rectangle {D : Finset V} {m : ℕ}
    (hp : P ⊆ X) (hq : Q ⊆ s \ X) (pd : P ⊆ D) (qd : Q ⊆ D)
    (cp : m+3 ≤ P.card) (cq : m+4 ≤ Q.card) (cq' : 2*m ≤ Q.card) : Mat E D m := by
  induction m generalizing P Q D with
  | zero => trivial
  | succ m ih =>
    by_cases e : ∃ a ∈ P, ∃ b ∈ Q, E a b
    · obtain ⟨a,ha,b,hb,ab⟩ := e
      have sep (u) (hu : u ∈ P) (v) (hv : v ∈ Q) : u ≠ v := by
        rintro rfl
        exact (mem_sdiff.mp (hq hv)).2 (hp hu)
      refine ⟨a,pd ha,b,qd hb,sep _ ha _ hb,ab,ih
        (Subset.trans (erase_subset a _) hp) (Subset.trans (erase_subset b _) hq) ?_ ?_ ?_ ?_ ?_⟩
      · intro u hu
        obtain ⟨ne,hu⟩ := mem_erase.mp hu
        exact mem_sdiff.mpr ⟨pd hu,by simp [ne,sep u hu b hb]⟩
      · intro u hu
        obtain ⟨ne,hu⟩ := mem_erase.mp hu
        exact mem_sdiff.mpr ⟨qd hu,by simp [ne,(sep a ha u hu).symm]⟩
      · rw [card_erase_of_mem ha]; omega
      · rw [card_erase_of_mem hb]; omega
      · rw [card_erase_of_mem hb]; omega
    by_cases cl : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → E a b
    · exact mat_mono (Uniform.clique_matching cq' cl) qd
    push Not at cl
    obtain ⟨a,ha,b,hb,ab,n⟩ := cl
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < P.card by omega)
    have off (w) (hw : w ∈ Q) : w ∉ X := (mem_sdiff.mp (hq hw)).2
    have dest (w) (hw : w ∈ Q) : w ∈ nb (co E) s u :=
      mem_nb.mpr ⟨(mem_sdiff.mp (hq hw)).1,fun eq => off w hw (eq ▸ hp hu),
        fun r => e ⟨u,hu,w,hw,r⟩⟩
    let W := nb (co E) s u \ {a,b}
    have sw : Q \ {a,b} ⊆ W :=
      fun _ h => mem_sdiff.mpr ⟨dest _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    have xw : X.erase u ⊆ W := by
      intro w hw
      obtain ⟨ne,hw⟩ := mem_erase.mp hw
      refine mem_sdiff.mpr ⟨mem_nb.mpr ⟨g.sub hw,ne.symm,g.cl u (hp hu) w hw⟩,?_⟩
      have o1 := off a ha
      have o2 := off b hb
      simp only [mem_insert,mem_singleton]
      grind
    exfalso
    apply g.blue
    refine ⟨u,g.sub (hp hu),a,dest a ha,b,dest b hb,ab,⟨ab,n⟩,
      blue_mixed_match (m:=1) (r:=4) (k:=3) sw xw ?_ (by decide) ?_ ?_ ?_ ?_⟩
    · exact disjoint_left.mpr
        (fun _ h h' => off _ (mem_sdiff.mp h).1 (mem_erase.mp h').2)
    · rw [card_erase_of_mem (hp hu),g.card]
    · intro w hw
      have nil : nb E (X.erase u) w = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        exact g.cl w (mem_erase.mp hw).2 v (mem_erase.mp (mem_nb.mp hv).1).2 (mem_nb.mp hv).2
      simp [nil]
    · have p := le_card_sdiff ({a,b} : Finset V) Q
      have q : ({a,b} : Finset V).card ≤ 2 := card_le_two
      omega
    · intro w hw
      have h : P.erase u ⊆ nb (co E) (X.erase u) w := by
        intro v hv
        obtain ⟨ne,hv⟩ := mem_erase.mp hv
        have wq := (mem_sdiff.mp hw).1
        exact mem_nb.mpr ⟨mem_erase.mpr ⟨ne,hp hv⟩,fun eq => off w wq (eq.symm ▸ hp hv),
          fun ew => e ⟨v,hv,w,wq,g.sym ew⟩⟩
      exact le_trans (by rw [card_erase_of_mem hu]; omega) (card_le_card h)

theorem full (five : Five E s) : Goal E s := by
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
  have tc : T.card = 21 := by
    have h := card_sdiff_add_card_eq_card g.sub
    have s0 := g.size
    have x0 := g.card
    unfold T
    omega
  have dX (a) (ha : a ∈ X) : nb E s a ⊆ T := by
    intro b hb
    obtain ⟨hb,e⟩ := mem_nb.mp hb
    exact mem_sdiff.mpr ⟨hb,fun h => g.cl a ha b h e⟩
  have arms (P Q : Finset V) (px : P ⊆ X) (qt : Q ⊆ T) (a) (ha : a ∈ P) :
      Q.card ≤ (nb E Q a).card + 6 := by
    have b := g.deg a (g.sub (px ha))
    have r := inter_est (dX a (px ha)) qt
    have w : nb E s a ∩ Q ⊆ nb E Q a :=
      fun _ h => mem_nb.mpr ⟨(mem_inter.mp h).2,(mem_nb.mp (mem_inter.mp h).1).2⟩
    have f := card_le_card w
    omega
  have xc := g.card
  let P := T.filter (fun z => (nb E X z).card ≤ 6)
  have pt : P ⊆ T := filter_subset _ _
  have miss (u) (hu : u ∈ X) : (nb (co E) P u).card ≤ 4 := by
    by_contra bad
    have nq : X.erase u ⊆ nb (co E) s u := by
      intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      exact mem_nb.mpr ⟨g.sub hz,ne.symm,g.cl u hu z hz⟩
    have se : Disjoint (nb (co E) P u) (X.erase u) := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp (pt (mem_nb.mp h).1)).2 (mem_erase.mp h').2)
    apply g.blue
    refine ⟨u,g.sub hu,blue_mixed_match (m:=1) (r:=3) (k:=5)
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
  have floor' (a) (ha : a ∈ H) : 8 ≤ (nb E X a).card := by
    by_contra bad
    have c := g.deg a (hs ha)
    have d := outside_count E s X a
    let R := nb E X a
    let Q := nb E T a
    have sep : Disjoint R Q := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp (mem_nb.mp h').1).2 (mem_nb.mp h).1)
    have rr : R ⊆ nb E s a := nb_mono E g.sub a
    have qq : Q ⊆ nb E s a := nb_mono E ts a
    have r4 : 4 ≤ R.card := (mem_filter.mp ha).2
    apply g.red
    refine ⟨a,hs ha,?_⟩
    by_cases rich : 7 ≤ R.card
    · have cq : 8 ≤ Q.card := by unfold Q T; omega
      exact g.rectangle (nb_sub _ _ _) (nb_sub _ _ _) rr qq rich cq cq
    have size : 9 ≤ Q.card := by unfold Q T; unfold R at rich; omega
    apply improve rr qq sep r4
    · intro u hu
      have q := arms R Q (nb_sub _ _ _) (nb_sub _ _ _) u hu
      change 9 ≤ Q.card at size
      omega
    intro u hu sm
    by_contra no
    have r9 : 6 ≤ R.card := by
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
    change 9 ≤ Q.card at size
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
  by_cases large : 17 ≤ H.card
  · exact ⟨H,hs,large,low⟩
  have lp : L ⊆ P := fun _ h => mem_filter.mpr ⟨(mem_sdiff.mp h).1,
    le_trans (nt _ h) (by decide)⟩
  have small (u) (hu : u ∈ X) : (nb (co E) L u).card ≤ 4 :=
    le_trans (card_le_card (nb_mono _ lp u)) (miss u hu)
  have lc : L.card = 5 := by
    have k := Witness.cost (a:=9) (b:=4) (T:=X) (Z:=L) g.sym (by
      intro a ha
      have c := Witness.loss (E:=E) (mem_sdiff.mp (mem_sdiff.mp ha).1).2
      have h := nt _ ha
      omega) small
    have sum : L.card + H.card = T.card := card_sdiff_add_card_eq_card ht
    omega
  exact (five X g.sub xc g.cl L sdiff_subset lc nt).elim
end Board

theorem clique12 (hs : Sym E) (hi : Irr E) (size : s.card = 33)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 8)
    (five : Five E s) (xs : X ⊆ s) (xc : 12 ≤ X.card) (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) : Goal E s := by
  obtain ⟨R,rx,cr⟩ := exists_subset_card_eq xc
  have g : Board E s R :=
    ⟨hs,hi,size,red,blue,EightFloor.eight_floor hs hi size red blue,
      Subset.trans rx xs,cr,fun a ha b hb => cl a (rx ha) b (rx hb)⟩
  exact g.full five

#print axioms clique12
/-- In a sparse 15-set with seven isolates, at most one outside vertex
can have at most three red edges to the isolates. -/
theorem near15 (hs : Sym E) (hi : Irr E) (size : s.card = 33)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 8)
    (zs : Z ⊆ s) (cz : Z.card = 15) (low : ∀ u ∈ Z, (nb E Z u).card < 6)
    (iz : I ⊆ Z) (ci : 7 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) :
    Goal E s := by
  have hd := EightFloor.eight_floor hs hi size red blue
  let Y := s \ Z
  let H := Y.filter (fun a => 4 ≤ (nb E I a).card)
  have cy : Y.card = 18 := by unfold Y; rw [card_sdiff_of_subset zs]; omega
  have hy : H ⊆ Y := filter_subset _ _
  have ys : Y ⊆ s := sdiff_subset
  have hsub := Subset.trans hy ys
  have hc : 17 ≤ H.card := by
    by_contra bad
    have sm (a) (ha : a ∈ Y \ H) : (nb E I a).card ≤ 3 := by
      have t : ¬ 4 ≤ (nb E I a).card :=
        fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
      omega
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp
      (show 1 < (Y \ H).card by rw [card_sdiff_of_subset hy]; omega)
    obtain ⟨u,hu,off⟩ := exists_mem_notMem_of_card_lt_card
      (show (nb E I a ∪ nb E I b).card < I.card by
        have p := card_union_le (nb E I a) (nb E I b)
        have f := sm a ha
        have h := sm b hb
        omega)
    have few (v) (hv : v ∈ ({a,b} : Finset V)) :
        v ∈ Y ∧ (nb E I v).card ≤ 3 ∧ ¬ E v u := by
      rcases mem_insert.mp hv with rfl|hv
      · exact ⟨(mem_sdiff.mp ha).1,sm _ ha,fun e => off (mem_union_left _ (mem_nb.mpr ⟨hu,e⟩))⟩
      obtain rfl := mem_singleton.mp hv
      exact ⟨(mem_sdiff.mp hb).1,sm _ hb,fun e => off (mem_union_right _ (mem_nb.mpr ⟨hu,e⟩))⟩
    have zu := iz hu
    have sub : ({a,b} : Finset V) ⊆ nb (co E) s u := by
      intro v hv
      obtain ⟨h,_,e⟩ := few v hv
      exact mem_nb.mpr ⟨ys h,fun eq => (mem_sdiff.mp h).2 (eq ▸ zu),fun k => e (hs k)⟩
    have zau : Z.erase u ⊆ nb (co E) s u := by
      intro v hv
      obtain ⟨ne,hv⟩ := mem_erase.mp hv
      exact mem_nb.mpr ⟨zs hv,ne.symm,isol u hu v hv⟩
    apply blue
    refine ⟨u,zs zu,blue_mixed_match (m:=6) (r:=6) (k:=2) sub zau ?_ (by decide)
      (by rw [card_erase_of_mem zu]; omega) ?_ (by simp [ab]) ?_⟩
    · exact disjoint_left.mpr (fun v hv hv' =>
        (mem_sdiff.mp (few v hv).1).2 (mem_erase.mp hv').2)
    · exact fun v hv => lt_of_le_of_lt (card_le_card (nb_mono E (erase_subset _ _) v))
        (low v (mem_erase.mp hv).2)
    · intro v hv
      obtain ⟨vy,dv,_⟩ := few v hv
      have vi : v ∉ I := fun h => (mem_sdiff.mp vy).2 (iz h)
      have q := Witness.loss (E:=E) vi
      have sub' : nb (co E) I v ⊆ insert u (nb (co E) (Z.erase u) v) := by
        intro w hw
        obtain ⟨hw,e⟩ := mem_nb.mp hw
        by_cases eq : w = u
        · exact mem_insert.mpr (Or.inl eq)
        exact mem_insert_of_mem (mem_nb.mpr ⟨mem_erase.mpr ⟨eq,iz hw⟩,e⟩)
      have f := le_trans (card_le_card sub') (card_insert_le _ _)
      omega
  have cross (a) (ha : a ∈ H) : 9 ≤ (nb E Z a).card := by
    by_contra bad
    have da := hd a (hsub ha)
    have s1 := outside_count E s Z a
    have ya : 7 ≤ (nb E Y a).card := by unfold Y; omega
    have sep : Disjoint I Y := disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp h').2 (iz h))
    apply red
    refine ⟨a,hsub ha,across (nb_mono E (Subset.trans iz zs) a) (nb_mono E ys a)
      (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) sep) (mem_filter.mp ha).2 ?_⟩
    intro u hu
    have ui := (mem_nb.mp hu).1
    have du := hd u (zs (iz ui))
    have inY : nb E s u ⊆ Y := by
      intro v hv
      obtain ⟨hv,e⟩ := mem_nb.mp hv
      exact mem_sdiff.mpr ⟨hv,fun h => isol u ui v h e⟩
    have p := inter_est (nb_sub E Y a) inY
    have f : nb E Y a ∩ nb E s u ⊆ nb E (nb E Y a) u :=
      fun _ h => mem_nb.mpr ⟨(mem_inter.mp h).1,(mem_nb.mp (mem_inter.mp h).2).2⟩
    have t := card_le_card f
    omega
  have zh : Z ⊆ s \ H := fun _ h =>
    mem_sdiff.mpr ⟨zs h,fun h' => (mem_sdiff.mp (hy h')).2 h⟩
  refine ⟨H,hsub,hc,?_⟩
  intro a ha
  by_contra bad
  have sep : Disjoint H Z := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (hy h)).2 h')
  apply red
  refine ⟨a,hsub ha,improve (nb_mono E hsub a) (nb_mono E zs a)
    (Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) sep) (by omega) ?_ ?_⟩
  · intro u hu
    have l := cross a ha
    have r := cross u (mem_nb.mp hu).1
    have p := inter_est (nb_sub E Z a) (nb_sub E Z u)
    rw [codeg]
    omega
  intro u hu du
  have f := (mem_filter.mp ha).2
  obtain ⟨i,hii,off⟩ := exists_mem_notMem_of_card_lt_card
    (show (nb E (nb E Z a) u).card < (nb E I a).card by omega)
  have ii := (mem_nb.mp hii).1
  have di := hd i (zs (iz ii))
  have inY : nb E s i ⊆ Y := by
    intro v hv
    obtain ⟨hv,e⟩ := mem_nb.mp hv
    exact mem_sdiff.mpr ⟨hv,fun h => isol i ii v h e⟩
  have p := inter_est (Subset.trans (nb_sub E H a) hy) inY
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (nb E H a ∩ nb E s i).card by omega)
  exact ⟨i,nb_mono E iz a hii,off,v,(mem_inter.mp hv).1,hs (mem_nb.mp (mem_inter.mp hv).2).2⟩

#print axioms near15
private theorem handshake (hs : Sym E) (hi : Irr E) (s : Finset V) :
    ∃ k : ℕ, (∑ x ∈ s, (nb E s x).card) = 2*k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k, hk⟩ := ih
    have self : nb E (insert a s) a = nb E s a := by
      ext x
      simp only [mem_nb, mem_insert]
      have := hi a
      grind
    have step (x : V) : (nb E (insert a s) x).card =
        (nb E s x).card + (if E a x then 1 else 0) := by
      by_cases h : E a x
      · have h' := hs h
        have pos : nb E (insert a s) x = insert a (nb E s x) := by
          ext z
          simp only [mem_nb, mem_insert]
          grind
        have na : a ∉ nb E s x := fun m => ha (mem_nb.mp m).1
        rw [pos, card_insert_of_notMem na, ite_eq_left h]
      · have h' : ¬ E x a := fun hxa => h (hs hxa)
        have neg : nb E (insert a s) x = nb E s x := by
          ext z
          simp only [mem_nb, mem_insert]
          grind
        rw [neg, ite_eq_right h, add_zero]
    have inc : (∑ x ∈ s, if E a x then 1 else 0 : ℕ) = (nb E s a).card := by
      rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), Nat.mul_one]
      rfl
    refine ⟨k + (nb E s a).card, ?_⟩
    rw [sum_insert ha, self, sum_congr rfl (fun x _ => step x), sum_add_distrib, hk, inc]
    omega

theorem parity33 (hs : Sym E) (hi : Irr E) (size : s.card = 33)
    (dg : ∀ x ∈ s, 15 ≤ (nb E s x).card) : ∃ x ∈ s, 16 ≤ (nb E s x).card := by
  by_contra bad
  have reg (x : V) (hx : x ∈ s) : (nb E s x).card = 15 := by
    have u : ¬ 16 ≤ (nb E s x).card := fun h => bad ⟨x, hx, h⟩
    have l := dg x hx
    omega
  obtain ⟨k, hk⟩ := handshake hs hi s
  rw [sum_const_nat reg, size] at hk
  omega

open NineCeiling LocalDegree

/-- For the exposed set of a maximum matching, when each endpoint
except one sees at most one exposed vertex, the remaining five together
can meet at most three exposed vertices. -/
theorem seen {U R : Finset V} {g : V → V} (C : NineFind.Core E Y U R g)
    {a : V} (ha : a ∈ R)
    (low : ∀ b ∈ R.erase a, (nb E U b).card ≤ 1) :
    ((R.erase a).biUnion (nb E U)).card ≤ 3 := by
  let D := R \ {a,g a}
  have dd : D.card = 4 := by
    have := del2 ha (C.mate ha) (C.diff ha)
    have h := C.nt
    unfold D; omega
  have sub : D ⊆ R.erase a := by
    intro b hb
    simp only [D,mem_sdiff,mem_insert,mem_singleton,mem_erase] at hb ⊢
    grind
  have fg := delete_pair C.pairing ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < D.card by omega)
  have gb : g b ∈ D := (fg _ hb).1
  let J := D \ {b,g b}
  have jj : J.card = 2 := by
    have := del2 hb gb (fg _ hb).2.2.1
    unfold J; omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < J.card by omega)
  have gc : g c ∈ J := (delete_pair fg hb c hc).1
  have full : J ⊆ {c,g c} := by
    have t := del2 hc gc (C.diff (mem_erase.mp (sub (mem_sdiff.mp hc).1)).2)
    intro v hv
    by_contra bad
    have := card_pos.mpr (show (J \ {c,g c}).Nonempty from ⟨v,mem_sdiff.mpr ⟨hv,bad⟩⟩)
    omega
  have one (x) (hx : x ∈ D) (gx : g x ∈ D) :
      (nb E U x ∪ nb E U (g x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have p := card_le_one.mp (low _ (sub hx))
    have q := card_le_one.mp (low _ (sub gx))
    have ij (i) (hi : i ∈ nb E U x) (j) (hj : j ∈ nb E U (g x)) : i = j := by
      by_contra bad
      exact C.partner (mem_erase.mp (sub hx)).2 (mem_nb.mp hi).1 (mem_nb.mp hj).1
        bad (mem_nb.mp hi).2 (mem_nb.mp hj).2
    rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with k|k
    · exact p i h j k
    · exact ij i h j k
    · exact (ij j k i h).symm
    · exact q i h j k
  have cover : (R.erase a).biUnion (nb E U) ⊆
      nb E U (g a) ∪ ((nb E U b ∪ nb E U (g b)) ∪ (nb E U c ∪ nb E U (g c))) := by
    intro i hi
    obtain ⟨v,hv,h⟩ := mem_biUnion.mp hi
    have list : v = g a ∨ (v = b ∨ v = g b) ∨ (v = c ∨ v = g c) := by
      by_cases h' : v ∈ J
      · exact Or.inr (Or.inr (by simpa using full h'))
      simp only [J,D,mem_sdiff,mem_insert,mem_singleton,mem_erase] at h' hv
      grind
    simp only [mem_union]
    grind
  have ua := low (g a) (mem_erase.mpr ⟨(C.diff ha).symm,C.mate ha⟩)
  have ub := one b hb gb
  have uc := one c (mem_sdiff.mp hc).1 (mem_sdiff.mp gc).1
  have f := le_trans (card_le_card cover) (card_union_le _ _)
  have h := card_union_le (nb E U b ∪ nb E U (g b)) (nb E U c ∪ nb E U (g c))
  omega




theorem find_small17 (hs : Sym E) (hi : Irr E) (size : s.card = 33)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 8) (five : Five E s) :
    ∃ Y ⊆ s, 17 ≤ Y.card ∧ ∀ y ∈ Y, (nb E Y y).card < 4 := by
  by_contra badgoal
  have hd := EightFloor.eight_floor hs hi size red blue
  obtain ⟨x,hx,dx⟩ := parity33 hs hi size hd
  obtain ⟨Y,yn,cy⟩ := exists_subset_card_eq dx
  have ys := Subset.trans yn (nb_sub _ _ _)
  have no : ¬ Mat E Y 4 := fun p => red ⟨x,hx,mat_mono p yn⟩
  obtain ⟨k,hk,mk,nk⟩ := getMax no
  obtain ⟨U,uy,cu,mu⟩ := unused mk
  have us := Subset.trans uy ys
  have cl (u) (hu : u ∈ U) (v) (hv : v ∈ U) : ¬ E u v := by
    intro e
    apply nk
    refine ⟨u,uy hu,v,uy hv,by intro eq; subst v; exact hi u e,e,mat_mono mu ?_⟩
    intro t ht
    simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
    grind
  have lim : ¬ 12 ≤ U.card := fun h => badgoal (clique12 hs hi size red blue five us h cl)
  obtain rfl : k = 3 := by omega
  let R := Y \ U
  have ry : R ⊆ Y := sdiff_subset
  have cr : R.card = 6 := by unfold R; rw [card_sdiff_of_subset uy]; omega
  obtain ⟨g,hg⟩ := make_pairs hs mu (by change R.card = 2*3; omega)
  have C : NineFind.Core E Y U R g :=
    ⟨hs,hi,no,uy,ry,cr,disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp h').2 h),cl,hg⟩
  have high : ∃ a ∈ R, ∀ v ∈ R, 1 < (nb E U v).card → 1 < (nb E U a).card := by
    by_cases h : ∃ a ∈ R, 1 < (nb E U a).card
    · obtain ⟨a,ha,h⟩ := h
      exact ⟨a,ha,fun _ _ _ => h⟩
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < R.card by omega)
    exact ⟨a,ha,fun v hv d => False.elim (h ⟨v,hv,d⟩)⟩
  obtain ⟨a,ha,mx⟩ := high
  let P := R.erase a
  have cp : P.card = 5 := by unfold P; rw [card_erase_of_mem ha,cr]
  have pr : P ⊆ R := erase_subset _ _
  have low (b) (hb : b ∈ P) : (nb E U b).card ≤ 1 := by
    by_contra bad
    have t := mx b (pr hb) (by omega)
    obtain ⟨W,wy,cw,l⟩ := C.two (pr hb) ha (mem_erase.mp hb).1 (by omega) (by omega)
    exact badgoal (clique12 hs hi size red blue five (Subset.trans wy ys) (by omega) l)
  let Z := U ∪ P
  have zs : Z ⊆ s := union_subset us (Subset.trans pr (Subset.trans ry ys))
  have cz : Z.card = 15 := by
    unfold Z
    rw [card_union_of_disjoint (Disjoint.mono_right pr C.dis)]
    omega
  let I := U \ P.biUnion (nb E U)
  have ci : 7 ≤ I.card := by
    have b : (P.biUnion (nb E U)).card ≤ 3 := seen C ha low
    have := le_card_sdiff (P.biUnion (nb E U)) U
    unfold I
    omega
  have iz : I ⊆ Z := Subset.trans sdiff_subset subset_union_left
  apply badgoal
  apply near15 hs hi size red blue zs cz _ iz ci
  · intro u hu v hv e
    obtain ⟨hu,no⟩ := mem_sdiff.mp hu
    rcases mem_union.mp hv with hv|hv
    · exact cl u hu v hv e
    exact no (mem_biUnion.mpr ⟨v,hv,mem_nb.mpr ⟨hu,hs e⟩⟩)
  · intro u hu
    have ub : nb E Z u ⊆ nb E U u ∪ P := by
      intro v hv
      obtain ⟨hv,e⟩ := mem_nb.mp hv
      rcases mem_union.mp hv with h|h
      · exact mem_union_left _ (mem_nb.mpr ⟨h,e⟩)
      exact mem_union_right _ h
    have d : (nb E U u).card ≤ 1 := by
      rcases mem_union.mp hu with h|h
      · have e : nb E U u = ∅ := by
          apply eq_empty_of_forall_notMem
          intro v hv
          exact cl u h v (mem_nb.mp hv).1 (mem_nb.mp hv).2
        simp [e]
      exact low u h
    rcases mem_union.mp hu with h|h
    · have nil : nb E U u = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        exact cl u h v (mem_nb.mp hv).1 (mem_nb.mp hv).2
      have f := le_trans (card_le_card ub) (card_union_le _ _)
      rw [nil,card_empty] at f
      omega
    have r : nb E Z u ⊆ nb E U u ∪ P.erase u := by
      intro v hv
      rcases mem_union.mp (ub hv) with m|m
      · exact mem_union_left _ m
      exact mem_union_right _ (mem_erase.mpr ⟨by intro e; subst v; exact hi u (mem_nb.mp hv).2,m⟩)
    have f := le_trans (card_le_card r) (card_union_le _ _)
    rw [card_erase_of_mem h] at f
    omega
#print axioms find_small17
end EightFind
end Fan
