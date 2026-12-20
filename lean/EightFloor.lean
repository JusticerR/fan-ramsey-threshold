import NoSmall18
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z P Q I : Finset V}
  {x y z : V}
namespace EightFloor
variable {n : ℕ}
open TenCase

/-- An asymmetric criterion for matching. A poor column can be
matched first, leaving all degree bounds valid at the smaller order. -/
theorem asymmetric {m b : ℕ} (ps : P ⊆ s) (qs : Q ⊆ s)
    (sep : Disjoint P Q) (cp : m ≤ P.card) (cq : m+b ≤ Q.card)
    (miss : ∀ u ∈ P, (Q.filter (fun v => (nb E P v).card < m ∧ ¬ E u v)).card ≤ b) :
    Mat E s m := by
  induction m generalizing P Q s with
  | zero => trivial
  | succ m ih =>
    by_cases h : ∃ u ∈ P, ∃ v ∈ Q, (nb E P v).card < m+1 ∧ E u v
    · obtain ⟨u,hu,v,hv,_,e⟩ := h
      have uv : u ≠ v := by intro eq; subst u; exact disjoint_left.mp sep hu hv
      refine ⟨u,ps hu,v,qs hv,uv,e,?_⟩
      apply ih (P:=P.erase u) (Q:=Q.erase v)
      · intro w hw
        obtain ⟨ne,hw⟩ := mem_erase.mp hw
        have off : w ≠ v := by intro eq; subst w; exact disjoint_left.mp sep hw hv
        exact mem_sdiff.mpr ⟨ps hw,by simp [ne,off]⟩
      · intro w hw
        obtain ⟨ne,hw⟩ := mem_erase.mp hw
        have off : w ≠ u := by intro eq; subst w; exact disjoint_left.mp sep hu hw
        exact mem_sdiff.mpr ⟨qs hw,by simp [ne,off]⟩
      · exact Disjoint.mono (erase_subset _ _) (erase_subset _ _) sep
      · rw [card_erase_of_mem hu]; omega
      · rw [card_erase_of_mem hv]; omega
      · intro w hw
        refine le_trans (card_le_card ?_) (miss w (mem_erase.mp hw).2)
        intro t ht
        obtain ⟨ht,dw,e'⟩ := mem_filter.mp ht
        have sub : nb E P t ⊆ insert u (nb E (P.erase u) t) := by
          intro a ha
          simp only [mem_nb,mem_insert,mem_erase] at ha ⊢
          grind
        have c := le_trans (card_le_card sub) (card_insert_le _ _)
        exact mem_filter.mpr ⟨(mem_erase.mp ht).2,by omega,e'⟩
    let R := Q.filter (fun v => m+1 ≤ (nb E P v).card)
    have qr : R ⊆ Q := filter_subset _ _
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < P.card by omega)
    have f : Q \ R ⊆ Q.filter (fun v => (nb E P v).card < m+1 ∧ ¬ E u v) := by
      intro v hv
      obtain ⟨hv,off⟩ := mem_sdiff.mp hv
      have d : ¬ m+1 ≤ (nb E P v).card := fun z => off (mem_filter.mpr ⟨hv,z⟩)
      exact mem_filter.mpr ⟨hv,by omega,fun e => h ⟨u,hu,v,hv,by omega,e⟩⟩
    have cf := le_trans (card_le_card f) (miss u hu)
    rw [card_sdiff_of_subset qr] at cf
    exact across (Subset.trans qr qs) ps (Disjoint.mono_left qr sep.symm) (by omega)
      (fun _ hv => (mem_filter.mp hv).2)

/-- In a 2n-set Z of small internal red degree, a point outside Z missing
a red isolate of Z must see every other point in Z in red. -/
theorem near_clique7 (hs : Sym E) (hn : 8 ≤ n) (blue : ¬ Has (co E) s n)
    (zs : Z ⊆ s) (cz : Z.card = 2*n) (low : ∀ u ∈ Z, (nb E Z u).card < 7)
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
  have small (u) (hu : u ∈ Z \ {a,b}) : (nb E (Z \ {a,b}) u).card < 7 :=
    lt_of_le_of_lt (card_le_card (nb_mono E sdiff_subset u)) (low u (mem_sdiff.mp hu).1)
  have mat := blue_match_general (by omega : 7 ≤ n-1) left small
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

theorem near16 (hs : Sym E) (hi : Irr E) (size : s.card = 33)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 8)
    (zs : Z ⊆ s) (cz : Z.card = 16) (low : ∀ u ∈ Z, (nb E Z u).card < 7)
    (iz : I ⊆ Z) (ci : 6 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) :
    False := by
  let Y := s \ Z
  have ys : Y ⊆ s := sdiff_subset
  have ysize : Y.card = 17 := by
    have h := card_sdiff_add_card_eq_card zs
    have f := size
    unfold Y
    omega
  have yz : s \ Y = Z := by
    ext u
    simp only [Y,mem_sdiff]
    exact ⟨fun h => by by_contra no; exact h.2 ⟨h.1,no⟩, fun h => ⟨zs h,fun h' => h'.2 h⟩⟩
  have split (u) (hu : u ∈ Y) := near_clique7 hs (by decide) blue zs cz low iz isol hu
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
  have match5 : Mat E Y 5 := by
    by_contra bad
    have b := active_bound (m:=4) (d:=3) hs hi bad (fun y hy => by have := lowY y hy; omega)
    obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
      (show (active E Y).card < Y.card by omega)
    have e : (nb E Y y).card = 0 :=
      Nat.eq_zero_of_not_pos (fun p => ny (mem_active.mpr ⟨hy,p⟩))
    exact blue (finish_blue_general hs hi (by decide : 2 ≤ 4) (by decide) ys
      (by omega) lowY ⟨y,hy,e⟩)
  obtain ⟨R,ry,cr,mr⟩ := Witness.pack match5
  have cost := Witness.cost (a := 2) (b := 1) (T := R) (Z := I) hs (by
    intro u hu
    by_contra bad
    have sub : R \ nb E s u ⊆ nb (co E) R u := by
      intro v hv
      obtain ⟨hv,no⟩ := mem_sdiff.mp hv
      refine mem_nb.mpr ⟨hv,?_,fun e => no (mem_nb.mpr ⟨ys (ry hv),e⟩)⟩
      intro e
      exact (mem_sdiff.mp (ry hv)).2 (e ▸ iz hu)
    have := card_le_card sub
    exact red ⟨u,zs (iz hu),Witness.shrink mr (by omega)⟩) (by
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

structure Board (E : V → V → Prop) (s X : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 33
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 8
  deg : ∀ v ∈ s, 14 ≤ (nb E s v).card
  sub : X ⊆ s
  card : X.card = 14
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
  have cz : Z.card = 16 := by
    unfold Z
    rw [card_insert_of_notMem (by simp [ab,na]),card_insert_of_notMem nB,xcard]
  have ci : 8 ≤ I.card := by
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
  exact near16 g.sym g.irr g.size g.red g.blue zs cz
    (fun u hu => lt_of_lt_of_le (low u hu) (by decide)) iz (by omega) isol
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
  have tc : T.card = 19 := by
    have h := card_sdiff_add_card_eq_card g.sub
    have s0 := g.size
    have x0 := g.card
    unfold T
    omega
  have hc : 18 ≤ H.card := by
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
  let P := T.filter (fun z => (nb E X z).card ≤ 10)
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
    refine ⟨u,g.sub hu,blue_mixed_match (m:=1) (r:=5) (k:=3)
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
  have floor' (a) (ha : a ∈ H) : 9 ≤ (nb E X a).card := by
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
    by_cases large : 7 ≤ R.card
    · apply asymmetric (b:=2) rr qq sep r4 size
      intro u hu
      refine le_trans (card_le_card ?_) (miss u (mem_nb.mp hu).1)
      intro v hv
      obtain ⟨hv,small,ne⟩ := mem_filter.mp hv
      have vt := (mem_nb.mp hv).1
      have vu : u ≠ v := by intro e; exact (mem_sdiff.mp vt).2 (e ▸ (mem_nb.mp hu).1)
      have p := inter_est (nb_sub E X a) (nb_sub E X v)
      unfold R at small large
      rw [codeg] at small
      exact mem_nb.mpr ⟨mem_filter.mpr ⟨vt,by omega⟩,vu,ne⟩
    have q8 : 8 ≤ Q.card := by unfold Q T; unfold R at large; omega
    apply improve rr qq sep r4
    · intro u hu
      have q := arms R Q (nb_sub _ _ _) (nb_sub _ _ _) u hu
      change 6 ≤ Q.card at size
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
    change 6 ≤ Q.card at size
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
  exact no_small18 g.sym g.irr g.size g.red g.blue hs hc low
end Board

theorem eight_floor (hs : Sym E) (hi : Irr E)
    (size : s.card = 33) (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 8) :
    ∀ x ∈ s, 15 ≤ (nb E s x).card := by
  let n := 8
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

#print axioms eight_floor
end EightFloor
end Fan
