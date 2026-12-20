import NineSmall
namespace Fan
open Finset LocalDegree
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s U T : Finset V} {f : V → V} {n : ℕ} {x y z p q r i j k : V}

namespace NineCeiling
open scoped Classical

def Paired (E : V → V → Prop) (T : Finset V) (f : V → V) : Prop :=
  ∀ x ∈ T, f x ∈ T ∧ f (f x) = x ∧ x ≠ f x ∧ E x (f x)

theorem del2 (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) :
    (T \ {x,y}).card + 2 = T.card := by
  have sub : ({x,y} : Finset V) ⊆ T := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    grind
  have h := card_sdiff_add_card_eq_card sub
  simpa [hxy] using h

theorem make_pairs (hs : Sym E) (h : Mat E T n) (hc : T.card = 2*n) :
    ∃ f : V → V, Paired E T f := by
  induction n generalizing T with
  | zero =>
    have ht : T = ∅ := card_eq_zero.mp (by omega)
    exact ⟨id, fun x hx => by simp [ht] at hx⟩
  | succ m ih =>
    rw [Mat] at h
    obtain ⟨a, ha, b, hb, ne, e, h⟩ := h
    have c := del2 ha hb ne
    obtain ⟨g, hg⟩ := ih h (by omega)
    let f := fun z => if z = a then b else if z = b then a else g z
    have fa : f a = b := by simp [f]
    have fb : f b = a := by simp [f, Ne.symm ne]
    have rest : ∀ x ∈ T \ {a,b}, f x = g x := by
      intro x hx
      simp only [mem_sdiff, mem_insert, mem_singleton] at hx
      simp only [f]
      grind
    refine ⟨f, ?_⟩
    intro x hx
    by_cases hxa : x = a
    · subst x
      rw [fa,fb]
      exact ⟨hb,rfl,ne,e⟩
    by_cases hxb : x = b
    · subst x
      rw [fb,fa]
      exact ⟨ha,rfl,ne.symm,hs e⟩
    have hx' : x ∈ T \ {a,b} := by simp [hx,hxa,hxb]
    obtain ⟨gx, gg, ex⟩ := hg x hx'
    rw [rest x hx',rest _ gx]
    exact ⟨(mem_sdiff.mp gx).1,gg,ex⟩

theorem delete_pair (h : Paired E T f) (hx : x ∈ T) :
    Paired E (T \ {x,f x}) f := by
  intro y hy
  simp only [mem_sdiff, mem_insert, mem_singleton] at hy
  obtain ⟨fy,inv,e⟩ := h y hy.1
  have inv' := (h x hx).2.1
  refine ⟨?_,inv,e⟩
  simp only [mem_sdiff, mem_insert, mem_singleton]
  grind

theorem read_pairs (h : Paired E T f) (hc : T.card = 2*n) : Mat E T n := by
  induction n generalizing T with
  | zero => exact True.intro
  | succ m ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨fa,_,e⟩ := h a ha
    have c := del2 ha fa e.1
    exact ⟨a,ha,f a,fa,e.1,e.2,ih (delete_pair h ha) (by omega)⟩

structure Board (E : V → V → Prop) (s U T : Finset V) (f : V → V) : Prop where
  sym : Sym E
  irr : Irr E
  blue : ¬ Mat E s 4
  us : U ⊆ s
  ts : T ⊆ s
  nu : U.card = 13
  nt : T.card = 6
  dis : Disjoint U T
  tri : ∀ i ∈ U, ∀ j ∈ U, ¬ E i j
  pairing : Paired E T f

namespace Board
variable (B : Board E s U T f)
include B

theorem mate (hx : x ∈ T) : f x ∈ T := (B.pairing x hx).1
theorem invol (hx : x ∈ T) : f (f x) = x := (B.pairing x hx).2.1
theorem diff (hx : x ∈ T) : x ≠ f x := (B.pairing x hx).2.2.1
theorem off (hi : i ∈ U) : i ∉ T := disjoint_left.mp B.dis hi
theorem sep (hx : x ∈ T) (hi : i ∈ U) : x ≠ i := fun e => B.off hi (e ▸ hx)
theorem clean (hx : x ∈ T) (hy : y ∈ T) (d : x ≠ y) : f x ≠ f y := by
  have h1 := B.invol hx
  have h2 := B.invol hy
  grind


theorem partner (hx : x ∈ T) (hi : i ∈ U) (hj : j ∈ U) (d : i ≠ j)
    (m : E x i) : ¬ E (f x) j := by
  by_contra mf
  have p := B.mate hx
  have dx := B.diff hx
  have cx := del2 hx p dx
  have size := B.nt
  have one := read_pairs (n := 2) (delete_pair B.pairing hx) (by omega)
  have io := B.off hi
  have jo := B.off hj
  have js := B.us hj
  have ps := B.ts p
  apply B.blue
  refine ⟨x,B.ts hx,i,B.us hi,B.sep hx hi,m,
          f x,?_,j,?_,B.sep p hj,mf,shrink one ?_⟩
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · intro t ht
    have ts := B.ts (mem_sdiff.mp ht).1
    simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
    grind


theorem cross (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ U) (hj : j ∈ U)
    (xy : x ≠ y) (ij : i ≠ j) (mx : E x i) (my : E y j) : ¬ E (f x) (f y) := by
  by_contra bad
  have np : y ≠ f x := fun h => (B.partner hx hi hj ij mx) (h ▸ my)
  have nq : x ≠ f y := fun h => (B.partner hy hj hi ij.symm my) (h ▸ mx)
  have px := B.mate hx
  have py := B.mate hy
  have dx := B.diff hx
  have dy := B.diff hy
  have pq := B.clean hx hy xy
  have hy' : y ∈ T \ {x,f x} := by simp [hy, xy.symm, np]
  have h1 := delete_pair B.pairing hx
  have c1 := del2 hx px dx
  have c2 := del2 hy' (h1 y hy').1 dy
  have size := B.nt
  have two := read_pairs (n := 1) (delete_pair h1 hy') (by omega)
  have io := B.off hi
  have jo := B.off hj
  have js := B.us hj
  have ys := B.ts hy
  have ps := B.ts px
  have qs := B.ts py
  apply B.blue
  refine ⟨x,B.ts hx,i,B.us hi,B.sep hx hi,mx,
          y,?_,j,?_,B.sep hy hj,my,
          f x,?_,f y,?_,pq,bad,shrink two ?_⟩
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · intro t ht
    have ts := B.ts (mem_sdiff.mp (mem_sdiff.mp ht).1).1
    simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
    grind

theorem two (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y)
    (dx : 1 < (nb E U x).card) (dy : 1 < (nb E U y).card) :
    ∃ W ⊆ s, 15 ≤ W.card ∧ ∀ a ∈ W, ∀ b ∈ W, ¬ E a b := by
  have q (w) (hw : w ∈ T) (d : 1 < (nb E U w).card) (u) (hu : u ∈ U) : ¬ E (f w) u := by
    obtain ⟨v,hv,vu⟩ := exists_mem_ne d u
    exact B.partner hw (mem_nb.mp hv).1 hu vu (mem_nb.mp hv).2
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (nb E U x).card)
  obtain ⟨v,hv,vu⟩ := exists_mem_ne dy u
  have c := B.cross hx hy (mem_nb.mp hu).1 (mem_nb.mp hv).1 ne vu.symm
    (mem_nb.mp hu).2 (mem_nb.mp hv).2
  have e := B.clean hx hy ne
  have a := disjoint_right.mp B.dis (B.mate hx)
  have b := disjoint_right.mp B.dis (B.mate hy)
  refine ⟨insert (f x) (insert (f y) U),
    insert_subset (B.ts (B.mate hx)) (insert_subset (B.ts (B.mate hy)) B.us),?_,?_⟩
  · simp [e,a,b,B.nu]
  intro z hz w hw
  have l := q x hx dx
  have r := q y hy dy
  have sym := B.sym
  have irr := B.irr
  have tri := B.tri
  simp only [mem_insert] at hz hw
  unfold Sym at sym
  unfold Irr at irr
  grind
end Board

theorem max18 (hs : Sym E) (hi : Irr E) (size : s.card = 37)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 9)
    (hx : x ∈ s) : (nb E s x).card ≤ 18 := by
  by_contra bad
  obtain ⟨Y,yn,cy⟩ := exists_subset_card_eq (show 19 ≤ (nb E s x).card by omega)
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
  have lim : ¬ 15 ≤ U.card := fun h => NineSmall.no_clique15 hs hi size red blue us h cl
  obtain rfl : k = 3 := by omega
  let R := Y \ U
  have ry : R ⊆ Y := sdiff_subset
  have cr : R.card = 6 := by unfold R; rw [card_sdiff_of_subset uy]; omega
  obtain ⟨g,hg⟩ := make_pairs hs mu (by change R.card = 2*3; omega)
  have B : Board E Y U R g :=
    ⟨hs,hi,no,uy,ry,by omega,cr,disjoint_left.mpr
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
    obtain ⟨W,wy,cw,l⟩ := B.two (pr hb) ha (mem_erase.mp hb).1 (by omega) (by omega)
    exact NineSmall.no_clique15 hs hi size red blue (Subset.trans wy ys) cw l
  let Z := U ∪ P
  have zs : Z ⊆ s := union_subset us (Subset.trans pr (Subset.trans ry ys))
  have cz : Z.card = 18 := by
    unfold Z
    rw [card_union_of_disjoint (Disjoint.mono_right pr B.dis)]
    omega
  let I := U \ P.biUnion (nb E U)
  have ci : 6 ≤ I.card := by
    have b : (P.biUnion (nb E U)).card ≤ P.card * 1 := by
      refine le_trans card_biUnion_le ?_
      rw [← sum_const_nat (s:=P) (m:=1) (f:=fun _ => 1) (by intros; rfl)]
      exact sum_le_sum low
    have := le_card_sdiff (P.biUnion (nb E U)) U
    unfold I
    omega
  have iz : I ⊆ Z := Subset.trans sdiff_subset subset_union_left
  apply NineSmall.near18 hs hi size red blue zs cz _ iz ci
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
    have := le_trans (card_le_card ub) (card_union_le _ _)
    omega
#print axioms max18
end NineCeiling
end Fan
