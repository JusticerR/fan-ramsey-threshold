import N25Outer
import N25NoRed7
import CorePeel

/-! The larger red neighbourhood in a 25-vertex counterexample.
A matching of size at most two immediately leaves eight independent
vertices. For a matching of size three, the delicate case is an endpoint
with at least two neighbours outside the matching. Deleting it leaves
an eleven-vertex graph with at least five isolated vertices. -/

namespace Fan.N25
open Finset NineCeiling LocalDegree
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z U R I D T : Finset V} {g : V → V} {a b x : V}

def Eight (E : V → V → Prop) (s : Finset V) : Prop :=
  ∃ X ⊆ s, 8 ≤ X.card ∧ ∀ a ∈ X, ∀ b ∈ X, ¬ E a b

def Near (E : V → V → Prop) (s : Finset V) : Prop :=
  ∃ Z ⊆ s, Z.card = 11 ∧ (∀ z ∈ Z, (nb E Z z).card ≤ 4) ∧
    ∃ I ⊆ Z, 5 ≤ I.card ∧ (∀ i ∈ I, ∀ z ∈ Z, ¬ E i z) ∧ ¬ Mat E Z 3

theorem two_pairs (p : Paired E D g) (cd : D.card = 4)
    (each : ∀ b ∈ D, (nb E T b ∪ nb E T (g b)).card ≤ 1) :
    (D.biUnion (nb E T)).card ≤ 2 := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < D.card by omega)
  have gb := (p b hb).1
  let J := D \ {b,g b}
  have jj : J.card = 2 := by
    have := del2 hb gb (p _ hb).2.2.1
    unfold J; omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < J.card by omega)
  have gc : g c ∈ J := (delete_pair p hb c hc).1
  have full : J ⊆ {c,g c} := by
    have t := del2 hc gc (p c (mem_sdiff.mp hc).1).2.2.1
    intro v hv
    by_contra bad
    have := card_pos.mpr (show (J \ {c,g c}).Nonempty from ⟨v,mem_sdiff.mpr ⟨hv,bad⟩⟩)
    omega
  have cover : D.biUnion (nb E T) ⊆
      (nb E T b ∪ nb E T (g b)) ∪ (nb E T c ∪ nb E T (g c)) := by
    intro i hi
    obtain ⟨v,hv,h⟩ := mem_biUnion.mp hi
    have list : (v = b ∨ v = g b) ∨ (v = c ∨ v = g c) := by
      by_cases h' : v ∈ J
      · exact Or.inr (by simpa using full h')
      simp only [J,mem_sdiff,mem_insert,mem_singleton] at h'
      grind
    simp only [mem_union]
    grind
  have f := le_trans (card_le_card cover) (card_union_le _ _)
  have h1 := each b hb
  have h2 := each c (mem_sdiff.mp hc).1
  omega

theorem ridge (C : NineFind.Core E Y U R g) (_cu : 6 ≤ U.card)
    (no : ∀ W ⊆ Y, U.card + 2 ≤ W.card → (∀ u ∈ W, ∀ v ∈ W, ¬ E u v) → False)
    (ha : a ∈ R) (da : 1 < (nb E U a).card) :
    ∃ Z ⊆ Y, Z.card = U.card+5 ∧ (∀ z ∈ Z, (nb E Z z).card ≤ 4) ∧
    ∃ I ⊆ Z, U.card ≤ I.card+1 ∧ (∀ i ∈ I, ∀ z ∈ Z, ¬ E i z) ∧ ¬ Mat E Z 3 := by
  let D := R \ {a,g a}
  let T := insert (g a) U
  have dd : D.card = 4 := by
    have := del2 ha (C.mate ha) (C.diff ha)
    have h := C.nt
    unfold D; omega
  have dr : D ⊆ R := sdiff_subset
  have sub : D ⊆ R.erase a := by
    intro b hb
    simp only [D,mem_sdiff,mem_insert,mem_singleton,mem_erase] at hb ⊢
    grind
  have low (b) (hb : b ∈ D) : (nb E U b).card ≤ 1 := by
    by_contra bad
    obtain ⟨W,wy,cw,l⟩ := C.two (dr hb) ha (mem_erase.mp (sub hb)).1 (by omega) da
    exact no W wy cw l
  have fg : Paired E D g := delete_pair C.pairing ha
  have mate := Sev.mate_none C ha da
  have clean (b) (hb : b ∈ D) (pos : ∃ i ∈ U, E b i) : ¬ E (g a) (g b) := by
    obtain ⟨i,hi,e⟩ := pos
    obtain ⟨j,hj,ne⟩ := exists_mem_ne da i
    exact C.cross ha (dr hb) (mem_nb.mp hj).1 hi (mem_erase.mp (sub hb)).1.symm ne
      (mem_nb.mp hj).2 e
  have ga : g a ∉ U := disjoint_right.mp C.dis (C.mate ha)
  have gd : g a ∉ D := by simp [D]
  have ct : T.card = U.card+1 := by simp [T,ga]
  have ty : T ⊆ Y := insert_subset (C.ts (C.mate ha)) C.us
  have dy := Subset.trans dr C.ts
  have sep : Disjoint T D := by
    refine disjoint_left.mpr ?_
    intro v hv h
    rcases mem_insert.mp hv with e|u
    · exact gd (e ▸ h)
    exact disjoint_left.mp C.dis u (dr h)
  have tri (u) (hu : u ∈ T) (v) (hv : v ∈ T) : ¬ E u v := by
    rcases mem_insert.mp hu with h|h <;> rcases mem_insert.mp hv with k|k
    · subst u; subst v; exact C.irr _
    · subst u; exact mate v k
    · subst v; exact fun e => mate u h (C.sym e)
    exact C.tri u h v k
  have tag (b) (hb : b ∈ D) : ∃ i ∈ T, E b i := by
    by_contra bad
    have bt := disjoint_right.mp sep hb
    apply no (insert b T) (insert_subset (dy hb) ty) (by rw [card_insert_of_notMem bt,ct])
    intro u hu v hv
    rcases mem_insert.mp hu with rfl|h <;> rcases mem_insert.mp hv with e|k
    · subst v; exact C.irr _
    · exact fun f => bad ⟨v,k,f⟩
    · subst v; exact fun f => bad ⟨u,h,C.sym f⟩
    exact tri u h v k
  have near (b) (hb : b ∈ D) (pos : ∃ i ∈ U, E b i) : ¬ E (g a) b := by
    obtain ⟨i,hi,e⟩ := tag _ (fg b hb).1
    rcases mem_insert.mp hi with h|h
    · subst i
      exact False.elim (clean _ hb pos (C.sym e))
    have r := clean (g b) (fg b hb).1 ⟨i,h,e⟩
    rwa [C.invol (dr hb)] at r
  have each (b) (hb : b ∈ D) : (nb E T b ∪ nb E T (g b)).card ≤ 1 := by
    have gb := (fg b hb).1
    by_cases h : ∃ i ∈ U, E b i ∨ E (g b) i
    · obtain ⟨i,hi,e⟩ := h
      have off : ¬ E (g a) b ∧ ¬ E (g a) (g b) := by
        rcases e with e|e
        · exact ⟨near _ hb ⟨i,hi,e⟩,clean _ hb ⟨i,hi,e⟩⟩
        have p := clean _ gb ⟨i,hi,e⟩
        rw [C.invol (dr hb)] at p
        exact ⟨p,near _ gb ⟨i,hi,e⟩⟩
      refine le_trans (card_le_card ?_) (Sev.pair_one C (dr hb) (low _ hb) (low _ gb))
      intro v hv
      rcases mem_union.mp hv with v1|v2
      · obtain ⟨v1,e⟩ := mem_nb.mp v1
        exact mem_union_left _ (mem_nb.mpr ⟨(mem_insert.mp v1).resolve_left
          (fun eq => off.1 (C.sym (eq ▸ e))),e⟩)
      obtain ⟨v2,e⟩ := mem_nb.mp v2
      exact mem_union_right _ (mem_nb.mpr ⟨(mem_insert.mp v2).resolve_left
        (fun eq => off.2 (C.sym (eq ▸ e))),e⟩)
    refine le_trans (card_le_card (t := {g a}) ?_) (le_of_eq (card_singleton _))
    intro v hv
    apply mem_singleton.mpr
    rcases mem_union.mp hv with v1|v2
    · obtain ⟨v1,e⟩ := mem_nb.mp v1
      exact (mem_insert.mp v1).resolve_right (fun k => h ⟨v,k,Or.inl e⟩)
    obtain ⟨v2,e⟩ := mem_nb.mp v2
    exact (mem_insert.mp v2).resolve_right (fun k => h ⟨v,k,Or.inr e⟩)
  let Z := T ∪ D
  let I := T \ D.biUnion (nb E T)
  have zy : Z ⊆ Y := union_subset ty dy
  have iz : I ⊆ Z := Subset.trans sdiff_subset subset_union_left
  have ci : U.card ≤ I.card+1 := by
    have b := two_pairs fg dd each
    have t := le_card_sdiff (D.biUnion (nb E T)) T
    unfold I
    omega
  have iso (i) (hi : i ∈ I) (j) (hj : j ∈ Z) : ¬ E i j := by
    obtain ⟨it,inone⟩ := mem_sdiff.mp hi
    rcases mem_union.mp hj with h|h
    · exact tri _ it _ h
    exact fun e => inone (mem_biUnion.mpr ⟨j,h,mem_nb.mpr ⟨it,C.sym e⟩⟩)
  have deg (u) (hu : u ∈ Z) : (nb E Z u).card ≤ 4 := by
    rcases mem_union.mp hu with ht|hd
    · refine le_trans (card_le_card ?_) (le_of_eq dd)
      intro v hv
      obtain ⟨hv,e⟩ := mem_nb.mp hv
      exact (mem_union.mp hv).resolve_left (fun h => tri u ht _ h e)
    have ub : nb E Z u ⊆ nb E T u ∪ D.erase u := by
      intro v hv
      obtain ⟨hv,e⟩ := mem_nb.mp hv
      rcases mem_union.mp hv with h|h
      · exact mem_union_left _ (mem_nb.mpr ⟨h,e⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨fun eq => C.irr _ (eq ▸ e),h⟩)
    have sm := le_trans (card_le_card (show nb E T u ⊆ nb E T u ∪ nb E T (g u) from
      subset_union_left)) (each u hd)
    have := le_trans (card_le_card ub) (card_union_le _ _)
    rw [card_erase_of_mem hd,dd] at this
    omega
  refine ⟨Z,zy,by unfold Z; rw [card_union_of_disjoint sep,ct,dd],deg,I,iz,ci,iso,?_⟩
  have ai : ∃ i ∈ I, E a i := by
    by_contra h
    have cover : insert (g a) (nb E U a) ⊆ T \ I := by
      intro t ht
      have tt : t ∈ T := (insert_subset_insert (g a) (nb_sub E U a)) ht
      have e : E a t := by
        rcases mem_insert.mp ht with eq|u
        · subst t; exact (C.pairing a ha).2.2.2
        exact (mem_nb.mp u).2
      exact mem_sdiff.mpr ⟨tt,fun k => h ⟨t,k,e⟩⟩
    have ca := card_le_card cover
    rw [card_insert_of_notMem (fun h => ga ((nb_sub E U a) h)),
      card_sdiff_of_subset (show I ⊆ T from sdiff_subset),ct] at ca
    omega
  obtain ⟨i,hi,e⟩ := ai
  have az : a ∉ Z := by
    intro h
    rcases mem_union.mp h with t|d
    · exact disjoint_right.mp C.dis ha ((mem_insert.mp t).resolve_left (C.diff ha))
    exact (mem_erase.mp (sub d)).1 rfl
  intro mat
  obtain ⟨P,pz,cp,mp⟩ := Witness.pack mat
  apply C.blue
  refine ⟨a,C.ts ha,i,zy (iz hi),fun eq => az (eq.symm ▸ iz hi),e,mat_mono mp ?_⟩
  intro v hv
  have va : v ≠ a := fun h => az (h ▸ pz hv)
  have vi : v ≠ i := by
    rintro rfl
    obtain ⟨w,hw,_,vw,_⟩ := Core.peel (k:=2) C.sym cp mp hv
    exact iso _ hi _ (pz hw) vw
  exact mem_sdiff.mpr ⟨zy (pz hv),by simp [va,vi]⟩


theorem high_case (C : NineFind.Core E Y U R g) (cu : U.card = 6)
    (no : ¬ Eight E Y) (ha : a ∈ R) (da : 1 < (nb E U a).card) :
    Near E Y := by
  obtain ⟨Z,zy,cz,low,I,iz,ci,iso,nm⟩ := ridge C (by omega)
    (fun W wy cw l => no ⟨W,wy,by omega,l⟩) ha da
  exact ⟨Z,zy,by omega,low,I,iz,by omega,iso,nm⟩
#print axioms high_case


/-- Any counterexample with no low-degree 13-set has an eight-point
independent set or an eleven-point set with a sparse internal graph. -/
theorem reduction (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (no : Sev.NoSide E s 13) :
    Eight E s ∨ Near E s := by
  have parity : ∃ x ∈ s, 12 ≤ (nb E s x).card := by
    by_contra bad
    have reg (x : V) (hx : x ∈ s) : (nb E s x).card = 11 := by
      have u : ¬ 12 ≤ (nb E s x).card := fun h => bad ⟨x,hx,h⟩
      have l := dg x hx
      omega
    obtain ⟨k,hk⟩ := SevenRed.handshake hs hi s
    rw [sum_const_nat reg,size] at hk
    omega
  obtain ⟨x,hx,dx⟩ := parity
  obtain ⟨Y,yn,cy⟩ := exists_subset_card_eq dx
  have ys := Subset.trans yn (nb_sub _ _ _)
  have nm : ¬ Mat E Y 4 := fun p => red ⟨x,hx,mat_mono p yn⟩
  obtain ⟨k,hk,mk,nk⟩ := getMax nm
  obtain ⟨U,uy,cu,mu⟩ := unused mk
  have us := Subset.trans uy ys
  have cl (u) (hu : u ∈ U) (v) (hv : v ∈ U) : ¬ E u v := by
    intro e
    apply nk
    refine ⟨u,uy hu,v,uy hv,by intro eq; subst v; exact hi u e,e,mat_mono mu ?_⟩
    intro t ht
    simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
    grind
  by_cases large : Eight E Y
  · obtain ⟨W,wy,cw,tw⟩ := large
    exact Or.inl ⟨W,Subset.trans wy ys,cw,tw⟩
  have lim : ¬ 8 ≤ U.card := fun h => large ⟨U,uy,h,cl⟩
  obtain rfl : k = 3 := by omega
  let R := Y \ U
  have ry : R ⊆ Y := sdiff_subset
  have cr : R.card = 6 := by unfold R; rw [card_sdiff_of_subset uy]; omega
  obtain ⟨g,hg⟩ := make_pairs hs mu (by change R.card = 2*3; omega)
  have C : NineFind.Core E Y U R g :=
    ⟨hs,hi,nm,uy,ry,cr,disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp h').2 h),cl,hg⟩
  have c6 : U.card = 6 := by omega
  by_cases high : ∃ a ∈ R, 1 < (nb E U a).card
  · obtain ⟨a,ha,da⟩ := high
    obtain ⟨Z,zy,b⟩ := high_case C c6 large ha da
    exact Or.inr ⟨Z,Subset.trans zy ys,b⟩
  have low (a) (ha : a ∈ R) : (nb E U a).card ≤ 1 :=
    Nat.le_of_not_lt (fun p => high ⟨a,ha,p⟩)
  have seven : NoSeven E s := fun _ ks ck cl => n25_no_red7 hs hi size red dg ks ck cl
  have L : Link E s x U R := ⟨hs,hi,red,blue,size,dg,seven,hx,
    Subset.trans (union_subset uy ry) yn,C.dis,cl,c6,cr,low,mu⟩
  let I := U \ R.biUnion (nb E U)
  have iu : I ⊆ U := sdiff_subset
  have ci : 3 ≤ I.card := by
    have d := Sev.few_seen C low
    have := le_card_sdiff (R.biUnion (nb E U)) U
    unfold I; omega
  have iso (i) (hi : i ∈ I) (r) (hr : r ∈ R) (e : E i r) : False :=
    (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨r,hr,mem_nb.mpr ⟨iu hi,hs e⟩⟩)
  by_cases big : 4 ≤ I.card
  · obtain ⟨W,ws,cw,low⟩ := L.outside_small iu iso big
    exact False.elim (no W ws cw low)
  have act (i) (hi : i ∈ U \ I) : ∃ r ∈ R, E i r := by
    obtain ⟨ui,ni⟩ := mem_sdiff.mp hi
    have it : i ∈ R.biUnion (nb E U) := Classical.byContradiction (fun h =>
      ni (mem_sdiff.mpr ⟨ui,h⟩))
    obtain ⟨r,hr,e⟩ := mem_biUnion.mp it
    exact ⟨r,hr,hs (mem_nb.mp e).2⟩
  rcases L.dichotomy iu iso (by omega) act with ⟨W,ws,cw,low⟩|large
  · exact False.elim (no W ws cw low)
  exact Or.inl large

#print axioms reduction
end Fan.N25
