import FanExchange
import FanSparseOverlap
import FanDensity

/-!
A reduction by deleting vertices covered by all maximum matchings.
It gives the local matching estimate used in the two degree regimes,
and the finite-order corollary with the larger minimum degree.
-/
namespace FanRevision
open Fan Finset Exchange
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {A : V → V → Prop}
variable {s T : Finset V} {a k : ℕ}

/-- Each vertex of S can be left exposed by a maximum matching of size k. -/
structure Exposable (A : V → V → Prop) (S : Finset V) (k : ℕ) : Prop where
  top : ¬ Mat A S (k+1)
  avoid : ∀ x ∈ S, Mat A (S.erase x) k

/-- Either a vertex is essential, or the matching may avoid any one vertex. -/
theorem peel_all (no : ¬ Mat A s (a+1)) :
    ∃ S ⊆ s, ∃ k, (s \ S).card + k ≤ a ∧ Exposable A S k := by
  induction a generalizing s with
  | zero => exact ⟨s,Subset.rfl,0,by simp,⟨no,fun _ _ => True.intro⟩⟩
  | succ a ih =>
    by_cases alt : ∀ x ∈ s, Mat A (s.erase x) (a+1)
    · exact ⟨s,Subset.rfl,a+1,by simp,⟨no,alt⟩⟩
    push Not at alt
    obtain ⟨x,hx,bad⟩ := alt
    obtain ⟨S,sub,k,lim,free⟩ := ih bad
    have sm := Subset.trans sub (erase_subset x s)
    refine ⟨S,sm,k,?_,free⟩
    rw [card_sdiff_of_subset sub,card_erase_of_mem hx] at lim
    rw [card_sdiff_of_subset sm]
    omega

private theorem at_most_one (hs : Sym A) (hi : Irr A) (e : Exposable A s k)
    (sub : T ⊆ s) (sz : T.card = 2*k) (mt : Mat A T k)
    (x : V) (hx : x ∈ T) : (nb A (s \ T) x).card ≤ 1 := by
  cases k with
  | zero => rw [card_eq_zero.mp sz] at hx; simp at hx
  | succ k =>
    obtain ⟨y,hy,ne,xy,m⟩ := peel hs sz mt hx
    have q : T \ {x,y} ⊆ s.erase x := by
      intro u hu
      refine mem_erase.mpr ⟨?_,sub (mem_sdiff.mp hu).1⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at hu
      grind
    have ct : (T \ {x,y}).card = 2*k := by
      rw [card_sdiff_of_subset (insert_subset hx (singleton_subset_iff.mpr hy)),
        card_insert_of_notMem (by simp [ne]),card_singleton]
      omega
    obtain ⟨R,rs,tr,cr,mr⟩ := extend_match hs q ct m (e.avoid x (sub hx))
    have cx := covered hi e.top (Subset.trans rs (erase_subset x s)) mr (sub hx)
      (fun h => (mem_erase.mp (rs h)).1 rfl)
    have yr := cx (mem_nb.mpr ⟨sub hy,xy⟩)
    have inc : T.erase x ⊆ R := by
      intro u hu
      obtain ⟨ux,ut⟩ := mem_erase.mp hu
      by_cases uy : u = y
      · exact uy.symm ▸ yr
      exact tr (mem_sdiff.mpr ⟨ut,by simp [ux,uy]⟩)
    have nbsub : nb A (s \ T) x ⊆ R \ T.erase x := by
      intro u hu
      obtain ⟨st,xu⟩ := mem_nb.mp hu
      obtain ⟨us,nt⟩ := mem_sdiff.mp st
      exact mem_sdiff.mpr ⟨cx (mem_nb.mpr ⟨us,xu⟩),fun h => nt (mem_erase.mp h).2⟩
    have bound := card_le_card nbsub
    rw [card_sdiff_of_subset inc,card_erase_of_mem hx] at bound
    omega

private theorem exposed_degree (hi : Irr A) (e : Exposable A s k) (x : V)
    (hx : x ∈ s) : (nb A s x).card ≤ 2*k := by
  obtain ⟨U,us,cu,mu⟩ := Exchange.Witness.pack (e.avoid x hx)
  have h := covered hi e.top (Subset.trans us (erase_subset x s)) mu hx
    (fun h => (mem_erase.mp (us h)).1 rfl)
  exact (card_le_card h).trans_eq cu

theorem exposed_edges (hs : Sym A) (hi : Irr A) (e : Exposable A s k)
    (low : ∀ y ∈ s, (nb A s y).card ≤ a) : arcs A s s ≤ 2*((a+1)*k) := by
  by_cases empty : s = ∅
  · simp [arcs,empty]
  obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp empty
  obtain ⟨T,st,sz,mt⟩ := Exchange.Witness.pack (e.avoid x hx)
  have sub := Subset.trans st (erase_subset x s)
  have part : arcs A T s ≤ T.card * a := by
    rw [← sum_const_nat (s := T) (m := a) (f := fun _ => a) (by intros; rfl)]
    exact sum_le_sum (fun y hy => low y (sub hy))
  have rest : arcs A (s \ T) s ≤ T.card := by
    have eq (u : V) (hu : u ∈ s \ T) : nb A s u = nb A T u := by
      obtain ⟨us,ut⟩ := mem_sdiff.mp hu
      have p := covered hi e.top sub mt us ut
      exact Subset.antisymm (fun _ h => mem_nb.mpr ⟨p h,(mem_nb.mp h).2⟩)
        (nb_mono A sub u)
    calc
      _ = arcs A (s \ T) T := sum_congr rfl (fun u hu => congrArg card (eq u hu))
      _ = arcs A T (s \ T) := degree_switch hs _ _
      _ ≤ ∑ _u ∈ T, (1 : ℕ) := sum_le_sum (at_most_one hs hi e sub sz mt)
      _ = _ := by simp
  have whole : arcs A (s \ T) s + arcs A T s = arcs A s s := sum_sdiff sub
  rw [← whole]
  apply (Nat.add_le_add rest part).trans
  rw [sz]
  nlinarith

variable [Fintype V] {D : ℕ}

/-- Local conditions on the remaining part of a neighbourhood. -/
structure GoodPart (A : V → V → Prop) (a : ℕ) (x : V) (S : Finset V) : Prop where
  sub : S ⊆ ng A x
  profile : ∃ k, (ng A x \ S).card + k ≤ a ∧ Exposable A S k

private theorem codeg_in (hi : Irr A) {x y : V} {S : Finset V}
    (gp : GoodPart A a x S) (hy : y ∈ S) : common A x y ≤ 2*a := by
  obtain ⟨k,price,ex⟩ := gp.profile
  have sub : ng A x ∩ ng A y ⊆ ng A x \ S ∪ nb A S y := by
    intro u hu
    obtain ⟨h1,h2⟩ := mem_inter.mp hu
    by_cases p : u ∈ S
    · exact mem_union_right _ (mem_nb.mpr ⟨p,(mem_nb.mp h2).2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h1,p⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  have bound := exposed_degree hi ex y hy
  unfold common
  omega

private theorem internal_codeg (hs : Sym A) (hi : Irr A)
    (deg : ∀ x, D ≤ (ng A x).card)
    (large : Fintype.card V + (4*a+2) ≤ 3*D)
    {x y z : V} {S : Finset V} (gp : GoodPart A a x S)
    (hy : y ∈ S) (hz : z ∈ S) (e : A y z) : 2*a < common A y z := by
  obtain ⟨k,price,ex⟩ := gp.profile
  have near := together hs hi ex.top ex.avoid hy hz e
  have sub : (ng A y ∪ ng A z) ∩ S ⊆ nb A S y ∪ nb A S z := by
    intro u hu
    obtain ⟨hu,us⟩ := mem_inter.mp hu
    exact (mem_union.mp hu).elim (fun h => mem_union_left _ (mem_nb.mpr ⟨us,(mem_nb.mp h).2⟩))
      (fun h => mem_union_right _ (mem_nb.mpr ⟨us,(mem_nb.mp h).2⟩))
  have c := (card_le_card sub).trans near
  have h := card_le_univ ((ng A y ∪ ng A z) ∪ S)
  have l := card_union_add_card_inter (ng A y ∪ ng A z) S
  have j := card_union_add_card_inter (ng A y) (ng A z)
  have u := card_sdiff_add_card_eq_card gp.sub
  have := deg x
  have := deg y
  have := deg z
  unfold common
  omega


private theorem moderate (hs : Sym A) (hi : Irr A)
    (ha : 3 ≤ a) (free : ¬ Has A univ (a+1))
    (order : 0 < Fintype.card V) (deg : ∀ x, D ≤ (ng A x).card)
    (t1 : Fintype.card V + (4*a+2) ≤ 3*D)
    (t2 : 2*Fintype.card V + 3*a < 5*D) : Canonical A (a+1) := by
  have supply (x : V) : ∃ S, GoodPart A a x S := by
    have none : ¬ Mat A (ng A x) (a+1) := fun mt => free ⟨x,mem_univ _,mt⟩
    obtain ⟨S,sub,h⟩ := peel_all none
    exact ⟨S,sub,h⟩
  choose S p using supply
  let rho := D-a
  let beta := 2*rho+D-Fintype.card V
  let d (x : V) := (S x).card-rho
  have rhoD : rho+a = D := by unfold rho;omega
  have betaN : beta + Fintype.card V = 2*rho+D := by unfold beta;omega
  have lo (x : V) : rho ≤ (S x).card := by
    obtain ⟨k,price,_⟩ := (p x).profile
    have := card_sdiff_add_card_eq_card (p x).sub
    have := deg x
    omega
  have sz (x : V) : (S x).card = rho + d x := by
    unfold d
    have := lo x
    omega
  have opposite (x y z : V) (hy : y ∈ S x) (hz : z ∈ S x) (e : A y z) :
      z ∉ S y := by
    intro bad
    exact Nat.not_le_of_gt (internal_codeg hs hi deg t1 (p x) hy hz e)
      (codeg_in hi (p y) bad)
  have avoid (x y : V) (hy : y ∈ S x) : Disjoint (S x) (S y) := by
    apply disjoint_left.mpr
    intro z hz h
    exact opposite x y z hy hz (mem_nb.mp ((p y).sub h)).2 h
  have lost (x : V) : (ng A x \ S x).card ≤ a := by
    obtain ⟨_,h,_⟩ := (p x).profile
    omega
  have sparse (x : V) : arcs A (S x) (S x) ≤ 2*((a+1)*d x) := by
    obtain ⟨k,price,ex⟩ := (p x).profile
    have kd : k ≤ d x := by
      have := deg x
      have := sz x
      have := card_sdiff_add_card_eq_card (p x).sub
      omega
    apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (a+1) kd))
    apply exposed_edges hs hi ex
    intro y hy
    have sub : nb A (S x) y ⊆ ng A y \ S y := by
      intro z hz
      obtain ⟨hz,e⟩ := mem_nb.mp hz
      exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨mem_univ _,e⟩,opposite x y z hy hz e⟩
    exact (card_le_card sub).trans (lost y)
  obtain ⟨f,across,_,twice,split⟩ :=
    sparse_partition hs S D rho (a+1) beta d order deg
      (by omega) (by omega) betaN (by omega) (by omega) sz sparse avoid
  apply canonical_of_same f
  · refine ⟨split,?_⟩
    intro x
    have sub : inside A f x ⊆ ng A x \ S x := by
      intro y hy
      obtain ⟨mem,e⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨mem,fun h => across _ _ h e.symm⟩
    exact Nat.lt_succ_of_le ((card_le_card sub).trans (lost x))
  · intro x y h
    have s := twice _ _ h
    have card : (S x ∩ S y).card ≤ common A x y :=
      card_le_card (inter_subset_inter (p x).sub (p y).sub)
    omega

/-- The finite-order minimum-degree corollary used in the Ramsey proof. -/
theorem finite_order_fan {m D : ℕ} (G : SimpleGraph V) (hm : 4 ≤ m)
    (order : 0 < Fintype.card V) (degree : ∀ x, D ≤ (ng G.Adj x).card)
    (t1 : Fintype.card V + (4*m-2) ≤ 3*D)
    (t2 : 2*Fintype.card V + 3*(m-1) < 5*D)
    (free : ¬ SimpleGraph.IsContained (WindmillAudit.windmill m) G) :
    Canonical G.Adj m := by
  cases m with
  | zero => omega
  | succ a =>
    exact moderate (fun {_ _} h => G.symm.symm _ _ h) (fun x => G.loopless.irrefl x)
      (by omega) (fun h => free ((WindmillAudit.graph_iff G).mpr h))
      order degree (by omega) (by omega)

#print axioms finite_order_fan
end
end FanRevision
