import FanMutual

/-!
The two-step test for the unique unordered partition.
The middle vertex is allowed to be an endpoint.
-/
namespace FanShort
open Finset Fan FanRevision
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : V → V → Prop}
variable {k D : ℕ} {S : V → Finset V}

def Related (A : V → V → Prop) (m : ℕ) (x y : V) : Prop :=
  ∃ z, 2*m-1 ≤ common A x z ∧ 2*m-1 ≤ common A y z

def TwoStepPartition (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : V → Bool, Admissible A m f ∧
    (∀ x y, f x = f y ↔ Related A m x y) ∧
    (∀ g, Admissible A m g → ∀ x y, g x = g y ↔ f x = f y)

theorem force (g : V → Bool) (ad : Admissible A (k+1) g)
    (x y : V) (h : Related A (k+1) x y) : g x = g y := by
  have near (u v : V) (b : 2*(k+1)-1 ≤ common A u v) : g u = g v := by
    by_contra bad
    have sub : ng A u ∩ ng A v ⊆ inside A g u ∪ inside A g v := by
      intro z hz
      obtain ⟨hu,hv⟩ := mem_inter.mp hz
      by_cases c : g z = g u
      · exact mem_union_left _ (mem_filter.mpr ⟨hu,c⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hv,sameBool c (Ne.symm bad)⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    have := ad.2 u
    have := ad.2 v
    unfold common at b
    omega
  obtain ⟨z,xz,yz⟩ := h
  exact (near x z xz).trans (near y z yz).symm

theorem unique (f : V → Bool) (ad : Admissible A (k+1) f)
    (rel : ∀ x y, f x = f y → Related A (k+1) x y) :
    TwoStepPartition A (k+1) := by
  refine ⟨f,ad,fun x y => ⟨rel x y,force f ad x y⟩,?_⟩
  intro g gg x y
  have same (u v : V) (h : f u = f v) : g u = g v := force g gg _ _ (rel u v h)
  refine ⟨?_,same x y⟩
  intro h
  by_contra bad
  have c (z : V) : g z = g x := by
    by_cases e : f z = f x
    · exact same z x e
    exact (same z y (sameBool e (Ne.symm bad))).trans h.symm
  obtain ⟨u,v,hv⟩ := gg.1
  exact hv ((c u).trans (c v).symm)

theorem no_edges (hi : Irr A) (p : ∀ x, GoodPart A k x (S x))
    (deg : ∀ x, D ≤ (ng A x).card)
    {x i : V} (sz : (S x).card + k = D) (ix : i ∈ S x) :
    Disjoint (ng A i) (S x) := by
  obtain ⟨j,pr,ex⟩ := (p x).profile
  have := card_sdiff_add_card_eq_card (p x).sub
  have := deg x
  have j0 : j = 0 := by omega
  subst j
  apply disjoint_left.mpr
  intro v hv vs
  have e := (mem_nb.mp hv).2
  exact ex.top ⟨i,ix,v,vs,fun h => hi v (h ▸ e),e,True.intro⟩

theorem via_middle (hs : Sym A) (hi : Irr A) (p : ∀ x, GoodPart A k x (S x))
    (deg : ∀ x, D ≤ (ng A x).card) (extra : 3*k < D)
    (f : V → Bool) (across : ∀ x y, y ∈ S x → f x ≠ f y)
    (same : ∀ x y, f x = f y ↔ (S x ∩ S y).Nonempty)
    {x y : V} (eq : f x = f y)
    (bound : 2*(3*D) + ((S x).card + (S y).card) ≤
      2*(S x ∩ S y).card + 2*(Fintype.card V + D + k))
    (t1 : Fintype.card V + 4*k ≤ 3*D) : Related A (k+1) x y := by
  by_cases h : 2*k < common A x y
  · refine ⟨x,?_,?_⟩
    · have := deg x
      unfold common
      rw [inter_self]
      omega
    · rw [common_flip A y x]
      omega
  let I := S x ∩ S y
  have sub : I ⊆ ng A x ∩ ng A y := inter_subset_inter (p x).sub (p y).sub
  have lo (u : V) : D ≤ (S u).card + k := by
    have := card_sdiff_add_card_eq_card (p u).sub
    have q := loss_bound p u
    unfold loss at q
    have := deg u
    omega
  have ci : I.card = 2*k := by
    have := card_le_card sub
    have := lo x
    have := lo y
    unfold common at h
    unfold I at *
    omega
  have sizes : (S x).card + k = D ∧ (S y).card + k = D := by
    have := lo x
    have := lo y
    unfold I at ci
    omega
  have diff (u v : V) (e : (S u ∩ S v).card = 2*k) :
      ∃ w ∈ S u, w ∉ S v := by
    by_contra! bad
    have t : S u ⊆ S v := by intro w hw; exact bad w hw
    rw [inter_eq_left.mpr t] at e
    have := lo u
    omega
  obtain ⟨a,ax,ay⟩ := diff x y ci
  obtain ⟨b,byy,bx⟩ := diff y x (by rw [inter_comm];exact ci)
  have opp : f a = f b := sameBool (across x a ax).symm
    (show f b ≠ f x by rw [eq];exact (across y b byy).symm)
  obtain ⟨z,hz⟩ := (same a b).mp opp
  obtain ⟨za,zb⟩ := mem_inter.mp hz
  have fz : f z = f x := sameBool (across a z za).symm (across x a ax)
  have nz : z ∉ S x ∪ S y := by
    intro h'
    exact (mem_union.mp h').elim (fun q => across x z q fz.symm)
      (fun q => across y z q (fz.trans eq).symm)
  have all : I ⊆ ng A z := by
    intro i hiI
    obtain ⟨ix,iy⟩ := mem_inter.mp hiI
    have dis := disjoint_union_right.mpr
      ⟨no_edges hi p deg sizes.1 ix,no_edges hi p deg sizes.2 iy⟩
    have full : ng A i ∪ (S x ∪ S y) = univ := by
      apply eq_univ_of_card
      rw [card_union_of_disjoint dis]
      have := card_union_add_card_inter (S x) (S y)
      have b := card_le_univ (ng A i ∪ (S x ∪ S y))
      rw [card_union_of_disjoint dis] at b
      have := deg i
      unfold I at ci
      omega
    have zi := (mem_union.mp (show z ∈ ng A i ∪ (S x ∪ S y) from
      full.symm ▸ mem_univ z)).resolve_right nz
    exact mem_nb.mpr ⟨mem_univ _,hs (mem_nb.mp zi).2⟩
  have strong (u v : V) (uv : v ∈ S u) (zu : z ∈ S v)
      (out : v ∉ I) (inc : I ⊆ S u) : 2*(k+1)-1 ≤ common A u z := by
    have zv := hs (mem_nb.mp ((p v).sub zu)).2
    have sz := card_le_card (show insert v I ⊆ ng A u ∩ ng A z from
      insert_subset (mem_inter.mpr ⟨(p u).sub uv,mem_nb.mpr ⟨mem_univ _,zv⟩⟩)
        (subset_inter (Subset.trans inc (p u).sub) all))
    rw [card_insert_of_notMem out] at sz
    unfold common
    omega
  exact ⟨z,strong x a ax za (fun q => ay (mem_inter.mp q).2) inter_subset_left,
    strong y b byy zb (fun q => bx (mem_inter.mp q).1) inter_subset_right⟩

end
end FanShort
