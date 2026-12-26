import FanOverlap
import ActiveBound
import SemanticBridge

/-!
Jieming Xing. Proof of the large-order minimum-degree theorem.
The final statement uses the standard abstract fan and SimpleGraph.IsContained.
'Fan.active_bound' and the bridge from the fan to a neighbourhood matching are
imported unchanged from the public fan Ramsey proof.
-/
namespace FanRevision
open Finset Fan
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V]

/-- Greedy pairing of the k selected vertices into their other neighbours. -/
private theorem match_of_high {A : V → V → Prop} (irr : Irr A)
    {k : ℕ} {u t : Finset V} (size : t.card = k) (sub : t ⊆ u)
    (many : ∀ y ∈ t, 2*k ≤ (nb A u y).card + 1) : Mat A u k := by
  induction k generalizing u t with
  | zero => exact True.intro
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by omega)
    have hx' := many x hx
    have inc : ¬ nb A u x ⊆ t := by
      intro h
      have sub' : nb A u x ⊆ t.erase x := by
        intro y hy
        refine mem_erase.mpr ⟨?_,h hy⟩
        rintro rfl
        exact irr _ (mem_nb.mp hy).2
      have e := card_le_card sub'
      rw [card_erase_of_mem hx] at e
      omega
    obtain ⟨z,hz,zt⟩ := not_subset.mp inc
    obtain ⟨zu,xz⟩ := mem_nb.mp hz
    refine ⟨x,sub hx,z,zu,fun h => zt (h ▸ hx),xz,?_⟩
    apply ih (t := t.erase x)
    · rw [card_erase_of_mem hx]; omega
    · intro y hy
      obtain ⟨hy1,hy2⟩ := mem_erase.mp hy
      exact mem_sdiff.mpr ⟨sub hy2,by simp [hy1,show y ≠ z from fun e => zt (e ▸ hy2)]⟩
    · intro y hy
      have hd := many y (mem_erase.mp hy).2
      have eq : nb A (u \ {x,z}) y = (nb A u y) \ {x,z} := by
        ext v
        simp only [mem_nb,mem_sdiff]
        tauto
      rw [eq]
      have h := le_card_sdiff ({x,z} : Finset V) (nb A u y)
      have : ({x,z} : Finset V).card ≤ 2 := card_le_two
      omega

variable [Fintype V]
abbrev ng (A : V → V → Prop) (x : V) := nb A univ x
def common (A : V → V → Prop) (x y : V) := (ng A x ∩ ng A y).card
def thick (A : V → V → Prop) (a : ℕ) (x y : V) : Prop := A x y ∧ 2*a < common A x y
def thin (A : V → V → Prop) (a : ℕ) (x y : V) : Prop := A x y ∧ common A x y ≤ 2*a

variable {A : V → V → Prop} {a : ℕ}

theorem common_flip (A : V → V → Prop) (x y : V) : common A x y = common A y x := by
  unfold common
  rw [inter_comm]

private theorem thick_sym (h : Sym A) : Sym (thick A a) := by
  intro x y e
  exact ⟨h e.1, (common_flip A x y) ▸ e.2⟩

private theorem thick_cap (irr : Irr A) (free : ¬ Has A univ (a+1)) (x : V) :
    (ng (thick A a) x).card ≤ a := by
  by_contra bad
  obtain ⟨t,ht,ct⟩ := exists_subset_card_eq (show a+1 ≤ (ng (thick A a) x).card by omega)
  apply free
  refine ⟨x,mem_univ _,match_of_high irr ct ?_ ?_⟩
  · exact fun _ hy => mem_nb.mpr ⟨mem_univ _, (mem_nb.mp (ht hy)).2.1⟩
  · intro y hy
    have h : 2*a < (ng A x ∩ ng A y).card := (mem_nb.mp (ht hy)).2.2
    rw [Fan.codeg]
    unfold ng at h
    omega

omit [DecidableEq V] in
private theorem three_sets (X Y Z : Finset V) [DecidableEq V] :
    X.card + Y.card + Z.card ≤ Fintype.card V + (X ∩ Y).card +
      (X ∩ Z).card + (Y ∩ Z).card := by
  have s : (X ∪ Y) ∩ Z ⊆ X ∩ Z ∪ Y ∩ Z := by
    intro v hv
    simp only [mem_inter,mem_union] at *
    tauto
  have hs := (card_le_card s).trans (card_union_le _ _)
  have := card_union_add_card_inter X Y
  have := card_union_add_card_inter (X ∪ Y) Z
  have := card_le_univ ((X ∪ Y) ∪ Z)
  omega

variable {D : ℕ}

private theorem triangle_count (deg : ∀ x, D ≤ (ng A x).card) (x y z : V) :
    3*D ≤ Fintype.card V + common A x y + common A x z + common A y z := by
  have h := three_sets (ng A x) (ng A y) (ng A z)
  have := deg x
  have := deg y
  have := deg z
  unfold common
  omega

private theorem many_common (deg : ∀ x, D ≤ (ng A x).card)
    (cap : ∀ x, (ng (thick A a) x).card ≤ a)
    {x y : V} (xy : thick A a x y) :
    3*D ≤ Fintype.card V + common A x y + 4*a := by
  have h := (card_union_le (ng (thick A a) x) (ng (thick A a) y)).trans
    (Nat.add_le_add (cap x) (cap y))
  have l : 2*a < (ng A x ∩ ng A y).card := xy.2
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show (ng (thick A a) x ∪ ng (thick A a) y).card < (ng A x ∩ ng A y).card by omega)
  obtain ⟨zx,zy⟩ := mem_inter.mp hz
  have hx : common A x z ≤ 2*a := by
    by_contra! bad
    exact nz (mem_union_left _ (mem_nb.mpr ⟨mem_univ _,(mem_nb.mp zx).2,bad⟩))
  have hy : common A y z ≤ 2*a := by
    by_contra! bad
    exact nz (mem_union_right _ (mem_nb.mpr ⟨mem_univ _,(mem_nb.mp zy).2,bad⟩))
  have hxyz := triangle_count deg x y z
  omega

omit [Fintype V] in
private theorem mat_monorel {B : V → V → Prop} {s : Finset V} {k : ℕ}
    (sub : ∀ x y, B x y → A x y) (mt : Mat B s k) : Mat A s k := by
  induction k generalizing s with
  | zero => exact True.intro
  | succ k ih =>
    obtain ⟨x,hx,y,hy,ne,e,t⟩ := mt
    exact ⟨x,hx,y,hy,ne,sub x y e,ih t⟩

private def counted (A B : V → V → Prop) (x v : V) : Prop := x ∈ active B (ng A v)

private theorem few_exceptions (hs : Sym A) (hi : Irr A) (free : ¬ Has A univ (a+1))
    (deg : ∀ x, D ≤ (ng A x).card) (large : 2*Fintype.card V < 5*D)
    (order : 120*a ≤ Fintype.card V) :
    (active (thick A a) univ).card ≤ 6*((a+1)*a) := by
  let E := active (thick A a) univ
  let B := thick A a
  let p := counted A B
  let N := Fintype.card V
  let l := N/6+1
  have cap := thick_cap hi free
  have lo (x : V) (hx : x ∈ E) : l ≤ (univ.filter (p x)).card := by
    obtain ⟨y,hy⟩ := card_pos.mp (mem_active.mp hx).2
    have xy : thick A a x y := (mem_nb.mp hy).2
    have hc := many_common deg cap xy
    have cm : l ≤ (ng A x ∩ ng A y).card := by
      unfold l N
      unfold common at hc
      omega
    apply cm.trans
    apply card_le_card
    intro v hv
    obtain ⟨vx,vy⟩ := mem_inter.mp hv
    refine mem_filter.mpr ⟨mem_univ _,mem_active.mpr ⟨?_,card_pos.mpr ⟨y,?_⟩⟩⟩
    · exact mem_nb.mpr ⟨mem_univ _,hs (mem_nb.mp vx).2⟩
    · exact mem_nb.mpr ⟨mem_nb.mpr ⟨mem_univ _,hs (mem_nb.mp vy).2⟩,xy⟩
  have up (v : V) (_ : v ∈ univ) : (E.filter (fun x => p x v)).card ≤ (a+1)*a := by
    have no : ¬ Mat B (ng A v) (a+1) := fun mt =>
      free ⟨v,mem_univ _,mat_monorel (fun _ _ h => h.1) mt⟩
    have h : (active B (ng A v)).card ≤ (a+1)*a :=
      active_bound (thick_sym hs) (fun w e => hi w e.1) no (fun x _ =>
        le_trans (card_le_card (nb_mono B (subset_univ _) x)) (cap x))
    exact le_trans (card_le_card (show _ ⊆ active B (ng A v) from
      fun _ hv => (mem_filter.mp hv).2)) h
  have t := count_pairs_bound E univ p lo up
  rw [card_univ] at t
  have u : Fintype.card V ≤ 6*l := by unfold l N; omega
  change E.card ≤ _
  exact Nat.le_of_mul_le_mul_right (calc
    E.card * l ≤ Fintype.card V * ((a+1)*a) := t
    _ ≤ (6*l) * ((a+1)*a) := Nat.mul_le_mul_right _ u
    _ = 6*((a+1)*a)*l := by ac_rfl) (show 0 < l by unfold l; omega)


/-- The neighbours of x on its own side of a two-colouring. -/
def inside (A : V → V → Prop) (f : V → Bool) (x : V) :=
  (ng A x).filter (fun y => f y = f x)

/-- A bipartition into nonempty parts of internal maximum degree < m. -/
def Admissible (A : V → V → Prop) (m : ℕ) (f : V → Bool) : Prop :=
  (∃ x y, f x ≠ f y) ∧ ∀ x, (inside A f x).card < m

private theorem cross_cap (f : V → Bool) (h : Admissible A (a+1) f)
    (x y : V) (d : f x ≠ f y) : common A x y ≤ 2*a := by
  have sub : ng A x ∩ ng A y ⊆ inside A f x ∪ inside A f y := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    by_cases e : f z = f x
    · exact mem_union_left _ (mem_filter.mpr ⟨h1,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h2,sameBool e (Ne.symm d)⟩)
  have t := (card_le_card sub).trans (card_union_le _ _)
  have := h.2 x
  have := h.2 y
  unfold common
  omega

/-- A completely specified unordered partition. -/
def Canonical (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : V → Bool, Admissible A m f ∧
    (∀ x y, f x = f y ↔ 2*m-1 ≤ common A x y) ∧
    (∀ g, Admissible A m g → ∀ x y, g x = g y ↔ f x = f y)

theorem canonical_of_same (f : V → Bool) (ok : Admissible A (a+1) f)
    (same : ∀ x y, f x = f y → 2*a < common A x y) : Canonical A (a+1) := by
  have force (g : V → Bool) (ad : Admissible A (a+1) g) (x y : V)
      (h : f x = f y) : g x = g y := by
    by_contra bad
    exact (Nat.not_le_of_lt (same _ _ h)) (cross_cap _ ad x y bad)
  refine ⟨f,ok,?_,?_⟩
  · intro x y
    constructor
    · intro h
      have := same x y h
      omega
    · intro h
      by_contra bad
      have := cross_cap _ ok x y bad
      omega
  · intro g hg x y
    refine ⟨?_,force g hg x y⟩
    intro h
    by_contra bad
    have c (z : V) : g z = g x := by
      by_cases e : f z = f x
      · exact force g hg _ _ e
      · exact (force g hg _ _ (sameBool e (Ne.symm bad))).trans h.symm
    obtain ⟨u,v,hv⟩ := hg.1
    exact hv ((c u).trans (c v).symm)

private theorem dense_relation (hs : Sym A) (hi : Irr A)
    (ha : 3 ≤ a) (free : ¬ Has A univ (a+1))
    (order : 30*(a+1)^2 ≤ Fintype.card V)
    (deg : ∀ x, D ≤ (ng A x).card)
    (large : 2*Fintype.card V < 5*D) : Canonical A (a+1) := by
  let E := active (thick A a) univ
  let S := ng (thin A a)
  let r := D-a
  have size : 120*a ≤ Fintype.card V := by
    nlinarith [Nat.zero_le ((a-1)^2), Nat.sub_add_cancel (show 1 ≤ a by omega)]
  have exc : E.card ≤ 6*((a+1)*a) := few_exceptions hs hi free deg large size
  have bound : Fintype.card V + 6*((a+1)*a) < 3*r := by
    have eq : r+a = D := Nat.sub_add_cancel (by omega)
    nlinarith
  have num : Fintype.card V + E.card < 3*r := by omega
  have thin_disj (x y : V) (hy : y ∈ S x) : Disjoint (S x) (S y) := by
    apply disjoint_left.mpr
    intro z zx zy
    have h1 : common A x y ≤ 2*a := (mem_nb.mp hy).2.2
    have h2 : common A x z ≤ 2*a := (mem_nb.mp zx).2.2
    have h3 : common A y z ≤ 2*a := (mem_nb.mp zy).2.2
    have := triangle_count deg x y z
    omega
  have more (x : V) : S x ⊆ ng A x :=
    fun _ h => mem_nb.mpr ⟨mem_univ _,(mem_nb.mp h).2.1⟩
  have either (x : V) : ng A x ⊆ S x ∪ ng (thick A a) x := by
    intro y hy
    have e := (mem_nb.mp hy).2
    rcases le_or_gt (common A x y) (2*a) with h|h
    · exact mem_union_left _ (mem_nb.mpr ⟨mem_univ _, e,h⟩)
    · exact mem_union_right _ (mem_nb.mpr ⟨mem_univ _,e,h⟩)
  have lo (x : V) : r ≤ (S x).card := by
    have h := (deg x).trans ((card_le_card (either x)).trans (card_union_le _ _))
    have := thick_cap hi free x
    unfold r
    omega
  have full (x : V) (hx : x ∉ E) : D ≤ (S x).card := by
    have h := (deg x).trans ((card_le_card (either x)).trans (card_union_le _ _))
    have z : ¬ 0 < (ng (thick A a) x).card := fun p => hx (mem_active.mpr ⟨mem_univ _,p⟩)
    omega
  have majority (x y : V) (hx : x ∉ E) (hy : y ∉ E) (meet : (S x ∩ S y).Nonempty) :
      (S x).card < 2*(S x ∩ S y).card := by
    obtain ⟨z,hz⟩ := meet
    obtain ⟨zx,zy⟩ := mem_inter.mp hz
    have w := union_third _ _ _ (thin_disj x z zx) (thin_disj y z zy)
    have := lo x
    have := lo y
    have := lo z
    obtain ⟨u,hu,gu⟩ := exists_mem_notMem_of_card_lt_card
      (show E.card < (S x ∩ S y).card by omega)
    obtain ⟨ux,uy⟩ := mem_inter.mp hu
    have w' := union_third _ _ _ (thin_disj x u ux) (thin_disj y u uy)
    have := full x hx
    have := full y hy
    have := full u gu
    omega
  obtain ⟨f,across,_,cover,split⟩ := two_classes S E r (by omega) lo thin_disj num majority
  apply canonical_of_same f
  · refine ⟨split,?_⟩
    intro x
    have s : inside A f x ⊆ ng (thick A a) x := by
      intro y hy
      obtain ⟨mem,fy⟩ := mem_filter.mp hy
      exact (mem_union.mp (either x mem)).resolve_left (fun u => across _ _ u fy.symm)
    exact Nat.lt_succ_of_le ((card_le_card s).trans (thick_cap hi free x))
  · intro x y h
    have part := cover x y h
    have sub : (S x ∩ S y).card ≤ common A x y :=
      card_le_card (inter_subset_inter (more x) (more y))
    have big : 2*a ≤ 6*((a+1)*a) := by nlinarith
    omega

/-- For N ≥ 30m² and minimum degree > 2N/5, an F_m-free graph admits
a unique unordered two-part partition of internal degrees less than m.
The threshold on the codegree is 2m-1. No partition is assumed as input. -/
theorem dense_fan {m : ℕ} (G : SimpleGraph V) (hm : 4 ≤ m)
    (order : 30*m^2 ≤ Fintype.card V)
    (degree : ∀ x, 2*Fintype.card V < 5*(ng G.Adj x).card)
    (free : ¬ SimpleGraph.IsContained (WindmillAudit.windmill m) G) :
    Canonical G.Adj m := by
  cases m with
  | zero => omega
  | succ a =>
    refine dense_relation (A := G.Adj) (D := 2*Fintype.card V/5+1)
      (fun {_ _} h => G.symm.symm _ _ h) (fun x => G.loopless.irrefl x) (by omega) ?_ order ?_ (by omega)
    · exact fun h => free ((WindmillAudit.graph_iff G).mpr h)
    · intro x
      have := degree x
      omega

#print axioms dense_fan
end
end FanRevision
