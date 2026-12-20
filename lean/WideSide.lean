import Five

/-! A large side in a dense graph without a red m-fan.
An edge is retained if its codegree is at most 2m−2. In any link, the
discarded vertices allow a greedy matching, so at most m−1 are discarded.
The full case controls the five-cycle count at the two boundary orders. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}
variable {x y z : V} {m n : ℕ}
namespace FanSide

private theorem lose_two (E : V → V → Prop) (s : Finset V) (x y z : V) :
    (nb E s z).card ≤ (nb E (s \ {x,y}) z).card + 2 := by
  have eq : nb E (s \ {x,y}) z = nb E s z \ {x,y} := by
    ext a
    simp only [mem_nb,mem_sdiff]
    grind
  rw [eq]
  have p := le_card_sdiff ({x,y} : Finset V) (nb E s z)
  have b : ({x,y} : Finset V).card ≤ 2 := card_le_two
  omega

/-- k marked points of degree at least 2k−1 can all be paired to
unmarked points, one at a time. -/
theorem marked (hi : Irr E) {k : ℕ} (sub : t ⊆ s) (ct : t.card = k)
    (hd : ∀ a ∈ t, 2*k ≤ (nb E s a).card + 1) : Mat E s k := by
  induction k generalizing s t with
  | zero => simp [Mat]
  | succ k ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < t.card by omega)
    have ca := card_erase_add_one ha
    have da := hd a ha
    obtain ⟨b,hb,nb'⟩ := exists_mem_notMem_of_card_lt_card
      (show (t.erase a).card < (nb E s a).card by omega)
    obtain ⟨hb,e⟩ := mem_nb.mp hb
    have ne : a ≠ b := by intro he; exact hi _ (he ▸ e)
    have nbt : b ∉ t := fun h => nb' (mem_erase.mpr ⟨ne.symm,h⟩)
    refine ⟨a,sub ha,b,hb,ne,e,ih (t := t.erase a) ?_ (by omega) ?_⟩
    · intro v hv
      obtain ⟨na,ht⟩ := mem_erase.mp hv
      refine mem_sdiff.mpr ⟨sub ht,?_⟩
      simp only [mem_insert,mem_singleton]
      grind
    · intro v hv
      have old := hd v (mem_erase.mp hv).2
      have price := lose_two E s a b v
      omega

noncomputable def hubs (m : ℕ) (E : V → V → Prop) (s : Finset V) (x : V) : Finset V :=
  (nb E s x).filter (fun y => 2*m ≤ (nb E (nb E s x) y).card+1)

noncomputable def keep (m : ℕ) (E : V → V → Prop) (s : Finset V) (x : V) : Finset V :=
  nb E s x \ hubs m E s x

theorem kept : y ∈ keep m E s x ↔
    y ∈ s ∧ E x y ∧ (nb E s x ∩ nb E s y).card+2 ≤ 2*m := by
  simp only [keep,hubs,mem_sdiff,mem_filter,codeg,mem_nb]
  grind

theorem sub (m : ℕ) (E : V → V → Prop) (s : Finset V) (x : V) :
    keep m E s x ⊆ s := fun _ h => (kept.mp h).1

omit [DecidableEq V] in
theorem hub_sub (m : ℕ) (E : V → V → Prop) (s : Finset V) (x : V) :
    hubs m E s x ⊆ nb E s x := filter_subset _ _

theorem counts (m : ℕ) (E : V → V → Prop) (s : Finset V) (x : V) :
    (keep m E s x).card + (hubs m E s x).card = (nb E s x).card :=
  card_sdiff_add_card_eq_card (hub_sub m E s x)

theorem flip (hs : Sym E) (hx : x ∈ s) (hy : y ∈ keep m E s x) :
    x ∈ keep m E s y := by
  obtain ⟨_,e,c⟩ := kept.mp hy
  rw [inter_comm] at c
  exact kept.mpr ⟨hx,hs e,c⟩

theorem limit (hi : Irr E) (red : ¬ Has E s m) (hx : x ∈ s) :
    (hubs m E s x).card < m := by
  by_contra h
  obtain ⟨t,ht,ct⟩ := exists_subset_card_eq (Nat.le_of_not_lt h)
  exact red ⟨x,hx,marked hi (Subset.trans ht (hub_sub m E s x)) ct
    (fun _ hv => (mem_filter.mp (ht hv)).2)⟩

theorem covered (hi : Irr E) (red : ¬ Has E s m) (hm : 2 ≤ m)
    (hx : x ∈ s) (full : m ≤ (hubs m E s x).card+1)
    (hy : y ∈ keep m E s x) (hz : z ∈ keep m E s x) : ¬ E y z := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  intro e
  have ne : y ≠ z := by intro h; exact hi _ (h ▸ e)
  obtain ⟨hy,ny⟩ := mem_sdiff.mp hy
  obtain ⟨hz,nz⟩ := mem_sdiff.mp hz
  have cap := limit hi red hx
  refine red ⟨x,hx,y,hy,z,hz,ne,e,marked hi (t := hubs (k+1) E s x) ?_ (by omega) ?_⟩
  · intro v hv
    refine mem_sdiff.mpr ⟨hub_sub _ _ _ _ hv,?_⟩
    simp only [mem_insert,mem_singleton]
    grind
  · intro v hv
    have old := (mem_filter.mp hv).2
    have price := lose_two E (nb E s x) y z v
    omega

structure Dense (m n : ℕ) (E : V → V → Prop) (s : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  large : 2 ≤ m
  threshold : 5*m ≤ n+4 ∨ (4 ≤ m ∧ 5*m ≤ n+5)
  size : s.card = 4*n+1
  red : ¬ Has E s m
  bound : ∀ x ∈ s, 2*n+1 ≤ (nb E s x).card + m

namespace Dense
variable (d : Dense m n E s)
include d

theorem floor_degree (hx : x ∈ s) : 2*n+2 ≤ (keep m E s x).card + 2*m := by
  have a := d.bound x hx
  have b := limit d.irr d.red hx
  have c := counts m E s x
  omega

theorem triangle (hx : x ∈ s) (hy : y ∈ keep m E s x) :
    Disjoint (keep m E s x) (keep m E s y) := by
  apply disjoint_left.mpr
  intro z hz hz'
  have a := d.bound x hx
  have b := d.bound y (sub m E s x hy)
  have c := d.bound z (sub m E s x hz)
  have u := (kept.mp hy).2.2
  have v := (kept.mp hz).2.2
  have w := (kept.mp hz').2.2
  have eq := card_union_add_card_inter (nb E s x) (nb E s y)
  have r := inter_est (union_subset (nb_sub E s x) (nb_sub E s y)) (nb_sub E s z)
  rw [union_inter_distrib_right] at r
  have k := card_union_le (nb E s x ∩ nb E s z) (nb E s y ∩ nb E s z)
  have sz := d.size
  have hn := d.threshold
  have hm := d.large
  omega

theorem block (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (full : m ≤ (hubs m E s y).card+1) (hz : z ∈ hubs m E s x) :
    z ∉ keep m E s y := by
  intro hz'
  exact covered d.irr d.red d.large (sub m E s x hy) full
    (flip d.sym hx hy) hz' (mem_nb.mp (hub_sub m E s x hz)).2

theorem slack {B C : Finset V} (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (hz : z ∈ keep m E s x) (dy : m ≤ (hubs m E s y).card+1)
    (dz : m ≤ (hubs m E s z).card+1) :
    hubs m E s x ⊆ deficit s (keep m E s x) (keep m E s y) B C (keep m E s z) := by
  intro i hi
  have ni : i ∉ keep m E s x := fun h => (mem_sdiff.mp h).2 hi
  have h1 := d.block hx hy dy hi
  have h2 := d.block hx hz dz hi
  have i' := (mem_nb.mp (hub_sub m E s x hi)).1
  simp [deficit,i',ni,h1,h2]

end Dense

private theorem rotate (s A B C D F : Finset V) :
    deficit s A B C D F = deficit s B C D F A := by
  ext i
  simp only [deficit,mem_sdiff,mem_union,mem_inter]
  grind

/- If a five-cycle exists then at most two units in total are missing
from the five capacities m−1 and from double coverage. A point with
both neighbours at capacity cannot occur. The five resulting strict
inequalities would force at least three missing units. -/
private theorem obstruction (a b c d e k m n : ℕ)
    (hm : 2 ≤ m) (hn : 5*m ≤ n+4 ∨ (4 ≤ m ∧ 5*m ≤ n+5))
    (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) (he : e < m)
    (tot : 2*n+3+k ≤ 5*m+a+b+c+d+e)
    (pa : m ≤ b+1 → m ≤ e+1 → a ≤ k)
    (pb : m ≤ c+1 → m ≤ a+1 → b ≤ k)
    (pc : m ≤ d+1 → m ≤ b+1 → c ≤ k)
    (pd : m ≤ e+1 → m ≤ c+1 → d ≤ k)
    (pe : m ≤ a+1 → m ≤ d+1 → e ≤ k) : False := by
  have aa : b+e+3 ≤ 2*m := by
    by_contra bad
    have := pa (by omega) (by omega)
    omega
  have bb : c+a+3 ≤ 2*m := by
    by_contra bad
    have := pb (by omega) (by omega)
    omega
  have cc : d+b+3 ≤ 2*m := by
    by_contra bad
    have := pc (by omega) (by omega)
    omega
  have dd : e+c+3 ≤ 2*m := by
    by_contra bad
    have := pd (by omega) (by omega)
    omega
  have ee : a+d+3 ≤ 2*m := by
    by_contra bad
    have := pe (by omega) (by omega)
    omega
  omega

namespace Dense
variable (r : Dense m n E s)
include r

theorem budget (hx : x ∈ s) :
    2*n+1 ≤ (keep m E s x).card + (hubs m E s x).card + m := by
  rw [counts]
  exact r.bound x hx

theorem pentagon {a b c d e : V} (ha : a ∈ s)
    (ab : b ∈ keep m E s a) (bc : c ∈ keep m E s b) (cd : d ∈ keep m E s c)
    (de : e ∈ keep m E s d) (ea : a ∈ keep m E s e) : False := by
  have hb := sub m E s a ab
  have hc := sub m E s b bc
  have hd := sub m E s c cd
  have he := sub m E s d de
  have ae := flip r.sym he ea
  have ba := flip r.sym ha ab
  have cb := flip r.sym hb bc
  have dc := flip r.sym hc cd
  have ed := flip r.sym hd de
  let U := deficit s (keep m E s a) (keep m E s b) (keep m E s c)
    (keep m E s d) (keep m E s e)
  have ua (b2 : m ≤ (hubs m E s b).card+1) (e2 : m ≤ (hubs m E s e).card+1) :
      hubs m E s a ⊆ U := r.slack ha ab ae b2 e2
  have ub (c2 : m ≤ (hubs m E s c).card+1) (a2 : m ≤ (hubs m E s a).card+1) :
      hubs m E s b ⊆ U := by
    unfold U
    rw [rotate]
    exact r.slack hb bc ba c2 a2
  have uc (d2 : m ≤ (hubs m E s d).card+1) (b2 : m ≤ (hubs m E s b).card+1) :
      hubs m E s c ⊆ U := by
    unfold U
    rw [rotate, rotate]
    exact r.slack hc cd cb d2 b2
  have ud (e2 : m ≤ (hubs m E s e).card+1) (c2 : m ≤ (hubs m E s c).card+1) :
      hubs m E s d ⊆ U := by
    unfold U
    rw [rotate, rotate, rotate]
    exact r.slack hd de dc e2 c2
  have ue (a2 : m ≤ (hubs m E s a).card+1) (d2 : m ≤ (hubs m E s d).card+1) :
      hubs m E s e ⊆ U := by
    unfold U
    rw [rotate, rotate, rotate, rotate]
    exact r.slack he ea ed a2 d2
  have total : 2*n+3+U.card ≤ 5*m+(hubs m E s a).card + (hubs m E s b).card +
      (hubs m E s c).card + (hubs m E s d).card + (hubs m E s e).card := by
    have f := deficit_bound (sub m E s a) (sub m E s b) (sub m E s c)
      (sub m E s d) (sub m E s e) (r.triangle ha ab) (r.triangle hb bc)
      (r.triangle hc cd) (r.triangle hd de) (r.triangle he ea)
    have f1 := r.budget ha
    have f2 := r.budget hb
    have f3 := r.budget hc
    have f4 := r.budget hd
    have f5 := r.budget he
    have sz := r.size
    unfold U
    omega
  exact obstruction _ _ _ _ _ _ _ _ r.large r.threshold
    (limit r.irr r.red ha) (limit r.irr r.red hb) (limit r.irr r.red hc)
    (limit r.irr r.red hd) (limit r.irr r.red he) total
    (fun h k => card_le_card (ua h k)) (fun h k => card_le_card (ub h k))
    (fun h k => card_le_card (uc h k)) (fun h k => card_le_card (ud h k))
    (fun h k => card_le_card (ue h k))

end Dense

namespace Dense
variable (d : Dense m n E s)
include d
theorem side :
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ y ∈ t, ∀ z ∈ t, z ∉ keep m E s y := by
  have sz := d.size
  have hm := d.large
  have hn := d.threshold
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < s.card by omega)
  have du := d.floor_degree hu
  let t := s.filter (fun y => (keep m E s u ∩ keep m E s y).Nonempty)
  have tb : t ⊆ s := filter_subset _ _
  by_cases k : 2*n+1 ≤ t.card
  · refine ⟨t,tb,k,?_⟩
    intro y hy z hz h
    obtain ⟨p,hp⟩ := (mem_filter.mp hy).2
    obtain ⟨q,hq⟩ := (mem_filter.mp hz).2
    obtain ⟨up,yp⟩ := mem_inter.mp hp
    obtain ⟨uq,zq⟩ := mem_inter.mp hq
    exact d.pentagon hu up (flip d.sym (tb hy) yp) h zq (flip d.sym hu uq)
  refine ⟨s \ t, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset tb]
    omega
  · intro y hy z hz e
    obtain ⟨hy1,hy2⟩ := mem_sdiff.mp hy
    obtain ⟨hz1,hz2⟩ := mem_sdiff.mp hz
    have dy := d.floor_degree hy1
    have dz := d.floor_degree hz1
    have sep : ¬ (keep m E s u ∩ keep m E s y).Nonempty :=
      fun q => hy2 (mem_filter.mpr ⟨hy1,q⟩)
    have b : ¬ ((keep m E s u ∪ keep m E s y) ∩ keep m E s z).Nonempty := by
      rintro ⟨i,hi⟩
      obtain ⟨h1,h2⟩ := mem_inter.mp hi
      rcases mem_union.mp h1 with h|h
      · exact hz2 (mem_filter.mpr ⟨hz1,i,mem_inter.mpr ⟨h,h2⟩⟩)
      · exact disjoint_left.mp (d.triangle hy1 e) h h2
    have p := inter_out (union_subset (sub m E s u) (sub m E s y)) (sub m E s z) b
    have q := card_union_add_card_inter (keep m E s u) (keep m E s y)
    rw [not_nonempty_iff_eq_empty.mp sep,card_empty] at q
    omega

theorem cross_side :
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ x ∈ t, 2*n+2 ≤ (nb E (s \ t) x).card + 2*m := by
  obtain ⟨t,st,big,ind⟩ := d.side
  refine ⟨t,st,big,?_⟩
  intro x hx
  have b : keep m E s x ⊆ nb E (s \ t) x := by
    intro y hy
    obtain ⟨hy',e,_⟩ := kept.mp hy
    exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨hy',fun h => ind x hx y h hy⟩,e⟩
  exact le_trans (d.floor_degree (st hx)) (Nat.add_le_add_right (card_le_card b) _)
end Dense
end FanSide

theorem wide_side_sharp (hs : Sym E) (hi : Irr E) (hm : 2 ≤ m) (hn : 5*m ≤ n+4)
    (size : s.card = 4*n+1) (red : ¬ Has E s m)
    (hd : ∀ x ∈ s, 2*n+1 ≤ (nb E s x).card + m) :
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ x ∈ t, 2*n+2 ≤ (nb E (s \ t) x).card + 2*m :=
  FanSide.Dense.cross_side ⟨hs,hi,hm,.inl hn,size,red,hd⟩

theorem wide_side_better (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m) (hn : 5*m ≤ n+5)
    (size : s.card = 4*n+1) (red : ¬ Has E s m)
    (hd : ∀ x ∈ s, 2*n+1 ≤ (nb E s x).card + m) :
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ x ∈ t, 2*n+2 ≤ (nb E (s \ t) x).card + 2*m :=
  FanSide.Dense.cross_side ⟨hs,hi,by omega,.inr ⟨hm,hn⟩,size,red,hd⟩

theorem wide_side (hs : Sym E) (hi : Irr E) (hm : 2 ≤ m) (hn : 5*m ≤ n+3)
    (size : s.card = 4*n+1) (red : ¬ Has E s m)
    (hd : ∀ x ∈ s, 2*n+1 ≤ (nb E s x).card + m) :
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ x ∈ t, 2*n+2 ≤ (nb E (s \ t) x).card + 2*m :=
  wide_side_sharp hs hi hm (by omega) size red hd

#print axioms wide_side
#print axioms wide_side_sharp
#print axioms wide_side_better
end Fan
