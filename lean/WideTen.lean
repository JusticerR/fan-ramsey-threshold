import WideSide
/-! A boundary case for the retained-graph method. At n = 5m−10, the
minimum degree bound 2n−m+3 still suffices when m ≥ 4. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}
variable {x y z : V} {m n : ℕ}
namespace FanSide

private theorem lossTen (E : V → V → Prop) (s : Finset V) (x y z : V) :
    (nb E s z).card ≤ (nb E (s \ {x,y}) z).card + 2 := by
  have eq : nb E (s \ {x,y}) z = nb E s z \ {x,y} := by
    ext a
    simp only [mem_nb,mem_sdiff]
    grind
  rw [eq]
  have p := le_card_sdiff ({x,y} : Finset V) (nb E s z)
  have b : ({x,y} : Finset V).card ≤ 2 := card_le_two
  omega

/-- First match those points with many neighbours outside the marked set.
The remaining high-degree points can be matched greedily. -/
private theorem flexibleTen (hi : Irr E) {k : ℕ} (st : t ⊆ s) (ct : t.card = k)
    (hd : ∀ a ∈ t, 2*k ≤ (nb E s a).card+1 ∨ k ≤ (nb E s a \ t).card) : Mat E s k := by
  induction k generalizing s t with
  | zero => simp [Mat]
  | succ k ih =>
    by_cases done : ∀ a ∈ t, 2*(k+1) ≤ (nb E s a).card+1
    · exact marked hi st ct done
    obtain ⟨a,ha,low⟩ : ∃ a ∈ t, ¬ 2*(k+1) ≤ (nb E s a).card+1 := by
      by_contra nope
      exact done (fun v hv => Classical.byContradiction (fun e => nope ⟨v,hv,e⟩))
    have da := (hd a ha).resolve_left low
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (nb E s a \ t).card by omega)
    obtain ⟨hb,nt⟩ := mem_sdiff.mp hb
    obtain ⟨hb,e⟩ := mem_nb.mp hb
    have ne : a ≠ b := by intro he; exact hi _ (he ▸ e)
    have ca := card_erase_add_one ha
    refine ⟨a,st ha,b,hb,ne,e,ih (t := t.erase a) ?_ (by omega) ?_⟩
    · intro v hv
      obtain ⟨na,ht⟩ := mem_erase.mp hv
      refine mem_sdiff.mpr ⟨st ht,?_⟩
      simp only [mem_insert,mem_singleton]
      grind
    · intro v hv
      rcases hd v (mem_erase.mp hv).2 with l|r
      · left
        have := lossTen E s a b v
        omega
      right
      have sub' : (nb E s v \ t) \ {b} ⊆ nb E (s \ {a,b}) v \ t.erase a := by
        intro w hw
        simp only [mem_sdiff,mem_nb,mem_insert,mem_singleton,mem_erase] at hw ⊢
        grind
      have t1 := card_le_card sub'
      have t2 := le_card_sdiff ({b} : Finset V) (nb E s v \ t)
      rw [card_singleton] at t2
      omega

structure TenDense (m n : ℕ) (E : V → V → Prop) (s : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  large : 4 ≤ m
  threshold : 5*m ≤ n+10
  size : s.card = 4*n+1
  red : ¬ Has E s m
  bound : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m

namespace TenDense
variable (d : TenDense m n E s)
include d

theorem floor_degree (hx : x ∈ s) : 2*n+4 ≤ (keep m E s x).card + 2*m := by
  have a := d.bound x hx
  have b := limit d.irr d.red hx
  have c := counts m E s x
  omega

theorem triangle_bound (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (hz : z ∈ keep m E s x) (hz' : z ∈ keep m E s y) :
    7*m ≤ (nb E s x ∩ nb E s y).card + (nb E s x ∩ nb E s z).card +
      (nb E s y ∩ nb E s z).card + 12 ∧
    m ≤ ((nb E s x ∩ nb E s z) \ (nb E s x ∩ nb E s y)).card := by
  have a := d.bound x hx
  have b := d.bound y (sub m E s x hy)
  have c := d.bound z (sub m E s x hz)
  have u := (kept.mp hy).2.2
  have w := (kept.mp hz').2.2
  have eq := card_union_add_card_inter (nb E s x) (nb E s y)
  have r := inter_est (union_subset (nb_sub E s x) (nb_sub E s y)) (nb_sub E s z)
  rw [union_inter_distrib_right] at r
  have k := card_union_add_card_inter (nb E s x ∩ nb E s z) (nb E s y ∩ nb E s z)
  have sz := d.size
  have hn := d.threshold
  have hm := d.large
  rw [card_sdiff]
  have rwInt : (nb E s x ∩ nb E s y) ∩ (nb E s x ∩ nb E s z) =
      (nb E s x ∩ nb E s z) ∩ (nb E s y ∩ nb E s z) := by
    ext i
    simp only [mem_inter]
    grind
  rw [rwInt]
  omega

theorem short_edge (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (hz : z ∈ keep m E s x) (hz' : z ∈ keep m E s y) :
    (nb E s x ∩ nb E s y).card + 3 ≤ 2*m := by
  by_contra bad
  have hy' := sub m E s x hy
  have hm := d.large
  have cap : (hubs m E s y).card+2 ≤ m := by
    by_contra h
    exact covered d.irr d.red (by omega) hy' (by omega) (flip d.sym hx hy) hz' (kept.mp hz).2.1
  let A := nb E s x ∩ nb E s y
  have bound : m ≤ (A \ hubs m E s y).card := by
    have h := le_card_sdiff (hubs m E s y) A
    unfold A at *
    omega
  obtain ⟨t,ht,tc⟩ := exists_subset_card_eq bound
  have ts : t ⊆ nb E s x := fun _ h => (mem_inter.mp (mem_sdiff.mp (ht h)).1).1
  apply d.red
  refine ⟨x,hx,flexibleTen d.irr ts tc ?_⟩
  intro a ha
  obtain ⟨hA,nH⟩ := mem_sdiff.mp (ht ha)
  obtain ⟨ax,ay⟩ := mem_inter.mp hA
  by_cases h : 2*m ≤ (nb E (nb E s x) a).card+1
  · exact Or.inl h
  right
  have xw : a ∈ keep m E s x := mem_sdiff.mpr ⟨ax, fun hh => h (mem_filter.mp hh).2⟩
  have yw : a ∈ keep m E s y := mem_sdiff.mpr ⟨ay,nH⟩
  rw [codeg]
  refine le_trans (d.triangle_bound hx hy xw yw).2 (card_le_card ?_)
  intro p hp
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨h1, fun hh => h2 (mem_sdiff.mp (ht hh)).1⟩

theorem triangle (hx : x ∈ s) (hy : y ∈ keep m E s x) :
    Disjoint (keep m E s x) (keep m E s y) := by
  apply disjoint_left.mpr
  intro z hz hz'
  have hys := sub m E s x hy
  have a := d.short_edge hx hy hz hz'
  have b := d.short_edge hx hz hy (flip d.sym hys hz')
  have c := d.short_edge hys hz' (flip d.sym hx hy) (flip d.sym hx hz)
  have k := (d.triangle_bound hx hy hz hz').1
  have hm := d.large
  omega

theorem block (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (full : m ≤ (hubs m E s y).card+1) (hz : z ∈ hubs m E s x) :
    z ∉ keep m E s y := by
  intro hz'
  exact covered d.irr d.red (le_trans (by decide : 2 ≤ 4) d.large) (sub m E s x hy) full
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

end TenDense


private theorem rotateTen (s A B C D F : Finset V) :
    deficit s A B C D F = deficit s B C D F A := by
  ext i
  simp only [deficit,mem_sdiff,mem_union,mem_inter]
  grind

/- If a five-cycle exists then at most two units in total are missing
from the five capacities m−1 and from double coverage. A point with
both neighbours at capacity cannot occur. The five resulting strict
inequalities would force at least three missing units. -/
private theorem obstructionTen (a b c d e k m n : ℕ)
    (hm : 4 ≤ m) (hn : 5*m ≤ n+10)
    (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) (he : e < m)
    (tot : 2*n+13+k ≤ 5*m+a+b+c+d+e)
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

namespace TenDense
variable (r : TenDense m n E s)
include r

theorem budget (hx : x ∈ s) :
    2*n+3 ≤ (keep m E s x).card + (hubs m E s x).card + m := by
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
    rw [rotateTen]
    exact r.slack hb bc ba c2 a2
  have uc (d2 : m ≤ (hubs m E s d).card+1) (b2 : m ≤ (hubs m E s b).card+1) :
      hubs m E s c ⊆ U := by
    unfold U
    rw [rotateTen, rotateTen]
    exact r.slack hc cd cb d2 b2
  have ud (e2 : m ≤ (hubs m E s e).card+1) (c2 : m ≤ (hubs m E s c).card+1) :
      hubs m E s d ⊆ U := by
    unfold U
    rw [rotateTen, rotateTen, rotateTen]
    exact r.slack hd de dc e2 c2
  have ue (a2 : m ≤ (hubs m E s a).card+1) (d2 : m ≤ (hubs m E s d).card+1) :
      hubs m E s e ⊆ U := by
    unfold U
    rw [rotateTen, rotateTen, rotateTen, rotateTen]
    exact r.slack he ea ed a2 d2
  have total : 2*n+13+U.card ≤ 5*m+(hubs m E s a).card + (hubs m E s b).card +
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
  exact obstructionTen _ _ _ _ _ _ _ _ r.large r.threshold
    (limit r.irr r.red ha) (limit r.irr r.red hb) (limit r.irr r.red hc)
    (limit r.irr r.red hd) (limit r.irr r.red he) total
    (fun h k => card_le_card (ua h k)) (fun h k => card_le_card (ub h k))
    (fun h k => card_le_card (uc h k)) (fun h k => card_le_card (ud h k))
    (fun h k => card_le_card (ue h k))

end TenDense

namespace TenDense
variable (d : TenDense m n E s)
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
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ x ∈ t, 2*n+4 ≤ (nb E (s \ t) x).card + 2*m := by
  obtain ⟨t,st,big,ind⟩ := d.side
  refine ⟨t,st,big,?_⟩
  intro x hx
  have b : keep m E s x ⊆ nb E (s \ t) x := by
    intro y hy
    obtain ⟨hy',e,_⟩ := kept.mp hy
    exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨hy',fun h => ind x hx y h hy⟩,e⟩
  exact le_trans (d.floor_degree (st hx)) (Nat.add_le_add_right (card_le_card b) _)
end TenDense
end FanSide

theorem wide_side_ten_general (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m) (hn : 5*m ≤ n+10)
    (size : s.card = 4*n+1) (red : ¬ Has E s m)
    (hd : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m) :
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ x ∈ t, 2*n+4 ≤ (nb E (s \ t) x).card + 2*m :=
  FanSide.TenDense.cross_side ⟨hs,hi,hm,hn,size,red,hd⟩

theorem wide_side_ten (hs : Sym E) (hi : Irr E) (hn : 10 ≤ n)
    (size : s.card = 4*n+1) (red : ¬ Has E s 4)
    (hd : ∀ x ∈ s, 2*n ≤ (nb E s x).card + 1) :
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ x ∈ t, 2*n ≤ (nb E (s \ t) x).card + 4 := by
  obtain ⟨t,st,big,out⟩ := wide_side_ten_general hs hi (by decide : 4 ≤ 4) (by omega)
    size red (fun x hx => by have := hd x hx; omega)
  exact ⟨t,st,big,fun x hx => by have := out x hx; omega⟩

#print axioms wide_side_ten
#print axioms wide_side_ten_general
end Fan
