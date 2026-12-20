import WideSide
/-! A boundary case for the retained-graph method. At n = 5m−8, the
minimum degree bound 2n−m+2 still suffices when m ≥ 4. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}
variable {x y z : V} {m n : ℕ}
namespace FanSide

private theorem loss (E : V → V → Prop) (s : Finset V) (x y z : V) :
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
private theorem flexible (hi : Irr E) {k : ℕ} (st : t ⊆ s) (ct : t.card = k)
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
        have := loss E s a b v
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

structure EdgeDense (m n : ℕ) (E : V → V → Prop) (s : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  large : 4 ≤ m
  threshold : 5*m ≤ n+8
  size : s.card = 4*n+1
  red : ¬ Has E s m
  bound : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m

namespace EdgeDense
variable (d : EdgeDense m n E s)
include d

theorem floor_degree (hx : x ∈ s) : 2*n+3 ≤ (keep m E s x).card + 2*m := by
  have a := d.bound x hx
  have b := limit d.irr d.red hx
  have c := counts m E s x
  omega

theorem triangle_bound (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (hz : z ∈ keep m E s x) (hz' : z ∈ keep m E s y) :
    7*m ≤ (nb E s x ∩ nb E s y).card + (nb E s x ∩ nb E s z).card +
      (nb E s y ∩ nb E s z).card + 11 ∧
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
  refine ⟨x,hx,flexible d.irr ts tc ?_⟩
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


theorem not_two {a b c f : V} (hx : x ∈ s) (h : m ≤ (hubs m E s x).card+2)
    (ha : a ∈ keep m E s x) (hb : b ∈ keep m E s x)
    (hc : c ∈ keep m E s x) (hf : f ∈ keep m E s x)
    (ab : E a b) (cf : E c f) (ca : c ≠ a) (cb : c ≠ b) (fa : f ≠ a) (fb : f ≠ b) : False := by
  obtain ⟨u,hu,cu⟩ := exists_subset_card_eq (by omega : m-2 ≤ (hubs m E s x).card)
  obtain ⟨ha,na⟩ := mem_sdiff.mp ha
  obtain ⟨hb,nb'⟩ := mem_sdiff.mp hb
  obtain ⟨hc,nc⟩ := mem_sdiff.mp hc
  obtain ⟨hf,nf⟩ := mem_sdiff.mp hf
  have dab : a ≠ b := by intro he; exact d.irr _ (he ▸ ab)
  have dcf : c ≠ f := by intro he; exact d.irr _ (he ▸ cf)
  apply d.red
  refine ⟨x,hx,?_⟩
  have hm := d.large
  rw [← Nat.sub_add_cancel (by omega : 2 ≤ m)]
  refine ⟨a,ha,b,hb,dab,ab,c,?_,f,?_,dcf,cf,marked d.irr (t := u) ?_ cu ?_⟩
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · intro v hv
    have vh := hu hv
    have vs := hub_sub m E s x vh
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind
  · intro v hv
    have old := (mem_filter.mp (hu hv)).2
    have a1 := loss E (nb E s x) a b v
    have a2 := loss E (nb E s x \ {a,b}) c f v
    omega

theorem monopoly {a c i : V} (hx : x ∈ s) (h : m ≤ (hubs m E s x).card+2)
    (ha : a ∈ keep m E s x) (hc : c ∈ keep m E s x) (ac : a ≠ c)
    (high : m ≤ (hubs m E s a).card+1) (suba : hubs m E s a ⊆ keep m E s x)
    (ci : i ∈ hubs m E s c) (xi : i ∈ keep m E s x) : i = a := by
  by_contra ia
  have hm := d.large
  obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card
    (show ({c,i} : Finset V).card < (hubs m E s a).card from
      lt_of_le_of_lt card_le_two (by omega))
  simp only [mem_insert, mem_singleton] at nj
  exact d.not_two hx h ha (suba hj) hc xi (mem_nb.mp (hub_sub m E s a hj)).2
    (mem_nb.mp (hub_sub m E s c ci)).2 ac.symm (by grind) ia (by grind)

end EdgeDense

structure Ring (m : ℕ) (E : V → V → Prop) (s : Finset V) (a b c d e : V) : Prop where
  ha : a ∈ s
  ab : b ∈ keep m E s a
  bc : c ∈ keep m E s b
  cd : d ∈ keep m E s c
  de : e ∈ keep m E s d
  ea : a ∈ keep m E s e

variable {a b c d e : V}
namespace Ring
theorem rot (r : Ring m E s a b c d e) : Ring m E s b c d e a :=
  ⟨sub m E s a r.ab,r.bc,r.cd,r.de,r.ea,r.ab⟩
end Ring

noncomputable def holes (m : ℕ) (E : V → V → Prop) (s : Finset V) (a b c d e : V) :=
  deficit s (keep m E s a) (keep m E s b) (keep m E s c) (keep m E s d) (keep m E s e)

theorem roll : holes m E s a b c d e = holes m E s b c d e a := by
  ext i
  simp only [holes,deficit,mem_sdiff,mem_union,mem_inter]
  grind

theorem hub_flip (hs : Sym E) (hx : x ∈ s) (hy : y ∈ hubs m E s x) :
    x ∈ hubs m E s y := by
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  apply mem_filter.mpr
  rw [codeg, inter_comm]
  rw [codeg] at h
  exact ⟨mem_nb.mpr ⟨hx,hs (mem_nb.mp hy).2⟩,h⟩

namespace EdgeDense
variable (g : EdgeDense m n E s)
include g

theorem skip (r : Ring m E s a b c d e) : a ≠ c := by
  intro h
  have q : a ∈ keep m E s d := h.symm ▸ flip g.sym r.rot.rot.ha r.cd
  exact disjoint_left.mp (g.triangle r.rot.rot.rot.ha r.de) q r.ea

theorem forward (r : Ring m E s a b c d e) : a ≠ b := by
  intro h
  exact g.irr _ (h ▸ (kept.mp r.ab).2.1)

theorem budget (hx : x ∈ s) :
    2*n+2 ≤ (keep m E s x).card + (hubs m E s x).card + m := by
  rw [counts]
  exact g.bound x hx

theorem total (r : Ring m E s a b c d e) :
    5*m+(holes m E s a b c d e).card ≤ 8+(hubs m E s a).card +
      (hubs m E s b).card + (hubs m E s c).card + (hubs m E s d).card +
      (hubs m E s e).card := by
  have f := deficit_bound (sub m E s a) (sub m E s b) (sub m E s c)
    (sub m E s d) (sub m E s e) (g.triangle r.ha r.ab) (g.triangle r.rot.ha r.bc)
    (g.triangle r.rot.rot.ha r.cd) (g.triangle r.rot.rot.rot.ha r.de)
    (g.triangle r.rot.rot.rot.rot.ha r.ea)
  have f1 := g.budget r.ha
  have f2 := g.budget r.rot.ha
  have f3 := g.budget r.rot.rot.ha
  have f4 := g.budget r.rot.rot.rot.ha
  have f5 := g.budget r.rot.rot.rot.rot.ha
  have sz := g.size
  have hn := g.threshold
  unfold holes
  omega

theorem flank (r : Ring m E s a b c d e)
    (b2 : m ≤ (hubs m E s b).card+1) (e2 : m ≤ (hubs m E s e).card+1) :
    hubs m E s a ⊆ holes m E s a b c d e :=
  g.slack r.ha r.ab (flip g.sym r.rot.rot.rot.rot.ha r.ea) b2 e2

theorem cap (hx : x ∈ s) : (hubs m E s x).card < m := limit g.irr g.red hx

theorem separate (r : Ring m E s a b c d e)
    (b2 : m ≤ (hubs m E s b).card+1) (e2 : m ≤ (hubs m E s e).card+1) : False := by
  let U := holes m E s a b c d e
  have tot := g.total r
  have hm := g.large
  have ha := g.cap r.ha
  have hb := g.cap r.rot.ha
  have hc := g.cap r.rot.rot.ha
  have hd := g.cap r.rot.rot.rot.ha
  have he := g.cap r.rot.rot.rot.rot.ha
  have au : hubs m E s a ⊆ U := g.flank r b2 e2
  have ac := card_le_card au
  change 5*m + U.card ≤ _ at tot
  have c2 : m ≤ (hubs m E s c).card+1 := by omega
  have d2 : m ≤ (hubs m E s d).card+1 := by omega
  have cu : hubs m E s c ⊆ U := by
    unfold U
    rw [roll,roll]
    exact g.flank r.rot.rot d2 b2
  have cc := card_le_card cu
  have a2 : m ≤ (hubs m E s a).card+1 := by omega
  have bu : hubs m E s b ⊆ U := by
    unfold U
    rw [roll]
    exact g.flank r.rot c2 a2
  have du : hubs m E s d ⊆ U := by
    unfold U
    rw [roll,roll,roll]
    exact g.flank r.rot.rot.rot e2 c2
  have ae := eq_of_subset_of_card_le au (by omega)
  have be := eq_of_subset_of_card_le bu (by omega)
  have ce := eq_of_subset_of_card_le cu (by omega)
  have de := eq_of_subset_of_card_le du (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
  have ai := hub_flip g.sym r.ha (show i ∈ hubs m E s a by rw [ae]; exact hi)
  have bi := hub_flip g.sym r.rot.ha (show i ∈ hubs m E s b by rw [be]; exact hi)
  have ci := hub_flip g.sym r.rot.rot.ha (show i ∈ hubs m E s c by rw [ce]; exact hi)
  have di := hub_flip g.sym r.rot.rot.rot.ha (show i ∈ hubs m E s d by rw [de]; exact hi)
  have aa := g.forward r
  have ab := g.forward r.rot
  have bc := g.forward r.rot.rot
  have ac' := g.skip r
  have bd := g.skip r.rot
  have da := g.skip r.rot.rot.rot
  have small := g.cap (show i ∈ s from (mem_sdiff.mp hi).1)
  have st : ({a,b,c,d} : Finset V) ⊆ hubs m E s i := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    grind
  have big := card_le_card st
  have num : ({a,b,c,d} : Finset V).card = 4 := by
    simp [aa,ab,bc,ac',bd,Ne.symm da]
  omega


theorem shape (r : Ring m E s a b c d e)
    (a2 : m ≤ (hubs m E s a).card+1) (b2 : m ≤ (hubs m E s b).card+1) :
    (holes m E s a b c d e).card = 0 ∧
    m = (hubs m E s c).card+2 ∧ m = (hubs m E s d).card+2 ∧
    m = (hubs m E s e).card+2 := by
  have tot := g.total r
  have ha := g.cap r.ha
  have hb := g.cap r.rot.ha
  have hc := g.cap r.rot.rot.ha
  have hd := g.cap r.rot.rot.rot.ha
  have he := g.cap r.rot.rot.rot.rot.ha
  have nc := Nat.lt_of_not_ge (fun h => g.separate r.rot h a2)
  have nd := Nat.lt_of_not_ge (fun h => g.separate r.rot.rot h b2)
  have ne := Nat.lt_of_not_ge (fun h => g.separate r b2 h)
  omega

theorem demand (r : Ring m E s a b c d e)
    (a2 : m ≤ (hubs m E s a).card+1) (b2 : m ≤ (hubs m E s b).card+1) :
    a ∈ hubs m E s d := by
  obtain ⟨hh,cc,dd,ee⟩ := g.shape r a2 b2
  have none : ∀ i ∈ s, i ∉ holes m E s a b c d e :=
    fun i _ v => Nat.ne_of_lt (card_pos.mpr ⟨i,v⟩) hh.symm
  have ha : hubs m E s a ⊆ keep m E s e := by
    intro i hi
    by_contra bad
    have s1 := (mem_nb.mp (hub_sub m E s a hi)).1
    have n1 : i ∉ keep m E s a := fun h => (mem_sdiff.mp h).2 hi
    have n2 := g.block r.ha r.ab b2 hi
    exact none i s1 (by simp [holes,deficit,s1,n1,n2,bad])
  have hb : hubs m E s b ⊆ keep m E s c := by
    intro i hi
    by_contra bad
    have s1 := (mem_nb.mp (hub_sub m E s b hi)).1
    have n1 : i ∉ keep m E s b := fun h => (mem_sdiff.mp h).2 hi
    have n2 := g.block r.rot.ha (flip g.sym r.ha r.ab) a2 hi
    exact none i s1 (by simp [holes,deficit,s1,n1,n2,bad])
  have hm := g.large
  obtain ⟨i,hi,ni⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b} : Finset V).card < (hubs m E s d).card by rw [card_singleton]; omega)
  have ix := (mem_nb.mp (hub_sub m E s d hi)).1
  have nc : i ∉ keep m E s c := by
    intro h
    have ib := g.monopoly r.rot.rot.ha cc.le (flip g.sym r.rot.ha r.bc)
      r.cd (g.skip r.rot) b2 hb hi h
    exact ni (mem_singleton.mpr ib)
  have nd : i ∉ keep m E s d := fun h => (mem_sdiff.mp h).2 hi
  have ie : i ∈ keep m E s e := by
    by_contra bad
    exact none i ix (by simp [holes,deficit,ix,nc,nd,bad])
  have ia := g.monopoly r.rot.rot.rot.rot.ha ee.le r.ea (flip g.sym r.rot.rot.rot.ha r.de)
    (g.skip r.rot.rot.rot).symm a2 ha hi ie
  exact ia ▸ hi

theorem no_adj (r : Ring m E s a b c d e)
    (a2 : m ≤ (hubs m E s a).card+1) (b2 : m ≤ (hubs m E s b).card+1) : False := by
  obtain ⟨_,cc,dd,ee⟩ := g.shape r a2 b2
  have count : (hubs m E s d).card < (keep m E s b ∩ keep m E s e).card := by
    have sep : ¬ (keep m E s a ∩ (keep m E s b ∪ keep m E s e)).Nonempty := by
      rintro ⟨i,hi⟩
      obtain ⟨ia,h⟩ := mem_inter.mp hi
      rcases mem_union.mp h with ib | ie
      · exact disjoint_left.mp (g.triangle r.ha r.ab) ia ib
      · exact disjoint_left.mp (g.triangle r.rot.rot.rot.rot.ha r.ea) ie ia
    have u := inter_out (sub m E s a) (union_subset (sub m E s b) (sub m E s e)) sep
    have be := card_union_add_card_inter (keep m E s b) (keep m E s e)
    have ba := g.floor_degree r.ha
    have bb := g.floor_degree r.rot.ha
    have bb' := g.floor_degree r.rot.rot.rot.rot.ha
    have hm := g.large
    have sz := g.size
    have hn := g.threshold
    omega
  obtain ⟨v,hv,nv⟩ := exists_mem_notMem_of_card_lt_card count
  obtain ⟨vb,ve⟩ := mem_inter.mp hv
  have f : Ring m E s v b c d e :=
    ⟨sub m E s b vb,flip g.sym r.rot.ha vb,r.bc,r.cd,r.de,ve⟩
  have tot := g.total f
  have cap := g.cap r.rot.ha
  exact nv (g.demand f (by omega) b2)

theorem lone (r : Ring m E s a b c d e) (a2 : m ≤ (hubs m E s a).card+1) : False := by
  have b1 := Nat.lt_of_not_ge (fun h => g.no_adj r a2 h)
  have c1 := Nat.lt_of_not_ge (fun h => g.separate r.rot h a2)
  have d1 := Nat.lt_of_not_ge (fun h => g.separate r.rot.rot.rot.rot a2 h)
  have e1 := Nat.lt_of_not_ge (fun h => g.no_adj r.rot.rot.rot.rot h a2)
  have cap := g.cap r.ha
  have tot := g.total r
  omega

theorem pentagon (ha : a ∈ s)
    (ab : b ∈ keep m E s a) (bc : c ∈ keep m E s b) (cd : d ∈ keep m E s c)
    (de : e ∈ keep m E s d) (ea : a ∈ keep m E s e) : False := by
  have r : Ring m E s a b c d e := ⟨ha,ab,bc,cd,de,ea⟩
  have h1 := Nat.lt_of_not_ge (g.lone r)
  have h2 := Nat.lt_of_not_ge (g.lone r.rot)
  have h3 := Nat.lt_of_not_ge (g.lone r.rot.rot)
  have h4 := Nat.lt_of_not_ge (g.lone r.rot.rot.rot)
  have h5 := Nat.lt_of_not_ge (g.lone r.rot.rot.rot.rot)
  have tot := g.total r
  omega

end EdgeDense

namespace EdgeDense
variable (reg : EdgeDense m n E s)
include reg
theorem side :
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ y ∈ t, ∀ z ∈ t, z ∉ keep m E s y := by
  have sz := reg.size
  have hm := reg.large
  have hn := reg.threshold
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < s.card by omega)
  have du := reg.floor_degree hu
  let t := s.filter (fun y => (keep m E s u ∩ keep m E s y).Nonempty)
  have tb : t ⊆ s := filter_subset _ _
  by_cases k : 2*n+1 ≤ t.card
  · refine ⟨t,tb,k,?_⟩
    intro y hy z hz h
    obtain ⟨p,hp⟩ := (mem_filter.mp hy).2
    obtain ⟨q,hq⟩ := (mem_filter.mp hz).2
    obtain ⟨up,yp⟩ := mem_inter.mp hp
    obtain ⟨uq,zq⟩ := mem_inter.mp hq
    exact reg.pentagon hu up (flip reg.sym (tb hy) yp) h zq (flip reg.sym hu uq)
  refine ⟨s \ t, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset tb]
    omega
  · intro y hy z hz e
    obtain ⟨hy1,hy2⟩ := mem_sdiff.mp hy
    obtain ⟨hz1,hz2⟩ := mem_sdiff.mp hz
    have dy := reg.floor_degree hy1
    have dz := reg.floor_degree hz1
    have sep : ¬ (keep m E s u ∩ keep m E s y).Nonempty :=
      fun q => hy2 (mem_filter.mpr ⟨hy1,q⟩)
    have b : ¬ ((keep m E s u ∪ keep m E s y) ∩ keep m E s z).Nonempty := by
      rintro ⟨i,hi⟩
      obtain ⟨h1,h2⟩ := mem_inter.mp hi
      rcases mem_union.mp h1 with h|h
      · exact hz2 (mem_filter.mpr ⟨hz1,i,mem_inter.mpr ⟨h,h2⟩⟩)
      · exact disjoint_left.mp (reg.triangle hy1 e) h h2
    have p := inter_out (union_subset (sub m E s u) (sub m E s y)) (sub m E s z) b
    have q := card_union_add_card_inter (keep m E s u) (keep m E s y)
    rw [not_nonempty_iff_eq_empty.mp sep,card_empty] at q
    omega

theorem cross_side :
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ x ∈ t, 2*n+3 ≤ (nb E (s \ t) x).card + 2*m := by
  obtain ⟨t,st,big,ind⟩ := reg.side
  refine ⟨t,st,big,?_⟩
  intro x hx
  have b : keep m E s x ⊆ nb E (s \ t) x := by
    intro y hy
    obtain ⟨hy',e,_⟩ := kept.mp hy
    exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨hy',fun h => ind x hx y h hy⟩,e⟩
  exact le_trans (reg.floor_degree (st hx)) (Nat.add_le_add_right (card_le_card b) _)
end EdgeDense
end FanSide

theorem wide_side_extra (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m) (hn : 5*m ≤ n+8)
    (size : s.card = 4*n+1) (red : ¬ Has E s m)
    (hd : ∀ x ∈ s, 2*n+2 ≤ (nb E s x).card + m) :
    ∃ t ⊆ s, 2*n+1 ≤ t.card ∧ ∀ x ∈ t, 2*n+3 ≤ (nb E (s \ t) x).card + 2*m :=
  FanSide.EdgeDense.cross_side ⟨hs,hi,hm,hn,size,red,hd⟩

#print axioms wide_side_extra
end Fan
