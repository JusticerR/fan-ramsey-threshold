import FanCores

/-!
Exposed vertices and the blue components used in the proof of Lemma 7.
The matching shift and component lemmas are adapted from Jieming Xing,
fan-ramsey-threshold v1.1.0, DeepPentPath.lean, with the exchange lemmas
from FanExchange in place of the original module chain.
-/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s S T U : Finset V} {x y z : V} {m n k : ℕ}

/-- The uncovered point x can move to any adjacent y. -/
theorem shift (hs : Sym E) (hi : Irr E)
    (no : ¬ Mat E S (k+1)) (ex : ∀ v ∈ S, Mat E (S.erase v) k)
    (sub : T ⊆ S) (ct : T.card = 2*k) (mt : Mat E T k)
    (hx : x ∈ S) (xt : x ∉ T) (hy : y ∈ S) (xy : E x y) :
    y ∈ T ∧ Mat E (insert x (T.erase y)) k := by
  have yt := Exchange.covered hi no sub mt hx xt (mem_nb.mpr ⟨hy,xy⟩)
  refine ⟨yt,?_⟩
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨w,wt,yw,ew,m⟩ := Exchange.peel hs ct mt yt
    have q : T \ {y,w} ⊆ S.erase y := by
      intro v hv
      refine mem_erase.mpr ⟨?_,sub (mem_sdiff.mp hv).1⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at hv
      grind
    have c : (T \ {y,w}).card = 2*k := by
      rw [card_sdiff_of_subset (insert_subset yt (singleton_subset_iff.mpr wt)),
        card_insert_of_notMem (by simp [yw]),card_singleton]
      omega
    obtain ⟨R,r0,tr,cr,mr⟩ := Exchange.extend_match hs q c m (ex y hy)
    have cy := Exchange.covered hi no (Subset.trans r0 (erase_subset y S)) mr hy
      (fun h => (mem_erase.mp (r0 h)).1 rfl)
    have wr := cy (mem_nb.mpr ⟨sub wt,ew⟩)
    have xr := cy (mem_nb.mpr ⟨hx,hs xy⟩)
    have inc : insert x (T.erase y) ⊆ R := by
      apply insert_subset xr
      intro v hv
      obtain ⟨vy,vt⟩ := mem_erase.mp hv
      by_cases vw : v = w
      · exact vw.symm ▸ wr
      exact tr (mem_sdiff.mpr ⟨vt,by simp [vy,vw]⟩)
    have xe : x ∉ T.erase y := fun h => xt (mem_erase.mp h).2
    have ca := card_erase_add_one yt
    have eq := eq_of_subset_of_card_le inc (by rw [card_insert_of_notMem xe]; omega)
    rwa [eq]

def Travel (E : V → V → Prop) (S : Finset V) :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ E a b)

namespace Travel

omit [DecidableEq V] in
theorem reverse (hs : Sym E) (p : Travel E S x y) : Travel E S y x := by
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    exact (Relation.ReflTransGen.single ⟨e.2.1,e.1,hs e.2.2⟩).trans ih

omit [DecidableEq V] in
theorem chain (p : Travel E S x y) (q : Travel E S y z) : Travel E S x z :=
  Relation.ReflTransGen.trans p q

theorem pinned (hs : Sym E) (hi : Irr E)
    (no : ¬ Mat E S (k+1)) (ex : ∀ v ∈ S, Mat E (S.erase v) k)
    (sub : T ⊆ S) (ct : T.card = 2*k) (mt : Mat E T k)
    (hx : x ∈ S) (xt : x ∉ T) (p : Travel E S x y) :
    y ∈ insert x T ∧ ∃ R ⊆ insert x T, y ∉ R ∧ R.card = 2*k ∧ Mat E R k := by
  induction p with
  | refl => exact ⟨mem_insert_self _ _,T,subset_insert _ _,xt,ct,mt⟩
  | @tail a b path edge ih =>
    obtain ⟨ax,R,rs,na,cr,mr⟩ := ih
    obtain ⟨as',bs,ab⟩ := edge
    obtain ⟨br,m⟩ := shift hs hi no ex (Subset.trans rs (insert_subset hx sub)) cr mr as' na bs ab
    have ba : b ≠ a := fun eq => na (eq ▸ br)
    have sz := card_erase_add_one br
    exact ⟨rs br,insert a (R.erase b),insert_subset ax (Subset.trans (erase_subset _ _) rs),
      by simp [ba],by rw [card_insert_of_notMem (by simp [na])]; omega,m⟩

end Travel

omit [DecidableEq V] in
theorem symblue (hs : Sym E) : Sym (co E) :=
  fun _ _ e => ⟨e.1.symm,fun a => e.2 (hs a)⟩

omit [DecidableEq V] in
theorem irrblue (E : V → V → Prop) : Irr (co E) := fun _ e => e.1 rfl

noncomputable def region (E : V → V → Prop) (S : Finset V) (x : V) : Finset V :=
  S.filter (Travel (co E) S x)

omit [DecidableEq V] in
theorem in_region (hx : x ∈ S) : x ∈ region E S x :=
  mem_filter.mpr ⟨hx,Relation.ReflTransGen.refl⟩

omit [DecidableEq V] in
theorem reg_sub (E : V → V → Prop) (S : Finset V) (x : V) : region E S x ⊆ S :=
  filter_subset _ _

omit [DecidableEq V] in
theorem connected (hs : Sym E) (_hx : x ∈ S) (hy : y ∈ region E S x) :
    region E S y = region E S x := by
  have xy := (mem_filter.mp hy).2
  ext i
  simp only [region,mem_filter]
  exact ⟨fun h => ⟨h.1,Travel.chain xy h.2⟩,
    fun h => ⟨h.1,Travel.chain (Travel.reverse (symblue hs) xy) h.2⟩⟩

omit [DecidableEq V] in
theorem off (hs : Sym E) (hx : x ∈ S) (hy : y ∈ S) (h : y ∉ region E S x) :
    Disjoint (region E S x) (region E S y) := by
  apply disjoint_left.mpr
  intro z zx zy
  have eq := (connected hs hx zx).symm.trans (connected hs hy zy)
  exact h (eq.symm ▸ in_region hy)

omit [DecidableEq V] in
theorem outgoing (hx : x ∈ S) (hy : y ∈ S) (h : y ∉ region E S x) : E x y := by
  by_contra bad
  have ne : x ≠ y := fun e => h (e ▸ in_region hx)
  exact h (mem_filter.mpr ⟨hy,Relation.ReflTransGen.single ⟨hx,hy,ne,bad⟩⟩)


/-- An optimal matching in the residual graph; U consists of its
    uncovered points. -/
structure Free (E : V → V → Prop) (S U : Finset V) (k : ℕ) : Prop where
  sym : Sym E
  us : U ⊆ S
  ct : (S \ U).card = 2*k
  mt : Mat (co E) (S \ U) k
  no : ¬ Mat (co E) S (k+1)
  ex : ∀ v ∈ S, Mat (co E) (S.erase v) k

namespace Free
variable (f : Free E S U k)
include f

theorem lone (hx : x ∈ U) (hy : y ∈ U) (h : y ∈ region E S x) : y = x := by
  have xx : x ∉ S \ U := fun h => (mem_sdiff.mp h).2 hx
  have k := (Travel.pinned (symblue f.sym) (irrblue E) f.no f.ex sdiff_subset
    f.ct f.mt (f.us hx) xx (mem_filter.mp h).2).1
  exact (mem_insert.mp k).resolve_right (fun h' => (mem_sdiff.mp h').2 hy)

theorem dis (hx : x ∈ U) (hy : y ∈ U) (h : x ≠ y) :
    Disjoint (region E S x) (region E S y) :=
  off f.sym (f.us hx) (f.us hy) fun e => h (f.lone hx hy e).symm

theorem out_count (hz : z ∈ S) : U.card ≤ (U \ region E S z).card + 1 := by
  have h : (U ∩ region E S z).card ≤ 1 := by
    by_contra bad
    obtain ⟨v,hv,w,hw,vw⟩ := one_lt_card.mp (Nat.lt_of_not_ge bad)
    obtain ⟨vu,vz⟩ := mem_inter.mp hv
    obtain ⟨wu,wz⟩ := mem_inter.mp hw
    rw [← connected f.sym hz vz] at wz
    exact vw (f.lone vu wu wz).symm
  have q := card_sdiff_add_card_inter U (region E S z)
  omega

theorem extra (hx : x ∈ U) (ne : region E S x ≠ {x}) :
    2 ≤ (region E S x \ U).card := by
  obtain ⟨v,hv,vx⟩ : ∃ v ∈ region E S x, v ≠ x := by
    by_contra none
    apply ne
    apply Subset.antisymm _ (singleton_subset_iff.mpr (in_region (f.us hx)))
    intro y hy
    exact mem_singleton.mpr (Classical.byContradiction fun ny => none ⟨y,hy,ny⟩)
  have vs := reg_sub E S x hv
  have vu : v ∉ U := fun h => vx (f.lone hx h hv)
  have vt := mem_sdiff.mpr ⟨vs,vu⟩
  have eq := f.ct
  have pos := card_pos.mpr ⟨v,vt⟩
  have mt := f.mt
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  obtain ⟨w,hw,vw,e,_⟩ := Exchange.peel (symblue f.sym) eq mt vt
  obtain ⟨ws,wu⟩ := mem_sdiff.mp hw
  have wx : w ∈ region E S x :=
    mem_filter.mpr ⟨ws,Travel.chain (mem_filter.mp hv).2
      (Relation.ReflTransGen.single ⟨vs,ws,e⟩)⟩
  exact one_lt_card.mpr ⟨v,mem_sdiff.mpr ⟨hv,vu⟩,w,mem_sdiff.mpr ⟨wx,wu⟩,vw⟩


end Free

omit [DecidableEq V] in
theorem double_co (hi : Irr E) : co (co E) = E := by
  funext u v
  apply propext
  unfold co
  constructor
  · intro h
    exact Classical.byContradiction fun a => h.2 ⟨h.1,a⟩
  · intro e
    exact ⟨fun a => hi v (a ▸ e), fun h => h.2 e⟩

theorem exposed_deg (hi : Irr E) (p : Exposable E S k) (hx : x ∈ S) :
    (nb E S x).card ≤ 2*k := by
  obtain ⟨T,sub,c,mt⟩ := Exchange.Witness.pack (p.avoid x hx)
  have h := covered hi p.top (Subset.trans sub (erase_subset x S)) mt hx
    (fun h => (mem_erase.mp (sub h)).1 rfl)
  exact (card_le_card h).trans_eq c

theorem maximum (p : Exposable E S k) (sn : S.Nonempty) : Mat E S k := by
  obtain ⟨u,hu⟩ := sn
  exact mat_mono (p.avoid u hu) (erase_subset u S)

theorem active_mono (E : V → V → Prop) (h : T ⊆ S) : active E T ⊆ active E S := by
  intro v hv
  obtain ⟨vt,dt⟩ := mem_active.mp hv
  exact mem_active.mpr ⟨h vt,lt_of_lt_of_le dt (card_le_card (nb_mono E h v))⟩

/-- At most three vertices per matched edge in a graph where each
vertex can be exposed by some maximum matching. -/
theorem support_degree (hs : Sym E) (hi : Irr E) (p : Exposable E S k)
    (xa : x ∈ active E S) :
    (active E S).card ≤ 3*k ∧ 2*(active E S).card + (nb E S x).card ≤ 6*k+2 := by
  have xs := (mem_active.mp xa).1
  obtain ⟨T,ts,ct,mt⟩ := Exchange.Witness.pack (p.avoid x xs)
  have st := Subset.trans ts (erase_subset x S)
  have xt : x ∉ T := fun h => (mem_erase.mp (ts h)).1 rfl
  let B := active E S \ T
  have us {u} (hu : u ∈ B) : u ∈ S := (mem_active.mp (mem_sdiff.mp hu).1).1
  have nt {u} (hu : u ∈ B) : u ∉ T := (mem_sdiff.mp hu).2
  have lower (u) (hu : u ∈ B) : 2 ≤ (nb E T u).card := by
    have ht := covered hi p.top st mt (us hu) (nt hu)
    obtain ⟨v,hv⟩ := card_pos.mp (mem_active.mp (mem_sdiff.mp hu).1).2
    obtain ⟨vs,e⟩ := mem_nb.mp hv
    have vt := ht hv
    -- In a matching avoiding v, u must have a different partner.
    obtain ⟨P,ps,cp,mp⟩ := Exchange.Witness.pack (p.avoid v vs)
    have up := covered hi p.top (Subset.trans ps (erase_subset v S)) mp vs
      (fun h => (mem_erase.mp (ps h)).1 rfl) (mem_nb.mpr ⟨us hu,hs e⟩)
    cases k with
    | zero => rw [card_eq_zero.mp cp] at up; simp at up
    | succ k =>
      obtain ⟨w,wp,_,ew,_⟩ := peel hs cp mp up
      obtain ⟨wv,ws⟩ := mem_erase.mp (ps wp)
      exact one_lt_card.mpr ⟨w,mem_nb.mpr ⟨ht (mem_nb.mpr ⟨ws,ew⟩),ew⟩,
        v,mem_nb.mpr ⟨vt,e⟩,wv⟩
  have upper (v) (hv : v ∈ T) : (nb E B v).card ≤ 1 := by
    by_contra bad
    obtain ⟨u,hu,w,hw,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge bad)
    obtain ⟨ub,vu⟩ := mem_nb.mp hu
    obtain ⟨wb,vw⟩ := mem_nb.mp hw
    obtain ⟨_,mv⟩ := shift hs hi p.top p.avoid st ct mt (us ub) (nt ub) (st hv) (hs vu)
    have vnot : v ∉ insert u (T.erase v) := by
      simp [show v ≠ u from fun h => hi u (h ▸ vu)]
    have t' := insert_subset (show u ∈ S from us ub) (Subset.trans (erase_subset v T) st)
    have w' := covered hi p.top t' mv (st hv) vnot (mem_nb.mpr ⟨us wb,vw⟩)
    exact nt wb (mem_erase.mp ((mem_insert.mp w').resolve_left ne.symm)).2
  have xb : x ∈ B := mem_sdiff.mpr ⟨xa,xt⟩
  have c : 2*(B.erase x).card + (nb E T x).card ≤ T.card := by
    calc
      _ = (∑ _ ∈ B.erase x, (2 : ℕ)) + (nb E T x).card := by simp [Nat.mul_comm]
      _ ≤ (∑ u ∈ B.erase x, (nb E T u).card) + (nb E T x).card := by
        exact Nat.add_le_add_right (sum_le_sum (fun u hu => lower u (mem_erase.mp hu).2)) _
      _ = ∑ u ∈ B, (nb E T u).card := sum_erase_add _ _ xb
      _ = ∑ v ∈ T, (nb E B v).card := degree_switch hs B T
      _ ≤ ∑ _ ∈ T, (1 : ℕ) := sum_le_sum upper
      _ = _ := by simp
  have g : nb E S x ⊆ nb E T x := fun _ hu =>
    mem_nb.mpr ⟨covered hi p.top st mt xs xt hu,(mem_nb.mp hu).2⟩
  have := card_le_card g
  have := lower x xb
  have := card_erase_add_one xb
  have h : (active E S).card - T.card ≤ B.card := le_card_sdiff T (active E S)
  omega

theorem support_le (hs : Sym E) (hi : Irr E) (p : Exposable E S k) :
    (active E S).card ≤ 3*k := by
  by_cases sn : (active E S).Nonempty
  · obtain ⟨x,hx⟩ := sn
    exact (support_degree hs hi p hx).1
  rw [not_nonempty_iff_eq_empty.mp sn,card_empty]
  omega

end FanShort.Switch
