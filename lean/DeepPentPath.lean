import CorePeel
import SharpRigid

/-! Moving an exposed point through its component, after deleting
    vertices that must be covered by every maximum matching. -/
namespace Fan.Deep
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s S T U : Finset V} {x y z : V} {m n k : ℕ}

theorem peel_down (no : ¬ Mat E s (k+1)) :
    ∃ S ⊆ s, ∃ j, S.card + k = s.card + j ∧
      ¬ Mat E S (j+1) ∧ ∀ x ∈ S, Mat E (S.erase x) j := by
  induction k generalizing s with
  | zero => exact ⟨s,Subset.refl _,0,rfl,no,fun _ _ => trivial⟩
  | succ k ih =>
    by_cases all : ∀ x ∈ s, Mat E (s.erase x) (k+1)
    · exact ⟨s,Subset.refl _,k+1,rfl,no,all⟩
    push Not at all
    obtain ⟨v,hv,h⟩ := all
    obtain ⟨S,ss,j,c,notmore,ex⟩ := ih h
    have eq := card_erase_add_one hv
    exact ⟨S,Subset.trans ss (erase_subset _ _),j,by omega,notmore,ex⟩

/-- The uncovered point x can move to any adjacent y. -/
theorem shift (hs : Sym E) (hi : Irr E)
    (no : ¬ Mat E S (k+1)) (ex : ∀ v ∈ S, Mat E (S.erase v) k)
    (sub : T ⊆ S) (ct : T.card = 2*k) (mt : Mat E T k)
    (hx : x ∈ S) (xt : x ∉ T) (hy : y ∈ S) (xy : E x y) :
    y ∈ T ∧ Mat E (insert x (T.erase y)) k := by
  have yt := Core.covered hi no sub mt hx xt (mem_nb.mpr ⟨hy,xy⟩)
  refine ⟨yt,?_⟩
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨w,wt,yw,ew,m⟩ := Core.peel hs ct mt yt
    have q : T \ {y,w} ⊆ S.erase y := by
      intro v hv
      refine mem_erase.mpr ⟨?_,sub (mem_sdiff.mp hv).1⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at hv
      grind
    have c : (T \ {y,w}).card = 2*k := by
      rw [card_sdiff_of_subset (insert_subset yt (singleton_subset_iff.mpr wt)),
        card_insert_of_notMem (by simp [yw]),card_singleton]
      omega
    obtain ⟨R,r0,tr,cr,mr⟩ := Core.extend_match hs q c m (ex y hy)
    have cy := Core.covered hi no (Subset.trans r0 (erase_subset y S)) mr hy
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


def Closed (E : V → V → Prop) (S A : Finset V) : Prop :=
  ∀ x ∈ A, region E S x ⊆ A

variable {A B : Finset V}

omit [DecidableEq V] in
theorem close_region (hs : Sym E) (hx : x ∈ S) : Closed E S (region E S x) := by
  intro y hy
  rw [connected hs hx hy]

theorem close_diff (hs : Sym E) (sa : A ⊆ S) (_sb : B ⊆ S)
    (ca : Closed E S A) (cb : Closed E S B) : Closed E S (A \ B) := by
  intro x hx y hy
  obtain ⟨xa,xb⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨ca x xa hy,?_⟩
  intro yb
  apply xb
  apply cb y yb
  rw [connected hs (sa xa) hy]
  exact in_region (sa xa)

theorem close_rest (hs : Sym E) (sa : A ⊆ S) (ca : Closed E S A) : Closed E S (S \ A) :=
  close_diff hs (Subset.refl _) sa (fun x _ => reg_sub E S x) ca

/-- If each component has size below m, a union of components can be
    chosen with size in the interval [m,2m−2]. -/
theorem choose_block (hs : Sym E) (sm : ∀ v ∈ S, (region E S v).card < m)
    (sa : A ⊆ S) (ca : Closed E S A) (sz : m ≤ A.card) (hm : 1 ≤ m) :
    ∃ T ⊆ A, Closed E S T ∧ m ≤ T.card ∧ T.card+2 ≤ 2*m := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases small : A.card+2 ≤ 2*m
    · exact ⟨A,Subset.refl _,ca,sz,small⟩
    obtain ⟨v,va⟩ := card_pos.mp (show 0 < A.card by omega)
    have vs := sa va
    have vt := in_region (E:=E) vs
    have ss : A \ region E S v ⊂ A := by
      refine ⟨sdiff_subset,fun hh => ?_⟩
      exact (mem_sdiff.mp (hh va)).2 vt
    have u := close_diff hs sa (reg_sub _ _ _) ca (close_region (E:=E) hs vs)
    have big : m ≤ (A \ region E S v).card := by
      have a := sm v vs
      have b := le_card_sdiff (region E S v) A
      omega
    obtain ⟨T,ta,cl,b,c⟩ := ih _ ss (Subset.trans sdiff_subset sa) u big
    exact ⟨T,Subset.trans ta sdiff_subset,cl,b,c⟩

theorem complete_match {P Q : Finset V} (sp : P ⊆ S) (sq : Q ⊆ S) (sep : Disjoint P Q)
    (pc : m ≤ P.card) (qc : m ≤ Q.card)
    (all : ∀ x ∈ P, ∀ y ∈ Q, E x y) : Mat E S m := by
  apply across sp sq sep pc
  intro x hx
  apply le_trans qc
  apply card_le_card
  exact fun _ h => mem_nb.mpr ⟨h,all x hx _ h⟩

theorem long_region (hs : Sym E) (hm : 1 ≤ m) (big : 4*m ≤ S.card+3)
    (red : ¬ Has E S m) : ∃ x ∈ S, m ≤ (region E S x).card := by
  by_contra bad
  have sm (v) (hv : v ∈ S) : (region E S v).card < m :=
    Nat.lt_of_not_ge fun h => bad ⟨v,hv,h⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  let A := S \ region E S z
  have ca : Closed E S A := close_rest hs (reg_sub _ _ _) (close_region hs hz)
  have large : 3*m ≤ A.card+2 := by
    have c := card_sdiff_add_card_eq_card (reg_sub E S z)
    have d := sm z hz
    unfold A
    omega
  obtain ⟨T,ta,cl,b,c⟩ := choose_block hs sm (show A ⊆ S from sdiff_subset) ca (by omega) hm
  have as' : A ⊆ nb E S z := by
    intro y hy
    obtain ⟨hy,ny⟩ := mem_sdiff.mp hy
    exact mem_nb.mpr ⟨hy,outgoing hz hy ny⟩
  have q : m ≤ (A \ T).card := by
    have a := card_sdiff_add_card_eq_card ta
    omega
  apply red
  refine ⟨z,hz,complete_match (Subset.trans ta as') (Subset.trans sdiff_subset as')
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h) b q ?_⟩
  intro x hx y hy
  exact outgoing (mem_nb.mp (as' (ta hx))).1 (mem_nb.mp (as' (mem_sdiff.mp hy).1)).1
    (fun h => (mem_sdiff.mp hy).2 (cl x hx h))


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
  obtain ⟨w,hw,vw,e,_⟩ := Core.peel (symblue f.sym) eq mt vt
  obtain ⟨ws,wu⟩ := mem_sdiff.mp hw
  have wx : w ∈ region E S x :=
    mem_filter.mpr ⟨ws,Travel.chain (mem_filter.mp hv).2
      (Relation.ReflTransGen.single ⟨vs,ws,e⟩)⟩
  exact one_lt_card.mpr ⟨v,mem_sdiff.mpr ⟨hv,vu⟩,w,mem_sdiff.mpr ⟨wx,wu⟩,vw⟩

theorem upper (_hm : 0 < m) (red : ¬ Has E S m) : U.card ≤ 2*m := by
  by_contra bad
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  apply red
  have cl {a b : V} (ha : a ∈ U) (hb : b ∈ U) (d : a ≠ b) := LocalDegree.red f.us f.mt f.no ha hb d
  have sub : U.erase x ⊆ nb E S x := by
    intro v hv
    obtain ⟨ne,hu⟩ := mem_erase.mp hv
    exact mem_nb.mpr ⟨f.us hu,cl hx hu ne.symm⟩
  have c := card_erase_add_one hx
  exact ⟨x,f.us hx,mat_mono (Uniform.clique_matching (show 2*m ≤ (U.erase x).card by omega)
    (fun _ hv _ hw dif => cl (mem_erase.mp hv).2 (mem_erase.mp hw).2 dif)) sub⟩

theorem one_single (hm : 5 ≤ m) (red : ¬ Has E S m)
    (um : m ≤ U.card+1) (hz : z ∈ S) (large : m ≤ (region E S z).card) :
    ∃ x ∈ U \ region E S z, region E S x = {x} := by
  let T := region E S z
  let I := U \ T
  have ts : T ⊆ S := reg_sub _ _ _
  have iu : I ⊆ U := sdiff_subset
  have u : U.card ≤ I.card + 1 := f.out_count hz
  have outside (x) (h : x ∈ I) : Disjoint T (region E S x) :=
    off f.sym hz (f.us (iu h)) (mem_sdiff.mp h).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < I.card by omega)
  by_contra bad
  have redTo (v) (hv : v ∈ I.erase x) : region E S v ⊆ nb E S x := by
    intro w hw
    obtain ⟨vx,hv⟩ := mem_erase.mp hv
    exact mem_nb.mpr ⟨reg_sub E S v hw,outgoing (f.us (iu hx)) (reg_sub E S v hw)
      (disjoint_left.mp (f.dis (iu hv) (iu hx) vx) hw)⟩
  have cnt := card_erase_add_one hx
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (I.erase x).card by omega)
  have ax := (mem_erase.mp ha).2
  have bx := (mem_erase.mp hb).2
  have ca := f.extra (iu ax) (fun h => bad ⟨a,ax,h⟩)
  have cb := f.extra (iu bx) (fun h => bad ⟨b,bx,h⟩)
  let J := (region E S a \ U) ∪ (region E S b \ U)
  have cj : 4 ≤ J.card := by
    unfold J
    rw [card_union_of_disjoint (Disjoint.mono sdiff_subset sdiff_subset (f.dis (iu ax) (iu bx) ab))]
    omega
  have ji : Disjoint (I.erase x) J := disjoint_left.mpr (by
    intro w hw hj
    have wu := iu (mem_erase.mp hw).2
    rcases mem_union.mp hj with h|h <;> exact (mem_sdiff.mp h).2 wu)
  have dj : Disjoint T J := disjoint_left.mpr (by
    intro w hw hj
    rcases mem_union.mp hj with h|h
    · exact disjoint_left.mp (outside a ax) hw (mem_sdiff.mp h).1
    exact disjoint_left.mp (outside b bx) hw (mem_sdiff.mp h).1)
  have ti : Disjoint T (I.erase x) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_erase.mp h').2).2 h
  have sep : Disjoint (I.erase x ∪ J) T := disjoint_left.mpr (by
    intro w hw ht
    rcases mem_union.mp hw with h|h
    · exact disjoint_left.mp ti ht h
    exact disjoint_left.mp dj ht h)
  have pc : m ≤ (I.erase x ∪ J).card := by rw [card_union_of_disjoint ji]; omega
  have jp : J ⊆ nb E S x :=
    union_subset (Subset.trans sdiff_subset (redTo a ha)) (Subset.trans sdiff_subset (redTo b hb))
  have ip : I.erase x ⊆ nb E S x := fun v h => redTo v h (in_region (f.us (iu (mem_erase.mp h).2)))
  have cross (v) (vs : v ∈ S) (vt : v ∉ T) (w) (hw : w ∈ T) : E v w := by
    apply f.sym
    exact outgoing (ts hw) vs (fun h => vt (close_region f.sym hz w hw h))
  have tn : T ⊆ nb E S x := fun w h =>
    mem_nb.mpr ⟨ts h,cross x (f.us (iu hx)) (mem_sdiff.mp hx).2 w h⟩
  have pn := union_subset ip jp
  exact red ⟨x,f.us (iu hx),complete_match pn tn sep pc large
    (fun v h => cross v (mem_nb.mp (pn h)).1 (disjoint_left.mp sep h))⟩

end Free
#print axioms Free.one_single
end Fan.Deep
