import TwoHub

/-! A 13-vertex graph with no red 3-fan and no blue six-edge matching
    contains a blue 9-clique. The proof uses only short augmenting paths. -/
namespace Fan
open Finset LocalDegree
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s U T : Finset V} {f : V → V} {n : ℕ} {x y z p q r i j k : V}

namespace ShortPath

def Paired (E : V → V → Prop) (T : Finset V) (f : V → V) : Prop :=
  ∀ x ∈ T, f x ∈ T ∧ f (f x) = x ∧ co E x (f x)

theorem del2 (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) :
    (T \ {x,y}).card + 2 = T.card := by
  have sub : ({x,y} : Finset V) ⊆ T := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    grind
  have h := card_sdiff_add_card_eq_card sub
  simpa [hxy] using h

theorem make_pairs (hs : Sym E) (h : Mat (co E) T n) (hc : T.card = 2*n) :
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
      exact ⟨hb,rfl,e⟩
    by_cases hxb : x = b
    · subst x
      rw [fb,fa]
      exact ⟨ha,rfl,ne.symm,fun e' => e.2 (hs e')⟩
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

theorem read_pairs (h : Paired E T f) (hc : T.card = 2*n) : Mat (co E) T n := by
  induction n generalizing T with
  | zero => exact True.intro
  | succ m ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨fa,_,e⟩ := h a ha
    have c := del2 ha fa e.1
    exact ⟨a,ha,f a,fa,e.1,e,ih (delete_pair h ha) (by omega)⟩

structure Board (E : V → V → Prop) (s U T : Finset V) (f : V → V) : Prop where
  sym : Sym E
  irr : Irr E
  red : ¬ Has E s 3
  blue : ¬ Mat (co E) s 6
  us : U ⊆ s
  ts : T ⊆ s
  nu : U.card = 3
  nt : T.card = 10
  dis : Disjoint U T
  tri : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → E i j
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

/- A single matched edge cannot be split into two blue edges to different
   anchors. Hence missing an anchor forces its mate red to the other two. -/
theorem partner (hx : x ∈ T) (hi : i ∈ U) (hj : j ∈ U) (d : i ≠ j)
    (m : ¬ E x i) : E (f x) j := by
  by_contra mf
  have p := B.mate hx
  have dx := B.diff hx
  have cx := del2 hx p dx
  have size := B.nt
  have one := read_pairs (n := 4) (delete_pair B.pairing hx) (by omega)
  have io := B.off hi
  have jo := B.off hj
  have js := B.us hj
  have ps := B.ts p
  apply B.blue
  refine ⟨x,B.ts hx,i,B.us hi,B.sep hx hi,⟨B.sep hx hi,m⟩,
          f x,?_,j,?_,B.sep p hj,⟨B.sep p hj,mf⟩,shrink one ?_⟩
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · intro t ht
    have ts := B.ts (mem_sdiff.mp ht).1
    simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
    grind

/- Missing different anchors on two distinct matched pairs forces a red
   edge between the mates. Otherwise a path with five edges augments. -/
theorem cross (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ U) (hj : j ∈ U)
    (xy : x ≠ y) (ij : i ≠ j) (mx : ¬ E x i) (my : ¬ E y j) : E (f x) (f y) := by
  by_contra bad
  have np : y ≠ f x := fun h => my (h.symm ▸ B.partner hx hi hj ij mx)
  have nq : x ≠ f y := fun h => mx (h.symm ▸ B.partner hy hj hi ij.symm my)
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
  have two := read_pairs (n := 3) (delete_pair h1 hy') (by omega)
  have io := B.off hi
  have jo := B.off hj
  have js := B.us hj
  have ys := B.ts hy
  have ps := B.ts px
  have qs := B.ts py
  apply B.blue
  refine ⟨x,B.ts hx,i,B.us hi,B.sep hx hi,⟨B.sep hx hi,mx⟩,
          y,?_,j,?_,B.sep hy hj,⟨B.sep hy hj,my⟩,
          f x,?_,f y,?_,pq,⟨pq,bad⟩,shrink two ?_⟩
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · intro t ht
    have ts := B.ts (mem_sdiff.mp (mem_sdiff.mp ht).1).1
    simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
    grind

/- Choose the remaining anchor among three. -/
theorem rest (i j : V) : ∃ k ∈ U, k ≠ i ∧ k ≠ j := by
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (s := {i,j}) (t := U) (lt_of_le_of_lt card_le_two (by rw [B.nu]; decide))
  simp only [mem_insert,mem_singleton] at nz
  exact ⟨z,hz,by grind⟩

theorem pick_extra (x y z w : V) :
    ∃ r ∈ T, r ≠ x ∧ r ≠ y ∧ r ≠ z ∧ r ≠ w := by
  obtain ⟨v,hv,nv⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x,y,z,w}) (t := T) (lt_of_le_of_lt card_le_four (by rw [B.nt]; decide))
  simp only [mem_insert,mem_singleton] at nv
  exact ⟨v,hv,by grind⟩

end Board

def Full (E : V → V → Prop) (U : Finset V) (x : V) : Prop := ∀ i ∈ U, E x i
def Broad (E : V → V → Prop) (U : Finset V) (x : V) : Prop :=
  ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ ¬ E x i ∧ ¬ E x j

def Narrow (E : V → V → Prop) (U : Finset V) (x i : V) : Prop :=
  ¬ E x i ∧ ∀ j ∈ U, j ≠ i → E x j

def Goal (E : V → V → Prop) (s : Finset V) : Prop :=
  ∃ t ⊆ s, 9 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b

namespace Board
variable (B : Board E s U T f)
include B

theorem broad_full (hx : x ∈ T) (wx : Broad E U x) : Full E U (f x) := by
  obtain ⟨i,hi,j,hj,ij,mi,mj⟩ := wx
  intro k hk
  by_cases e : i = k
  · exact B.partner hx hj hk (by grind) mj
  exact B.partner hx hi hk e mi

theorem broad_join (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y)
    (wx : Broad E U x) (hk : k ∈ U) (m : ¬ E y k) : E (f x) (f y) := by
  obtain ⟨i,hi,j,hj,ij,mi,mj⟩ := wx
  by_cases e : i = k
  · exact B.cross hx hy hj hk xy (by grind) mj m
  exact B.cross hx hy hi hk xy e mi m

/- A matched bridge pq and two further vertices x,y can be used with
   the two noncentral anchors to obtain three leaves of a fan at k. -/
theorem fan (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hp : p ∈ T) (hq : q ∈ T) (hx : x ∈ T) (hy : y ∈ T)
    (xp : x ≠ p) (xq : x ≠ q) (yp : y ≠ p) (yq : y ≠ q) (xy : x ≠ y)
    (pq : E p q) (pk : E p k) (qk : E q k)
    (xi : E x i) (xk : E x k) (yj : E y j) (yk : E y k) : False := by
  have np : p ∈ nb E s k := mem_nb.mpr ⟨B.ts hp,B.sym pk⟩
  have nq : q ∈ nb E s k := mem_nb.mpr ⟨B.ts hq,B.sym qk⟩
  have nx : x ∈ nb E s k := mem_nb.mpr ⟨B.ts hx,B.sym xk⟩
  have ny : y ∈ nb E s k := mem_nb.mpr ⟨B.ts hy,B.sym yk⟩
  have ni : i ∈ nb E s k := mem_nb.mpr ⟨B.us hi,B.tri k hk i hi ik.symm⟩
  have nj : j ∈ nb E s k := mem_nb.mpr ⟨B.us hj,B.tri k hk j hj jk.symm⟩
  have npq : p ≠ q := fun h => B.irr _ (h ▸ pq)
  have io := B.off hi
  have jo := B.off hj
  apply B.red
  refine ⟨k,B.us hk,p,np,q,nq,npq,pq,x,?_,i,?_,B.sep hx hi,xi,y,?_,j,?_,B.sep hy hj,yj,True.intro⟩ <;>
    simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind

theorem narrow_unique (hx : x ∈ T) (hy : y ∈ T)
    (hi : i ∈ U) (hj : j ∈ U) (nx : Narrow E U x i) (ny : Narrow E U y j) : i = j := by
  by_contra ij
  obtain ⟨k,hk,ki,kj⟩ := B.rest i j
  have xy : x ≠ y := fun e => nx.1 (e.symm ▸ ny.2 i hi ij)
  have py := B.partner hx hi hj ij nx.1
  have qx := B.partner hy hj hi (Ne.symm ij) ny.1
  have xp := B.diff hx
  have yq := B.diff hy
  have yp : y ≠ f x := fun e => ny.1 (e.symm ▸ py)
  have xq : x ≠ f y := fun e => nx.1 (e.symm ▸ qx)
  exact B.fan hj hi hk (Ne.symm ij) kj.symm ki.symm (B.mate hx) (B.mate hy) hx hy
    xp xq yp yq xy (B.cross hx hy hi hj xy ij nx.1 ny.1)
    (B.partner hx hi hk ki.symm nx.1) (B.partner hy hj hk kj.symm ny.1)
    (nx.2 j hj (Ne.symm ij)) (nx.2 k hk ki) (ny.2 i hi ij) (ny.2 k hk kj)

/- If x misses two anchors and y misses just i, no vertex outside these
   pairs can be red to i and another anchor k. -/
theorem block (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ U)
    (xy : x ≠ y) (wx : Broad E U x) (ny : Narrow E U y i)
    (hz : z ∈ T) (zp : z ≠ f x) (zq : z ≠ f y) (zy : z ≠ y)
    (zi : E z i) (hk : k ∈ U) (ki : k ≠ i) (zk : E z k) : False := by
  obtain ⟨j,hj,ji,jk⟩ := B.rest i k
  have full := B.broad_full hx wx
  have yp : y ≠ f x := fun e => ny.1 (e.symm ▸ full i hi)
  exact B.fan hi hj hk ji.symm ki.symm jk (B.mate hx) (B.mate hy) hz hy
    zp zq yp (B.diff hy) zy (B.broad_join hx hy xy wx hi ny.1)
    (full k hk) (B.partner hy hi hk ki.symm ny.1)
    zi zk (ny.2 j hj ji) (ny.2 k hk ki)

theorem outside_miss (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ U)
    (xy : x ≠ y) (wx : Broad E U x) (ny : Narrow E U y i)
    (hz : z ∈ T) (zx : z ≠ x) (zp : z ≠ f x) (zy : z ≠ y) (zq : z ≠ f y) : ¬ E z i := by
  intro zi
  obtain ⟨k,hk,ki,_⟩ := B.rest i i
  obtain ⟨j,hj,ji,jk⟩ := B.rest i k
  have b (l : V) (hl : l ∈ U) (li : l ≠ i) : ¬ E z l :=
    fun h => B.block hx hy hi xy wx ny hz zp zq zy zi hl li h
  have wz : Broad E U z := ⟨j,hj,k,hk,jk,b j hj ji,b k hk ki⟩
  have rz := B.broad_full hz wz
  have iv := B.invol hz
  have fq : f z ≠ y := fun h => zq (by grind)
  exact B.block hx hy hi xy wx ny (B.mate hz) (B.clean hz hx zx) (B.clean hz hy zy)
    fq (rz i hi) hk ki (rz k hk)

theorem outside_narrow (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ U)
    (xy : x ≠ y) (wx : Broad E U x) (ny : Narrow E U y i)
    (hz : z ∈ T) (zx : z ≠ x) (zp : z ≠ f x) (zy : z ≠ y) (zq : z ≠ f y) :
    Narrow E U z i := by
  have i1 := B.invol hz
  have i2 := B.invol hx
  have i3 := B.invol hy
  have m := B.outside_miss hx hy hi xy wx ny hz zx zp zy zq
  have mf := B.outside_miss hx hy hi xy wx ny (B.mate hz)
    (by grind) (B.clean hz hx zx) (by grind) (B.clean hz hy zy)
  refine ⟨m, ?_⟩
  intro j hj ji
  have e := B.partner (B.mate hz) hi hj ji.symm mf
  rwa [i1] at e

/- A third pair allows reapplying the preceding argument also to the
   original narrow pair. Thus every other vertex outside the broad pair
   misses exactly i. -/
theorem all_narrow (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ U)
    (xy : x ≠ y) (wx : Broad E U x) (ny : Narrow E U y i)
    (hz : z ∈ T) (zx : z ≠ x) (zp : z ≠ f x) : Narrow E U z i := by
  obtain ⟨r,hr,rx,rp,ry,rq⟩ := B.pick_extra x (f x) y (f y)
  have nr := B.outside_narrow hx hy hi xy wx ny hr rx rp ry rq
  by_cases zy : z = y
  · exact zy.symm ▸ ny
  by_cases zq : z = f y
  · have iv := B.invol hy
    have i' := B.invol hr
    exact B.outside_narrow hx hr hi rx.symm wx nr hz zx zp (by grind) (by grind)
  exact B.outside_narrow hx hy hi xy wx ny hz zx zp zy zq

/- A set joined entirely to a triangle is independent. -/
theorem independent {W : Finset V} (sub : W ⊆ s) (big : 4 ≤ W.card)
    (js : j ∈ s) (ks : k ∈ s) (ps : p ∈ s) (jk : E j k) (jp : E j p)
    (ko : k ∉ W) (po : p ∉ W) (kp : k ≠ p)
    (hall : ∀ a ∈ W, E a j ∧ E a k ∧ E a p) :
    ∀ a ∈ W, ∀ b ∈ W, ¬ E a b := by
  intro a ha b hb edge
  obtain ⟨u,hu,nu⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b}) (t := W) (lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨v,hv,nv⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b,u}) (t := W) (lt_of_le_of_lt card_le_three (by omega))
  simp only [mem_insert,mem_singleton] at nu nv
  have aj : ∀ y ∈ W, y ∈ nb E s j :=
    fun y hy => mem_nb.mpr ⟨sub hy,B.sym (hall y hy).1⟩
  have nk := mem_nb.mpr (show k ∈ s ∧ E j k from ⟨ks,jk⟩)
  have np := mem_nb.mpr (show p ∈ s ∧ E j p from ⟨ps,jp⟩)
  have n1 := aj u hu
  have n2 := aj v hv
  have ab : a ≠ b := fun e => B.irr _ (e ▸ edge)
  apply B.red
  refine ⟨j,js,a,aj a ha,b,aj b hb,ab,edge,u,?_,k,?_,by grind,
    (hall u hu).2.1,v,?_,p,?_,by grind,(hall v hv).2.2,True.intro⟩ <;>
    simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind

theorem mixed (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ U)
    (xy : x ≠ y) (wx : Broad E U x) (ny : Narrow E U y i) : Goal E s := by
  obtain ⟨j,hj,ji,_⟩ := B.rest i i
  obtain ⟨k,hk,ki,kj⟩ := B.rest i j
  let W := T \ {x,f x}
  have sub : W ⊆ T := sdiff_subset
  have ws : W ⊆ s := Subset.trans sub B.ts
  have noI : i ∉ W := fun h => B.off hi (sub h)
  have noK : k ∉ W := fun h => B.off hk (sub h)
  have noP : f x ∉ W := by simp [W]
  have full := B.broad_full hx wx
  have np := B.mate hx
  have pnk := B.sep np hk
  have size : W.card = 8 := by
    have := del2 hx np (B.diff hx)
    rw [B.nt] at this
    unfold W
    omega
  have nw (a : V) (ha : a ∈ W) : Narrow E U a i := by
    simp only [W,mem_sdiff,mem_insert,mem_singleton] at ha
    exact B.all_narrow hx hy hi xy wx ny ha.1 (by grind) (by grind)
  have into (a : V) (ha : a ∈ W) : E a (f x) := by
    have at' := sub ha
    have fa : f a ∈ W := (delete_pair B.pairing hx a ha).1
    have hf : x ≠ f a := fun e => (show x ∉ W by simp [W]) (e.symm ▸ fa)
    have e := B.broad_join hx (sub fa) hf wx hi (nw _ fa).1
    rw [B.invol at'] at e
    exact B.sym e
  have ind := B.independent ws (by omega) (B.us hj) (B.us hk) (B.ts np)
    (B.tri j hj k hk kj.symm) (B.sym (full j hj)) noK noP pnk.symm
    (fun a ha => ⟨(nw a ha).2 j hj ji,(nw a ha).2 k hk ki,into a ha⟩)
  refine ⟨insert i W,insert_subset (B.us hi) ws,by rw [card_insert_of_notMem noI]; omega,?_⟩
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl | haW <;> rcases mem_insert.mp hb with rfl | hbW
  · exact B.irr _ e
  · exact (nw _ hbW).1 (B.sym e)
  · exact (nw _ haW).1 e
  · exact ind _ haW _ hbW e

/- With a narrow vertex and no broad one, the other two anchors are
   joined to every matched vertex. -/
theorem narrow_case (hy : y ∈ T) (hi : i ∈ U) (ny : Narrow E U y i) : Goal E s := by
  by_cases h : ∃ x ∈ T, Broad E U x
  · obtain ⟨x,hx,wx⟩ := h
    have xy : x ≠ y := by
      intro eq
      subst x
      obtain ⟨p,hp,q,hq,pq,mp,mq⟩ := wx
      by_cases pi : p = i
      · exact mq (ny.2 q hq (by grind))
      exact mp (ny.2 p hp pi)
    exact B.mixed hx hy hi xy wx ny
  have all (x : V) (hx : x ∈ T) (j : V) (hj : j ∈ U) (ji : j ≠ i) : E j x := by
    apply B.sym
    by_contra miss
    have nx : Narrow E U x j :=
      ⟨miss, fun k hk kj => Classical.byContradiction fun mk =>
        h ⟨x,hx,k,hk,j,hj,kj,mk,miss⟩⟩
    exact ji (B.narrow_unique hx hy hj hi nx ny)
  obtain ⟨j,hj,ji,_⟩ := B.rest i i
  obtain ⟨k,hk,ki,kj⟩ := B.rest i j
  exact two_hub B.sym B.irr B.red B.ts B.nt (B.us hi) (B.us hj) (B.us hk)
    (B.off hi) (B.off hj) (B.off hk) (B.tri i hi j hj ji.symm) (B.tri j hj k hk kj.symm)
    (B.tri k hk i hi ki) (fun a ha => ⟨all a ha j hj ji,all a ha k hk ki⟩)

/- In the absence of narrow vertices each matched pair has a full endpoint.
   We can obtain one outside any three specified pairs. -/
theorem spare (mode : ∀ a ∈ T, Full E U a ∨ Broad E U a)
    (_hx : x ∈ T) (_hy : y ∈ T) (_hz : z ∈ T) :
    ∃ a ∈ T, a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ Full E U a := by
  obtain ⟨u,hu,nu⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x,y,z,f x,f y,f z}) (t := T)
    (lt_of_le_of_lt card_le_six (by rw [B.nt]; decide))
  simp only [mem_insert, mem_singleton] at nu
  rcases mode u hu with full | w
  · exact ⟨u,hu,by grind,by grind,by grind,full⟩
  · have inv := B.invol hu
    exact ⟨f u,B.mate hu,by grind,by grind,by grind,B.broad_full hu w⟩

theorem no_two (mode : ∀ a ∈ T, Full E U a ∨ Broad E U a)
    (hx : x ∈ T) (hy : y ∈ T) (wx : Broad E U x) (wy : Broad E U y) : x = y := by
  by_contra xy
  have px := B.mate hx
  have qy := B.mate hy
  obtain ⟨a,ha,ap,aq,_,ra⟩ := B.spare mode px qy qy
  obtain ⟨b,hb,bp,bq,ba,rb⟩ := B.spare mode px qy ha
  have rp := B.broad_full hx wx
  have rq := B.broad_full hy wy
  obtain ⟨i,hi,j,hj,ij,mi,_⟩ := wy
  obtain ⟨k,hk,ki,kj⟩ := B.rest i j
  exact B.fan hi hj hk ij ki.symm kj.symm px qy ha hb ap aq bp bq ba.symm
    (B.broad_join hx hy xy wx hi mi) (rp k hk) (rq k hk)
    (ra i hi) (ra k hk) (rb j hj) (rb k hk)

theorem finish : Goal E s := by
  by_cases narrow : ∃ a ∈ T, ∃ b ∈ U, Narrow E U a b
  · obtain ⟨a,ha,b,hb,n⟩ := narrow
    exact B.narrow_case ha hb n
  have mode (a : V) (ha : a ∈ T) : Full E U a ∨ Broad E U a := by
    by_cases h : Broad E U a
    · exact .inr h
    left
    intro b hb
    by_contra miss
    exact narrow ⟨a,ha,b,hb,miss,fun c hc cb => Classical.byContradiction fun mc =>
      h ⟨c,hc,b,hb,cb,mc,miss⟩⟩
  have drop : ∃ x ∈ T, ∀ y ∈ T, y ≠ x → Full E U y := by
    by_cases one : ∃ x ∈ T, Broad E U x
    · obtain ⟨x,hx,wx⟩ := one
      exact ⟨x,hx,fun y hy yx => (mode y hy).resolve_right
        (fun wy => yx (B.no_two mode hy hx wy wx))⟩
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [B.nt]; decide)
      exact ⟨x,hx,fun y hy _ => (mode y hy).resolve_right (fun wy => one ⟨y,hy,wy⟩)⟩
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < U.card by rw [B.nu]; decide)
  obtain ⟨x,hx,all⟩ := drop
  have size : (T.erase x).card = 9 := by rw [card_erase_of_mem hx, B.nt]
  have sub : T.erase x ⊆ s := Subset.trans (erase_subset _ _) B.ts
  have nn (y : V) (hy : y ∈ U) : y ∉ T.erase x :=
    fun m => B.off hy (mem_erase.mp m).2
  refine ⟨T.erase x,sub,by omega,B.independent sub (by omega) (B.us ha) (B.us hb) (B.us hc)
    (B.tri a ha b hb ab) (B.tri a ha c hc ac) (nn b hb) (nn c hc) bc ?_⟩
  intro y hy
  obtain ⟨ne,ht⟩ := mem_erase.mp hy
  exact ⟨all y ht ne a ha, all y ht ne b hb, all y ht ne c hc⟩

end Board
end ShortPath

/-- There are at least nine mutually blue vertices in this local obstruction. -/
theorem thirteen (hs : Sym E) (hi : Irr E) (size : s.card = 13)
    (hr : ¬ Has E s 3) (hm : ¬ Mat (co E) s 6) :
    ∃ t ⊆ s, 9 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  have h5 : Mat (co E) s 5 := by
    by_contra bad
    exact hr (force_red hs hi (by decide) (by omega) bad)
  obtain ⟨U,hu,cu,m⟩ := unused h5
  have nu : U.card = 3 := by omega
  have nt : (s \ U).card = 10 := by rw [card_sdiff_of_subset hu]; omega
  obtain ⟨f,pairing⟩ := ShortPath.make_pairs hs m (by omega)
  have cl : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → E i j := fun _ h _ h' => red hu m hm h h'
  have dis : Disjoint U (s \ U) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have b : ShortPath.Board E s U (s \ U) f :=
    ⟨hs,hi,hr,hm,hu,sdiff_subset,nu,nt,dis,cl,pairing⟩
  exact b.finish

#print axioms thirteen
end Fan
