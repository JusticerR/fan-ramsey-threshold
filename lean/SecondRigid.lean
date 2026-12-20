import Thirteen
import SharpRigid
import AnchorCross

namespace Fan
open Finset LocalDegree Uniform
open ShortPath (Paired del2 read_pairs delete_pair make_pairs Broad Narrow Full)
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s U T : Finset V} {f : V → V} {n d : ℕ} {x y z p q r i j k : V}
namespace SecondPath
variable {A W : Finset V}

theorem three_hubs (_hs : Sym E) (hi : Irr E) (hr : ¬ Has E s (d+3))
    (sa : A ⊆ s) (sw : W ⊆ s) (ca : A.card = d+2) (cw : d+5 ≤ W.card)
    (sep : Disjoint A W) (cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → E x y)
    (all : ∀ x ∈ A, ∀ y ∈ W, E x y) :
    ∃ t ⊆ s, W.card-2 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  by_cases h : ∃ x ∈ W, ∃ y ∈ W, E x y
  · obtain ⟨x,hx,y,hy,exy⟩ := h
    refine ⟨W \ {x,y},Subset.trans sdiff_subset sw,?_,?_⟩
    · have p := le_card_sdiff ({x,y} : Finset V) W
      have q : ({x,y} : Finset V).card ≤ 2 := card_le_two
      omega
    · intro a ha b hb ab
      have xy : x ≠ y := by intro e; subst y; exact hi x exy
      have ne : a ≠ b := by intro e; subst b; exact hi a ab
      have mw : Mat E W 2 := ⟨x,hx,y,hy,xy,exy,a,ha,b,hb,ne,ab,True.intro⟩
      have f := anchor_bound (k := 2) sa sw (by omega) (by omega) sep cl all mw
      rw [show A.card-1+2 = d+3 by omega] at f
      exact hr f
  · exact ⟨W,sw,by omega,fun a ha b hb ab => h ⟨a,ha,b,hb,ab⟩⟩

theorem four_hubs (_hs : Sym E) (hi : Irr E) (hr : ¬ Has E s (d+3))
    (sa : A ⊆ s) (sw : W ⊆ s) (ca : A.card = d+3) (cw : d+5 ≤ W.card)
    (sep : Disjoint A W) (cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → E x y)
    (all : ∀ x ∈ A, ∀ y ∈ W, E x y) :
    ∀ a ∈ W, ∀ b ∈ W, ¬ E a b := by
  intro a ha b hb ab
  have ne : a ≠ b := by intro e; subst b; exact hi a ab
  have mw : Mat E W 1 := ⟨a,ha,b,hb,ne,ab,True.intro⟩
  have f := anchor_bound (k := 1) sa sw (by omega) (by omega) sep cl all mw
  rw [show A.card-1+1 = d+3 by omega] at f
  exact hr f



def Goal (E : V → V → Prop) (s : Finset V) (n : ℕ) : Prop :=
  ∃ t ⊆ s, 2*(n+3)-3 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b

structure Board (E : V → V → Prop) (s U T : Finset V) (f : V → V) (n d : ℕ) : Prop where
  sym : Sym E
  irr : Irr E
  red : ¬ Has E s (d+3)
  blue : ¬ Mat (co E) s (n+3)
  us : U ⊆ s
  ts : T ⊆ s
  nu : U.card = d+3
  nt : T.card = 2*(n+2)
  big : d+2 ≤ n
  dis : Disjoint U T
  tri : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → E i j
  pairing : Paired E T f
  rich : ∃ R ⊆ T, d+4 ≤ R.card ∧ ∀ a ∈ R, ∃ i ∈ U, MissAt E U a i

namespace Board
variable (B : Board E s U T f n d)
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
  have one := read_pairs (n := n+1) (delete_pair B.pairing hx) (by omega)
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
  have two := read_pairs (n := n) (delete_pair h1 hy') (by omega)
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
    (s := {i,j}) (t := U) (lt_of_le_of_lt card_le_two (by rw [B.nu]; omega))
  simp only [mem_insert,mem_singleton] at nz
  exact ⟨z,hz,by grind⟩

theorem pick_extra (x y z w : V) :
    ∃ r ∈ T, r ≠ x ∧ r ≠ y ∧ r ≠ z ∧ r ≠ w := by
  obtain ⟨v,hv,nv⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x,y,z,w}) (t := T) (lt_of_le_of_lt card_le_four (by have := B.big; rw [B.nt]; omega))
  simp only [mem_insert,mem_singleton] at nv
  exact ⟨v,hv,by grind⟩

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

/- Greedily match every vertex of W to an anchor it sees. Save the two
   vertices p,q with distinct exceptions for the end. Their two remaining
   choices can always be paired in one of the two possible orders. -/
omit B in
private theorem fill {A W : Finset V} {m : ℕ} {w : V} (sa : A ⊆ s) (sw : W ⊆ s) (sep : Disjoint A W)
    (ac : m + 2 ≤ A.card) (wc : W.card = m)
    (rich : ∀ x ∈ W, ∃ v, MissAt E A x v)
    (ps : p ∈ s) (qs : q ∈ s) (pa : p ∉ A) (qa : q ∉ A)
    (pw : p ∉ W) (qw : q ∉ W) (pq : p ≠ q)
    (rp : MissAt E A p z) (rq : MissAt E A q w) (zw : z ≠ w) :
    Mat E s (m+2) := by
  induction m generalizing A W s with
  | zero =>
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have as' := sa ha
    have bs := sa hb
    by_cases good : a ≠ z ∧ b ≠ w
    · refine ⟨p,ps,a,as',by grind,rp a ha good.1,
        q,?_,b,?_,by grind,rq b hb good.2,True.intro⟩ <;>
        simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
    · refine ⟨p,ps,b,bs,by grind,rp b hb (by grind),
        q,?_,a,?_,by grind,rq a ha (by grind),True.intro⟩ <;>
        simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
  | succ m ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
    obtain ⟨v,hv⟩ := rich x hx
    obtain ⟨y,hy,yv⟩ := exists_mem_ne (show 1 < A.card by omega) v
    have ny := disjoint_left.mp sep hy
    have nx := disjoint_right.mp sep hx
    rw [Mat]
    refine ⟨x,sw hx,y,sa hy,by grind,hv y hy yv,?_⟩
    apply ih (A := A.erase y) (W := W.erase x)
    · intro a ha
      obtain ⟨ay,aa⟩ := mem_erase.mp ha
      exact mem_sdiff.mpr ⟨sa aa,by simp only [mem_insert,mem_singleton]; grind⟩
    · intro a ha
      obtain ⟨ax,aw⟩ := mem_erase.mp ha
      exact mem_sdiff.mpr ⟨sw aw,by simp only [mem_insert,mem_singleton]; grind⟩
    · exact Disjoint.mono (erase_subset _ _) (erase_subset _ _) sep
    · rw [card_erase_of_mem hy]; omega
    · rw [card_erase_of_mem hx]; omega
    · intro r hr
      obtain ⟨u,hu⟩ := rich r (mem_erase.mp hr).2
      exact ⟨u,fun i hi => hu i (mem_erase.mp hi).2⟩
    · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    · exact fun h => pa (mem_erase.mp h).2
    · exact fun h => qa (mem_erase.mp h).2
    · exact fun h => pw (mem_erase.mp h).2
    · exact fun h => qw (mem_erase.mp h).2
    · exact fun i hi => rp i (mem_erase.mp hi).2
    · exact fun i hi => rq i (mem_erase.mp hi).2


theorem bridge (hp : p ∈ T) (hq : q ∈ T) (hx : x ∈ T) (hy : y ∈ T)
    (xp : x ≠ p) (xq : x ≠ q) (yp : y ≠ p) (yq : y ≠ q) (xy : x ≠ y)
    (pq : E p q) (ij : i ≠ j) (rx : MissAt E U x i) (ry : MissAt E U y j)
    (rp : ∀ c ∈ U, c ≠ i → c ≠ j → E p c)
    (rq : ∀ c ∈ U, c ≠ i → c ≠ j → E q c) : False := by
  obtain ⟨R,sr,cr,rr⟩ := B.rich
  classical
  have enough : d ≤ (R \ {p,q,x,y}).card := by
    have h := le_card_sdiff ({p,q,x,y} : Finset V) R
    have j : ({p,q,x,y} : Finset V).card ≤ 4 := card_le_four
    omega
  obtain ⟨S,sr',sc⟩ := exists_subset_card_eq enough
  have inR : S ⊆ R := fun _ h => (mem_sdiff.mp (sr' h)).1
  let g := fun a => if ha : a ∈ R then Classical.choose (rr a ha) else a
  have gg (a : V) (ha : a ∈ S) : MissAt E U a (g a) := by
    simp only [g,dite_eq_left (inR ha)]
    exact (Classical.choose_spec (rr a (inR ha))).2
  have small : (insert i (insert j (S.image g))).card < U.card := by
    have one := card_insert_le i (insert j (S.image g))
    have two := card_insert_le j (S.image g)
    have three := card_image_le (s := S) (f := g)
    rw [B.nu]
    omega
  obtain ⟨c,hc,nc⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,not_or] at nc
  have out (a : V) (ha : a ∈ T) (ap : a ≠ p) (aq : a ≠ q) (ra : E a c) :
      a ∈ nb E s c \ {p,q} := mem_sdiff.mpr ⟨mem_nb.mpr ⟨B.ts ha,B.sym ra⟩,by simp [ap,aq]⟩
  have sa : U.erase c ⊆ nb E s c \ {p,q} := by
    intro a ha
    obtain ⟨ac,au⟩ := mem_erase.mp ha
    exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨B.us au,B.tri c hc a au ac.symm⟩,
      by simp [(B.sep hp au).symm,(B.sep hq au).symm]⟩
  have sw : S ⊆ nb E s c \ {p,q} := by
    intro a ha
    have neq := (mem_sdiff.mp (sr' ha)).2
    simp only [mem_insert,mem_singleton,not_or] at neq
    exact out a (sr (inR ha)) neq.1 neq.2.1
      (gg a ha c hc (fun eq => nc.2.2 (mem_image.mpr ⟨a,ha,eq.symm⟩)))
  have no (a : V) (ha : a ∈ T) : a ∉ U.erase c :=
    fun e => B.off (mem_erase.mp e).2 ha
  have dis : Disjoint (U.erase c) S :=
    disjoint_left.mpr fun _ ha h => no _ (sr (inR h)) ha
  have nxs : x ∉ S := fun h => (mem_sdiff.mp (sr' h)).2 (by simp)
  have nys : y ∉ S := fun h => (mem_sdiff.mp (sr' h)).2 (by simp)
  apply B.red
  refine ⟨c, B.us hc, p, mem_nb.mpr ⟨B.ts hp,B.sym (rp c hc nc.1 nc.2.1)⟩,
    q,mem_nb.mpr ⟨B.ts hq,B.sym (rq c hc nc.1 nc.2.1)⟩,fun h => B.irr _ (h ▸ pq),pq,?_⟩
  exact fill (m := d) sa sw dis (by rw [card_erase_of_mem hc,B.nu];omega) sc
    (fun u hu => ⟨g u,fun a ha => gg u hu a (mem_erase.mp ha).2⟩)
    (out x hx xp xq (rx c hc nc.1)) (out y hy yp yq (ry c hc nc.2.1))
    (no x hx) (no y hy) nxs nys xy
    (fun a ha => rx a (mem_erase.mp ha).2) (fun a ha => ry a (mem_erase.mp ha).2) ij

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
  exact B.bridge (B.mate hx) (B.mate hy) hx hy xp xq yp yq xy
    (B.cross hx hy hi hj xy ij nx.1 ny.1) ij nx.2 ny.2
    (fun c hc ci _ => B.partner hx hi hc ci.symm nx.1)
    (fun c hc _ cj => B.partner hy hj hc cj.symm ny.1)

theorem block (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ U)
    (xy : x ≠ y) (wx : Broad E U x) (ny : Narrow E U y i)
    (hz : z ∈ T) (zp : z ≠ f x) (zq : z ≠ f y) (zy : z ≠ y)
    (ji : j ≠ i) (r : MissAt E U z j) : False := by
  have full := B.broad_full hx wx
  have yp : y ≠ f x := fun e => ny.1 (e.symm ▸ full i hi)
  exact B.bridge (B.mate hx) (B.mate hy) hz hy zp zq yp (B.diff hy) zy
    (B.broad_join hx hy xy wx hi ny.1) ji r ny.2
    (fun c hc _ _ => full c hc) (fun c hc _ ci => B.partner hy hi hc ci.symm ny.1)

theorem outside_miss (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ U)
    (xy : x ≠ y) (wx : Broad E U x) (ny : Narrow E U y i)
    (hz : z ∈ T) (zx : z ≠ x) (zp : z ≠ f x) (zy : z ≠ y) (zq : z ≠ f y) : ¬ E z i := by
  intro zi
  obtain ⟨k,hk,ki,_⟩ := B.rest i i
  by_cases broad : Broad E U z
  · have rz := B.broad_full hz broad
    have iv := B.invol hz
    have fq : f z ≠ y := fun h => zq (by grind)
    exact B.block hx hy hi xy wx ny (B.mate hz) (B.clean hz hx zx) (B.clean hz hy zy)
      fq ki (fun c hc _ => rz c hc)
  by_cases miss : ∃ j ∈ U, ¬ E z j
  · obtain ⟨j,hj,mj⟩ := miss
    have ji : j ≠ i := fun e => mj (e.symm ▸ zi)
    exact B.block hx hy hi xy wx ny hz zp zq zy ji
      (fun c hc cj => Classical.byContradiction fun mc => broad ⟨c,hc,j,hj,cj,mc,mj⟩)
  exact B.block hx hy hi xy wx ny hz zp zq zy ki
    (fun c hc _ => Classical.byContradiction fun mc => miss ⟨c,hc,mc⟩)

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

theorem mixed (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ U)
    (xy : x ≠ y) (wx : Broad E U x) (ny : Narrow E U y i) : Goal E s n := by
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
  have size : W.card = 2*(n+2)-2 := by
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
  let A := insert (f x) (U.erase i)
  have au : U.erase i ⊆ U := erase_subset _ _
  have pu : f x ∉ U.erase i := fun h => B.off (au h) np
  have as' : A ⊆ s := insert_subset (B.ts np) (Subset.trans au B.us)
  have ca : A.card = d+3 := by
    unfold A
    rw [card_insert_of_notMem pu,card_erase_of_mem hi,B.nu]; omega
  have sep : Disjoint A W := by
    apply disjoint_left.mpr
    intro z ha hw
    rcases mem_insert.mp ha with rfl | hm
    · exact noP hw
    · exact B.off (au hm) (sub hw)
  have cl (a) (ha : a ∈ A) (b) (hb : b ∈ A) (d : a ≠ b) : E a b := by
    rcases mem_insert.mp ha with e | ea <;> rcases mem_insert.mp hb with e' | eb
    · exact (d (e.trans e'.symm)).elim
    · exact e.symm ▸ full b (au eb)
    · exact e'.symm ▸ B.sym (full a (au ea))
    · exact B.tri a (au ea) b (au eb) d
  have all (a) (ha : a ∈ A) (b) (hb : b ∈ W) : E a b := by
    rcases mem_insert.mp ha with e | ea
    · exact e.symm ▸ B.sym (into b hb)
    · exact B.sym ((nw b hb).2 a (au ea) (mem_erase.mp ea).1)
  have big := B.big
  have ind := four_hubs B.sym B.irr B.red as' ws ca (by omega) sep cl all
  refine ⟨insert i W,insert_subset (B.us hi) ws,by rw [card_insert_of_notMem noI]; omega,?_⟩
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl | haW <;> rcases mem_insert.mp hb with rfl | hbW
  · exact B.irr _ e
  · exact (nw _ hbW).1 (B.sym e)
  · exact (nw _ haW).1 e
  · exact ind _ haW _ hbW e

/- With a narrow vertex and no broad one, the other two anchors are
   joined to every matched vertex. -/
theorem narrow_case (hy : y ∈ T) (hi : i ∈ U) (ny : Narrow E U y i) : Goal E s n := by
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
  let A := U.erase i
  let W := insert i T
  have as' : A ⊆ s := Subset.trans (erase_subset _ _) B.us
  have ws : W ⊆ s := insert_subset (B.us hi) B.ts
  have ca : A.card = d+2 := by unfold A; rw [card_erase_of_mem hi,B.nu]; omega
  have cw : W.card = 2*(n+2)+1 := by unfold W; rw [card_insert_of_notMem (B.off hi),B.nt]
  have sep : Disjoint A W := by
    apply disjoint_left.mpr
    intro z ha hw
    obtain ⟨zi,zu⟩ := mem_erase.mp ha
    exact (mem_insert.mp hw).elim zi (B.off zu)
  have cl (a) (ha : a ∈ A) (b) (hb : b ∈ A) : a ≠ b → E a b :=
    B.tri a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
  have fill' (a) (ha : a ∈ A) (b) (hb : b ∈ W) : E a b := by
    obtain ⟨ai,au⟩ := mem_erase.mp ha
    rcases mem_insert.mp hb with e | h
    · exact e.symm ▸ B.tri a au i hi ai
    · exact all b h a au ai
  have big := B.big
  obtain ⟨t,hs,ht,st⟩ := three_hubs B.sym B.irr B.red as' ws ca (by omega) sep cl fill'
  exact ⟨t,hs,by omega,st⟩

theorem spare (mode : ∀ a ∈ T, Full E U a ∨ Broad E U a)
    (_hx : x ∈ T) (_hy : y ∈ T) (_hz : z ∈ T) :
    ∃ a ∈ T, a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ Full E U a := by
  obtain ⟨u,hu,nu⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x,y,z,f x,f y,f z}) (t := T)
    (lt_of_le_of_lt card_le_six (by have := B.big; rw [B.nt]; omega))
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
  exact B.bridge px qy ha hb ap aq bp bq ba.symm (B.broad_join hx hy xy wx hi mi) ij
    (fun c hc _ => ra c hc) (fun c hc _ => rb c hc)
    (fun c hc _ _ => rp c hc) (fun c hc _ _ => rq c hc)

theorem finish : Goal E s n := by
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
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by have := B.big; rw [B.nt]; omega)
      exact ⟨x,hx,fun y hy _ => (mode y hy).resolve_right (fun wy => one ⟨y,hy,wy⟩)⟩
  obtain ⟨x,hx,all⟩ := drop
  have size := card_erase_of_mem hx
  rw [B.nt] at size
  have sub : T.erase x ⊆ s := Subset.trans (erase_subset _ _) B.ts
  have sep : Disjoint U (T.erase x) := Disjoint.mono_right (erase_subset _ _) B.dis
  have big := B.big
  refine ⟨T.erase x,sub,by omega,four_hubs B.sym B.irr B.red B.us sub B.nu
      (by omega) sep B.tri ?_⟩
  intro a ha y hy
  obtain ⟨ne,ht⟩ := mem_erase.mp hy
  exact B.sym (all y ht ne a ha)

end Board
end SecondPath

/-- Two below the fan versus matching upper bound, there is a blue clique of order 2n−3. -/
theorem second_rigid {m : ℕ} (hs : Sym E) (hi : Irr E) (hm : 3 ≤ m) (hn : m+2 ≤ n)
    (hc : s.card = 2*n+m-2) (hr : ¬ Has E s m) (hb : ¬ Mat (co E) s n) :
    ∃ t ⊆ s, 2*n-3 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  obtain ⟨b,rfl⟩ : ∃ b, m = b+3 := ⟨m-3,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  have h5 : Mat (co E) s (k+2) := by
    by_contra bad
    exact hr (sharp_force hs (by omega) (by omega) (by omega) bad)
  obtain ⟨U,hu,cu,m⟩ := unused h5
  have nu : U.card = b+3 := by omega
  have nt : (s \ U).card = 2*(k+2) := by rw [card_sdiff_of_subset hu]; omega
  obtain ⟨f,pairing⟩ := make_pairs hs m (by omega)
  have cl : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → E i j := fun _ h _ h' => red hu m hb h h'
  have dis : Disjoint U (s \ U) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  obtain ⟨R,sr,cr,rr⟩ := selected hu (card_pos.mp (by omega)) m hb
  have b : SecondPath.Board E s U (s \ U) f k b :=
    ⟨hs,hi,hr,hb,hu,sdiff_subset,nu,nt,by omega,dis,cl,pairing,⟨R,sr,by omega,rr⟩⟩
  exact b.finish

#print axioms second_rigid
end Fan
