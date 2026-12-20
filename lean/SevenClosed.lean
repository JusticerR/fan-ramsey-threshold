import Balanced12
import Unbalanced

/-!
At the boundary n = 4*m - 7, a retained triangle would force
a common neighbourhood with enough vertices to build an m-matching.
The matching argument also treats the equality case at m = 6.
-/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t C T B : Finset V}
variable {x y z a b c d e : V} {m n : ℕ}
namespace FanSide.Boundary

private theorem lossPair (E : V → V → Prop) (s : Finset V) (x y z : V) :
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
        have := lossPair E s a b v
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


private theorem more (hi : Irr E) {k : ℕ} {G : Finset V} (sub : t ⊆ s) (large : k ≤ t.card)
    (gs : G ⊆ t) (gc : 2 ≤ G.card)
    (d : ∀ x ∈ t, k ≤ (nb E s x \ t).card + 2 ∨ 2*k ≤ (nb E s x).card+1)
    (good : ∀ x ∈ G, k ≤ (nb E s x \ t).card ∨ 2*k ≤ (nb E s x).card+1) :
    Mat E s k := by
  induction k generalizing t s with
  | zero => trivial
  | succ k ih =>
    by_cases done : ∀ x ∈ t, k+1 ≤ (nb E s x \ t).card ∨ 2*(k+1) ≤ (nb E s x).card+1
    · obtain ⟨U,ut,cu⟩ := exists_subset_card_eq large
      apply flexible hi (Subset.trans ut sub) cu
      intro x hx
      rcases done x (ut hx) with h|h
      · exact Or.inr (le_trans h (card_le_card (sdiff_subset_sdiff (Subset.refl _) ut)))
      exact Or.inl h
    push Not at done
    obtain ⟨a,ha,lo,sh⟩ := done
    have na : a ∉ G := by intro e; have := good a e; omega
    have pd := (d a ha).resolve_right (by omega)
    have cg : G ⊆ t.erase a := fun _ h => mem_erase.mpr ⟨by grind,gs h⟩
    have cs := card_erase_add_one ha
    by_cases low : k+1 ≤ 2
    · obtain ⟨U,ug,cu⟩ := exists_subset_card_eq (le_trans low gc)
      apply flexible hi (Subset.trans ug (Subset.trans gs sub)) cu
      intro x hx
      rcases good x (ug hx) with h|h
      · exact Or.inr (le_trans h (card_le_card (sdiff_subset_sdiff (Subset.refl _) (Subset.trans ug gs))))
      exact Or.inl h
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (nb E s a \ t).card by omega)
    obtain ⟨hb,nt⟩ := mem_sdiff.mp hb
    obtain ⟨hb,e⟩ := mem_nb.mp hb
    have ne : a ≠ b := by intro he; exact hi _ (he ▸ e)
    have price (v) : (nb E s v \ t).card ≤ (nb E (s \ {a,b}) v \ t.erase a).card + 1 := by
      have w : (nb E s v \ t) \ {b} ⊆ nb E (s \ {a,b}) v \ t.erase a := by
        intro z hz
        simp only [mem_sdiff,mem_nb,mem_insert,mem_singleton,mem_erase] at hz ⊢
        grind
      have v1 := card_le_card w
      have v2 := le_card_sdiff ({b} : Finset V) (nb E s v \ t)
      rw [card_singleton] at v2
      omega
    refine ⟨a,sub ha,b,hb,ne,e,ih ?_ (by omega) cg ?_ ?_⟩
    · intro v hv
      obtain ⟨va,hv⟩ := mem_erase.mp hv
      refine mem_sdiff.mpr ⟨sub hv,?_⟩
      simp only [mem_insert,mem_singleton]
      grind
    · intro v hv
      have := d v (mem_erase.mp hv).2
      have p := price v
      have h := lossPair E s a b v
      omega
    · intro v hv
      have := good v hv
      have p := price v
      have h := lossPair E s a b v
      omega


structure Dense (m : ℕ) (E : V → V → Prop) (s : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  large : 6 ≤ m
  red : ¬ Has E s m
  bound : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
    5*m + s.card ≤ (nb E s x).card + (nb E s y).card + (nb E s z).card + 6

namespace Dense
variable (g : Dense m E s)
include g

theorem spare (hx : x ∈ s) {k : ℕ} (eq : (hubs m E s x).card + k = m) :
    ¬ Mat E (keep m E s x) k := by
  intro mt
  obtain ⟨T,tk,ct,mt⟩ := Witness.pack mt
  have ts : T ⊆ nb E s x := fun _ h => (mem_sdiff.mp (tk h)).1
  have ht : hubs m E s x ⊆ nb E s x \ T := fun _ h =>
    mem_sdiff.mpr ⟨hub_sub m E s x h,fun r => (mem_sdiff.mp (tk r)).2 h⟩
  have mat := marked g.irr ht rfl (by
    intro v hv
    have h := (mem_filter.mp hv).2
    have q := outside_count E (nb E s x) T v
    have c := card_le_card (nb_sub E T v)
    omega)
  apply g.red
  refine ⟨x,hx,?_⟩
  rw [← eq]
  exact Witness.join mt mat ts sdiff_subset (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)


/-- Count intersections of the three neighbourhoods, assigning the
triple intersection entirely to the y side. -/
theorem union_bound (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hc : C = nb E s x ∩ nb E s y) :
    5*m ≤ C.card + (nb E (nb E s x) z \ C).card + (nb E (nb E s y) z).card + 6 := by
  have tot := g.bound x hx y hy z hz
  have eq := card_union_add_card_inter (nb E s x) (nb E s y)
  rw [← hc] at eq
  have p := inter_est (union_subset (nb_sub E s x) (nb_sub E s y)) (nb_sub E s z)
  have cover : (nb E s x ∪ nb E s y) ∩ nb E s z ⊆
      (nb E (nb E s x) z \ C) ∪ nb E (nb E s y) z := by
    intro i hi
    simp only [hc,codeg,mem_inter,mem_sdiff,mem_union] at hi ⊢
    grind
  have up := le_trans (card_le_card cover) (card_union_le _ _)
  omega

theorem exterior (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ keep m E s y)
    (hc : C = nb E s x ∩ nb E s y) :
    3*m ≤ C.card + (nb E (nb E s x) z \ C).card + 4 := by
  have h := g.union_bound hx hy (sub m E s y hz) hc
  have a := (kept.mp hz).2.2
  rw [← codeg] at a
  omega

/-- A large common neighbourhood has very few discarded points.
Match retained points out of C while leaving y free, then match y into C. -/
theorem candidates (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (hz : z ∈ keep m E s x) (hz' : z ∈ keep m E s y)
    (hc : C = nb E s x ∩ nb E s y) (large : 2*m ≤ C.card + 3) :
    2*m ≤ (C \ hubs m E s x).card + 3 := by
  by_contra bad
  let H := hubs m E s x
  let D := C \ H
  let K := keep m E s x
  let k := m - 1 - H.card
  let Q := (K \ C) \ {y}
  have hm := g.large
  have ys := sub m E s x hy
  have cap : H.card < m := limit g.irr g.red hx
  have cap' : (hubs m E s y).card + 2 ≤ m := by
    by_contra e
    exact covered g.irr g.red (by omega) ys (by omega) (flip g.sym hx hy) hz' (kept.mp hz).2.1
  have eq : H.card + (k+1) = m := by unfold k; omega
  have dd : C.card ≤ D.card + H.card := by
    have := le_card_sdiff H C
    unfold D
    omega
  have Dk : D ⊆ K := by
    intro a ha
    obtain ⟨ha,nh⟩ := mem_sdiff.mp ha
    rw [hc] at ha
    exact mem_sdiff.mpr ⟨(mem_inter.mp ha).1,nh⟩
  obtain ⟨U,ud,cu⟩ := exists_subset_card_eq
    (show k ≤ (D \ hubs m E s y).card by
      have l := le_card_sdiff (hubs m E s y) D
      omega)
  have uu : U ⊆ D := Subset.trans ud sdiff_subset
  have uc : U ⊆ C := Subset.trans uu sdiff_subset
  obtain ⟨w,wd,wu⟩ := exists_mem_notMem_of_card_lt_card (show U.card < D.card by omega)
  have wc : w ∈ C := (mem_sdiff.mp wd).1
  have yw : E y w := by
    rw [hc] at wc
    exact (mem_nb.mp (mem_inter.mp wc).2).2
  have ny : y ∉ C := by
    intro p
    rw [hc] at p
    exact g.irr _ (mem_nb.mp (mem_inter.mp p).2).2
  apply g.spare hx eq
  refine ⟨y,hy,w,Dk wd,fun r => ny (r ▸ wc),yw,?_⟩
  refine across (P := U) (Q := Q) ?_ ?_ ?_ (by omega) ?_
  · intro v hv
    have vc := uc hv
    refine mem_sdiff.mpr ⟨Dk (uu hv),?_⟩
    simp only [mem_insert,mem_singleton]
    grind
  · intro v hv
    obtain ⟨hv,ne⟩ := mem_sdiff.mp hv
    obtain ⟨vk,nc⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨vk,?_⟩
    simp only [mem_insert,mem_singleton] at ne ⊢
    grind
  · exact disjoint_left.mpr fun v hv h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (uc hv)
  intro v hv
  have vk : v ∈ keep m E s y := by
    have vc := uc hv
    rw [hc] at vc
    exact mem_sdiff.mpr ⟨(mem_inter.mp vc).2,(mem_sdiff.mp (ud hv)).2⟩
  have cost := g.exterior hx ys vk hc
  have cover : nb E (nb E s x) v \ C ⊆ nb E Q v ∪ (H \ C) ∪ {y} := by
    intro i hi
    simp only [Q,K,keep,H,mem_sdiff,mem_nb,mem_union,mem_singleton] at hi ⊢
    grind
  have up := le_trans (card_le_card cover) (card_union_le _ _)
  rw [card_singleton] at up
  have up' := card_union_le (nb E Q v) (H \ C)
  have bal : (H \ C).card + C.card = H.card + D.card := by
    unfold D
    rw [card_sdiff,card_sdiff,inter_comm C H]
    have b₁ : (H ∩ C).card ≤ H.card := card_le_card inter_subset_left
    have b₂ : (H ∩ C).card ≤ C.card := card_le_card inter_subset_right
    omega
  change ¬ 2*m ≤ D.card + 3 at bad
  omega


/-- If two candidates have at least m choices outside the set of candidates,
match everybody else first. -/
theorem few (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (hc : C = nb E s x ∩ nb E s y) (subT : T ⊆ C \ hubs m E s y) (ct : m ≤ T.card) :
    (T.filter (fun v => m ≤ (nb E (nb E s x) v \ T).card)).card ≤ 1 := by
  by_contra bad
  have tx : T ⊆ nb E s x := by
    intro v hv
    have p := (mem_sdiff.mp (subT hv)).1
    rw [hc] at p
    exact (mem_inter.mp p).1
  apply g.red
  refine ⟨x,hx,more g.irr tx ct (filter_subset _ _) (Nat.lt_of_not_ge bad) ?_ ?_⟩
  · intro v hv
    left
    obtain ⟨vc,nh⟩ := mem_sdiff.mp (subT hv)
    rw [hc] at vc
    have h := g.exterior hx (sub m E s x hy)
      (show v ∈ keep m E s y from mem_sdiff.mpr ⟨(mem_inter.mp vc).2,nh⟩) hc
    have c := (kept.mp hy).2.2
    rw [← hc] at c
    have out : (nb E (nb E s x) v \ C).card ≤ (nb E (nb E s x) v \ T).card :=
      card_le_card (sdiff_subset_sdiff (Subset.refl _) (Subset.trans subT sdiff_subset))
    omega
  · intro v hv
    exact Or.inl (mem_filter.mp hv).2

/-- Two of the low-exterior-degree points have a common neighbour inside C. -/
theorem shared (hc : C.card + 2 ≤ 2*m) (cb : 2*m ≤ B.card + 6)
    (inside : ∀ v ∈ B, m ≤ (nb E C v).card + 2) :
    ∃ p ∈ C, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ E a p ∧ E b p := by
  have hm := g.large
  obtain ⟨p,pc,hp⟩ : ∃ p ∈ C, 1 < (nb E B p).card := by
    by_contra bad
    have h : B.card * 4 ≤ C.card * 1 := by
      calc
        B.card * 4 = ∑ _v ∈ B, (4 : ℕ) := (sum_const_nat (by intros; rfl)).symm
        _ ≤ ∑ v ∈ B, (nb E C v).card := by
          apply sum_le_sum
          intro v hv
          have := inside v hv
          omega
        _ = ∑ p ∈ C, (nb E B p).card := degree_switch g.sym B C
        _ ≤ ∑ _p ∈ C, (1 : ℕ) := by
          apply sum_le_sum
          intro p pc
          exact Nat.le_of_not_lt (fun h => bad ⟨p,pc,h⟩)
        _ = C.card * 1 := sum_const_nat (by intros; rfl)
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hp
  obtain ⟨ab,pa⟩ := mem_nb.mp ha
  obtain ⟨bb,pb⟩ := mem_nb.mp hb
  exact ⟨p,pc,a,ab,b,bb,ne,g.sym pa,g.sym pb⟩

/-- Within the common neighbourhood, the vertices of low exterior degree
on both sides have enough internal edges to supply three exclusions. -/
theorem omit_three (hc : C.card + 2 ≤ 2*m) (cb : 2*m ≤ B.card + 6)
    (inside : ∀ v ∈ B, m ≤ (nb E C v).card + 2) :
    ∃ U : Finset V, U.card ≤ 3 ∧
      ∃ a ∈ B \ U, ∃ b ∈ B \ U, a ≠ b ∧
        2 ≤ (nb E C a ∩ U).card ∧ 2 ≤ (nb E C b ∩ U).card := by
  have hm := g.large
  obtain ⟨p,pc,a,ab,b,bb,ne,ap,bp⟩ := g.shared hc cb inside
  have pa : p ≠ a := by intro h; exact g.irr _ (h ▸ ap)
  have pb : p ≠ b := by intro h; exact g.irr _ (h ▸ bp)
  have three : ({a,b,p} : Finset V).card ≤ 3 := by
    have h := card_insert_le a ({b,p} : Finset V)
    have h' : ({b,p} : Finset V).card ≤ 2 := card_le_two
    omega
  obtain ⟨u,ua,un⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b,p} : Finset V).card < (nb E C a).card by have := inside a ab; omega)
  obtain ⟨w,wb,wn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b,p} : Finset V).card < (nb E C b).card by have := inside b bb; omega)
  simp only [mem_insert,mem_singleton] at un wn
  refine ⟨{p,u,w},?_,a,mem_sdiff.mpr ⟨ab,?_⟩,b,mem_sdiff.mpr ⟨bb,?_⟩,ne,?_,?_⟩
  · have h := card_insert_le p ({u,w} : Finset V)
    have h' : ({u,w} : Finset V).card ≤ 2 := card_le_two
    omega
  · simp only [mem_insert,mem_singleton]; grind
  · simp only [mem_insert,mem_singleton]; grind
  · exact one_lt_card.mpr ⟨p,mem_inter.mpr ⟨mem_nb.mpr ⟨pc,ap⟩,by simp⟩,
       u,mem_inter.mpr ⟨ua,by simp⟩,by grind⟩
  · exact one_lt_card.mpr ⟨p,mem_inter.mpr ⟨mem_nb.mpr ⟨pc,bp⟩,by simp⟩,
       w,mem_inter.mpr ⟨wb,by simp⟩,by grind⟩


theorem no_high (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (hz : z ∈ keep m E s x) (hz' : z ∈ keep m E s y)
    (hc : C = nb E s x ∩ nb E s y) (large : 2*m ≤ C.card + 3) : False := by
  have hm := g.large
  have cx : C.card + 2 ≤ 2*m := by rw [hc]; exact (kept.mp hy).2.2
  have hc' : C = nb E s y ∩ nb E s x := hc.trans (inter_comm _ _)
  have ys := sub m E s x hy
  have yx := flip g.sym hx hy
  let P := C \ hubs m E s y
  let Q := C \ hubs m E s x
  have cp : 2*m ≤ P.card + 3 := g.candidates ys yx hz' hz hc' large
  have cq : 2*m ≤ Q.card + 3 := g.candidates hx hy hz hz' hc large
  let F := P.filter (fun v => m ≤ (nb E (nb E s x) v \ P).card)
  let G := Q.filter (fun v => m ≤ (nb E (nb E s y) v \ Q).card)
  have cf : F.card ≤ 1 := g.few hx hy hc (Subset.refl _) (by omega)
  have cg : G.card ≤ 1 := g.few ys yx hc' (Subset.refl _) (by omega)
  let B := (P \ F) ∩ (Q \ G)
  have cb : 2*m ≤ B.card + 6 := by
    have p := le_card_sdiff F P
    have q := le_card_sdiff G Q
    have h := inter_est (show P \ F ⊆ C from Subset.trans sdiff_subset sdiff_subset)
      (show Q \ G ⊆ C from Subset.trans sdiff_subset sdiff_subset)
    unfold B
    omega
  have inside : ∀ v ∈ B, m ≤ (nb E C v).card + 2 := by
    intro v hv
    obtain ⟨vp,vq⟩ := mem_inter.mp hv
    obtain ⟨vp,vf⟩ := mem_sdiff.mp vp
    obtain ⟨vq,vg⟩ := mem_sdiff.mp vq
    have px : (nb E (nb E s x) v \ P).card < m :=
      Nat.lt_of_not_ge (fun h => vf (mem_filter.mpr ⟨vp,h⟩))
    have qy : (nb E (nb E s y) v \ Q).card < m :=
      Nat.lt_of_not_ge (fun h => vg (mem_filter.mpr ⟨vq,h⟩))
    have vc : v ∈ C := (mem_sdiff.mp vp).1
    rw [hc] at vc
    have vs := (mem_nb.mp (mem_inter.mp vc).1).1
    have bound := g.union_bound hx ys vs hc
    have ex : (nb E (nb E s x) v \ C).card ≤ (nb E (nb E s x) v \ P).card :=
      card_le_card (sdiff_subset_sdiff (Subset.refl _) sdiff_subset)
    have cover : nb E (nb E s y) v ⊆ (nb E (nb E s y) v \ Q) ∪ nb E C v := by
      intro i hi
      by_cases inQ : i ∈ Q
      · exact mem_union_right _ (mem_nb.mpr ⟨(mem_sdiff.mp inQ).1,(mem_nb.mp hi).2⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,inQ⟩)
    have up := le_trans (card_le_card cover) (card_union_le _ _)
    omega
  obtain ⟨U,cu,a,ha,b,hb,ne,da,db⟩ := g.omit_three cx cb inside
  let T := P \ U
  have ct : m ≤ T.card := by
    have h := le_card_sdiff U P
    unfold T
    omega
  have small := g.few hx hy hc (show T ⊆ P from sdiff_subset) ct
  apply Nat.not_lt_of_ge small
  have good (v : V) (hv : v ∈ B \ U) (dv : 2 ≤ (nb E C v ∩ U).card) :
      v ∈ T.filter (fun w => m ≤ (nb E (nb E s x) w \ T).card) := by
    obtain ⟨hv,nu⟩ := mem_sdiff.mp hv
    have vp := (mem_sdiff.mp (mem_inter.mp hv).1).1
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨vp,nu⟩,?_⟩
    obtain ⟨vc,nh⟩ := mem_sdiff.mp vp
    rw [hc] at vc
    have vk : v ∈ keep m E s y := mem_sdiff.mpr ⟨(mem_inter.mp vc).2,nh⟩
    have ex := g.exterior hx ys vk hc
    have sep : Disjoint (nb E (nb E s x) v \ C) (nb E C v ∩ U) := by
      exact disjoint_left.mpr fun _ hi hj =>
        (mem_sdiff.mp hi).2 (mem_nb.mp (mem_inter.mp hj).1).1
    have both : (nb E (nb E s x) v \ C) ∪ (nb E C v ∩ U) ⊆ nb E (nb E s x) v \ T := by
      intro i hi
      rcases mem_union.mp hi with h | h
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun ht =>
          (mem_sdiff.mp h).2 (mem_sdiff.mp (mem_sdiff.mp ht).1).1⟩
      obtain ⟨h,iu⟩ := mem_inter.mp h
      obtain ⟨ic,vi⟩ := mem_nb.mp h
      rw [hc] at ic
      exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨(mem_inter.mp ic).1,vi⟩,
        fun it => (mem_sdiff.mp it).2 iu⟩
    have add := card_le_card both
    rw [card_union_of_disjoint sep] at add
    omega
  exact one_lt_card.mpr ⟨a,good a ha da,b,good b hb db,ne⟩


theorem short (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (low : (nb E s x ∩ nb E s y).card + 4 ≤ 2*m) :
    ((nb E s x ∩ nb E s y) \ hubs m E s y).card < m := by
  by_contra bad
  obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (Nat.le_of_not_lt bad)
  have tx : T ⊆ nb E s x := Subset.trans ht (Subset.trans sdiff_subset inter_subset_left)
  apply g.red
  refine ⟨x,hx,flexible g.irr tx ct ?_⟩
  intro v hv
  obtain ⟨vc,nh⟩ := mem_sdiff.mp (ht hv)
  have vk : v ∈ keep m E s y := mem_sdiff.mpr ⟨(mem_inter.mp vc).2,nh⟩
  have ex := g.exterior hx (sub m E s x hy) vk rfl
  right
  have h : m ≤ (nb E (nb E s x) v \ (nb E s x ∩ nb E s y)).card := by omega
  exact le_trans h (card_le_card (sdiff_subset_sdiff (Subset.refl _) (Subset.trans ht sdiff_subset)))

theorem triangle (hx : x ∈ s) (hy : y ∈ keep m E s x) :
    Disjoint (keep m E s x) (keep m E s y) := by
  apply disjoint_left.mpr
  intro z hz hz'
  have ys := sub m E s x hy
  have zs := sub m E s x hz
  have yx := flip g.sym hx hy
  have zx := flip g.sym hx hz
  have zy := flip g.sym ys hz'
  have l₁ : (nb E s x ∩ nb E s y).card + 4 ≤ 2*m := by
    by_contra bad
    exact g.no_high hx hy hz hz' rfl (by omega)
  have l₂ : (nb E s z ∩ nb E s y).card + 4 ≤ 2*m := by
    by_contra bad
    exact g.no_high zs zy zx yx rfl (by omega)
  have l₃ : (nb E s x ∩ nb E s z).card + 4 ≤ 2*m := by
    by_contra bad
    exact g.no_high hx hz hy zy rfl (by omega)
  have first := g.short hx hy l₁
  have next := g.short zs zy l₂
  have cap := limit g.irr g.red ys
  have cover : nb E s y ∩ (nb E s x ∪ nb E s z) ⊆
      ((nb E s x ∩ nb E s y) \ hubs m E s y) ∪
      ((nb E s z ∩ nb E s y) \ hubs m E s y) ∪ hubs m E s y := by
    intro i hi
    simp only [mem_inter,mem_union,mem_sdiff] at hi ⊢
    grind
  have up := le_trans (card_le_card cover) (card_union_le _ _)
  have add := card_union_le ((nb E s x ∩ nb E s y) \ hubs m E s y)
    ((nb E s z ∩ nb E s y) \ hubs m E s y)
  have inter := inter_est (nb_sub E s y) (union_subset (nb_sub E s x) (nb_sub E s z))
  have un := card_union_add_card_inter (nb E s x) (nb E s z)
  have tot := g.bound x hx y ys z zs
  omega

end Dense
end FanSide.Boundary

open FanSide
theorem boundary_triangle_general (hs : Sym E) (hi : Irr E) {m n : ℕ}
    (hm : 6 ≤ m) (hn : 4*m ≤ n + 7) (size : s.card = 4*n + 1)
    (red : ¬ Has E s m) (hd : ∀ x ∈ s, 2*n + 3 ≤ (nb E s x).card + m)
    (hx : x ∈ s) (hy : y ∈ keep m E s x) :
    Disjoint (keep m E s x) (keep m E s y) := by
  have g : Boundary.Dense m E s := ⟨hs,hi,hm,red,by
    intro a ha b hb c hc
    have da := hd a ha
    have db := hd b hb
    have dc := hd c hc
    omega⟩
  exact g.triangle hx hy

theorem boundary_triangle (hs : Sym E) (hi : Irr E) {m : ℕ}
    (hm : 6 ≤ m) (size : s.card + 27 = 16*m)
    (red : ¬ Has E s m) (hd : ∀ x ∈ s, 7*m ≤ (nb E s x).card + 11)
    (hx : x ∈ s) (hy : y ∈ keep m E s x) :
    Disjoint (keep m E s x) (keep m E s y) :=
  boundary_triangle_general hs hi (n := 4*m-7) hm (by omega) (by omega) red
    (fun v hv => by have := hd v hv; omega) hx hy

theorem seven_triangle (hs : Sym E) (hi : Irr E) (size : s.card = 85)
    (red : ¬ Has E s 7) (hd : ∀ x ∈ s, 38 ≤ (nb E s x).card)
    (hx : x ∈ s) (hy : y ∈ keep 7 E s x) :
    Disjoint (keep 7 E s x) (keep 7 E s y) :=
  boundary_triangle hs hi (by decide) (by omega) red
    (fun v hv => by have := hd v hv; omega) hx hy

#print axioms boundary_triangle_general
#print axioms seven_triangle
end Fan
