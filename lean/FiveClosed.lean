import NearTriangle
import Unbalanced
import Witness

/-! The retained graph is triangle-free all the way down to m = 5.
Two vertices are reserved for the last two steps of a greedy matching. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t C T B : Finset V}
variable {x y z a b c d e : V} {m n : ℕ}
namespace FanSide.FiveBoundary

structure Dense (m : ℕ) (E : V → V → Prop) (s : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  large : 5 ≤ m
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



theorem reserved (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (hc : C = nb E s x ∩ nb E s y) (subT : T ⊆ C \ hubs m E s y) (ct : m ≤ T.card)
    (ha : a ∈ T) (hb : b ∈ T) (ne : a ≠ b)
    (da : m ≤ (nb E (nb E s x) a \ T).card)
    (db : m ≤ (nb E (nb E s x) b \ T).card + 1) : False := by
  have hm := g.large
  have tx : T ⊆ nb E s x := Subset.trans subT (Subset.trans sdiff_subset (by
    rw [hc]; exact inter_subset_left))
  have ab : ({a,b} : Finset V) ⊆ T := insert_subset ha (singleton_subset_iff.mpr hb)
  obtain ⟨U,au,ut,cu⟩ := exists_subsuperset_card_eq ab
    (show ({a,b} : Finset V).card ≤ m by
      have h : ({a,b} : Finset V).card ≤ 2 := card_le_two
      omega) ct
  have price (v) : (nb E (nb E s x) v \ T).card ≤ (nb E (nb E s x) v \ U).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _) ut)
  apply g.red
  refine ⟨x,hx,?_⟩
  have eq : m = m-2+2 := by omega
  rw [eq]
  refine Link.two_last (Subset.trans ut tx) (by omega) (au (by simp : a ∈ ({a,b} : Finset V)))
    (au (by simp : b ∈ ({a,b} : Finset V))) ne (by have := price a; omega)
      (by have := price b; omega) ?_
  intro v hv
  obtain ⟨vc,nh⟩ := mem_sdiff.mp (subT (ut hv))
  rw [hc] at vc
  have h := g.exterior hx (sub m E s x hy)
    (show v ∈ keep m E s y from mem_sdiff.mpr ⟨(mem_inter.mp vc).2,nh⟩) hc
  have c := (kept.mp hy).2.2
  rw [← hc] at c
  have out : (nb E (nb E s x) v \ C).card ≤ (nb E (nb E s x) v \ T).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _) (Subset.trans subT sdiff_subset))
  have h' := price v
  omega

theorem few (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (hc : C = nb E s x ∩ nb E s y) (subT : T ⊆ C \ hubs m E s y) (ct : m ≤ T.card) :
    (T.filter (fun v => m ≤ (nb E (nb E s x) v \ T).card)).card ≤ 1 := by
  by_contra bad
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge bad)
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  obtain ⟨hb,db⟩ := mem_filter.mp hb
  exact g.reserved hx hy hc subT ct ha hb ne da (by omega)

/-- Two of the low-exterior-degree points have a common neighbour inside C. -/
theorem shared (hc : C.card + 2 ≤ 2*m) (cb : 2*m ≤ B.card + 6)
    (inside : ∀ v ∈ B, m ≤ (nb E C v).card + 2) :
    ∃ p ∈ C, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ E a p ∧ E b p := by
  have hm := g.large
  obtain ⟨p,pc,hp⟩ : ∃ p ∈ C, 1 < (nb E B p).card := by
    by_contra bad
    have h : B.card * 3 ≤ C.card * 1 := by
      calc
        B.card * 3 = ∑ _v ∈ B, (3 : ℕ) := (sum_const_nat (by intros; rfl)).symm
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
on both sides have enough internal edges to supply two exclusions. -/
theorem omit_two (hc : C.card + 2 ≤ 2*m) (cb : 2*m ≤ B.card + 6)
    (inside : ∀ v ∈ B, m ≤ (nb E C v).card + 2) :
    ∃ U : Finset V, U.card ≤ 2 ∧
      ∃ a ∈ B \ U, ∃ b ∈ B \ U, a ≠ b ∧
        2 ≤ (nb E C a ∩ U).card ∧ 1 ≤ (nb E C b ∩ U).card := by
  have hm := g.large
  obtain ⟨p,pc,a,ab,b,bb,ne,ap,bp⟩ := g.shared hc cb inside
  have pa : p ≠ a := by intro h; exact g.irr _ (h ▸ ap)
  have pb : p ≠ b := by intro h; exact g.irr _ (h ▸ bp)
  have two : ({b,p} : Finset V).card ≤ 2 := card_le_two
  obtain ⟨u,ua,un⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b,p} : Finset V).card < (nb E C a).card by have := inside a ab; omega)
  have au : a ≠ u := by
    intro h
    have e := (mem_nb.mp ua).2
    exact g.irr _ (h ▸ e)
  simp only [mem_insert,mem_singleton] at un
  refine ⟨{p,u},card_le_two,a,mem_sdiff.mpr ⟨ab,?_⟩,b,mem_sdiff.mpr ⟨bb,?_⟩,ne,?_,?_⟩
  · simp only [mem_insert,mem_singleton]; grind
  · simp only [mem_insert,mem_singleton]; grind
  · exact one_lt_card.mpr ⟨p,mem_inter.mpr ⟨mem_nb.mpr ⟨pc,ap⟩,by simp⟩,
       u,mem_inter.mpr ⟨ua,by simp⟩,by grind⟩
  · exact card_pos.mpr ⟨p,mem_inter.mpr ⟨mem_nb.mpr ⟨pc,bp⟩,by simp⟩⟩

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
  obtain ⟨U,cu,a,ha,b,hb,ne,da,db⟩ := g.omit_two cx cb inside
  let T := P \ U
  have ct : m ≤ T.card := by
    have h := le_card_sdiff U P
    unfold T
    omega
  have good (v : V) (hv : v ∈ B \ U) :
      v ∈ T ∧ m + (nb E C v ∩ U).card ≤ (nb E (nb E s x) v \ T).card + 2 := by
    obtain ⟨hv,nu⟩ := mem_sdiff.mp hv
    have vp := (mem_sdiff.mp (mem_inter.mp hv).1).1
    refine ⟨mem_sdiff.mpr ⟨vp,nu⟩,?_⟩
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
  obtain ⟨at',ga⟩ := good a ha
  obtain ⟨bt,gb⟩ := good b hb
  exact g.reserved hx hy hc (show T ⊆ P from sdiff_subset) ct at' bt ne (by omega) (by omega)

theorem short (hx : x ∈ s) (hy : y ∈ keep m E s x)
    (low : (nb E s x ∩ nb E s y).card + 4 ≤ 2*m) :
    ((nb E s x ∩ nb E s y) \ hubs m E s y).card < m := by
  by_contra bad
  obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (Nat.le_of_not_lt bad)
  have tx : T ⊆ nb E s x := Subset.trans ht (Subset.trans sdiff_subset inter_subset_left)
  apply g.red
  refine ⟨x,hx,across tx (show nb E s x \ T ⊆ nb E s x from sdiff_subset)
    (disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha)) (by omega) ?_⟩
  intro v hv
  obtain ⟨vc,nh⟩ := mem_sdiff.mp (ht hv)
  have vk : v ∈ keep m E s y := mem_sdiff.mpr ⟨(mem_inter.mp vc).2,nh⟩
  have ex := g.exterior hx (sub m E s x hy) vk rfl
  have eq : nb E (nb E s x \ T) v = nb E (nb E s x) v \ T := by
    ext i
    simp only [mem_nb,mem_sdiff]
    grind
  rw [eq]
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
end FanSide.FiveBoundary

open FanSide
theorem boundary_five_general (hs : Sym E) (hi : Irr E) {m n : ℕ}
    (hm : 5 ≤ m) (hn : 4*m ≤ n + 7) (size : s.card = 4*n + 1)
    (red : ¬ Has E s m) (hd : ∀ x ∈ s, 2*n + 3 ≤ (nb E s x).card + m)
    (hx : x ∈ s) (hy : y ∈ keep m E s x) :
    Disjoint (keep m E s x) (keep m E s y) := by
  have g : FiveBoundary.Dense m E s := ⟨hs,hi,hm,red,by
    intro a ha b hb c hc
    have da := hd a ha
    have db := hd b hb
    have dc := hd c hc
    omega⟩
  exact g.triangle hx hy


theorem five_triangle (hs : Sym E) (hi : Irr E) (size : s.card = 53)
    (red : ¬ Has E s 5) (hd : ∀ x ∈ s, 24 ≤ (nb E s x).card)
    (hx : x ∈ s) (hy : y ∈ keep 5 E s x) :
    Disjoint (keep 5 E s x) (keep 5 E s y) :=
  boundary_five_general hs hi (n := 13) (by decide) (by decide) size red
    (fun v hv => by have := hd v hv; omega) hx hy

#print axioms boundary_five_general
#print axioms five_triangle
end Fan
