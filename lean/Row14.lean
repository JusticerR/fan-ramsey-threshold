import NearSix
namespace Fan
open Finset
open scoped Classical
open Witness
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y Z U : Finset V}
namespace Block14

def usable (E : V → V → Prop) (Y : Finset V) (z y : V) : Prop :=
  co E z y ∧ (2 ≤ (nb (co E) Y z ∩ nb (co E) Y y).card ∨
    1 ≤ (nb (co E) Y z ∩ nb (co E) Y y).card ∧
    (z ∈ Y ∨ Mat E (Y \ nb (co E) Y z) 3) ∧ (y ∈ Y ∨ Mat E (Y \ nb (co E) Y y) 3))

theorem flip (hs : Sym E) : Sym (usable E Y) := by
  intro z y h
  refine ⟨⟨h.1.1.symm, fun a => h.1.2 (hs a)⟩,?_⟩
  rw [inter_comm]
  rcases h.2 with p|⟨p,q,r⟩
  · exact .inl p
  exact .inr ⟨p,r,q⟩

theorem row (hs : Sym E) (hi : Irr E) (red : ¬ Has E s 4)
    (ys : Y ⊆ s) (cy : Y.card = 14) (low : ∀ y ∈ Y, (nb E Y y).card < 4)
    (pos : ∀ y ∈ Y, 2 ≤ (nb E Y y).card) (z : V) (hz : z ∈ s \ Y) :
    2 ≤ (nb (usable E Y) Y z).card := by
  let B := nb (co E) Y z
  let G := nb (usable E Y) Y z
  let A := Y \ B
  let L := Y.filter (fun y => 3 ≤ (nb E Y y).card)
  have by' : B ⊆ Y := nb_sub _ _ _
  have gb : G ⊆ B := fun _ h => mem_nb.mpr ⟨(mem_nb.mp h).1,(mem_nb.mp h).2.1⟩
  by_contra bad
  change ¬ 2 ≤ G.card at bad
  have no : ¬ Mat E A 4 := by
    intro mat
    apply red
    refine ⟨z,(mem_sdiff.mp hz).1,mat_mono mat ?_⟩
    intro y hy
    obtain ⟨yy,off⟩ := mem_sdiff.mp hy
    refine mem_nb.mpr ⟨ys yy,?_⟩
    by_contra bad
    exact off (mem_nb.mpr ⟨yy,fun e => (mem_sdiff.mp hz).2 (e.symm ▸ yy),bad⟩)
  have cb := deleted_loss hs hi (by decide : 4 ≤ 4) low pos by' no
  obtain ⟨k,hk,mk,nu⟩ := LocalDegree.getMax no
  obtain ⟨U,ua,cu,mu⟩ := LocalDegree.unused mk
  have uy : U ⊆ Y := Subset.trans ua sdiff_subset
  have hd (a) (ha : a ∈ A) : (nb E A a).card < 4 :=
    lt_of_le_of_lt (card_le_card (nb_mono E sdiff_subset a)) (low _ (mem_sdiff.mp ha).1)
  have inc := exposed_incidence_bound hs hi (by decide : 4 ≤ 4) hd ua mu nu
  have tight (h : k = 3) (a) (ab : a ∈ B) :
      (B ∩ nb (co E) Y a).card = 0 := by
    subst k
    by_contra h
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (B ∩ nb (co E) Y a).card by omega)
    obtain ⟨bb,bc⟩ := mem_inter.mp hb
    have e := (mem_nb.mp bc).2
    have one (u) (ub : u ∈ B) (v) (vb : v ∈ B) (uv : co E u v) : u ∈ G :=
      mem_nb.mpr ⟨by' ub,(mem_nb.mp ub).2,Or.inr ⟨card_pos.mpr ⟨v,
        mem_inter.mpr ⟨vb,mem_nb.mpr ⟨by' vb,uv⟩⟩⟩,Or.inr mk,Or.inl (by' ub)⟩⟩
    exact bad (one_lt_card.mpr ⟨a,one a ab b bb e,b,one b bb a ab ⟨e.1.symm,fun n => e.2 (hs n)⟩,e.1⟩)
  have cut (a) (ha : a ∈ B \ G) : (nb E U a).card + B.card ≤ 5 ∧
      (k = 3 → (nb E U a).card + B.card ≤ 4) := by
    obtain ⟨ab,ng⟩ := mem_sdiff.mp ha
    have few : (B ∩ nb (co E) Y a).card < 2 := by
      apply Nat.lt_of_not_ge
      exact fun p => ng (mem_nb.mpr ⟨by' ab,(mem_nb.mp ab).2,Or.inl p⟩)
    have r : B ⊆ nb E B a ∪ (B ∩ nb (co E) Y a) ∪ {a} := by
      intro x hx
      by_cases eq : a = x
      · exact mem_union_right _ (mem_singleton.mpr eq.symm)
      apply mem_union_left
      by_cases e : E a x
      · exact mem_union_left _ (mem_nb.mpr ⟨hx,e⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨hx,mem_nb.mpr ⟨by' hx,eq,e⟩⟩)
    have up := le_trans (card_le_card r) (card_union_le _ _)
    rw [card_singleton] at up
    have v := card_union_le (nb E B a) (B ∩ nb (co E) Y a)
    have l := low a (by' ab)
    have w := card_le_card (union_subset (nb_mono E uy a) (nb_mono E by' a))
    rw [card_union_of_disjoint (disjoint_left.mpr (fun i h k =>
      (mem_sdiff.mp (ua (mem_nb.mp h).1)).2 (mem_nb.mp k).1))] at w
    constructor
    · omega
    intro h
    have := tight h a ab
    omega
  have free : (∑ x ∈ G, (nb E U x).card) ≤ G.card*3 := by
    rw [← sum_const_nat (s:=G) (f:=fun _ => 3) (m:=3) (by intros; rfl)]
    exact sum_le_sum fun x hx => le_trans (card_le_card (nb_mono E uy x))
      (Nat.le_of_lt_succ (low x (by' (gb hx))))
  have pay {l : ℕ} (w : 5 ≤ B.card+l ∨ (k = 3 ∧ 4 ≤ B.card+l)) : (∑ x ∈ B \ G, (nb E U x).card) ≤ (B \ G).card*l := by
    rw [← sum_const_nat (s:=B \ G) (f:=fun _ => l) (m:=l) (by intros; rfl)]
    exact sum_le_sum fun x hx => by have := cut x hx; omega
  have total : U.card*2 + (U ∩ L).card ≤ ∑ v ∈ Y, (nb E U v).card := by
    rw [degree_switch hs Y U]
    have eq : U ∩ L = U.filter (fun v => 3 ≤ (nb E Y v).card) := by
      ext v
      simp only [L,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,uy h.1,h.2⟩⟩
    rw [eq,← sum_ind,← sum_const_nat (s:=U) (f:=fun _ => 2) (m:=2) (by intros; rfl),← sum_add_distrib]
    apply sum_le_sum
    intro v hv
    have := pos v (uy hv)
    split <;> omega
  rw [← sum_sdiff by',← sum_sdiff gb] at total
  have cl := inter_est uy (show L ⊆ Y from filter_subset _ _)
  have ca : A.card + B.card = Y.card := card_sdiff_add_card_eq_card by'
  have cg := card_sdiff_add_card_eq_card gb
  change (∑ v ∈ A, (nb E U v).card) + _ ≥ _ at total
  by_cases k3 : k = 3
  · have zero : G.card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro a ha
      have c := tight k3 a (gb ha)
      change (nb (co E) Y z ∩ nb (co E) Y a).card = 0 at c
      rcases (mem_nb.mp ha).2.2 with p|⟨p,_⟩ <;> omega
    by_cases b : B.card = 2
    · have := pay (l:=2) (by omega); omega
    by_cases b : B.card = 3
    · have := pay (l:=1) (by omega); omega
    have := pay (l:=0) (by omega)
    have bound : B.card ≤ 4 := by
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B \ G).card by omega)
      have := (cut v hv).2 k3
      omega
    omega
  by_cases a : B.card = 2
  · have := pay (l:=3) (by omega); omega
  by_cases a : B.card = 3
  · have := pay (l:=2) (by omega); omega
  by_cases b : B.card = 4
  · have := pay (l:=1) (by omega); omega
  by_cases f : B.card = 5
  · have := pay (l:=0) (by omega); omega
  have eq : B \ G = ∅ := eq_empty_of_forall_notMem fun v hv => by have := cut v hv; omega
  rw [eq,card_empty] at cg
  omega

#print axioms row
end Block14
end Fan
