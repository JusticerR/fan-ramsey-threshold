import NearSix
namespace Fan
open Finset
open scoped Classical
open Witness
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y Z U : Finset V}
namespace Block16

def usable (E : V → V → Prop) (Y : Finset V) (z y : V) : Prop :=
  co E z y ∧ 2 ≤ (nb (co E) Y z ∩ nb (co E) Y y).card

theorem flip (hs : Sym E) : Sym (usable E Y) := by
  intro z y h
  exact ⟨⟨h.1.1.symm, fun a => h.1.2 (hs a)⟩,by rw [inter_comm]; exact h.2⟩

theorem row (hs : Sym E) (hi : Irr E) (red : ¬ Has E s 4)
    (ys : Y ⊆ s) (cy : Y.card = 16) (low : ∀ y ∈ Y, (nb E Y y).card < 4)
    (pos : ∀ y ∈ Y, 2 ≤ (nb E Y y).card) (z : V) (hz : z ∈ s \ Y) :
    1 ≤ (nb (usable E Y) Y z).card ∧
    (2 ≤ (nb (usable E Y) Y z).card ∨ (Y.filter (fun y => 3 ≤ (nb E Y y).card)).card ≤ 10) := by
  let B := nb (co E) Y z
  let G := nb (usable E Y) Y z
  let A := Y \ B
  let L := Y.filter (fun y => 3 ≤ (nb E Y y).card)
  have by' : B ⊆ Y := nb_sub _ _ _
  have gb : G ⊆ B := fun _ h => mem_nb.mpr ⟨(mem_nb.mp h).1,(mem_nb.mp h).2.1⟩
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
  have cut (a) (ha : a ∈ B \ G) : (nb E U a).card + B.card ≤ 5 := by
    obtain ⟨ab,ng⟩ := mem_sdiff.mp ha
    have few : (B ∩ nb (co E) Y a).card < 2 := by
      apply Nat.lt_of_not_ge
      exact fun p => ng (mem_nb.mpr ⟨by' ab,(mem_nb.mp ab).2,p⟩)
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
    omega
  have free : (∑ x ∈ G, (nb E U x).card) ≤ G.card*3 := by
    rw [← sum_const_nat (s:=G) (f:=fun _ => 3) (m:=3) (by intros; rfl)]
    exact sum_le_sum fun x hx => le_trans (card_le_card (nb_mono E uy x))
      (Nat.le_of_lt_succ (low x (by' (gb hx))))
  have pay {l : ℕ} (w : 5 ≤ B.card+l) : (∑ x ∈ B \ G, (nb E U x).card) ≤ (B \ G).card*l := by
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
  change 1 ≤ G.card ∧ (2 ≤ G.card ∨ L.card ≤ 10)
  change (∑ v ∈ A, (nb E U v).card) + _ ≥ _ at total
  by_cases a : B.card = 3
  · have := pay (l:=2) (by omega)
    omega
  by_cases b : B.card = 4
  · have := pay (l:=1) (by omega)
    omega
  by_cases f : B.card = 5
  · have := pay (l:=0) (by omega)
    omega
  have eq : B \ G = ∅ := eq_empty_of_forall_notMem fun v hv => by have := cut v hv; omega
  rw [eq,card_empty] at cg
  omega

end Block16
end Fan
