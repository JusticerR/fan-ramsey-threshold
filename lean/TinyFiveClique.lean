import TinyEightGap

namespace Fan.TinyEight.Board
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X A B : Finset V}
variable (g : Board E s X)
include g

theorem five_clique (ax : A ⊆ X) (bt : B ⊆ s \ X) (ca : A.card = 5)
    (cb : B.card = 5) (nb' : ∀ b ∈ B, nb E X b = X \ A)
    (cl : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → E a b) : False := by
  let D := X \ A
  let T := (s \ X) \ B
  have ds : D ⊆ s := Subset.trans sdiff_subset g.sub
  have bs : B ⊆ s := Subset.trans bt sdiff_subset
  have cd : D.card = 3 := by unfold D; rw [card_sdiff_of_subset ax,g.card,ca]
  have ct : T.card = 12 := by
    unfold T
    rw [card_sdiff_of_subset bt,card_sdiff_of_subset g.sub,g.size,g.card,cb]
  have dx (b) (hb : b ∈ B) : D ⊆ nb E s b := by
    change X \ A ⊆ _
    rw [← nb' b hb]
    exact nb_mono _ g.sub _
  have row (b) (hb : b ∈ B) : 4 ≤ (nb E T b).card := by
    have p := g.deg b (bs hb)
    have r := outside_count E s X b
    have k := outside_count E (s \ X) B b
    have u : nb E B b ⊆ B.erase b := by
      intro y hy
      obtain ⟨yb,e⟩ := mem_nb.mp hy
      exact mem_erase.mpr ⟨fun r => g.irr b (r ▸ e),yb⟩
    have t := card_le_card u
    rw [card_erase_of_mem hb,cb] at t
    have d : (nb E X b).card = 3 := by rw [nb' b hb]; exact cd
    unfold T
    omega
  have col (y) (hy : y ∈ T) : (nb E B y).card ≤ 1 := by
    by_contra! bad
    obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp bad
    obtain ⟨bb,yb⟩ := mem_nb.mp hb
    obtain ⟨bc,yc⟩ := mem_nb.mp hc
    obtain ⟨yt,yn⟩ := mem_sdiff.mp hy
    obtain ⟨ys,yx⟩ := mem_sdiff.mp yt
    let P := B \ {b,c}
    have cp : 3 ≤ P.card := by
      have := le_card_sdiff ({b,c} : Finset V) B
      have d : ({b,c} : Finset V).card ≤ 2 := card_le_two
      unfold P; omega
    have ps : P ⊆ nb E s b \ {y,c} := by
      intro a ha
      obtain ⟨ab,n⟩ := mem_sdiff.mp ha
      simp only [mem_insert,mem_singleton] at n
      refine mem_sdiff.mpr ⟨mem_nb.mpr ⟨bs ab,cl b bb a ab (by grind)⟩,?_⟩
      simp only [mem_insert,mem_singleton]; grind
    have dq : D ⊆ nb E s b \ {y,c} := by
      intro d hd
      have xd := (mem_sdiff.mp hd).1
      have xc := (mem_sdiff.mp (bt bc)).2
      refine mem_sdiff.mpr ⟨dx b bb hd,?_⟩
      simp only [mem_insert,mem_singleton]; grind
    have sep : Disjoint P D := disjoint_left.mpr fun _ m j =>
      (mem_sdiff.mp (bt (mem_sdiff.mp m).1)).2 (mem_sdiff.mp j).1
    apply g.red
    refine ⟨b,bs bb,y,mem_nb.mpr ⟨ys,g.sym yb⟩,c,mem_nb.mpr ⟨bs bc,cl b bb c bc ne⟩,
      fun h => yn (h.symm ▸ bc),yc,across ps dq sep cp ?_⟩
    intro a ha
    have u : D ⊆ nb E D a := fun d hd => mem_nb.mpr
      ⟨hd,(mem_nb.mp (dx a (mem_sdiff.mp ha).1 hd)).2⟩
    exact le_trans cd.ge (card_le_card u)
  have v := bill_lower (a:=4) B B (fun b => (nb E T b).card) (Subset.refl _) row
  rw [degree_switch g.sym] at v
  have u : (∑ y ∈ T, (nb E B y).card) ≤ T.card * 1 := by
    rw [← sum_const_nat (s:=T) (f:=fun _ => 1) (m:=1) (by intros; rfl)]
    exact sum_le_sum col
  omega

#print axioms five_clique
end Fan.TinyEight.Board
