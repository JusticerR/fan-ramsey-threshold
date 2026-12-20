import FiveClosed
import OpenCut
import Balanced12
import Unbalanced

/-! In a retained pentagon, account for every red incidence inside
    the two links adjacent to a given position. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}
variable {x y z a b c d e : V} {m n : ℕ}
namespace FanSide

structure PlusDense (m n : ℕ) (E : V → V → Prop) (s : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  large : (m=5 ∧ n=11) ∨ (m=6 ∧ n=15)
  size : s.card = 4*n+1
  red : ¬ Has E s m
  bound : ∀ x ∈ s, 2*n+4 ≤ (nb E s x).card + m

namespace PlusDense
variable (g : PlusDense m n E s)
include g

theorem floor_degree (hx : x ∈ s) : 2*n+5 ≤ (keep m E s x).card + 2*m := by
  have a := g.bound x hx
  have b := limit g.irr g.red hx
  have c := counts m E s x
  omega

theorem cap (hx : x ∈ s) : (hubs m E s x).card < m := limit g.irr g.red hx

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

variable (tri : ∀ {x y : V}, x ∈ s → y ∈ keep m E s x → Disjoint (keep m E s x) (keep m E s y))

theorem budget (hx : x ∈ s) :
    2*n+4 ≤ (keep m E s x).card + (hubs m E s x).card + m := by
  rw [counts]
  exact g.bound x hx

include tri
theorem common (r : Ring m E s a b c d e) :
    2*n ≤ (keep m E s b ∩ keep m E s e).card + (hubs m E s b).card +
      (hubs m E s e).card + 4*m-12 := by
  have sep : ¬ (keep m E s a ∩ (keep m E s b ∪ keep m E s e)).Nonempty := by
    rintro ⟨i,hi⟩
    obtain ⟨ia,h⟩ := mem_inter.mp hi
    rcases mem_union.mp h with ib | ie
    · exact disjoint_left.mp (tri r.ha r.ab) ia ib
    · exact disjoint_left.mp (tri r.rot.rot.rot.rot.ha r.ea) ie ia
  have u := inter_out (sub m E s a) (union_subset (sub m E s b) (sub m E s e)) sep
  have be := card_union_add_card_inter (keep m E s b) (keep m E s e)
  have ba := g.floor_degree r.ha
  have bb := g.budget r.rot.ha
  have bb' := g.budget r.rot.rot.rot.rot.ha
  have hm := g.large
  have sz := g.size

  omega

theorem inner (hx : x ∈ s) :
    ∀ z ∈ keep m E s x, (nb E (keep m E s x) z).card < m := by
  intro z hz
  apply lt_of_le_of_lt _ (g.cap (sub m E s x hz))
  apply card_le_card
  intro v hv
  obtain ⟨hv,ev⟩ := mem_nb.mp hv
  by_contra nh
  exact disjoint_left.mp (tri hx hz) hv
    (show v ∈ keep m E s z from mem_sdiff.mpr ⟨mem_nb.mpr ⟨sub m E s x hv,ev⟩,nh⟩)


theorem light (hx : x ∈ s) :
    ∃ U ⊆ keep m E s x, ∃ k, k+(hubs m E s x).card < m ∧
       U.card+2*k = (keep m E s x).card ∧
       (∑ v ∈ U, (nb E (keep m E s x) v).card) ≤ (m-2)*k := by
  have hm := g.large
  have cap := g.cap hx
  have bud := g.budget hx
  obtain ⟨k,hk,mt,no⟩ := LocalDegree.getMax
    (g.spare hx (show (hubs m E s x).card + (m - (hubs m E s x).card) = m by omega))
  obtain ⟨U,hu,cu,mu⟩ := LocalDegree.unused mt
  have b := exposed_incidence_bound g.sym g.irr (by omega : 4 ≤ m) (g.inner tri hx) hu mu no
  rw [degree_switch g.sym] at b
  exact ⟨U,hu,k,by omega,cu,b⟩

theorem away (r : Ring m E s a b c d e) :
    2*n+13 ≤ (keep m E s b ∩ keep m E s e).card + 5*m := by
  by_contra bad
  obtain ⟨B,bs,k,bk,bn,bd⟩ := g.light tri r.rot.ha
  obtain ⟨F,fs,l,fl,fn',fd⟩ := g.light tri r.rot.rot.rot.rot.ha
  have hm := g.large
  let I := B ∩ F
  have ci : m-2 ≤ I.card := by
    have up := card_le_card (union_subset_union bs fs)
    have left := card_union_add_card_inter B F
    have u := card_union_add_card_inter (keep m E s b) (keep m E s e)
    have c := g.common tri r
    unfold I
    omega
  have cover (v) (hv : v ∈ I) :
      k+l+1 ≤ (nb E (keep m E s b) v).card + (nb E (keep m E s e) v).card := by
    have f := g.bound v (sub m E s b (bs (mem_inter.mp hv).1))
    have rr := inter_est (nb_sub E s v) (union_subset (sub m E s b) (sub m E s e))
    have rem : nb E s v ∩ (keep m E s b ∪ keep m E s e) ⊆
        nb E (keep m E s b) v ∪ nb E (keep m E s e) v := by
      intro z hz
      simp only [mem_inter,mem_union,mem_nb] at hz ⊢
      grind
    have h := le_trans (card_le_card rem) (card_union_le _ _)
    have add := card_union_add_card_inter (keep m E s b) (keep m E s e)
    have sz := g.size
    have a := g.budget r.rot.ha
    have p := g.budget r.rot.rot.rot.rot.ha
    omega
  have lb := sum_le_sum cover
  rw [sum_const_nat (m := k+l+1) (by intros; rfl),sum_add_distrib] at lb
  have b1 : (∑ v ∈ I, (nb E (keep m E s b) v).card) ≤ (m-2)*k :=
    le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_left (by intros; exact Nat.zero_le _)) bd
  have b2 : (∑ v ∈ I, (nb E (keep m E s e) v).card) ≤ (m-2)*l :=
    le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; exact Nat.zero_le _)) fd
  have c := le_trans (Nat.mul_le_mul_right (k+l+1) ci) (le_trans lb (Nat.add_le_add b1 b2))
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at c
  omega

theorem pentagon (r : Ring m E s a b c d e) : False := by
  have lb (i j k l p : V) (r : Ring m E s i j k l p) :
      (keep m E s j ∩ keep m E s p).card + (keep m E s k ∩ keep m E s p).card ≤
      (keep m E s p).card := by
    have d : Disjoint (keep m E s j ∩ keep m E s p) (keep m E s k ∩ keep m E s p) :=
      Disjoint.mono inter_subset_left inter_subset_left (tri r.rot.ha r.bc)
    rw [← card_union_of_disjoint d]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hm := g.large
  have a0 := g.away tri r
  have b0 := g.away tri r.rot
  have c0 := g.away tri r.rot.rot
  have d0 := g.away tri r.rot.rot.rot
  have e0 := g.away tri r.rot.rot.rot.rot

  have l1 := lb _ _ _ _ _ r
  have l2 := lb _ _ _ _ _ r.rot
  have l3 := lb _ _ _ _ _ r.rot.rot
  have l4 := lb _ _ _ _ _ r.rot.rot.rot
  have l5 := lb _ _ _ _ _ r.rot.rot.rot.rot
  have tot := deficit_bound (sub m E s a) (sub m E s b) (sub m E s c)
    (sub m E s d) (sub m E s e) (tri r.ha r.ab) (tri r.rot.ha r.bc)
    (tri r.rot.rot.ha r.cd) (tri r.rot.rot.rot.ha r.de)
    (tri r.rot.rot.rot.rot.ha r.ea)

  have sz := g.size
  rw [inter_comm (keep m E s c) (keep m E s e)] at l1
  rw [inter_comm (keep m E s d) (keep m E s a)] at l2
  rw [inter_comm (keep m E s e) (keep m E s b)] at l3
  rw [inter_comm (keep m E s a) (keep m E s c)] at l4
  rw [inter_comm (keep m E s b) (keep m E s d)] at l5
  omega

end PlusDense
end FanSide

theorem plus_side (hs : Sym E) (hi : Irr E) (pm : (m=5 ∧ n=11) ∨ (m=6 ∧ n=15))
    (size : s.card = 4*n+1) (red : ¬ Has E s m)
    (hd : ∀ x ∈ s, 2*n+4 ≤ (nb E s x).card + m)
    (tri : ∀ {x y : V}, x ∈ s → y ∈ FanSide.keep m E s x →
      Disjoint (FanSide.keep m E s x) (FanSide.keep m E s y)) :
    ∃ Y ⊆ s, 2*n+1 ≤ Y.card ∧
      (∀ y ∈ Y, 2*n+5 ≤ (nb E (s \ Y) y).card + 2*m) ∧
      ∀ z ∈ s \ Y, 2*n+5 ≤ (nb E Y z).card + 2*m := by
  have g : FanSide.PlusDense m n E s := ⟨hs,hi,pm,size,red,hd⟩
  exact FanSide.two_sides (m := m) (r := 5) hs size (by omega)
    (fun _ hx => g.floor_degree hx) (fun _ hx _ hy => tri hx hy)
    (fun a b c d e f => g.pentagon tri ⟨a,b,c,d,e,f⟩)

#print axioms plus_side
end Fan
