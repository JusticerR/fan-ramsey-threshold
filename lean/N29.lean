import SevIso
import SevFive
import SevFill
import NoSmall15
import NoSmall16
import NearSix

/-! Exact fan Ramsey numbers for F₄ against Fₙ for all n ≥ 7.

A counterexample on 29 vertices has minimum red degree 13. Parity
then yields a vertex with 14 red neighbours. Three disjoint red edges
inside these neighbours expose eight independent vertices. The proof
splits according to how many of the six matched vertices are adjacent
to two of these eight. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}

namespace Sev
open NineCeiling LocalDegree
private theorem handshake (hs : Sym E) (hi : Irr E) (s : Finset V) :
    ∃ k : ℕ, (∑ x ∈ s, (nb E s x).card) = 2*k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k, hk⟩ := ih
    have self : nb E (insert a s) a = nb E s a := by
      ext x
      simp only [mem_nb, mem_insert]
      have := hi a
      grind
    have step (x : V) : (nb E (insert a s) x).card =
        (nb E s x).card + (if E a x then 1 else 0) := by
      by_cases h : E a x
      · have h' := hs h
        have pos : nb E (insert a s) x = insert a (nb E s x) := by
          ext z
          simp only [mem_nb, mem_insert]
          grind
        have na : a ∉ nb E s x := fun m => ha (mem_nb.mp m).1
        rw [pos, card_insert_of_notMem na, ite_eq_left h]
      · have h' : ¬ E x a := fun hxa => h (hs hxa)
        have neg : nb E (insert a s) x = nb E s x := by
          ext z
          simp only [mem_nb, mem_insert]
          grind
        rw [neg, ite_eq_right h, add_zero]
    have inc : (∑ x ∈ s, if E a x then 1 else 0 : ℕ) = (nb E s a).card := by
      rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), Nat.mul_one]
      rfl
    refine ⟨k + (nb E s a).card, ?_⟩
    rw [sum_insert ha, self, sum_congr rfl (fun x _ => step x), sum_add_distrib, hk, inc]
    omega

theorem parity29 (hs : Sym E) (hi : Irr E) (size : s.card = 29)
    (dg : ∀ x ∈ s, 13 ≤ (nb E s x).card) : ∃ x ∈ s, 14 ≤ (nb E s x).card := by
  by_contra bad
  have reg (x : V) (hx : x ∈ s) : (nb E s x).card = 13 := by
    have u : ¬ 14 ≤ (nb E s x).card := fun h => bad ⟨x, hx, h⟩
    have l := dg x hx
    omega
  obtain ⟨k, hk⟩ := handshake hs hi s
  rw [sum_const_nat reg, size] at hk
  omega


theorem excluded (hs : Sym E) (hi : Irr E) (size : s.card = 29)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 7) : False := by
  have nn : NoNear E s := fun _ zs cz low _ iz ci iso =>
    near14_six hs hi size red blue zs cz low iz ci iso
  have n16 : NoSide E s 16 := fun _ ys cy low => no_small16 hs hi size red blue ys cy low
  have hd := floor13 hs hi size red blue nn n16
  have n15 : NoSide E s 15 := fun _ ys cy low => no_small15 hs hi size red blue hd ys cy low
  have five : SevClique.Five E s := fun _ xs xc cl _ ls lc nt =>
    sev_five hs hi size red blue hd n15 xs xc cl ls lc nt
  have bound (W : Finset V) (ws : W ⊆ s) (wc : 10 ≤ W.card)
      (cl : ∀ u ∈ W, ∀ v ∈ W, ¬ E u v) : False := by
    obtain ⟨H,hsub,large,small⟩ := SevClique.clique10 hs hi size red blue hd five ws wc cl
    exact n15.larger hsub large small
  obtain ⟨x,hx,dx⟩ := parity29 hs hi size hd
  obtain ⟨Y,yn,cy⟩ := exists_subset_card_eq dx
  have ys := Subset.trans yn (nb_sub _ _ _)
  have no : ¬ Mat E Y 4 := fun p => red ⟨x,hx,mat_mono p yn⟩
  obtain ⟨k,hk,mk,nk⟩ := getMax no
  obtain ⟨U,uy,cu,mu⟩ := unused mk
  have us := Subset.trans uy ys
  have cl (u) (hu : u ∈ U) (v) (hv : v ∈ U) : ¬ E u v := by
    intro e
    apply nk
    refine ⟨u,uy hu,v,uy hv,by intro eq; subst v; exact hi u e,e,mat_mono mu ?_⟩
    intro t ht
    simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
    grind
  have lim : ¬ 10 ≤ U.card := fun h => bound U us h cl
  obtain rfl : k = 3 := by omega
  let R := Y \ U
  have ry : R ⊆ Y := sdiff_subset
  have cr : R.card = 6 := by unfold R; rw [card_sdiff_of_subset uy]; omega
  obtain ⟨g,hg⟩ := make_pairs hs mu (by change R.card = 2*3; omega)
  have C : NineFind.Core E Y U R g :=
    ⟨hs,hi,no,uy,ry,cr,disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp h').2 h),cl,hg⟩
  have c8 : U.card = 8 := by omega
  by_cases high : ∃ a ∈ R, 1 < (nb E U a).card
  · obtain ⟨a,ha,da⟩ := high
    let P := R.erase a
    have cp : P.card = 5 := by unfold P; rw [card_erase_of_mem ha,cr]
    have pr : P ⊆ R := erase_subset _ _
    have low (b) (hb : b ∈ P) : (nb E U b).card ≤ 1 := by
      by_contra high'
      obtain ⟨W,wy,cw,l⟩ := C.two (pr hb) ha (mem_erase.mp hb).1 (by omega) da
      exact bound W (Subset.trans wy ys) (by omega) l
    let Z := U ∪ P
    have zy : Z ⊆ Y := union_subset uy (Subset.trans pr ry)
    have cz : Z.card = 13 := by
      unfold Z
      rw [card_union_of_disjoint (Disjoint.mono_right pr C.dis),c8,cp]
    have mate : nb E U (g a) = ∅ := eq_empty_of_forall_notMem (fun i hi =>
      mate_none C ha da i (mem_nb.mp hi).1 (mem_nb.mp hi).2)
    have zero : ∃ b ∈ P, (nb E U b).card = 0 :=
      ⟨g a,mem_erase.mpr ⟨(C.diff ha).symm,C.mate ha⟩,by simp [mate]⟩
    have fill : Fill E Z 5 := fun _ ds dc =>
      sev_fill hs hi size red hd hx (Subset.trans zy yn) (Disjoint.mono_right pr C.dis)
        cl low (Or.inr ⟨rfl,zero⟩) cp ds dc
    obtain ⟨I,iz,ci,iso⟩ := isolate C c8
      (fun W wy wc => bound W (Subset.trans wy ys) wc) ha da low
    exact close13 hs size red blue n15 hd (Subset.trans zy ys) cz fill iz ci iso
  have low (a) (ha : a ∈ R) : (nb E U a).card ≤ 1 :=
    Nat.le_of_not_lt (fun p => high ⟨a,ha,p⟩)
  have zy : U ∪ R ⊆ Y := union_subset uy ry
  have cz : (U ∪ R).card = 14 := by rw [card_union_of_disjoint C.dis,c8,cr]
  have fill : Fill E (U ∪ R) 6 := fun _ ds dc =>
    sev_fill hs hi size red hd hx (Subset.trans zy yn) C.dis cl low (Or.inl rfl) cr ds dc
  let I := U \ R.biUnion (nb E U)
  have ci : 5 ≤ I.card := by
    have d := few_seen C low
    have := le_card_sdiff (R.biUnion (nb E U)) U
    unfold I; omega
  have iz : I ⊆ U ∪ R := Subset.trans sdiff_subset subset_union_left
  apply close14 hs size red blue n15 (Subset.trans zy ys) cz fill iz ci
  intro u hu v hv e
  obtain ⟨hu,no⟩ := mem_sdiff.mp hu
  rcases mem_union.mp hv with hv|hv
  · exact cl u hu v hv e
  exact no (mem_biUnion.mpr ⟨v,hv,mem_nb.mpr ⟨hu,hs e⟩⟩)
end Sev

theorem four_seven_on (hs : Sym E) (hi : Irr E) (size : s.card = 29) :
    Has E s 4 ∨ Has (co E) s 7 := by
  by_cases red : Has E s 4
  · exact Or.inl red
  exact Or.inr (by by_contra blue; exact Sev.excluded hs hi size red blue)

theorem four_seven : Exact 4 7 29 :=
  exact_general (n := 7) (by decide) (fun _ hs hi => four_seven_on hs hi (card_fin _))

theorem four_from_seven {n : ℕ} (hn : 7 ≤ n) : Exact 4 n (4*n+1) := by
  by_cases k : n = 7
  · subst n; exact four_seven
  exact four_from_eight (by omega)

#print axioms four_seven
#print axioms four_from_seven
end Fan
