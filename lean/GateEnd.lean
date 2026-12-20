import Across
import LowSix

/-! An independent set of order 2n−2 is impossible in a counterexample. -/
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V} {n : ℕ}
namespace Gate
variable (g : Gate E s t n)
include g

theorem to_clique {x : V} (hx : x ∈ s \ t) (good : 3 ≤ (nb E t x).card) :
    2*n ≤ (nb E t x).card + 5 := by
  have h0 := (mem_sdiff.mp hx).1
  have l := min_strong g.sym g.irr g.red g.blue g.large g.size x h0
  have part := outside_count E s t x
  have hard : ¬ Mat E (nb E t x ∪ nb E (s \ t) x) 3 := by
    intro m
    exact g.red ⟨x,h0,mat_mono m (union_subset (nb_mono E g.sub x) (nb_mono E sdiff_subset x))⟩
  have k := g.small_right (nb_sub E t x) (nb_sub E (s \ t) x) good hard
  have hn := g.large
  by_contra bad
  exact hard (g.block3 (nb_sub E t x) (nb_sub E (s \ t) x) (by omega) (by omega))

theorem closed : False := by
  let Y := (s \ t).filter (fun x => 3 ≤ (nb E t x).card)
  have sub : Y ⊆ s \ t := filter_subset _ _
  have ys : Y ⊆ s := Subset.trans sub sdiff_subset
  have hn := g.large
  have ct := g.ct
  have sz := g.size
  have cy := card_sdiff_add_card_eq_card g.sub
  have big : 2*n+1 ≤ Y.card := by
    have f := g.fewLow
    have a := card_filter_add_card_filter_not (s := s \ t)
      (fun z => (nb E t z).card ≤ 2)
    have b : ((s \ t).filter (fun z => ¬ (nb E t z).card ≤ 2)) ⊆ Y := by
      intro z hz
      obtain ⟨h,hz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h,by omega⟩
    have e := card_le_card b
    omega
  have ts : t ⊆ s \ Y := by
    intro x hx
    exact mem_sdiff.mpr ⟨g.sub hx,fun h => (mem_sdiff.mp (sub h)).2 hx⟩
  have ex (x) (hx : x ∈ Y) : 2*n ≤ (nb E t x).card + 5 :=
    g.to_clique (sub hx) (mem_filter.mp hx).2
  have outside (x) (hx : x ∈ Y) (y) (hy : y ∈ Y) :
      3 ≤ (nb E (s \ Y) x ∩ nb E (s \ Y) y).card := by
    refine le_trans ?_ (card_le_card (inter_subset_inter (nb_mono E ts x) (nb_mono E ts y)))
    have a := ex x hx
    have b := ex y hy
    have c := inter_est (nb_sub E t x) (nb_sub E t y)
    omega
  have hd := three_out g.sym g.irr g.red ys outside
  have tot := card_sdiff_add_card_eq_card ys
  have many (x) (hx : x ∈ Y) : 2*n ≤ (nb E (s \ Y) x).card + 3 := by
    have a := hd x hx
    have b := outside_count E s Y x
    have c := min_strong g.sym g.irr g.red g.blue hn sz x (ys hx)
    omega
  have outside' (x) (hx : x ∈ Y) (y) (hy : y ∈ Y) :
      6 ≤ (nb E (s \ Y) x ∩ nb E (s \ Y) y).card := by
    have a := many x hx
    have b := many y hy
    have c := inter_est (nb_sub E (s \ Y) x) (nb_sub E (s \ Y) y)
    omega
  have iso := centre6 g.sym g.irr g.red ys (by omega) outside' hd
  exact g.blue (finish_blue g.sym g.irr (by omega) ys big hd iso)
end Gate

theorem exclude_near_clique (hs : Sym E) (hi : Irr E) (hn : 6 ≤ n) (size : s.card = 4*n+1)
    (red : ¬ Has E s 3) (blue : ¬ Has (co E) s n)
    (sub : t ⊆ s) (big : 2*n-2 ≤ t.card) (cl : ∀ a ∈ t, ∀ b ∈ t, ¬ E a b) : False := by
  obtain ⟨x,xt,hx⟩ := exists_subset_card_eq big
  have g : Gate E s x n := ⟨hs,hi,red,blue,hn,size,Subset.trans xt sub,hx,
    fun a ha b hb => cl a (xt ha) b (xt hb)⟩
  exact g.closed

#print axioms exclude_near_clique
end Fan
