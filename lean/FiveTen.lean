import TenSplit
import TenBal17
import TenUnbal17
import TenUnbal
import TenNotHigh
import RoundThree

/-! The exact first value for F₅, including the order-41 upper bound. -/
namespace Fan
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}

theorem min18only (hs : Sym E) (hi : Irr E) (size : s.card = 41)
    (red : ¬ Has E s 5) (blue : ¬ Has (co E) s 10) :
    (∀ x ∈ s, 18 ≤ (nb E s x).card) ∧ ∃ x ∈ s, (nb E s x).card = 18 := by
  have dg (x) (hx : x ∈ s) : 17 ≤ (nb E s x).card := by
    have := critical_floor hs hi (by decide) (by decide) (by decide) size red blue x hx
    omega
  have bound (x) (hx : x ∈ s) : 18 ≤ (nb E s x).card := by
    by_contra bad
    have h : s.erase x ⊆ nb E s x ∪ nb (co E) s x := by
      intro y hy
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      by_cases e : E x y
      · exact mem_union.mpr (Or.inl (mem_nb.mpr ⟨hy,e⟩))
      · exact mem_union.mpr (Or.inr (mem_nb.mpr ⟨hy,Ne.symm hne,e⟩))
    have c := le_trans (card_le_card h) (card_union_le _ _)
    rw [card_erase_of_mem hx,size] at c
    obtain ⟨u,sub,uc⟩ := exists_subset_card_eq
      (show 2*10+5-2 ≤ (nb (co E) s x).card by omega)
    have us : u ⊆ s := fun _ h => (mem_nb.mp (sub h)).1
    have nbm : ¬ Mat (co E) u 10 := fun mt => blue ⟨x,hx,mat_mono mt sub⟩
    obtain ⟨b,bu,hc,cl⟩ := second_rigid (n:=10) (m:=5) hs hi (by omega : 3 ≤ 5) (by omega) (by omega : u.card = 2*10+5-2) (fun h' => red (has_mono h' us)) nbm
    have xc (a) (ha : a ∈ b) : co E x a := (mem_nb.mp (sub (bu ha))).2
    have xt : x ∉ b := fun h' => (xc x h').1 rfl
    have sz : 18 ≤ (insert x b).card := by rw [card_insert_of_notMem xt]; omega
    have ss : insert x b ⊆ s := insert_subset hx (fun _ h' => us (bu h'))
    have cl' : ∀ a ∈ insert x b, ∀ w ∈ insert x b, ¬ E a w := by
      intro a ha w hw
      rcases mem_insert.mp ha with rfl | ma <;> rcases mem_insert.mp hw with rfl | mw
      · exact hi _
      · exact (xc _ mw).2
      · exact fun e => (xc _ ma).2 (hs e)
      · exact cl _ ma _ mw
    obtain ⟨v,vt,cv⟩ := exists_subset_card_eq sz
  
    have vc := fun z hz w hw => cl' z (vt hz) w (vt hw)
    obtain ⟨Y,ys,lb,xy,iy,iz⟩ := ten_split hs hi ⟨rfl,rfl⟩ (l:=2) (.inl rfl) size red blue
      (fun y hy => by have := dg y hy; omega) (Subset.trans vt ss) cv vc
    by_cases big : 22 ≤ Y.card
    · exact ten_unbal17 hs hi size red blue dg ys big iy xy cv vc
    have lb1 := lb rfl
    by_cases bal : Y.card = 21
    · exact ten_bal17 hs hi size red blue ys bal iy iz xy cv vc
    omega
  refine ⟨bound,?_⟩
  by_contra h
  apply ten_not_high hs hi size red blue
  intro y hy
  have := bound y hy
  have ne : (nb E s y).card ≠ 18 := fun p => h ⟨y,hy,p⟩
  omega

theorem ten_end (hs : Sym E) (hi : Irr E) (size : s.card = 41)
    (red : ¬ Has E s 5) (blue : ¬ Has (co E) s 10) : False := by
  obtain ⟨hd,x,hx,dx⟩ := min18only hs hi size red blue
  obtain ⟨X,xs,cx,cl⟩ := min_clique hs hi (by decide) (by decide) size red blue hx (by omega)
  obtain ⟨W,ws,_,_,iw,iw'⟩ := ten_split hs hi ⟨rfl,rfl⟩ (l:=4) (.inr rfl)
    size red blue (fun y hy => by have := hd y hy; omega) xs cx cl
  obtain ⟨Y,ys,big,iy,iz⟩ := select_large_side hs hi (n:=10) (m:=5) size ⟨W,ws,iw,iw'⟩
  by_cases more : 22 ≤ Y.card
  · exact ten_unbal hs hi size red blue hd ys more iy iz
  have cy : Y.card = 21 := by omega
  let Z := s \ Y
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint Y Z := disjoint_left.mpr (fun _ h hz => (mem_sdiff.mp hz).2 h)
  have cz : Z.card = 20 := by unfold Z; rw [card_sdiff_of_subset ys,size,cy]
  have many (z) (hz : z ∈ Z) (w) (hw : w ∈ Z) :
      2*5 ≤ (nb E Y z ∩ nb E Y w).card + (nb E Z z).card := by
    have c := inter_est (nb_sub E Y z) (nb_sub E Y w)
    have a := hd z (zs hz)
    have b := hd w (zs hw)
    have l := iz w hw
    have p := outside_count E s Y z
    have q := outside_count E s Y w
    unfold Z at *
    omega
  have mt := Witness.exists_match hs hi (by decide) (by decide) (by decide)
    blue ys (by omega) iy
  have loss_bound (y) (hy : y ∈ Y) : (nb (co E) Z y).card ≤ 6 := by
    have a := hd y (ys hy)
    have q := outside_count E s Y y
    have l := iy y hy
    have v := loss (E:=E) (disjoint_left.mp sep hy)
    unfold Z at *
    omega
  have c := cost_adaptive hs (by decide) ys zs sep red blue (by omega)
    many iz loss_bound mt
  omega


theorem five_ten : Exact 5 10 41 := by
  apply exact_general (n:=10) (by decide)
  intro E hs hi
  by_cases red : Has E univ 5
  · exact Or.inl red
  right
  by_contra blue
  exact ten_end hs hi (card_fin _) red blue

theorem precise_threshold_five {m n : ℕ} (hm : 5 ≤ m) (hn : m ≤ n) :
    Exact m n (4*n+1) ↔ m*(m-1)/2 ≤ n := by
  by_cases h : 6 ≤ m
  · exact precise_threshold_six h hn
  have : m = 5 := by omega
  subst m
  constructor
  · intro e
    have p := necessary (by decide : 4 ≤ 5) hn e
    omega
  intro p
  by_cases h : n = 10
  · subst n; exact five_ten
  exact five_from_eleven (by omega)

theorem last_pair : GoodnessConjecture ↔ Exact 4 6 25 := by
  rw [reduction_two]
  exact ⟨And.left, fun p => ⟨p,five_ten⟩⟩

#check five_ten
#check precise_threshold_five
#check last_pair
#print axioms min18only
#print axioms ten_end
#print axioms five_ten
#print axioms precise_threshold_five
#print axioms last_pair
end Fan
