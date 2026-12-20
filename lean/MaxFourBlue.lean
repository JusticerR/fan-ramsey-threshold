import MaxFourCore

/-!
The auxiliary set Q has at least six active vertices and no red
three-matching. A vertex of red degree four would have to meet every
red two-matching. This ensures that any eight points of Q contain four
disjoint blue edges.
-/
namespace Fan.MaxFour
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z Q U R T : Finset V} {x y z w u : V}

/-- Removing a high-degree vertex lowers the matching number unless
all active vertices lie in its closed neighbourhood. -/
theorem drop_four (hs : Sym E) (hi : Irr E) (hx : x ∈ Q)
    (dx : (nb E Q x).card = 4) (many : 6 ≤ (active E Q).card)
    (no : ¬ Mat E Q 3) : ¬ Mat E (Q.erase x) 2 := by
  intro mt
  have eq : nb E (Q.erase x) x = nb E Q x := by
    ext i
    have n := hi x
    simp only [mem_nb,mem_erase]
    grind
  have h := mandatory_subset (k:=1) hs hi (erase_subset x Q) hx (notMem_erase _ _)
    (by rw [eq,dx]) mt no
  have sub : active E Q ⊆ insert x (nb E Q x) := by
    intro i ia
    by_cases m : i ∈ insert x (active E (Q.erase x))
    · rw [← eq]
      exact insert_subset_insert x h.1 m
    exact mem_insert_of_mem (after_delete hs Q x (mem_sdiff.mpr ⟨ia,m⟩))
  have t := le_trans (card_le_card sub) (card_insert_le x (nb E Q x))
  omega

/-- For six vertices of red matching number at most one and maximum
red degree four, the blue graph has a perfect matching. -/
theorem blue_three (hi : Irr E) (cu : 6 ≤ U.card)
    (hd : ∀ v ∈ U, (nb E U v).card ≤ 4) (no : ¬ Mat E U 2) :
    Mat (co E) U 3 := by
  by_cases low : ∀ v ∈ U, (nb E U v).card < 3
  · exact blue_match_general (by decide : 3 ≤ 3) cu low
  push Not at low
  obtain ⟨x,hx,dx⟩ := low
  have c := colour_balance E hx
  have d := hd x hx
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (nb (co E) U x).card by omega)
  obtain ⟨au,xa⟩ := mem_nb.mp ha
  refine ⟨x,hx,a,au,xa.1,xa,Uniform.clique_matching (m:=2) ?_ ?_⟩
  · have t := le_card_sdiff ({x,a} : Finset V) U
    have b : ({x,a} : Finset V).card ≤ 2 := card_le_two
    omega
  intro i ih j jh ij
  refine ⟨ij,?_⟩
  intro e
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset V).card < (nb E U x).card from lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨wu,xw⟩ := mem_nb.mp hw
  have ne : x ≠ w := by rintro rfl; exact hi x xw
  apply no
  refine ⟨x,hx,w,wu,ne,xw,i,?_,j,?_,ij,e,trivial⟩ <;>
    simp only [mem_sdiff,mem_insert,mem_singleton] at ih jh nw ⊢ <;> grind

theorem blue_four (hs : Sym E) (hi : Irr E)
    (tq : T ⊆ Q) (ct : 8 ≤ T.card) (many : 6 ≤ (active E Q).card)
    (hd : ∀ v ∈ Q, (nb E Q v).card ≤ 4) (no : ¬ Mat E Q 3) :
    Mat (co E) T 4 := by
  by_cases low : ∀ v ∈ T, (nb E T v).card < 4
  · exact blue_match_general (by decide : 4 ≤ 4) ct low
  push Not at low
  obtain ⟨x,hx,dx⟩ := low
  have u := hd x (tq hx)
  have v := card_le_card (nb_mono E tq x)
  have er := drop_four hs hi (tq hx) (by omega) many no
  have c := colour_balance E hx
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (nb (co E) T x).card by omega)
  obtain ⟨at',xa⟩ := mem_nb.mp ha
  have uq : T \ {x,a} ⊆ Q.erase x := by
    intro i ih
    obtain ⟨it,ne⟩ := mem_sdiff.mp ih
    exact mem_erase.mpr ⟨fun e => ne (mem_insert.mpr (Or.inl e)),tq it⟩
  refine ⟨x,hx,a,at',xa.1,xa,blue_three hi ?_ ?_ (fun h => er (mat_mono h uq))⟩
  · have t := le_card_sdiff ({x,a} : Finset V) T
    have b : ({x,a} : Finset V).card ≤ 2 := card_le_two
    omega
  · have sub := Subset.trans uq (erase_subset _ _)
    exact fun i ih => le_trans (card_le_card (nb_mono E sub i)) (hd i (sub ih))


namespace Board
variable (g : Board E s Y Z)
include g

theorem leaf_data (mat : Mat E Z 3)
    (hz : z ∈ Z) (dz : (nb E Z z).card = 1) :
    6 ≤ (active E (nb (co E) Z z)).card ∧ ¬ Mat E (nb (co E) Z z) 3 := by
  obtain ⟨w,hw⟩ := card_eq_one.mp dz
  have wz : w ∈ nb E Z z := by rw [hw]; simp
  obtain ⟨wz',zw⟩ := mem_nb.mp wz
  have ne : z ≠ w := fun h => g.irr z (h ▸ zw)
  let Q := nb (co E) Z z
  have inQ (i) (iz : i ∈ Z) (n : i ≠ z) (n' : i ≠ w) : i ∈ Q := by
    refine mem_nb.mpr ⟨iz,n.symm,?_⟩
    intro zi
    have inz := mem_nb.mpr ⟨iz,zi⟩
    rw [hw] at inz
    exact n' (mem_singleton.mp inz)
  have cover : Z ⊆ insert w (nb E Z w ∪ active E Q) := by
    intro i iz
    by_cases iw : i = w
    · exact mem_insert.mpr (Or.inl iw)
    apply mem_insert_of_mem
    by_cases wi : E w i
    · exact mem_union_left _ (mem_nb.mpr ⟨iz,wi⟩)
    have iq := inQ i iz (fun h => wi (h.symm ▸ g.sym zw)) iw
    obtain ⟨j,hj⟩ := card_pos.mp (g.nonisolated mat iz)
    obtain ⟨jz,ij⟩ := mem_nb.mp hj
    have jn : j ≠ z := by
      rintro rfl
      exact (mem_nb.mp iq).2.2 (g.sym ij)
    have jw : j ≠ w := fun e => wi (e ▸ g.sym ij)
    have jq := inQ j jz jn jw
    exact mem_union_right _ (mem_active.mpr ⟨iq,card_pos.mpr ⟨j,mem_nb.mpr ⟨jq,ij⟩⟩⟩)
  constructor
  · have h := le_trans (card_le_card cover) (card_insert_le w _)
    have b := card_union_le (nb E Z w) (active E Q)
    have d := g.bound w wz'
    have c := g.cz
    change 6 ≤ (active E Q).card
    omega
  · intro h
    apply g.no
    refine ⟨z,hz,w,wz',ne,zw,mat_mono h ?_⟩
    intro i iq
    obtain ⟨iz,zi⟩ := mem_nb.mp iq
    refine mem_sdiff.mpr ⟨iz,?_⟩
    simp only [mem_insert,mem_singleton]
    exact fun e => e.elim (fun h => zi.1 h.symm) (fun h => zi.2 (h.symm ▸ zw))

theorem contradiction (mat : Mat E Z 3) : False := by
  obtain ⟨z,hz,dz,rest⟩ := g.unmatched_leaf mat
  obtain ⟨many,no⟩ := g.leaf_data mat hz dz
  let P := nb (co E) Y z
  let Q := nb (co E) Z z
  have qz : Q ⊆ Z := nb_sub _ _ _
  have py : P ⊆ Y := nb_sub _ _ _
  have ps : P ⊆ nb (co E) s z := nb_mono _ g.ys _
  have qs : Q ⊆ nb (co E) s z := nb_mono _ g.zs _
  have sep := Disjoint.mono py qz g.sep
  have cq : 10 ≤ Q.card := by
    have c := colour_balance E hz
    have b := g.cz
    unfold Q
    omega
  have cp : 2 ≤ P.card := g.two_missed hz (by omega)
  obtain ⟨v,hv,w,hw,vw⟩ := one_lt_card.mp cp
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (nb (co E) Q v).card from
    lt_of_lt_of_le (by decide) (g.options hz (by omega) rest v hv))
  obtain ⟨j,hj,ji⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset V).card < (nb (co E) Q w).card by
      rw [card_singleton]
      exact g.options hz (by omega) rest w hw)
  obtain ⟨iq,vi⟩ := mem_nb.mp hi
  obtain ⟨jq,wj⟩ := mem_nb.mp hj
  have u : 8 ≤ (Q \ {i,j}).card := by
    have t := le_card_sdiff ({i,j} : Finset V) Q
    have b : ({i,j} : Finset V).card ≤ 2 := card_le_two
    omega
  have low (a) (ha : a ∈ Q) : (nb E Q a).card ≤ 4 :=
    le_trans (card_le_card (nb_mono E qz a)) (g.bound a (qz ha))
  have endgame := blue_four g.sym g.irr sdiff_subset u many low no
  have nv := disjoint_left.mp sep hv
  have nw := disjoint_left.mp sep hw
  have ws := ps hw
  have js := qs jq
  simp only [mem_singleton] at ji
  apply g.blue
  refine ⟨z,g.zs hz,v,ps hv,i,qs iq,vi.1,vi,w,?_,j,?_,wj.1,wj,mat_mono endgame ?_⟩
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · intro a ha
    have aq := (mem_sdiff.mp ha).1
    have as' := qs aq
    simp only [mem_sdiff,mem_insert,mem_singleton] at ha ⊢
    grind

end Board
end Fan.MaxFour

namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y : Finset V}

theorem no_small13_maxfour (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (ys : Y ⊆ s) (cy : Y.card = 13)
    (low : ∀ y ∈ Y, (nb E Y y).card < 4)
    (hiY : ∀ z ∈ s \ Y, 7 ≤ (nb E Y z).card ∧ (nb E (s \ Y) z).card ≤ 4)
    (eq : ∃ z ∈ s \ Y, (nb E (s \ Y) z).card = 4) (nm : ¬ Mat E (s \ Y) 4) : False := by
  let Z := s \ Y
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint Y Z := disjoint_sdiff_self_right
  have zy : s \ Z = Y := by
    ext i
    simp only [Z,mem_sdiff]
    grind
  have cz : Z.card = 12 := by unfold Z; rw [card_sdiff_of_subset ys,size,cy]
  have g : MaxFour.Board E s Y Z :=
    ⟨⟨hs,hi,red,blue,dg,ys,zs,sep,rfl,zy,cy,cz,low,fun z hz => le_trans (by decide) (hiY z hz).1⟩,
      size,fun z hz => (hiY z hz).1,fun z hz => (hiY z hz).2,nm⟩
  obtain ⟨x,hx,dx⟩ := eq
  exact g.contradiction (g.has_three hx dx)

#print axioms no_small13_maxfour
end Fan
