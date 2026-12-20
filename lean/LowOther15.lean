import SevHall
import NoSmall18

/-! Structure of a fifteen-vertex set of red maximum degree three.
The complement has the same red maximum degree at order 29. -/
namespace Fan
open Finset
open scoped Classical
open Witness
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s P Q Y Z A B T W : Finset V} {x y z a b v : V} {k r m : ℕ}

namespace Small15

/-- Reserve one external vertex with one additional blue choice. -/
theorem last_match (sp : P ⊆ s) (sq : Q ⊆ s) (sep : Disjoint P Q)
    (rm : m ≤ r) (qc : 2*r+k+1 ≤ Q.card)
    (hd : ∀ x ∈ Q, (nb E Q x).card < m)
    (pc : k+1 ≤ P.card) (out : ∀ x ∈ P, k ≤ (nb (co E) Q x).card)
    (vp : v ∈ P) (rich : k+1 ≤ (nb (co E) Q v).card) :
    Mat (co E) s (r+k+1) := by
  induction k generalizing P Q s with
  | zero =>
    refine blue_mixed_match (k:=1) (P:={v}) (singleton_subset_iff.mpr (sp vp)) sq
      (Disjoint.mono_left (singleton_subset_iff.mpr vp) sep) rm (by omega) hd (by simp) ?_
    intro w hw
    obtain rfl := mem_singleton.mp hw
    exact rich
  | succ k ih =>
    obtain ⟨u,up,uv⟩ := exists_mem_ne (show 1 < P.card by omega) v
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nb (co E) Q u).card by have := out u up; omega)
    obtain ⟨wq,e⟩ := mem_nb.mp hw
    have diff (a) (ha : a ∈ P) (b) (hb : b ∈ Q) : a ≠ b := by
      rintro rfl
      exact disjoint_left.mp sep ha hb
    have charge (i) : (nb (co E) Q i).card ≤ (nb (co E) (Q.erase w) i).card + 1 := by
      have cover : nb (co E) Q i ⊆ insert w (nb (co E) (Q.erase w) i) := by
        intro h hh
        simp only [mem_insert,mem_nb,mem_erase] at hh ⊢
        grind
      exact le_trans (card_le_card cover) (card_insert_le _ _)
    refine ⟨u,sp up,w,sq wq,e.1,e,ih (P:=P.erase u) (Q:=Q.erase w)
      ?_ ?_ (Disjoint.mono (erase_subset _ _) (erase_subset _ _) sep)
      (by rw [card_erase_of_mem wq]; omega) ?_ (by rw [card_erase_of_mem up]; omega)
      ?_ (mem_erase.mpr ⟨uv.symm,vp⟩) (by have := charge v; omega)⟩
    · intro i hi
      obtain ⟨iu,ip⟩ := mem_erase.mp hi
      exact mem_sdiff.mpr ⟨sp ip,by simp [iu,diff i ip w wq]⟩
    · intro i hi
      obtain ⟨iw,iq⟩ := mem_erase.mp hi
      exact mem_sdiff.mpr ⟨sq iq,by simp [iw,(diff u up i iq).symm]⟩
    · intro i hi
      exact lt_of_le_of_lt (card_le_card (nb_mono E (erase_subset _ _) i))
        (hd i (mem_erase.mp hi).2)
    · intro i hi
      have h := charge i
      have o := out i (mem_erase.mp hi).2
      omega

structure Board (E : V → V → Prop) (s Y : Finset V) : Prop where
  sym : Sym E
  irr : Irr E
  size : s.card = 29
  red : ¬ Has E s 4
  blue : ¬ Has (co E) s 7
  deg : ∀ x ∈ s, 13 ≤ (nb E s x).card
  sub : Y ⊆ s
  card : Y.card = 15
  low : ∀ y ∈ Y, (nb E Y y).card < 4

namespace Board
variable (g : Board E s Y)
include g

theorem other_size : (s \ Y).card = 14 := by
  rw [card_sdiff_of_subset g.sub,g.size,g.card]

theorem pos (hy : y ∈ Y) : 1 ≤ (nb E Y y).card := by
  by_contra bad
  exact g.blue (NarrowFloor.finish g.sym g.irr (by decide) (by decide) g.sub
    (by rw [g.card]) g.low ⟨y,hy,by omega⟩)

theorem outer (hy : y ∈ Y) : (nb (co E) (s \ Y) y).card ≤ 4 := by
  have l := g.low y hy
  have d := g.deg y (g.sub hy)
  have a := outside_count E s Y y
  have b := loss (E:=E) (show y ∉ s \ Y from fun h => (mem_sdiff.mp h).2 hy)
  have c := g.other_size
  omega

theorem inside (hy : y ∈ Y) : 11 ≤ (nb (co E) Y y).card ∧
    ∀ w ∈ nb (co E) Y y, (nb E (nb (co E) Y y) w).card < 4 := by
  have a := colour_balance E hy
  have b := g.low y hy
  have c := g.card
  exact ⟨by omega,fun w hw => lt_of_le_of_lt
    (card_le_card (nb_mono E (nb_sub _ _ _) w)) (g.low w (mem_nb.mp hw).1)⟩

theorem three (hy : y ∈ Y) (qs : Q ⊆ s \ Y) (qc : 3 ≤ Q.card)
    (off : ∀ w ∈ Q, ¬ E y w)
    (opt : ∀ w ∈ Q, 2 ≤ (nb (co E) (nb (co E) Y y) w).card)
    (vq : v ∈ Q) : (nb (co E) (nb (co E) Y y) v).card ≤ 2 := by
  by_contra bad
  obtain ⟨cnt,low⟩ := g.inside hy
  have qb : Q ⊆ nb (co E) s y := by
    intro w hw
    obtain ⟨ws,ny⟩ := mem_sdiff.mp (qs hw)
    exact mem_nb.mpr ⟨ws,fun e => ny (e ▸ hy),off w hw⟩
  have cut : Disjoint Q (nb (co E) Y y) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (qs h)).2 (mem_nb.mp h').1
  exact g.blue ⟨y,g.sub hy,last_match (k:=2) (r:=4) qb (nb_mono (co E) g.sub y) cut
    (by decide) cnt low qc opt vq (by omega)⟩

theorem clique (hy : y ∈ Y) (qs : Q ⊆ s \ Y) (qc : 3 ≤ Q.card)
    (off : ∀ w ∈ Q, ¬ E y w)
    (opt : ∀ w ∈ Q, 2 ≤ (nb (co E) (nb (co E) Y y) w).card)
    (ha : a ∈ Q) (hb : b ∈ Q) (ne : a ≠ b) : E a b := by
  by_contra ab
  obtain ⟨cnt,low⟩ := g.inside hy
  have qb : Q ⊆ nb (co E) s y := by
    intro w hw
    obtain ⟨ws,ny⟩ := mem_sdiff.mp (qs hw)
    exact mem_nb.mpr ⟨ws,fun e => ny (e ▸ hy),off w hw⟩
  have cut : Disjoint Q (nb (co E) Y y) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (qs h)).2 (mem_nb.mp h').1
  apply g.blue
  refine ⟨y,g.sub hy,a,qb ha,b,qb hb,ne,⟨ne,ab⟩,?_⟩
  refine blue_mixed_match (r:=5) (k:=1)
    (sdiff_subset_sdiff qb (Subset.refl ({a,b} : Finset V))) ?_
    (Disjoint.mono_left sdiff_subset cut) (by decide) cnt low ?_ ?_
  · intro v hv
    have out := disjoint_right.mp cut hv
    refine mem_sdiff.mpr ⟨nb_mono (co E) g.sub y hv,?_⟩
    simp only [mem_insert,mem_singleton]; grind
  · have q := le_card_sdiff ({a,b} : Finset V) Q
    have cap : ({a,b} : Finset V).card ≤ 2 := card_le_two
    omega
  · intro w hw
    exact le_trans (by decide : 1 ≤ 2) (opt w (mem_sdiff.mp hw).1)


/-- A blue rectangle of sides at least six and four is impossible.
If blue choices are tight, the four outside vertices form a red clique
complete to the other nine vertices of Y. -/
theorem rectangle (py : P ⊆ Y) (qz : Q ⊆ s \ Y) (pc : 6 ≤ P.card) (qc : 3 ≤ Q.card)
    (sum : 10 ≤ P.card + Q.card) (off : ∀ u ∈ P, ∀ w ∈ Q, ¬ E u w) : False := by
  obtain ⟨y,yp⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨v,vq⟩ := card_pos.mp (show 0 < Q.card by omega)
  have all (w) (hw : w ∈ Q) : P ⊆ nb (co E) Y w := by
    intro i ip
    have wy := (mem_sdiff.mp (qz hw)).2
    exact mem_nb.mpr ⟨py ip,fun e => wy (e ▸ py ip),fun h => off i ip w hw (g.sym h)⟩
  have opt (u) (up : u ∈ P) (w) (hw : w ∈ Q) :
      2 ≤ (nb (co E) (nb (co E) Y u) w).card := by
    have a := inter_est (nb_sub (co E) Y u) (nb_sub (co E) Y w)
    have b := (g.inside (py up)).1
    have c := card_le_card (all w hw)
    have d := g.card
    rw [codeg]
    omega
  have narrow (w) (hw : w ∈ Q) : nb (co E) Y w = P := by
    have upper := g.three (py yp) qz qc (off y yp) (opt y yp) hw
    rw [codeg] at upper
    have a := inter_est (nb_sub (co E) Y y) (nb_sub (co E) Y w)
    have b := (g.inside (py yp)).1
    have d := g.card
    exact (eq_of_subset_of_card_le (all w hw) (by omega)).symm
  have cp : P.card = 6 := by
    have upper := g.three (py yp) qz qc (off y yp) (opt y yp) vq
    rw [codeg] at upper
    have a := inter_est (nb_sub (co E) Y y) (nb_sub (co E) Y v)
    have b := (g.inside (py yp)).1
    have c := g.card
    rw [narrow v vq] at upper a
    omega
  have closed (u) (up : u ∈ P) : nb E Y u ⊆ P := by
    have upper := g.three (py up) qz qc (off u up) (opt u up) vq
    rw [codeg,narrow v vq] at upper
    have eq : nb (co E) P u = nb (co E) Y u ∩ P := by
      ext i
      simp only [mem_nb,mem_inter]
      exact ⟨fun h => ⟨⟨py h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
    rw [← eq] at upper
    have c := colour_balance E up
    have d := g.low u (py up)
    have h := eq_of_subset_of_card_le (nb_mono E py u) (by omega)
    rw [← h]
    exact nb_sub _ _ _
  have cs : (Y \ P).card = 9 := by rw [card_sdiff_of_subset py,g.card,cp]
  have cross (q) (hq : q ∈ Q) (u) (hu : u ∈ Y \ P) : E q u := by
    by_contra bad
    obtain ⟨uy,nu⟩ := mem_sdiff.mp hu
    have qy := (mem_sdiff.mp (qz hq)).2
    exact nu (narrow q hq ▸ (show u ∈ nb (co E) Y q from
      mem_nb.mpr ⟨uy,fun e => qy (e ▸ uy),bad⟩))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Y \ P).card by omega)
  have ay := (mem_sdiff.mp ha).1
  obtain ⟨b,hb⟩ := card_pos.mp (g.pos ay)
  obtain ⟨by',ab⟩ := mem_nb.mp hb
  have nb' : b ∉ P := fun bp =>
    (mem_sdiff.mp ha).2 (closed b bp (mem_nb.mpr ⟨ay,g.sym ab⟩))
  have hb' : b ∈ Y \ P := mem_sdiff.mpr ⟨by',nb'⟩
  have vd : Y \ P ⊆ nb E s v := fun _ h =>
    mem_nb.mpr ⟨g.sub (mem_sdiff.mp h).1,cross v vq _ h⟩
  have cand : Q.erase v ⊆ nb E s v \ {a,b} := by
    intro i ih
    obtain ⟨iv,iq⟩ := mem_erase.mp ih
    obtain ⟨is,ny⟩ := mem_sdiff.mp (qz iq)
    refine mem_sdiff.mpr ⟨mem_nb.mpr ⟨is,g.clique (py yp) qz qc (off y yp)
      (opt y yp) vq iq iv.symm⟩,?_⟩
    simp only [mem_insert,mem_singleton]; grind
  have far : Disjoint (Q.erase v) ((Y \ P) \ {a,b}) := by
    apply disjoint_left.mpr
    intro i ih ij
    exact (mem_sdiff.mp (qz (mem_erase.mp ih).2)).2 (mem_sdiff.mp (mem_sdiff.mp ij).1).1
  have ce := card_erase_add_one vq
  apply g.red
  refine ⟨v,(mem_sdiff.mp (qz vq)).1,a,vd ha,b,vd hb',fun e => g.irr _ (e ▸ ab),ab,?_⟩
  refine across (m:=3) cand (sdiff_subset_sdiff vd (Subset.refl _)) far (by omega) ?_
  intro i hi
  have e : (Y \ P) \ {a,b} ⊆ nb E ((Y \ P) \ {a,b}) i := fun _ h =>
    mem_nb.mpr ⟨h,cross i (mem_erase.mp hi).2 _ (mem_sdiff.mp h).1⟩
  have a' := card_le_card e
  have b' := le_card_sdiff ({a,b} : Finset V) (Y \ P)
  have c' : ({a,b} : Finset V).card ≤ 2 := card_le_two
  omega


theorem rect_small (py : P ⊆ Y) (qz : Q ⊆ s \ Y) (pc : 1 ≤ P.card)
    (sum : 10 ≤ P.card + Q.card) (off : ∀ u ∈ P, ∀ w ∈ Q, ¬ E u w) :
    Q.card ≤ 2 ∧ 8 ≤ P.card := by
  obtain ⟨y,yp⟩ := card_pos.mp pc
  have blue : Q ⊆ nb (co E) (s \ Y) y := by
    intro w hw
    exact mem_nb.mpr ⟨qz hw,fun e => (mem_sdiff.mp (qz hw)).2 (e ▸ py yp),off y yp w hw⟩
  have b := le_trans (card_le_card blue) (g.outer (py yp))
  by_cases q3 : 3 ≤ Q.card
  · exact False.elim (g.rectangle py qz (by omega) q3 sum off)
  omega

theorem missing (hz : z ∈ s \ Y) (r4 : 4 ≤ (nb E Y z).card)
    (q4 : 4 ≤ (nb E (s \ Y) z).card) :
    ∃ A ⊆ nb E Y z, ∃ B ⊆ nb E (s \ Y) z,
      (∀ a ∈ A, ∀ b ∈ B, ¬ E a b) ∧ 8 ≤ A.card ∧
      1 ≤ B.card ∧ (nb E Y z).card + (nb E (s \ Y) z).card < A.card + B.card + 4 := by
  have sep : Disjoint (nb E Y z) (nb E (s \ Y) z) := disjoint_left.mpr
    (fun _ ha hb => (mem_sdiff.mp (mem_nb.mp hb).1).2 (mem_nb.mp ha).1)
  obtain ⟨A,ap,B,bq,off,fail⟩ := absent_cross (nb_mono E g.sub z)
    (nb_mono E (show s \ Y ⊆ s from sdiff_subset) z) sep
    (show ¬ Mat E (nb E s z) 4 from fun h => g.red ⟨z,(mem_sdiff.mp hz).1,h⟩)
  have pa := card_le_card ap
  have qb := card_le_card bq
  have d := g.deg z (mem_sdiff.mp hz).1
  have e := outside_count E s Y z
  have h := g.rect_small (Subset.trans ap (nb_sub E Y z))
    (Subset.trans bq (nb_sub E (s \ Y) z)) (by omega) (by omega) off
  exact ⟨A,ap,B,bq,off,h.2,by omega,fail⟩

theorem eight (hz : z ∈ s \ Y) (r4 : 4 ≤ (nb E Y z).card) :
    8 ≤ (nb E Y z).card := by
  by_contra bad
  have a := g.deg z (mem_sdiff.mp hz).1
  have b := outside_count E s Y z
  obtain ⟨A,ap,_,_,_,ca,_⟩ := g.missing hz r4 (by omega)
  exact bad (le_trans ca (card_le_card ap))

theorem high_side (hs : W ⊆ s \ Y) (high : ∀ w ∈ W, 4 ≤ (nb E Y w).card)
    (hz : z ∈ W) : (nb E W z).card < 4 := by
  by_contra bad
  have t := card_le_card (nb_mono E hs z)
  obtain ⟨A,ap,B,bq,off,ca,cb,fail⟩ := g.missing (hs hz) (high z hz) (by omega)
  have sub : B ⊆ (s \ Y) \ W := by
    intro v hv
    refine mem_sdiff.mpr ⟨(mem_nb.mp (bq hv)).1,?_⟩
    intro vw
    have a := g.eight (hs vw) (high v vw)
    have dis : Disjoint A (nb E Y v) := disjoint_left.mpr
      (fun i ih ij => off i ih v hv (g.sym (mem_nb.mp ij).2))
    have l := card_le_card (union_subset (Subset.trans ap (nb_sub E Y z)) (nb_sub E Y v))
    rw [card_union_of_disjoint dis] at l
    have := g.card
    omega
  have small : (nb E W z).card ≤ 3 := by
    have cut : Disjoint B (nb E W z) :=
      disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (sub h)).2 (mem_nb.mp h').1)
    have cnt := card_le_card (union_subset bq (nb_mono E hs z))
    rw [card_union_of_disjoint cut] at cnt
    have u := card_le_card ap
    omega
  omega


/-- At most two vertices of the complement have under four red neighbours in Y. -/
theorem exceptional (ls : A ⊆ s \ Y) (poor : ∀ a ∈ A, (nb E Y a).card < 4) :
    A.card ≤ 2 := by
  have ingress (a) (ha : a ∈ A) : 12 ≤ (nb (co E) Y a).card := by
    have f := loss (E:=E) (mem_sdiff.mp (ls ha)).2
    have p := poor a ha
    have c := g.card
    omega
  have bound (v) (hv : v ∈ Y) : (nb (co E) A v).card ≤ 2 := by
    by_contra bad
    obtain ⟨cnt,low⟩ := g.inside hv
    have sep : Disjoint (nb (co E) A v) (nb (co E) Y v) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (ls (mem_nb.mp h).1)).2 (mem_nb.mp h').1
    apply g.blue
    refine ⟨v,g.sub hv,blue_mixed_match (r:=4) (k:=3)
      (nb_mono _ (Subset.trans ls sdiff_subset) v) (nb_mono _ g.sub v) sep
      (by decide) cnt low (by omega) ?_⟩
    intro u hu
    have f := inter_est (nb_sub (co E) Y v) (nb_sub (co E) Y u)
    have p := ingress u (mem_nb.mp hu).1
    have c := g.card
    rw [codeg]; omega
  have coSym : Sym (co E) := fun _ _ h => ⟨h.1.symm,fun e => h.2 (g.sym e)⟩
  have budget : A.card * 12 ≤ Y.card * 2 := by
    calc
      A.card * 12 = ∑ _a ∈ A, (12 : ℕ) := (sum_const_nat (by intros; rfl)).symm
      _ ≤ ∑ a ∈ A, (nb (co E) Y a).card := sum_le_sum ingress
      _ = ∑ v ∈ Y, (nb (co E) A v).card := degree_switch coSym A Y
      _ ≤ ∑ _v ∈ Y, (2 : ℕ) := sum_le_sum bound
      _ = Y.card * 2 := sum_const_nat (by intros; rfl)
  rw [g.card] at budget
  omega

theorem upper (ts : T ⊆ s) (hd : ∀ v ∈ T, (nb E T v).card < 4) : T.card ≤ 15 := by
  by_contra bad
  have lo (v) (hv : v ∈ T) : 2 ≤ (nb E T v).card := by
    by_contra low
    have c := colour_balance E hv
    apply g.blue
    refine ⟨v,ts hv,mat_mono (blue_match_general (by decide : 4 ≤ 7)
      (show 2*7 ≤ (nb (co E) T v).card by omega) ?_) (nb_mono _ ts v)⟩
    intro w hw
    exact lt_of_le_of_lt (card_le_card (nb_mono E (nb_sub _ _ _) w)) (hd w (mem_nb.mp hw).1)
  have mt := matching_from_degrees (k:=5) g.sym g.irr (by decide) hd lo (by omega)
  have sep : Disjoint T (s \ T) := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
  have out (v) (hv : v ∈ T) : (nb (co E) (s \ T) v).card ≤ (s \ T).card - 10 := by
    have d := g.deg v (ts hv)
    have c := hd v hv
    have part := outside_count E s T v
    have b := loss (E:=E) (disjoint_left.mp sep hv)
    omega
  have budget := basic_cost (k:=2) g.sym ts sdiff_subset sep g.red out mt
  have c := g.size
  have add := card_sdiff_add_card_eq_card ts
  have pos : 10 ≤ (s \ T).card := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
    have d := g.deg v (ts hv)
    have h := hd v hv
    have part := outside_count E s T v
    have f := card_le_card (nb_sub E (s \ T) v)
    omega
  omega

theorem conclusion (z) (hz : z ∈ s \ Y) : (nb E (s \ Y) z).card < 4 := by
  let Z := s \ Y
  let L := Z.filter (fun v => (nb E Y v).card < 4)
  let H := Z \ L
  let T := s \ H
  have ls : L ⊆ Z := filter_subset _ _
  have hs : H ⊆ Z := sdiff_subset
  have high (v) (hv : v ∈ H) : 4 ≤ (nb E Y v).card := by
    obtain ⟨vz,nl⟩ := mem_sdiff.mp hv
    exact Nat.le_of_not_lt (fun h => nl (mem_filter.mpr ⟨vz,h⟩))
  have cl := g.exceptional ls (fun _ h => (mem_filter.mp h).2)
  have cz : Z.card = 14 := g.other_size
  have ch : H.card + L.card = Z.card := card_sdiff_add_card_eq_card ls
  have hsub : H ⊆ s := Subset.trans hs sdiff_subset
  have ct : T.card + H.card = s.card := card_sdiff_add_card_eq_card hsub
  have outer (v) (hv : v ∈ T) : 10 ≤ (nb E H v).card + L.card := by
    obtain ⟨vs,nh⟩ := mem_sdiff.mp hv
    have low : (nb E Y v).card < 4 := by
      by_cases vy : v ∈ Y
      · exact g.low v vy
      by_contra bad
      apply nh
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨vs,vy⟩,fun h => bad (mem_filter.mp h).2⟩
    have d := g.deg v vs
    have a := outside_count E s Y v
    have b := outside_count E Z L v
    have c := card_le_card (nb_sub E L v)
    change (nb E (Z \ L) v).card + L.card ≥ 10
    unfold Z at *
    omega
  have inn : ∀ w ∈ T, (nb E T w).card < 4 := by
    apply many_outside g.red (show T ⊆ s from sdiff_subset)
    intro a ha b hb
    have eq : s \ T = H := by
      ext i
      simp only [T,mem_sdiff]
      exact ⟨fun h => Classical.byContradiction fun e => h.2 ⟨h.1,e⟩,
        fun h => ⟨hsub h,fun f => f.2 h⟩⟩
    rw [eq]
    have u := inter_est (nb_sub E H a) (nb_sub E H b)
    have v := outer a ha
    have w := outer b hb
    omega
  have up : T.card ≤ 15 := g.upper sdiff_subset inn
  have size := g.size
  have eq : H = Z := eq_of_subset_of_card_le hs (by omega)
  have low (v) (hv : v ∈ H) : (nb E H v).card < 4 := g.high_side hs high hv
  rw [eq] at low
  exact low z hz

end Board
end Small15

theorem low_other15 (hs : Sym E) (hi : Irr E) (size : s.card = 29)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 7)
    (dg : ∀ x ∈ s, 13 ≤ (nb E s x).card)
    (ys : Y ⊆ s) (cy : Y.card = 15) (low : ∀ y ∈ Y, (nb E Y y).card < 4) :
    ∀ z ∈ s \ Y, (nb E (s \ Y) z).card < 4 :=
  (show Small15.Board E s Y from ⟨hs,hi,size,red,blue,dg,ys,cy,low⟩).conclusion

#print axioms low_other15
end Fan
