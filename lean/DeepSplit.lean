import SevHall
import ForcedMinimum
import DeepPent

/-! A clique of order 2n−4 yields a partition with small red degree
on both sides, by applying the empty rectangle criterion twice. -/
namespace Fan
open Finset
open scoped Classical
open Witness
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {s X Y Z L : Finset V} {m n : ℕ}

theorem deep_split (hs : Sym E) (hi : Irr E)
    (pm : (m=5 ∧ n=11) ∨ (m=6 ∧ n=15) ∨ (m=5 ∧ n=10))
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (dg : ∀ x ∈ s, 2*n+3 ≤ (nb E s x).card + m)
    (dg' : ∀ x ∈ s, 19 ≤ (nb E s x).card)
    (xs : X ⊆ s) (cx : X.card = 2*n-4)
    (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) :
    ∃ Y ⊆ s, (∀ y ∈ Y, (nb E Y y).card < m) ∧
      ∀ z ∈ s \ Y, (nb E (s \ Y) z).card < m := by
  let T := s \ X
  let H := T.filter (fun h => m ≤ (nb E X h).card)
  let L := T \ H
  let Z := s \ H
  have ht : H ⊆ T := filter_subset _ _
  have ts : T ⊆ s := sdiff_subset
  have hsub := Subset.trans ht ts
  have zs : Z ⊆ s := sdiff_subset
  have lt' : L ⊆ T := sdiff_subset
  have tx : T.card = 2*n+5 := by
    have q := card_sdiff_add_card_eq_card xs
    unfold T; omega
  have ch : L.card + H.card = T.card := card_sdiff_add_card_eq_card ht
  have sl (a) (ha : a ∈ L) : (nb E X a).card < m := by
    obtain ⟨h,nh⟩ := mem_sdiff.mp ha
    exact Nat.lt_of_not_ge fun b => nh (mem_filter.mpr ⟨h,b⟩)
  have miss (x) (hx : x ∈ X) : (nb (co E) L x).card ≤ 4 := by
    by_contra bad
    have sq : X.erase x ⊆ nb (co E) s x := by
      intro u hu
      obtain ⟨ne,h⟩ := mem_erase.mp hu
      exact mem_nb.mpr ⟨xs h,ne.symm,cl _ hx _ h⟩
    have sep : Disjoint (nb (co E) L x) (X.erase x) := disjoint_left.mpr
      fun _ hv hw => (mem_sdiff.mp (lt' (mem_nb.mp hv).1)).2 (mem_erase.mp hw).2
    apply blue
    refine ⟨x,xs hx,?_⟩
    rw [← Nat.sub_add_cancel (show 5 ≤ n by omega)]
    apply blue_mixed_match (m:=1) (nb_mono (co E) (Subset.trans lt' ts) x)
      sq sep (by omega) (by rw [card_erase_of_mem hx]; omega) _ (by omega)
    · intro a ha
      have al := (mem_nb.mp ha).1
      have low := sl a al
      have e := loss (E:=E) (mem_sdiff.mp (lt' al)).2
      have v : nb (co E) X a ⊆ insert x (nb (co E) (X.erase x) a) := by
        intro b hb
        simp only [mem_nb,mem_insert,mem_erase] at hb ⊢
        grind
      have p := le_trans (card_le_card v) (card_insert_le _ _)
      omega
    intro v hv
    have nil : nb E (X.erase x) v = ∅ := eq_empty_of_forall_notMem
      (fun w hw => cl v (mem_erase.mp hv).2 w (mem_erase.mp (mem_nb.mp hw).1).2 (mem_nb.mp hw).2)
    simp [nil]
  have lc : L.card ≤ 5 := by
    have c := cost (a:=X.card+1-m) (b:=4) (T:=X) (Z:=L) hs (by
      intro a ha
      have e := loss (E:=E) (mem_sdiff.mp (lt' ha)).2
      have l := sl a ha
      omega) miss
    rw [cx] at c
    rcases pm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have small (h) (hh : h ∈ H) : m + X.card ≤ 2*(nb E X h).card := by
    by_contra bad
    have dx := dg h (hsub hh)
    have ex := dg' h (hsub hh)
    have d := outside_count E s X h
    change _ ≤ (nb E T h).card + _ at d
    have high : m ≤ (nb E X h).card := (mem_filter.mp hh).2
    have sep : Disjoint (nb E X h) (nb E T h) := disjoint_left.mpr
      fun _ u v => (mem_sdiff.mp (mem_nb.mp v).1).2 (mem_nb.mp u).1
    obtain ⟨A,ap,B,bq,off,large⟩ := absent_cross (nb_mono E xs h) (nb_mono E ts h)
      sep (fun mt => red ⟨h,hsub hh,mt⟩)
    have ax := Subset.trans ap (nb_sub E X h)
    have bt := Subset.trans bq (nb_sub E T h)
    have u := card_le_card ap
    have v := card_le_card bq
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    have sa : nb E s a ⊆ T \ B := by
      intro x hx
      obtain ⟨us,e⟩ := mem_nb.mp hx
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨us,fun j => cl a (ax ha) x j e⟩,
        fun k => off a ha x k e⟩
    have g := dg a (xs (ax ha))
    have k := card_le_card sa
    rw [card_sdiff_of_subset bt] at k
    apply blue
    have p := rectangle_fan (r:=n-5) (l:=5) (k:=0) hs xs cl ax bt off
      True.intro (by omega) (by omega) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 5 ≤ n)] at p
  have xz : X ⊆ s \ H := fun u hu => mem_sdiff.mpr ⟨xs hu,fun k => (mem_sdiff.mp (ht k)).2 hu⟩
  have lowH := many_outside red hsub (by
    intro x hx y hy
    apply le_trans _ (card_le_card (inter_subset_inter (nb_mono E xz x) (nb_mono E xz y)))
    have a := small x hx
    have b := small y hy
    have c := inter_est (nb_sub E X x) (nb_sub E X y)
    omega)
  refine ⟨H,hsub,lowH,?_⟩
  have fromX (x) (hx : x ∈ X) : nb E Z x ⊆ L := by
    intro u hu
    obtain ⟨h,e⟩ := mem_nb.mp hu
    obtain ⟨us,nn⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨us,fun ux => cl x hx u ux e⟩,nn⟩
  have cap (x) (hx : x ∈ Z) : (nb E Z x).card + 2 ≤ m+L.card := by
    by_cases h : x ∈ X
    · have := card_le_card (fromX x h)
      omega
    have xl : x ∈ L := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩,(mem_sdiff.mp hx).2⟩
    have g : nb E Z x ⊆ nb E X x ∪ L.erase x := by
      intro v hv
      obtain ⟨vz,e⟩ := mem_nb.mp hv
      by_cases j : v ∈ X
      · exact mem_union_left _ (mem_nb.mpr ⟨j,e⟩)
      have ne : v ≠ x := by rintro rfl; exact hi _ e
      exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp vz).1,j⟩,(mem_sdiff.mp vz).2⟩⟩)
    have p := le_trans (card_le_card g) (card_union_le _ _)
    have ce := card_erase_add_one xl
    have := sl x xl
    omega
  intro x hx
  change (nb E Z x).card < m
  by_contra bad
  have d := outside_count E s H x
  change _ ≤ (nb E Z x).card + _ at d
  have g := dg x (zs hx)
  have e := dg' x (zs hx)
  have h := cap x hx
  have sep : Disjoint (nb E Z x) (nb E H x) := disjoint_left.mpr
    fun _ u v => (mem_sdiff.mp (mem_nb.mp u).1).2 (mem_nb.mp v).1
  obtain ⟨A,ap,B,bq,off,large⟩ := absent_cross (nb_mono E zs x) (nb_mono E hsub x)
    sep (fun mt => red ⟨x,zs hx,mt⟩)
  have az := Subset.trans ap (nb_sub E Z x)
  have bh := Subset.trans bq (nb_sub E H x)
  have u := card_le_card ap
  have v := card_le_card bq
  have smallB (a) (ha : a ∈ A) : B.card + (nb E s a).card ≤ H.card + (nb E Z a).card := by
    have f : nb E H a ⊆ H \ B := fun _ hv => mem_sdiff.mpr
      ⟨(mem_nb.mp hv).1,fun k => off a ha _ k (mem_nb.mp hv).2⟩
    have q := card_le_card f
    rw [card_sdiff_of_subset bh] at q
    have r := outside_count E s H a
    change _ ≤ (nb E Z a).card + _ at r
    have := card_le_card bh
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have r := smallB a ha
  have sa := cap a (az ha)
  have ga := dg a (zs (az ha))
  have ea := dg' a (zs (az ha))
  obtain ⟨b,hb,nb'⟩ := exists_mem_notMem_of_card_lt_card (show L.card < A.card by omega)
  have bx : b ∈ X := Classical.byContradiction fun k => nb' (mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨zs (az hb),k⟩,(mem_sdiff.mp (az hb)).2⟩)
  have db := card_le_card (fromX b bx)
  have r' := smallB b hb
  have gb := dg b (xs bx)
  have eb := dg' b (xs bx)
  omega

#print axioms deep_split
end Fan
