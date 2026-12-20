import Bill
/-! An unbalanced cut has many vertices of small internal red degree
unless it already has a long matching. Such vertices cost no missed
cross edges and can be inserted into a maximum matching. -/
namespace Fan.Witness
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z A B T U : Finset V} {m n k l : ℕ}

theorem deleted_loss (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m)
    (hy : ∀ y ∈ Y, (nb E Y y).card < m)
    (low : ∀ y ∈ Y, 2 ≤ (nb E Y y).card)
    (ba : B ⊆ Y) (no : ¬ Mat E (Y \ B) m) :
    2*Y.card ≤ (m+2)*(m-1) + (m+1)*B.card := by
  obtain ⟨j,hj,mt,nu⟩ := LocalDegree.getMax no
  obtain ⟨R,rs,cr,mr⟩ := LocalDegree.unused mt
  have rt : R ⊆ Y := Subset.trans rs sdiff_subset
  have hd (x) (hx : x ∈ Y \ B) : (nb E (Y \ B) x).card < m :=
    lt_of_le_of_lt (card_le_card (nb_mono E sdiff_subset x)) (hy x (mem_sdiff.mp hx).1)
  have inc := exposed_incidence_bound hs hi hm hd rs mr nu
  have bounds : (∑ b ∈ B, (nb E R b).card) ≤ B.card*(m-1) := by
    calc
      _ ≤ ∑ _b ∈ B, (m-1) := by
        apply sum_le_sum
        intro b hb
        have h := lt_of_le_of_lt (card_le_card (nb_mono E rt b)) (hy b (ba hb))
        omega
      _ = _ := sum_const_nat (by intros; rfl)
  have total : R.card*2 ≤ ∑ v ∈ Y, (nb E R v).card := by
    rw [degree_switch hs Y R]
    calc
      R.card*2 = ∑ _v ∈ R, (2 : ℕ) := (sum_const_nat (by intros; rfl)).symm
      _ ≤ _ := sum_le_sum (fun v hv => low v (rt hv))
  rw [← sum_sdiff ba] at total
  have c := card_sdiff_add_card_eq_card ba
  have b := Nat.mul_le_mul_left (m+2) (show j ≤ m-1 by omega)
  have q := Nat.add_mul (m-2) 4 j
  rw [show m-2+4=m+2 by omega] at q
  have p := Nat.add_mul (m-1) 2 B.card
  rw [show m-1+2=m+1 by omega,Nat.mul_comm (m-1)] at p
  omega

theorem protected_two (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m)
    (hn : 2*m ≤ n) (size : (m+2)*(m-1)+(m+1)*3 < 4*n+4)
    (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z) (big : 2*n+2 ≤ Y.card)
    (hy : ∀ y ∈ Y, (nb E Y y).card < m) {y : V} (yy : y ∈ Y)
    (d : (nb E Y y).card ≤ 2) : (nb (co E) Z y).card = 0 := by
  have miss (z) (hz : z ∈ Z) : 4 ≤ (nb (co E) Y z).card := by
    let B := nb (co E) Y z
    have f : Y \ B ⊆ nb E s z := by
      intro x hx
      obtain ⟨xy,xn⟩ := mem_sdiff.mp hx
      refine mem_nb.mpr ⟨ys xy,?_⟩
      by_contra h
      have neq : z ≠ x := fun e => disjoint_left.mp sep xy (e ▸ hz)
      exact xn (mem_nb.mpr ⟨xy,neq,h⟩)
    have c := deleted_loss hs hi hm hy (degree_two hn ys blue hy big)
      (nb_sub (co E) Y z) (fun mt => red ⟨z,zs hz,mat_mono mt f⟩)
    by_contra bad
    have g := Nat.mul_le_mul_left (m+1)
      (show (nb (co E) Y z).card ≤ 3 by omega)
    omega
  have ws : Z ⊆ s \ Y := fun z hz => mem_sdiff.mpr ⟨zs hz,disjoint_right.mp sep hz⟩
  have h := blue_loss_variable hn blue ys (by omega) hy ws y yy (by
    intro z hz
    have a := miss z (mem_nb.mp hz).1
    omega)
  omega

theorem low_pack (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m)
    (hd : ∀ y ∈ Y, (nb E Y y).card < m)
    (low : ∀ y ∈ Y, 2 ≤ (nb E Y y).card) (us : U ⊆ Y)
    (mt : Mat E (Y \ U) k) (nu : ¬ Mat E Y (k+1)) :
    3*U.card ≤ (m-2)*k + (U.filter (fun x => (nb E Y x).card ≤ 2)).card := by
  have inc := exposed_incidence_bound hs hi hm hd us mt nu
  rw [degree_switch hs Y U] at inc
  calc
    3*U.card = ∑ _u ∈ U, (3 : ℕ) := by
      rw [Nat.mul_comm]; exact (sum_const_nat (by intros; rfl)).symm
    _ ≤ ∑ u ∈ U, ((nb E Y u).card + if (nb E Y u).card ≤ 2 then 1 else 0) := by
      apply sum_le_sum
      intro u hu
      have d := low u (us hu)
      split <;> omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ind U (fun u => (nb E Y u).card ≤ 2)]
      exact Nat.add_le_add_right inc _

private theorem choose_cover (hs : Sym E) (hm : 1 ≤ m)
    (ts : T ⊆ Y) (us : U ⊆ Y) (sep : Disjoint U T)
    (hd : ∀ y ∈ Y, (nb E Y y).card < m)
    (deg : ∀ x ∈ U, 1 ≤ (nb E T x).card)
    (big : l*(m-1) < U.card+(m-1)) :
    ∃ P ⊆ U, ∃ Q ⊆ T, P.card = l ∧ Q.card = l ∧ Mat E (P ∪ Q) l := by
  induction l generalizing T U with
  | zero => exact ⟨∅,empty_subset _,∅,empty_subset _,by simp,by simp,True.intro⟩
  | succ l ih =>
    rw [Nat.succ_mul] at big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨z,hz⟩ := card_pos.mp (deg x hx)
    obtain ⟨zt,xz⟩ := mem_nb.mp hz
    let R := U \ nb E U z
    have xr : x ∉ R := fun h => (mem_sdiff.mp h).2 (mem_nb.mpr ⟨hx,hs xz⟩)
    have sh : R ⊆ U := sdiff_subset
    have bd := lt_of_le_of_lt (card_le_card (nb_mono E us z)) (hd z (ts zt))
    have rr : l*(m-1) < R.card+(m-1) := by
      have c := le_card_sdiff (nb E U z) U
      unfold R; omega
    have nr (v) (hv : v ∈ R) : 1 ≤ (nb E (T.erase z) v).card := by
      obtain ⟨w,hw⟩ := card_pos.mp (deg v (sh hv))
      obtain ⟨wt,vw⟩ := mem_nb.mp hw
      have ne : w ≠ z := by
        rintro rfl
        exact (mem_sdiff.mp hv).2 (mem_nb.mpr ⟨sh hv,hs vw⟩)
      exact card_pos.mpr ⟨w,mem_nb.mpr ⟨mem_erase.mpr ⟨ne,wt⟩,vw⟩⟩
    obtain ⟨P,pu,Q,qt,cp,cq,mq⟩ := ih (Subset.trans (erase_subset z T) ts)
      (Subset.trans sh us) (Disjoint.mono sh (erase_subset _ _) sep) nr rr
    have xp : x ∉ P := fun h => xr (pu h)
    have zq : z ∉ Q := fun h => (mem_erase.mp (qt h)).1 rfl
    have xt := disjoint_left.mp sep hx
    have zu := disjoint_right.mp sep zt
    have ps : P ⊆ U := Subset.trans pu sh
    have qs : Q ⊆ T := Subset.trans qt (erase_subset _ _)
    refine ⟨insert x P,insert_subset hx ps,insert z Q,insert_subset zt qs,
      by rw [card_insert_of_notMem xp,cp],by rw [card_insert_of_notMem zq,cq],?_⟩
    refine ⟨x,by simp,z,by simp,by grind,xz,mat_mono mq ?_⟩
    intro y hy
    have xy : y ≠ x := by
      rintro rfl
      exact (mem_union.mp hy).elim xp (fun h => xt (qs h))
    have zy : y ≠ z := by
      rintro rfl
      exact (mem_union.mp hy).elim (fun h => zu (ps h)) zq
    simp only [mem_sdiff,mem_insert,mem_union,mem_singleton] at hy ⊢
    grind


theorem protected_charge (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m)
    (hn : 2*m ≤ n) (size : (m+2)*(m-1)+(m+1)*3 < 4*n+4)
    (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z) (big : 2*n+2 ≤ Y.card)
    (hy : ∀ y ∈ Y, (nb E Y y).card < m)
    (hz : ∀ z ∈ Z, (nb E Z z).card < m)
    (many : ∀ z ∈ Z, ∀ w ∈ Z, 2*m ≤ (nb E Y z ∩ nb E Y w).card + 1)
    {b : ℕ} (bound : ∀ y ∈ Y, (nb (co E) Z y).card ≤ b)
    (us : U ⊆ Y) (mt : Mat E (Y \ U) k) (nu : ¬ Mat E Y (k+1))
    (lk : l ≤ k) (lc : l*(m-1) + (m-2)*k < 3*U.card + (m-1)) :
    Z.card * (k+1-m) ≤ (2*k-l) * b := by
  let P := U.filter (fun x => (nb E Y x).card ≤ 2)
  have pu : P ⊆ U := filter_subset _ _
  have ps := Subset.trans pu us
  have lo := degree_two hn ys blue hy big
  have lim := low_pack hs hi hm hy lo us mt nu
  have enough : l*(m-1) < P.card+(m-1) := by unfold P; omega
  have deg (x) (hx : x ∈ P) : 1 ≤ (nb E (Y \ U) x).card := by
    obtain ⟨y,hy'⟩ := card_pos.mp (show 0 < (nb E Y x).card by have := lo x (ps hx); omega)
    obtain ⟨yy,xy⟩ := mem_nb.mp hy'
    have ne : x ≠ y := by intro e; subst y; exact hi x xy
    have yu : y ∉ U := by
      intro t
      have xu := pu hx
      apply nu
      refine ⟨x,us xu,y,yy,ne,xy,mat_mono mt ?_⟩
      intro v hv
      simp only [mem_sdiff,mem_insert,mem_singleton] at hv ⊢
      grind
    exact card_pos.mpr ⟨y,mem_nb.mpr ⟨mem_sdiff.mpr ⟨yy,yu⟩,xy⟩⟩
  have dis : Disjoint P (Y \ U) := disjoint_left.mpr
    (fun x hx h => (mem_sdiff.mp h).2 (pu hx))
  obtain ⟨A,ap,B,bt,ac,bc,xy⟩ := choose_cover hs (by omega : 1 ≤ m)
    sdiff_subset ps dis hy deg enough
  have rem : Mat E ((Y \ U) \ B) (k-l) := by
    apply shrink mt
    have f : (Y \ U) \ ((Y \ U) \ B) ⊆ B := by
      intro x hx
      simp only [mem_sdiff] at hx
      grind
    have c := card_le_card f
    omega
  obtain ⟨D,dt,dc,dm⟩ := pack rem
  have sep' : Disjoint (A ∪ B) D := by
    apply disjoint_left.mpr
    intro x hx dx
    obtain ⟨ut,bn⟩ := mem_sdiff.mp (dt dx)
    exact (mem_union.mp hx).elim (fun h => disjoint_left.mp dis (ap h) ut) bn
  have bs : B ⊆ Y := Subset.trans bt sdiff_subset
  have ds : D ⊆ Y := Subset.trans dt (Subset.trans sdiff_subset sdiff_subset)
  have ts : A ∪ B ∪ D ⊆ Y := union_subset (union_subset (Subset.trans ap ps) bs) ds
  have cp := join xy dm (subset_union_left (s₁:=A ∪ B) (s₂:=D)) subset_union_right sep'
  rw [Nat.sub_add_cancel lk] at cp
  have row (z) (hz' : z ∈ Z) : k+1-m ≤ (nb (co E) (B ∪ D) z).card := by
    have need' := need ys zs sep hz' red (Nat.le_of_lt (hz z hz')) (many z hz') ts cp
    have sub : nb (co E) (A ∪ B ∪ D) z ⊆ nb (co E) (B ∪ D) z := by
      intro x hx
      obtain ⟨h,e⟩ := mem_nb.mp hx
      refine mem_nb.mpr ⟨?_,e⟩
      rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h
        · have q := protected_two hs hi hm hn size red blue ys zs sep big hy
            (ps (ap h)) (mem_filter.mp (ap h)).2
          have p := card_pos.mpr (show (nb (co E) Z x).Nonempty from
            ⟨z,mem_nb.mpr ⟨hz',e.1.symm,fun a => e.2 (hs a)⟩⟩)
          omega
        · exact mem_union_left _ h
      · exact mem_union_right _ h
    have c := card_le_card sub
    omega
  have pay := cost hs row (fun y h => bound y (union_subset bs ds h))
  have c := card_union_le B D
  exact le_trans pay (Nat.mul_le_mul_right _ (by omega))


private theorem large_est (hm : 9 ≤ m) (hq : m*(m-1) ≤ 2*n) :
    (m+2)*(m+4) < 4*n+4 ∧ 2*(m+5)*(2*m-4) < (2*n-1)*6 := by
  rw [Nat.mul_sub,Nat.mul_one] at hq
  have sq := Nat.mul_le_mul_right m hm
  have sq2 := Nat.mul_le_mul_right (m-9) hm
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm m 9] at sq2
  constructor
  · rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm m 4]
    omega
  · rw [Nat.mul_assoc 2, Nat.mul_sub, Nat.mul_comm (m+5) (2*m),
        Nat.mul_assoc 2, Nat.mul_add m m, Nat.mul_comm m 5,
        Nat.mul_comm (m+5) 4, Nat.mul_comm (2*n-1) 6]
    omega

theorem exclude_excess_sharp (hs : Sym E) (hi : Irr E) (hm : 5 ≤ m)
    (hq : m*(m-1) ≤ 2*n) (small : (m=5 → 12 ≤ n) ∧ (m=6 → 16 ≤ n))
    (size : s.card = 4*n+1) (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z)
    (sz : Y.card + Z.card = s.card) (big : 2*n+2 ≤ Y.card)
    (hy : ∀ y ∈ Y, (nb E Y y).card < m) (hz : ∀ z ∈ Z, (nb E Z z).card < m)
    (many : ∀ z ∈ Z, ∀ w ∈ Z, 2*m ≤ (nb E Y z ∩ nb E Y w).card + 1)
    (out : ∀ y ∈ Y, 2*n+3 ≤ (nb E Z y).card + 2*m) : False := by
  have hn : 2*m ≤ n := by
    have t := Nat.mul_le_mul_right m (show 4 ≤ m-1 by omega)
    rw [Nat.mul_comm (m-1)] at t
    omega
  by_cases large : 9 ≤ m
  · obtain ⟨hk,hc⟩ := large_est large hq
    exact exclude_excess hs hi (by omega) hn hk hc size red blue ys zs sep sz big hy hz many out
  let b := Z.card + 2*m - (2*n+3)
  have bound (y) (yh : y ∈ Y) : (nb (co E) Z y).card ≤ b := by
    have e := loss (E:=E) (disjoint_left.mp sep yh)
    have a := out y yh
    unfold b; omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Y.card by omega)
  have valid := le_trans (out v hv) (Nat.add_le_add_right (card_le_card (nb_sub E Z v)) _)
  have lim : Z.card+2*m = b+(2*n+3) := by unfold b; omega
  have cheap {l : ℕ} (mt : Mat E Y (m+l)) :
      Z.card * (l+1) ≤ 2*(m+l)*b :=
    extra_cost hs ys zs sep red many hz bound mt
  have maxed {a : ℕ} (no : ¬ Mat E Y a) :
      ∃ k < a, ∃ U ⊆ Y, U.card+2*k = Y.card ∧ Mat E (Y \ U) k ∧
        ¬ Mat E Y (k+1) ∧ 2*Y.card ≤ (m+2)*k := by
    obtain ⟨k,hk,mt,nm⟩ := LocalDegree.getMax no
    obtain ⟨U,us,cu,mu⟩ := LocalDegree.unused mt
    exact ⟨k,hk,U,us,cu,mu,nm,Nat.le_of_not_lt (fun e => nm
      (matching_from_degrees hs hi (by omega) hy (degree_two hn ys blue hy big) e))⟩
  have useq {k : ℕ} {U : Finset V}
      (us : U ⊆ Y) (mt : Mat E (Y \ U) k) (nu : ¬ Mat E Y (k+1))
      (l : ℕ) (lk : l ≤ k) (lc : l*(m-1) + (m-2)*k < 3*U.card + (m-1))
      (cb : (m+2)*(m-1)+(m+1)*3 < 4*n+4) :
      Z.card * (k+1-m) ≤ (2*k-l) * b :=
    protected_charge hs hi (by omega) hn cb red blue ys zs sep big hy hz many bound us mt nu lk lc
  rcases (show m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega) with rfl|rfl|rfl|rfl
  · have n5 := small.1 rfl
    by_cases mt : Mat E Y (5+4)
    · have a := cheap (l := 4) mt
      omega
    obtain ⟨k,hk,U,us,cu,mu,nu,lo⟩ := maxed mt
    obtain rfl : k = 8 := by omega
    have a := useq us mu nu 1 (by omega) (by omega) (by omega)
    omega
  · have n6 := small.2 rfl
    by_cases mt : Mat E Y (6+5)
    · have a := cheap (l := 5) mt
      omega
    obtain ⟨k,hk,U,us,cu,mu,nu,lo⟩ := maxed mt
    rcases (show k = 9 ∨ k = 10 by omega) with rfl|rfl
    · have a := useq us mu nu 3 (by omega) (by omega) (by omega)
      omega
    · have a := useq us mu nu 1 (by omega) (by omega) (by omega)
      omega
  · by_cases mt : Mat E Y (7+5)
    · have a := cheap (l := 5) mt
      omega
    obtain ⟨k,hk,U,us,cu,mu,nu,lo⟩ := maxed mt
    rcases (show k = 10 ∨ k = 11 by omega) with rfl|rfl
    · have a := useq us mu nu 4 (by omega) (by omega) (by omega)
      omega
    · have a := useq us mu nu 2 (by omega) (by omega) (by omega)
      omega
  · by_cases mt : Mat E Y (8+5)
    · have a := cheap (l := 5) mt
      omega
    obtain ⟨k,hk,U,us,cu,mu,nu,lo⟩ := maxed mt
    obtain rfl : k = 12 := by omega
    have a := useq us mu nu 2 (by omega) (by omega) (by omega)
    omega

#print axioms protected_two
#print axioms low_pack
#print axioms protected_charge
#print axioms exclude_excess_sharp
end Fan.Witness
