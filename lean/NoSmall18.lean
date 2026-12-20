import FourNine
import ExcessSharp
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z A B T U : Finset V} {m n k l b : ℕ}
namespace Witness
theorem basic_need {z : V} (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z)
    (hz : z ∈ Z) (red : ¬ Has E s m)
    (ty : T ⊆ Y) (mt : Mat E T k) :
    k + 1 ≤ m + (nb (co E) T z).card := by
  by_contra bad
  have sub : T \ nb E Y z ⊆ nb (co E) T z := by
    intro x hx
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
    refine mem_nb.mpr ⟨ht,?_,fun e => hn (mem_nb.mpr ⟨ty ht,e⟩)⟩
    intro h
    exact disjoint_left.mp sep (ty ht) (h ▸ hz)
  have c := card_le_card sub
  exact red ⟨z,zs hz,mat_mono (shrink mt (B:=nb E Y z) (by omega)) (nb_mono E ys z)⟩


theorem basic_cost (hs : Sym E) (ys : Y ⊆ s) (zs : Z ⊆ s)
    (sep : Disjoint Y Z) (red : ¬ Has E s m)
    (out : ∀ y ∈ Y, (nb (co E) Z y).card ≤ b)
    (mat : Mat E Y (m+k)) :
    Z.card * (k+1) ≤ 2*(m+k)*b := by
  obtain ⟨T,ty,ct,mt⟩ := pack mat
  rw [← ct]
  apply cost hs _ (fun y hy => out y (ty hy))
  intro z hz
  have := basic_need ys zs sep hz red ty mt
  omega


private theorem choose_free (hs : Sym E) (hm : 1 ≤ m)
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


theorem basic_protected (hs : Sym E) (hi : Irr E) (hm : 4 ≤ m)
    (hn : 2*m ≤ n) (size : (m+2)*(m-1)+(m+1)*3 < 4*n+4)
    (red : ¬ Has E s m) (blue : ¬ Has (co E) s n)
    (ys : Y ⊆ s) (zs : Z ⊆ s) (sep : Disjoint Y Z) (big : 2*n+2 ≤ Y.card)
    (hy : ∀ y ∈ Y, (nb E Y y).card < m)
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
  obtain ⟨A,ap,B,bt,ac,bc,xy⟩ := choose_free hs (by omega : 1 ≤ m)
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
    have need' := basic_need ys zs sep hz' red ts cp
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



end Witness
open Witness

theorem no_small18 (hs : Sym E) (hi : Irr E) (size : s.card = 33)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 8)
    (ys : Y ⊆ s) (cy : 18 ≤ Y.card) (low : ∀ y ∈ Y, (nb E Y y).card < 4) : False := by
  obtain ⟨T,ty,ct⟩ := exists_subset_card_eq cy
  have ts := Subset.trans ty ys
  have hd (y) (hy : y ∈ T) : (nb E T y).card < 4 :=
    lt_of_le_of_lt (card_le_card (nb_mono E ty y)) (low y (ty hy))
  let Z := s \ T
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint T Z := disjoint_left.mpr (fun _ h hz => (mem_sdiff.mp hz).2 h)
  have sz : Z.card+T.card = s.card := card_sdiff_add_card_eq_card ts
  have g := critical_floor hs hi (by decide) (by decide) (by decide) (by omega) red blue
  have bound (y) (hy : y ∈ T) : (nb (co E) Z y).card ≤ 4 := by
    have a := g y (ts hy)
    have c := outside_count E s T y
    have e := hd y hy
    have l := loss (E:=E) (disjoint_left.mp sep hy)
    unfold Z at *
    omega
  by_cases h : Mat E T 7
  · have bad := basic_cost (k:=3) hs ts zs sep red bound h
    omega
  have ld := degree_two (by decide : 2*4 ≤ 8) ts blue hd (by omega)
  have mt := matching_from_degrees (k:=5) hs hi (by decide) hd ld (by omega)
  obtain ⟨U,ut,cu,mu⟩ := LocalDegree.unused mt
  have bad := basic_protected (l:=1) hs hi (by decide) (by decide) (by decide)
    red blue ts zs sep (by omega) hd bound ut mu h (by decide) (by omega)
  omega

#print axioms no_small18
end Fan
