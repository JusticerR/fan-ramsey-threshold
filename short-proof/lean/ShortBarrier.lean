import ShortGiant

/-! Compensating the cost of the smallest component by the sizes of the other components. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


omit [Fintype V] in
theorem region_sum (f : Free E S T k) (pt : P ⊆ T)
    (sub : ∀ u ∈ P, region E S u ⊆ Q) (low : ∀ u ∈ P, a ≤ (region E S u).card) :
    P.card*a ≤ Q.card := by
  calc
    _ = ∑ _ ∈ P, a := by simp
    _ ≤ ∑ v ∈ P, (region E S v).card := sum_le_sum low
    _ = (P.biUnion (region E S)).card := (card_biUnion (by
      intro u hu v hv ne
      exact f.dis (pt hu) (pt hv) ne)).symm
    _ ≤ _ := card_le_card (by
      intro v hv
      obtain ⟨u,hu,vu⟩ := mem_biUnion.mp hv
      exact sub u hu vu)

omit [Fintype V] in
theorem compensate (f : Free E S T k) (rt : r ∈ T) (vs : v ∈ S)
    (mi : ∀ y ∈ T, (region E S r).card ≤ (region E S y).card)
    (big : 3 ≤ T.card) :
    T.card+(region E S r).card ≤ ((S \ region E S v) \ region E S r).card + 3 := by
  let C := region E S r
  let L := region E S v
  let J := (S \ L) \ C
  let P := (T \ L) \ C
  have rs := f.us rt
  have pt : P ⊆ T := Subset.trans sdiff_subset sdiff_subset
  have count : T.card ≤ P.card+2 := by
    have a : T.card ≤ (T \ L).card+1 := f.out_count vs
    have b : T.card ≤ (T \ C).card+1 := f.out_count rs
    have u := inter_est (show T \ L ⊆ T from sdiff_subset) (show T \ C ⊆ T from sdiff_subset)
    have e : (T \ L) ∩ (T \ C) = P := by ext; simp [P]; tauto
    rw [e] at u
    omega
  have sub (u : V) (up : u ∈ P) : region E S u ⊆ J := by
    intro z hz
    have us := f.us (pt up)
    have a := off f.sym vs us (mem_sdiff.mp (mem_sdiff.mp up).1).2
    have b := off f.sym rs us (mem_sdiff.mp up).2
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨reg_sub E S u hz,fun h => disjoint_left.mp a h hz⟩,
      fun h => disjoint_left.mp b h hz⟩
  have t : P.card*C.card ≤ J.card := region_sum f pt sub fun y h => mi _ (pt h)
  have a : 1 ≤ C.card := card_pos.mpr ⟨r,in_region rs⟩
  have b : 1 ≤ P.card := by omega
  have d : P.card + C.card ≤ P.card*C.card+1 := by nlinarith only [a,b]
  change T.card+C.card ≤ J.card+3
  omega

namespace Frame
variable (h : Frame E m n)
include h

theorem barrier (hm : 4 ≤ m) (hq : m*(m-1) ≤ 2*n) (hj : 2 ≤ j) (jl : m ≤ j+3)
    (hx : (R E x).card+j ≤ 2*n) : ∃ X, Sep E X X ∧ 2*n+2*j+2 ≤ X.card + 2*m := by
  obtain ⟨S,sb,T,k,f,est,cap,sz,tc⟩ := h.residual' hx
  have nt : 4 ≤ T.card := by omega
  have bound : 3*m ≤ S.card+2 := by
    by_cases a : m=4
    · have := h.large
      omega
    have q : 5 ≤ m := by omega
    have b : 2*m ≤ n := by
      have e := Nat.mul_le_mul_left m (show 4 ≤ m-1 by omega)
      omega
    omega
  obtain ⟨r,rt,mi⟩ := exists_min_image T (fun u => (region E S u).card)
    (card_pos.mp (show 0 < T.card by omega))
  have lc := region_sum f Subset.rfl (fun u _ => reg_sub E S u) mi
  have cc := card_sdiff_add_card_eq_card (reg_sub E S r)
  have h4 := (Nat.mul_le_mul_right (region E S r).card nt).trans lc
  obtain ⟨v,hv,_,lt,no⟩ := h.large_component (f.us rt) (by omega)
  let L := region E S v
  let C := region E S r
  let J := (S \ L) \ C
  obtain ⟨vs,vc⟩ := mem_sdiff.mp hv
  have cost := compensate f rt vs mi (by omega)
  have cd : Disjoint C L := off h.sym (f.us rt) vs vc
  have cy : C ⊆ S \ L := fun u hu =>
    mem_sdiff.mpr ⟨reg_sub E S r hu,fun g => disjoint_left.mp cd hu g⟩
  have cl := card_sdiff_add_card_eq_card cy
  have ls := reg_sub E S v
  have lc := card_sdiff_add_card_eq_card ls
  obtain ⟨i,li,m',no'⟩ := LocalDegree.getMax no
  obtain ⟨I,iu,c,rest⟩ := LocalDegree.unused m'
  have ib := Subset.trans iu (Subset.trans ls sb)
  have ind := free_missing h.irr rest iu no'
  have xi : x ∉ I := fun t => (mem_B.mp (ib t)).1 rfl
  refine ⟨insert x I,insert_indep ind h.sym h.irr (fun _ t => (mem_B.mp (ib t)).2),?_⟩
  rw [card_insert_of_notMem xi]
  change J.card+C.card = (S \ L).card at cl
  change T.card+C.card ≤ J.card+3 at cost
  change i < m-J.card at li
  change (S \ L).card+L.card = S.card at lc
  change I.card+2*i=L.card at c
  omega

theorem weak_floor (hm : 4 ≤ m) (hq : m*(m-1) ≤ 2*n) (v : V) :
    2*n+2 ≤ (R E v).card+m := by
  by_contra bad
  obtain ⟨X,cl,s⟩ := h.barrier (x:=v) (j:=m-1) hm hq (by omega) (by omega) (by omega)
  have := h.small_blue hq cl
  omega

end Frame

theorem Frame.four (h : Frame E 4 n) : Four E n := by
  refine ⟨h,fun v => ?_⟩
  have := h.weak_floor (by decide) (by have := h.large; omega) v
  omega
end
end FanShort.Switch

