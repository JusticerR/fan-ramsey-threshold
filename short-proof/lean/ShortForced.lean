import ShortLeaf

/-! A three-edge matching with at least three uncovered nonisolates has at most four compulsory vertices. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


theorem swap_free (ps : P ⊆ S) (us : u ∈ S) (up : u ∉ P) (xp : x ∈ P)
    (yp : y ∈ P) (xy : x ≠ y) (ux : E u x) (mat : Mat E (P \ {x,y}) k) :
    ¬ Must E S (k+1) y := by
  have d (v : V) (vp : v ∈ P) : u ≠ v := fun q => up (q.symm ▸ vp)
  intro f
  apply f
  refine ⟨u,mem_erase.mpr ⟨d y yp,us⟩,x,mem_erase.mpr ⟨xy,ps xp⟩,d x xp,ux,mat_mono mat ?_⟩
  intro a ha
  have ap := (mem_sdiff.mp ha).1
  have au := (d _ ap).symm
  have s := ps ap
  simp only [mem_sdiff,mem_erase,mem_insert,mem_singleton] at ha ⊢
  grind

theorem few_forced (hs : Sym E) (hi : Irr E) (lo : Low E S 3)
    (act : 9 ≤ (active E S).card) (no : ¬ Mat E S 4)
    (f : ∀ u ∈ A, Must E S 3 u) : A.card ≤ 4 := by
  by_contra bad
  have mat : Mat E S 3 := by
    by_contra h
    have := active_bound (m:=2) hs hi h lo
    omega
  obtain ⟨P,ps,cp,mp⟩ := Exchange.Witness.pack mat
  have ap : A ⊆ P := fun u hu => present mp ps (f u hu)
  have lost := card_sdiff_add_card_eq_card ap
  let U := active E S \ P
  have cu : 3 ≤ U.card := by
    have := le_card_sdiff P (active E S)
    unfold U
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨ua,up⟩ := mem_sdiff.mp hu
  obtain ⟨us,pu⟩ := mem_active.mp ua
  obtain ⟨x,xn⟩ := card_pos.mp pu
  have xp := covered (k:=3) hi no ps mp us up xn
  obtain ⟨y,yp,xy,exy,m⟩ := peel (k:=2) hs cp mp xp
  have yf := swap_free ps us up xp yp xy (mem_nb.mp xn).2 m
  have ya : y ∈ P \ A := mem_sdiff.mpr ⟨yp,fun h => yf (f y h)⟩
  have forced (b : V) (bp : b ∈ P) (by' : b ≠ y) : Must E S 3 b := by
    apply f
    by_contra ba
    have : 1 < (P \ A).card := one_lt_card.mpr ⟨b,mem_sdiff.mpr ⟨bp,ba⟩,y,ya,by'⟩
    omega
  have adj (v : V) (hv : v ∈ U) : E x v := by
    obtain ⟨va,vp⟩ := mem_sdiff.mp hv
    obtain ⟨vs,pv⟩ := mem_active.mp va
    obtain ⟨a,an⟩ := card_pos.mp pv
    have e := (mem_nb.mp an).2
    have pa := covered (k:=3) hi no ps mp vs vp an
    by_cases ax : a=x
    · exact ax ▸ hs e
    by_cases ay : a=y
    · subst a
      have rest : Mat E (P \ {y,x}) 2 := by rwa [pair_comm]
      exact False.elim (swap_free ps vs vp yp xp xy.symm e rest (forced x xp xy))
    have ca : (P \ {x,y}).card = 2*(1+1) := by
      rw [card_sdiff_of_subset (insert_subset xp (singleton_subset_iff.mpr yp)),
        card_insert_of_notMem (by simp [xy]),card_singleton]
      omega
    obtain ⟨b,hb,ab,_,r⟩ := peel hs ca m (mem_sdiff.mpr ⟨pa,by simp [ax,ay]⟩)
    have pb := (mem_sdiff.mp hb).1
    have by' : b ≠ y := fun q => (mem_sdiff.mp hb).2 (by simp [q])
    have mb : Mat E (P \ {a,b}) 2 := by
      have bx : b ≠ x := fun q => (mem_sdiff.mp hb).2 (by simp [q])
      refine ⟨x,mem_sdiff.mpr ⟨xp,by simp [Ne.symm ax,bx.symm]⟩,
        y,mem_sdiff.mpr ⟨yp,by simp [Ne.symm ay,by'.symm]⟩,xy,exy,mat_mono r ?_⟩
      intro t ht
      simp only [mem_sdiff] at ht ⊢
      grind
    exact False.elim (swap_free ps vs vp pa pb ab e mb (forced b pb by'))
  have bound : insert y U ⊆ nb E S x := by
    apply insert_subset (mem_nb.mpr ⟨ps yp,exy⟩)
    exact fun v hv => mem_nb.mpr ⟨(mem_active.mp (mem_sdiff.mp hv).1).1,adj v hv⟩
  have c := (card_le_card bound).trans (lo x (ps xp))
  rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 yp)] at c
  unfold U at cu
  omega
end
end FanShort.Switch

