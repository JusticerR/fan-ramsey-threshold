import N25Reduction
import TinyFloorEnd

namespace Fan
open Finset NineCeiling LocalDegree Witness TenCase N25
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z U R I D T : Finset V} {g : V → V} {a b x : V}

theorem n25_near12 (hs : Sym E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (no : Sev.NoSide E s 13) (zs : Z ⊆ s) (cz : Z.card = 12)
    (low : ∀ z ∈ Z, (nb E Z z).card ≤ 4) (iz : I ⊆ Z)
    (ci : 5 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) : False := by
  let Y := s \ Z
  have ys : Y ⊆ s := sdiff_subset
  have cy : Y.card = 13 := by unfold Y; rw [card_sdiff_of_subset zs,size,cz]
  have yz : s \ Y = Z := by
    ext u
    simp only [Y,mem_sdiff]
    exact ⟨fun h => by by_contra n; exact h.2 ⟨h.1,n⟩, fun h => ⟨zs h,fun h' => h'.2 h⟩⟩
  have split (u) (hu : u ∈ Y) := near_clique hs (by decide) blue zs cz
    (fun v hv => Nat.lt_succ_of_le (low v hv)) iz isol hu
  apply no Y ys cy
  apply many_outside red ys
  intro u hu v hv
  rw [yz]
  have p := inter_est (nb_sub E Z u) (nb_sub E Z v)
  have out (w) (hw : w ∈ Y) : 5 ≤ (nb E Z w).card := by
    rcases split w hw with h|h
    · exact le_trans ci (card_le_card h)
    omega
  have u1 := out u hu
  have v1 := out v hv
  rcases split u hu with su|su
  · rcases split v hv with sv|sv
    · exact le_trans (by decide : 4 ≤ 5) (le_trans ci (card_le_card (subset_inter su sv)))
    omega
  omega

theorem n25_ceiling (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (no : Sev.NoSide E s 13) :
    ∀ x ∈ s, (nb E s x).card ≤ 12 := by
  intro x hx
  by_contra bad
  have dx : 13 ≤ (nb E s x).card := by omega
  obtain ⟨Y,yn,cy⟩ := exists_subset_card_eq dx
  have ys := Subset.trans yn (nb_sub _ _ _)
  have nm : ¬ Mat E Y 4 := fun p => red ⟨x,hx,mat_mono p yn⟩
  obtain ⟨k,hk,mk,nk⟩ := getMax nm
  obtain ⟨U,uy,cu,mu⟩ := unused mk
  have us := Subset.trans uy ys
  have cl (u) (hu : u ∈ U) (v) (hv : v ∈ U) : ¬ E u v := by
    intro e
    apply nk
    refine ⟨u,uy hu,v,uy hv,by intro eq; subst v; exact hi u e,e,mat_mono mu ?_⟩
    intro t ht
    simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
    grind
  have lim : ¬ 9 ≤ U.card := fun h => no_clique9 hs hi size red blue dg no us h cl
  obtain rfl : k = 3 := by omega
  let R := Y \ U
  have ry : R ⊆ Y := sdiff_subset
  have cr : R.card = 6 := by unfold R; rw [card_sdiff_of_subset uy]; omega
  obtain ⟨g,hg⟩ := make_pairs hs mu (by change R.card = 2*3; omega)
  have C : NineFind.Core E Y U R g :=
    ⟨hs,hi,nm,uy,ry,cr,disjoint_left.mpr
      (fun _ h h' => (mem_sdiff.mp h').2 h),cl,hg⟩
  have c7 : U.card = 7 := by omega
  by_cases high : ∃ a ∈ R, 1 < (nb E U a).card
  · obtain ⟨a,ha,da⟩ := high
    obtain ⟨Z,zy,cz,low,I,iz,ci,iso,_⟩ := ridge C (by omega)
      (fun W wy cw l => no_clique9 hs hi size red blue dg no (Subset.trans wy ys) (by omega) l) ha da
    exact n25_near12 hs size red blue no (Subset.trans zy ys) (by omega) low iz (by omega) iso
  have low (a) (ha : a ∈ R) : (nb E U a).card ≤ 1 :=
    Nat.le_of_not_lt (fun p => high ⟨a,ha,p⟩)
  have seven : NoSeven E s := fun _ ks ck cl => n25_no_red7 hs hi size red dg ks ck cl
  let J := U \ R.biUnion (nb E U)
  have cj : 4 ≤ J.card := by
    have d := Sev.few_seen C low
    have := le_card_sdiff (R.biUnion (nb E U)) U
    unfold J; omega
  obtain ⟨I,ij,ci⟩ := exists_subset_card_eq cj
  have iu : I ⊆ U := Subset.trans ij sdiff_subset
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (U \ I).card by
    rw [card_sdiff_of_subset iu,c7,ci]; decide)
  obtain ⟨ha,na⟩ := mem_sdiff.mp ha
  let A := U.erase a
  have au : A ⊆ U := erase_subset _ _
  have ca : A.card = 6 := by unfold A; rw [card_erase_of_mem ha,c7]
  have L : Link E s x A R := ⟨hs,hi,red,blue,size,dg,seven,hx,
    Subset.trans (union_subset (Subset.trans au uy) ry) yn,Disjoint.mono_left au C.dis,
    fun u hu v hv => cl _ (au hu) _ (au hv),ca,cr,
    fun u hu => le_trans (card_le_card (nb_mono E au u)) (low _ hu),mu⟩
  have ia : I ⊆ A := fun i hi => mem_erase.mpr ⟨fun e => na (e ▸ hi),iu hi⟩
  have iso (i) (hi : i ∈ I) (r) (hr : r ∈ R) (e : E i r) : False :=
    (mem_sdiff.mp (ij hi)).2 (mem_biUnion.mpr ⟨r,hr,mem_nb.mpr ⟨iu hi,hs e⟩⟩)
  obtain ⟨W,ws,cw,low⟩ := L.outside_small ia iso (by omega)
  exact no W ws cw low

#print axioms n25_ceiling
end Fan
