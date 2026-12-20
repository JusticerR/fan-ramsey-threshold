import EssentialLeaf
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z P Q I : Finset V}
open Witness TenCase

set_option maxHeartbeats 1300000 in
private theorem tiny_core (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (zs : Z ⊆ s) (cz : Z.card = 12)
    (iz : I ⊆ Z) (ci : 3 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v)
    (low : ∀ y ∈ s \ Z, (nb E (s \ Z) y).card < 4)
    (sp : ∀ y ∈ s \ Z, I ⊆ nb E Z y ∨ 11 ≤ (nb E Z y).card) :
    (4 ≤ I.card → ∀ z ∈ Z, (nb E Z z).card < 4) ∧
    I.card ≤ 7 ∧ ¬ Mat E Z 2 := by
  let W := active E Z
  have wz : W ⊆ Z := fun _ h => (mem_active.mp h).1
  let Y := s \ Z
  have ys : Y ⊆ s := sdiff_subset
  have ysize : Y.card = 13 := by
    have := card_sdiff_add_card_eq_card zs
    unfold Y; omega
  have lowY : ∀ y ∈ Y, (nb E Y y).card < 4 := low
  have split (y) (hy : y ∈ Y) := sp y hy
  obtain ⟨R,ry,cr,mr⟩ := Witness.pack (NarrowFloor.exists_edges hs hi (by decide : 2 ≤ 4) (by decide) (by decide) blue ys (by omega) lowY)

  have dg := NarrowFloor.four_floor hs hi (by decide) size red blue
  have sep : Disjoint Y Z := disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 k
  let D := R.filter (fun y => I ⊆ nb E Z y)
  let H := R \ D
  have dr : D ⊆ R := filter_subset _ _
  have hr : H ⊆ R := sdiff_subset
  have cd : H.card + D.card = R.card := card_sdiff_add_card_eq_card dr
  have hcost (y) (hy : y ∈ H) : (nb (co E) Z y).card ≤ 1 := by
    have f := loss (E:=E) (mem_sdiff.mp (ry (hr hy))).2
    rcases split y (ry (hr hy)) with h|h
    · exact False.elim ((mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hr hy,h⟩))
    omega
  have ch : I.card ≤ H.card := by
    have c := cost (a:=1) (b:=1) (T:=H) (Z:=I) hs (by
      intro z hz
      have nk := basic_need ys zs sep (iz hz) red ry mr
      have sub : nb (co E) R z ⊆ nb (co E) H z := by
        intro v hv
        obtain ⟨vr,n,e⟩ := mem_nb.mp hv
        exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨vr,fun k => e (hs (mem_nb.mp ((mem_filter.mp k).2 hz)).2)⟩,n,e⟩
      have := card_le_card sub
      omega) (fun y hy => le_trans (card_le_card (nb_mono _ iz y)) (hcost y hy))
    omega
  have all (z) (hz : z ∈ W) : H ⊆ nb E Y z := by
    intro y hy
    refine mem_nb.mpr ⟨ry (hr hy),?_⟩
    by_contra e
    have no : ¬ I ⊆ nb E Z y := fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hr hy,h⟩)
    obtain ⟨u,hu,ne⟩ := not_subset.mp no
    have a : u ≠ z := by
      rintro rfl
      obtain ⟨v,hv⟩ := card_pos.mp (mem_active.mp hz).2
      exact isol _ hu v (mem_nb.mp hv).1 (mem_nb.mp hv).2
    have sub : ({u,z} : Finset V) ⊆ nb (co E) Z y := by
      have off := disjoint_left.mp sep (ry (hr hy))
      apply insert_subset
      · exact mem_nb.mpr ⟨iz hu,fun h => off (h.symm ▸ iz hu),fun r => ne (mem_nb.mpr ⟨iz hu,r⟩)⟩
      exact singleton_subset_iff.mpr (mem_nb.mpr ⟨wz hz,fun h => off (h.symm ▸ wz hz),fun r => e (hs r)⟩)
    have l := le_trans (card_le_card sub) (hcost y hy)
    rw [card_insert_of_notMem (by simp [a]),card_singleton] at l
    omega
  have nbD (z) (hz : z ∈ W) : nb (co E) R z ⊆ nb (co E) D z := by
    intro v hv
    obtain ⟨vr,e⟩ := mem_nb.mp hv
    refine mem_nb.mpr ⟨?_,e⟩
    by_contra no
    exact e.2 (mem_nb.mp (all z hz (mem_sdiff.mpr ⟨vr,no⟩))).2

  constructor
  · intro ci4 z hz
    by_contra bad
    have zw : z ∈ W := mem_active.mpr ⟨hz,by omega⟩
    apply red
    refine ⟨z,zs hz,across (P:=H) (Q:=nb E Z z) (Subset.trans (all _ zw) (nb_mono E ys z))
      (nb_mono E zs z) (Disjoint.mono (Subset.trans hr ry) (nb_sub _ _ _) sep) (by omega) ?_⟩
    intro y hy
    refine le_trans (Nat.le_of_not_lt bad) (card_le_card ?_)
    intro v hv
    obtain ⟨vz,e⟩ := mem_nb.mp hv
    have vw : v ∈ W := mem_active.mpr ⟨vz,card_pos.mpr ⟨z,mem_nb.mpr ⟨hz,hs e⟩⟩⟩
    exact mem_nb.mpr ⟨hv,hs (mem_nb.mp (all v vw hy)).2⟩
  constructor
  · by_cases h : W.Nonempty
    · obtain ⟨z,hz⟩ := h
      have k := basic_need ys zs sep (wz hz) red ry mr
      have := card_le_card (Subset.trans (nbD z hz) (nb_sub _ _ _))
      omega
    exact False.elim (NarrowFloor.clique hs hi (by decide) (by decide) (by decide) size red blue zs
      (by omega) (fun a ha b hb e => h ⟨a,mem_active.mpr ⟨ha,card_pos.mpr ⟨b,mem_nb.mpr ⟨hb,e⟩⟩⟩⟩))
  intro matchZ
  have pos (v) (hv : v ∈ Y) : 1 ≤ (nb E Y v).card := by
    by_contra bad
    exact blue (NarrowFloor.finish hs hi (by decide) (by decide) ys (by omega) lowY ⟨v,hv,by omega⟩)
  let F := Y.filter (fun v => ¬ I ⊆ nb E Z v)
  have fy : F ⊆ Y := filter_subset _ _
  have hf : H ⊆ F := fun v hv => mem_filter.mpr ⟨ry (hr hv),
    fun a => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hr hv,a⟩)⟩
  have leaf (y) (hy : y ∈ F) : (nb E Y y).card = 1 := by
    have e := pos y (fy hy)
    by_contra no
    have l := lowY y (fy hy)
    have big := (split y (fy hy)).resolve_left (mem_filter.mp hy).2
    obtain ⟨i,ii,miss⟩ := not_subset.mp (mem_filter.mp hy).2
    have full : Z.erase i ⊆ nb E Z y := by
      have s1 : nb E Z y ⊆ Z.erase i := fun z hz =>
        mem_erase.mpr ⟨fun eq => miss (eq ▸ hz),(mem_nb.mp hz).1⟩
      rw [eq_of_subset_of_card_le s1 (by rw [card_erase_of_mem (iz ii)]; omega)]
    apply red
    apply lift_adaptive zs ys sep.symm (fy hy) (by omega)
    · intro v hv
      have u := dg v (ys hv)
      have t := outside_count E s Z v
      have w := lowY v hv
      have c := inter_est (nb_sub E Z y) (nb_sub E Z v)
      unfold Y at *; omega
    obtain ⟨A,az,ca,ma⟩ := pack matchZ
    have ae : A ⊆ Z.erase i := by
      intro w hw
      refine mem_erase.mpr ⟨?_,az hw⟩
      rintro rfl
      obtain ⟨j,hj,_,ej,_⟩ := Core.peel (k:=1) hs ca ma hw
      exact isol _ ii _ (az hj) ej
    apply shrink ma
    have empty := sdiff_eq_empty_iff_subset.mpr (Subset.trans ae full)
    rw [empty,card_empty]
    omega
  refine LastLeaf.two_essential hs hi ysize lowY pos fy (le_trans ci (le_trans ch (card_le_card hf)))
    leaf ?_ (mat_mono mr ry)
  intro T ty mt y hy
  obtain ⟨i,ii,miss⟩ := not_subset.mp (mem_filter.mp hy).2
  have off : ¬ E y i := fun e => miss (mem_nb.mpr ⟨iz ii,e⟩)
  exact LastLeaf.essential hs red blue ys ysize lowY (fy hy) (leaf y hy)
    (mem_sdiff.mpr ⟨zs (iz ii),disjoint_right.mp sep (iz ii)⟩) off
    (fun v hv no => leaf v (mem_filter.mpr ⟨hv,fun sub => no (mem_nb.mp (sub ii)).2⟩)) ty mt

theorem tiny_three (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (zs : Z ⊆ s) (cz : Z.card = 12)
    (iz : I ⊆ Z) (ci : 3 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v)
    (low : ∀ y ∈ s \ Z, (nb E (s \ Z) y).card < 4)
    (lz : ∀ z ∈ Z, (nb E Z z).card < 5) : False := by
  have h := tiny_core hs hi size red blue zs cz iz ci isol low
    (fun _ hy => (near_clique hs (by decide : 6 ≤ 6) blue zs cz lz iz isol hy).imp_right (by omega))
  have n := h.2.2
  let J := Z \ active E Z
  have sub : active E Z ⊆ Z := fun _ h => (mem_active.mp h).1
  have eq : J.card + (active E Z).card = Z.card := card_sdiff_add_card_eq_card sub
  have cz' := active_bound (d:=4) (m:=1) hs hi n (fun y hy => Nat.le_of_lt_succ (lz y hy))
  have jz : J ⊆ Z := sdiff_subset
  have jiso (u) (hu : u ∈ J) (v) (hv : v ∈ Z) (e : E u v) : False :=
    (mem_sdiff.mp hu).2 (mem_active.mpr ⟨jz hu,card_pos.mpr ⟨v,mem_nb.mpr ⟨hv,e⟩⟩⟩)
  have g := tiny_core hs hi size red blue zs cz jz (by omega) jiso low
    (fun _ hy => (near_clique hs (by decide) blue zs cz lz jz jiso hy).imp_right (by omega))
  have k := active_bound (d:=3) (m:=1) hs hi n (fun y hy => Nat.le_of_lt_succ (g.1 (by omega) y hy))
  have := g.2.1
  omega

theorem tiny_near (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 10 ≤ (nb E s x).card)
    (zs : Z ⊆ s) (cz : Z.card = 12)
    (iz : I ⊆ Z) (ci : 4 ≤ I.card) (isol : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v)
    (low : ∀ y ∈ s \ Z, (nb E (s \ Z) y).card < 4)
    (sp : ∀ y ∈ s \ Z, I ⊆ nb E Z y ∨ 11 ≤ (nb E Z y).card) : False := by
  have h := tiny_core hs hi size red blue zs cz iz (by omega) isol low sp
  exact tiny_three hs hi size red blue zs cz iz (by omega) isol low
    (fun z hz => by have := h.1 ci z hz; omega)

#print axioms tiny_three
#print axioms tiny_near
end Fan
