import SevHall
import TightBalance
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X Y Z P Q I : Finset V}
open Witness
open TenCase
theorem near14_six (hs : Sym E) (hi : Irr E) (size : s.card = 29)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 7)
    (zs : Z ⊆ s) (cz : Z.card = 14) (low : ∀ u ∈ Z, (nb E Z u).card < 5)
    (iz0 : I ⊆ Z) (ci0 : 6 ≤ I.card) (isol0 : ∀ u ∈ I, ∀ v ∈ Z, ¬ E u v) :
    False := by
  let W := active E Z
  have wz : W ⊆ Z := fun _ h => (mem_active.mp h).1
  let J := Z \ W
  have iz : J ⊆ Z := sdiff_subset
  have ij : I ⊆ J := by
    intro x hx
    refine mem_sdiff.mpr ⟨iz0 hx,?_⟩
    intro hw
    obtain ⟨y,hy⟩ := card_pos.mp (mem_active.mp hw).2
    exact isol0 x hx y (mem_nb.mp hy).1 (mem_nb.mp hy).2
  have ci : 6 ≤ J.card := le_trans ci0 (card_le_card ij)
  have isol (x) (hx : x ∈ J) (y) (hy : y ∈ Z) (e : E x y) : False :=
    (mem_sdiff.mp hx).2 (mem_active.mpr ⟨iz hx,card_pos.mpr ⟨y,mem_nb.mpr ⟨hy,e⟩⟩⟩)
  have cj : J.card + W.card = Z.card := card_sdiff_add_card_eq_card wz
  let Y := s \ Z
  have ys : Y ⊆ s := sdiff_subset
  have ysize : Y.card = 15 := by
    have h := card_sdiff_add_card_eq_card zs
    have f := size
    unfold Y
    omega
  have yz : s \ Y = Z := by
    ext u
    simp only [Y,mem_sdiff]
    exact ⟨fun h => by by_contra no; exact h.2 ⟨h.1,no⟩, fun h => ⟨zs h,fun h' => h'.2 h⟩⟩
  have split (u) (hu : u ∈ Y) := near_clique hs (by decide) blue zs cz low iz isol hu
  have cross (u) (hu : u ∈ Y) (v) (hv : v ∈ Y) :
      4 ≤ (nb E (s \ Y) u ∩ nb E (s \ Y) v).card := by
    rw [yz]
    have p := inter_est (nb_sub E Z u) (nb_sub E Z v)
    have out (w) (hw : w ∈ Y) : 6 ≤ (nb E Z w).card := by
      rcases split w hw with h|h
      · exact le_trans ci (card_le_card h)
      · omega
    have u1 := out u hu
    have v1 := out v hv
    rcases split u hu with su|su
    · rcases split v hv with sv|sv
      · exact le_trans (by decide : 4 ≤ 6) (le_trans ci (card_le_card (subset_inter su sv)))
      omega
    omega
  have lowY := many_outside red ys cross
  obtain ⟨R,ry,cr,mr⟩ := Witness.pack (NarrowFloor.exists_edges hs hi (by decide : 2 ≤ 4) (by decide) (by decide) blue ys (by omega) lowY)

  have dg := NarrowFloor.four_floor hs hi (by decide) size red blue
  have sep : Disjoint Y Z := disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 k
  let D := R.filter (fun y => J ⊆ nb E Z y)
  let H := R \ D
  have dr : D ⊆ R := filter_subset _ _
  have hr : H ⊆ R := sdiff_subset
  have cd : H.card + D.card = R.card := card_sdiff_add_card_eq_card dr
  have hcost (y) (hy : y ∈ H) : (nb (co E) Z y).card ≤ 1 := by
    have f := loss (E:=E) (mem_sdiff.mp (ry (hr hy))).2
    rcases split y (ry (hr hy)) with h|h
    · exact False.elim ((mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hr hy,h⟩))
    omega
  have ch : J.card ≤ H.card := by
    have c := cost (a:=1) (b:=1) (T:=H) (Z:=J) hs (by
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
    have no : ¬ J ⊆ nb E Z y := fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hr hy,h⟩)
    obtain ⟨u,hu,ne⟩ := not_subset.mp no
    have a : u ≠ z := fun h => (mem_sdiff.mp hu).2 (h.symm ▸ hz)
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
  have dz (z) (hz : z ∈ Z) : (nb E Z z).card ≤ 1 := by
    by_contra bad
    have zw : z ∈ W := mem_active.mpr ⟨hz,by omega⟩
    have eq : nb E W z = nb E Z z := by
      apply Subset.antisymm (nb_mono _ wz z)
      intro v hv
      obtain ⟨vz,e⟩ := mem_nb.mp hv
      exact mem_nb.mpr ⟨mem_active.mpr ⟨vz,card_pos.mpr ⟨z,mem_nb.mpr ⟨hz,hs e⟩⟩⟩,e⟩
    have lo := low z hz
    have p := need_adaptive ys (Subset.trans wz zs) (Disjoint.mono_right wz sep)
      zw red (by rw [eq]; omega) (by
        intro w hw
        have c := card_le_card (subset_inter (all z zw) (all w hw))
        rw [eq]
        omega) ry mr
    have lim := card_le_card (Subset.trans (nbD z zw) (nb_sub _ _ _))
    rw [eq] at p
    omega
  have out (z) (hz : z ∈ Z) : 11 ≤ (nb E Y z).card := by
    have h := dg z (zs hz)
    have c := outside_count E s Z z
    have l := dz z hz
    unfold Y; omega
  have k := cost (a:=2) (b:=5) (T:=D) (Z:=W) hs (by
    intro z hz
    have p := need ys zs sep (wz hz) red (by have := dz z (wz hz); omega) (by
      intro w hw
      have c := inter_est (nb_sub E Y z) (nb_sub E Y w)
      have h := out z (wz hz)
      have l := out w hw
      omega) ry mr
    have l := (mem_active.mp hz).2
    have b := card_le_card (nbD z hz)
    omega) (by
      intro y hy
      apply le_trans (card_le_card (nb_mono _ wz y))
      have y0 := ry (dr hy)
      have f := loss (E:=E) (mem_sdiff.mp y0).2
      have l := lowY y y0
      have p := outside_count E s Z y
      have v := dg y (ys y0)
      unfold Y at *
      omega)
  omega

#print axioms near14_six
end Fan
