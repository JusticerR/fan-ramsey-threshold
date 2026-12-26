import Joint

/-! At a mutually retained pair all common retained neighbours
see almost all of their intersection, but little of the union. -/
namespace FanShort
open Finset Fan FanRevision
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {A : V → V → Prop}
variable {k D : ℕ} {S : V → Finset V}

theorem intersection_count (A : V → V → Prop) (x y z : V) :
    footprint A x y z + (nb A (ng A x ∩ ng A y) z).card =
      common A x y + common A x z := by
  have u : (ng A x ∩ ng A y) ∪ (ng A x ∩ ng A z) =
      ng A x ∩ (ng A y ∪ ng A z) := by ext; simp; tauto
  have i : (ng A x ∩ ng A y) ∩ (ng A x ∩ ng A z) =
      nb A (ng A x ∩ ng A y) z := by ext; simp [ng]; tauto
  have h := card_union_add_card_inter (ng A x ∩ ng A y) (ng A x ∩ ng A z)
  rw [u,i] at h
  exact h

theorem no_mutual (hs : Sym A) (hi : Irr A) (p : ∀ x, GoodPart A k x (S x))
    (deg : ∀ x, D ≤ (ng A x).card) (hk : 3 ≤ k)
    (lb : InternalBound A k S)
    (t3 : Fintype.card V + 6*k+3 ≤ 4*D) {x y : V}
    (e : Heavy A k S x y) (back : x ∈ S y) : False := by
  let W := S x ∩ S y
  let P := ng A x ∩ ng A y
  have c : 2*k ≤ P.card + 1 := e.2
  have low (z : V) (hz : z ∈ W) :
      P.card + loss A S x ≤ (nb A P z).card + 2 := by
    obtain ⟨zx,zy⟩ := mem_inter.mp hz
    have b := footprint_cap hs hi p e.1 zx (mem_nb.mp ((p y).sub zy)).2
    have a := lb y x z back zy (mem_nb.mp ((p x).sub zx)).2
    have l := intersection_count A x y z
    change common A x y + loss A S x ≤
      (nb A (ng A x ∩ ng A y) z).card + 2
    omega
  obtain ⟨J,cj,nj⟩ := joint hs hi p deg e.1 back
  have highly (z w : V) (hz : z ∈ W) (hw : w ∈ W) : 2*k < common A z w := by
    have q := card_le_card (union_subset (nj z hz) (nj w hw))
    have u := card_union_add_card_inter (ng A z) (ng A w)
    have := deg z
    have := deg w
    unfold common
    omega
  obtain ⟨z,hz⟩ : W.Nonempty := by
    have := lost_vertices A S x y
    have := loss_bound p y
    have := cap hi p e.1
    apply card_pos.mp
    change 0 < (S x ∩ S y).card
    have := e.2
    omega
  have hzy := (mem_inter.mp hz).2
  have hzx := (mem_inter.mp hz).1
  have bound := lb x y z e.1 hzx (mem_nb.mp ((p y).sub hzy)).2
  have head := head_loss hi p hk lb (x := y) (y := z) ⟨hzy,by omega⟩
  have sub : nb A P z ⊆ ((ng A x \ S x) ∪ (ng A y \ S y)) ∪ (ng A z \ S z) := by
    intro w hw
    obtain ⟨wp,zw⟩ := mem_nb.mp hw
    obtain ⟨wx,wy⟩ := mem_inter.mp wp
    by_cases xw : w ∈ S x
    · by_cases yw : w ∈ S y
      · have nw : w ∉ S z := by
          intro wz
          have := cap hi p wz
          have := highly z w hz (mem_inter.mpr ⟨xw,yw⟩)
          omega
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_nb.mpr ⟨mem_univ _,zw⟩,nw⟩)
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨wy,yw⟩))
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨wx,xw⟩))
  have bd : (nb A P z).card ≤ loss A S x + loss A S y + loss A S z :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have := low z hz
  have := head_loss hi p hk lb e
  omega

theorem no_heavy (hs : Sym A) (hi : Irr A) (p : ∀ x, GoodPart A k x (S x))
    (deg : ∀ x, D ≤ (ng A x).card) (hk : 3 ≤ k)
    (lb : InternalBound A k S)
    (t3 : Fintype.card V + 6*k+3 ≤ 4*D) {x y : V}
    (e : Heavy A k S x y) : False := by
  let H := univ.filter fun v => ∃ u, Heavy A k S u v
  have is_head {u v : V} (a : Heavy A k S u v) : v ∈ H :=
    mem_filter.mpr ⟨mem_univ _,u,a⟩
  have lower (u : V) (hu : u ∈ H) : 2 ≤ (H.filter (Heavy A k S u)).card := by
    obtain ⟨v,a⟩ := (mem_filter.mp hu).2
    have sub : S v ∩ S u ⊆ H.filter (Heavy A k S u) :=
      fun _ t => mem_filter.mpr ⟨is_head (next_arc p lb a t),next_arc p lb a t⟩
    have := lost_vertices A S v u
    have := a.2
    have := cap hi p a.1
    have := head_loss hi p hk lb a
    exact le_trans (by omega) (card_le_card sub)
  have upper (v : V) (hv : v ∈ H) :
      (H.filter (fun u => Heavy A k S u v)).card ≤ 1 := by
    obtain ⟨u,e'⟩ := (mem_filter.mp hv).2
    apply le_trans _ (head_loss hi p hk lb e')
    apply card_le_card
    intro z hz
    have h := (mem_filter.mp hz).2
    exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨mem_univ _,hs (mem_nb.mp ((p z).sub h.1)).2⟩,
      no_mutual hs hi p deg hk lb t3 h⟩
  have c := count_pairs_bound H H (Heavy A k S) lower upper
  have q : 0 < H.card := card_pos.mpr ⟨y,is_head e⟩
  omega

end
end FanShort
