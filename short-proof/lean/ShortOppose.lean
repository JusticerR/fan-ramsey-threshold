import ShortNear

/-! The two opposite rectangles at a near-maximum blue clique, for four blades. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


structure Tight (E : V → V → Prop) (n s : ℕ) (X T L H : Finset V)
    extends Near E 4 n s X T L H where
  start : 2 ≤ s
  stop : s ≤ 3
  minimum : ∀ v, 2*n+s ≤ (R E v).card+4

namespace Tight
variable (g : Tight E n s X T L H)
include g

theorem max_five (hx : x ∈ X) : (nb (co E) T x).card ≤ 5 := by
  have c := g.part.split E x
  rw [sep_nb g.ind hx,card_empty] at c
  have := g.minimum x
  have := g.ct
  have := outside_sum E (g.part.other hx)
  omega

theorem common (iX : I ⊆ X) (wt : W ⊆ T) (cw : s ≤ W.card)
    (sep : Sep E I W) : I.card ≤ s+1 := by
  by_contra bad
  obtain ⟨D,dw,cd⟩ := exists_subset_card_eq cw
  have d := Disjoint.mono Subset.rfl (Subset.trans dw wt) g.part.apart
  have ii : I ⊆ X ∪ D := Subset.trans iX subset_union_left
  have no : Sep E I (X ∪ D) := by
    intro i hi v hv
    rcases mem_union.mp hv with h|h
    · exact g.ind _ (iX hi) _ h
    exact sep _ hi _ (dw h)
  have c : (X ∪ D).card=2*n := by rw [card_union_of_disjoint d,cd,g.size]
  have few := g.stop
  have hn := g.large
  have many := g.start
  have mat (P : Finset V) (p : P ⊆ X ∪ D) (cp : P.card+2=2*n) :
      Mat (co E) P (n-1) := by
    have u := card_le_card (show D ∩ P ⊆ D from inter_subset_left)
    apply fill_clique g.ind d p (by omega) _ (by omega)
    intro v hv
    have cnt := inter_est ii p
    apply le_trans (b:=(I ∩ P).card) (by omega)
    apply card_le_card
    intro j hj
    obtain ⟨ji,jp⟩ := mem_inter.mp hj
    have a := (mem_inter.mp hv).1
    exact mem_nb.mpr ⟨mem_inter.mpr ⟨iX ji,jp⟩,fun q => disjoint_left.mp d (iX ji) (q ▸ a),
      fun e => sep _ ji v (dw a) (g.sym e)⟩
  exact g.toFrame.four.no_isolates c ii (by omega) no (g.sole c ii no mat)

theorem red_D (ax : A ⊆ X) (dt : D ⊆ T) (blue : Sep E A D)
    (ca : s ≤ A.card) (cd : s+1 ≤ D.card) (uy : u ∈ D) (vy : v ∈ D) (uv : u ≠ v) :
    E u v := by
  by_contra bad
  have hl := g.start
  have hn := g.fit
  have := g.size
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have xu := (blue.blue (Disjoint.mono ax dt g.part.apart)) x hx
  have xb := toB xu
  have d := Disjoint.mono (Subset.trans (show D \ {u,v} ⊆ D from sdiff_subset) dt)
    (erase_subset x X) g.part.apart.symm
  have e := card_erase_add_one hx
  have e' := card_erase_add_one (ax hx)
  have ct := two_out uy vy uv
  have match' : Cross (co E) (D \ {u,v}) (X.erase x) (s-1) := by
    apply greedy d (by omega)
    intro w hw
    have hw' := (mem_sdiff.mp hw).1
    have sub : A.erase x ⊆ nb (co E) (X.erase x) w := by
      intro a ha
      obtain ⟨ne,aA⟩ := mem_erase.mp ha
      exact mem_nb.mpr ⟨mem_erase.mpr ⟨ne,ax aA⟩,symblue g.sym
        ((blue.blue (Disjoint.mono ax dt g.part.apart)) _ aA _ hw')⟩
    exact le_trans (by omega) (card_le_card sub)
  have q : X.erase x ⊆ B E x \ {u,v} := by
    intro a ha
    have at' := g.part.other (mem_erase.mp ha).2
    have au : a ≠ u := fun q => at' (q.symm ▸ dt uy)
    have av : a ≠ v := fun q => at' (q.symm ▸ dt vy)
    exact mem_sdiff.mpr ⟨toB (erase_side g.ind (ax hx)) ha,by simp [au,av]⟩
  have b : D \ {u,v} ⊆ B E x \ {u,v} := fun _ h =>
    mem_sdiff.mpr ⟨xb (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have m := complete (n:=n-1) (ind_low g.ind) (erase_subset x X) (by omega) d
    match' b q (by omega)
  apply g.noB x
  have f : Mat (co E) (B E x) (n-1+1) := ⟨u,xb uy,v,xb vy,uv,⟨uv,bad⟩,m⟩
  rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)] at f

theorem no_corner (ut : U ⊆ T) (uz : U ⊆ R E z) (wx : W ⊆ X)
    (join : Joined E U W) (red : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → E a b)
    (cu : 4 ≤ U.card) (cw : 5 ≤ W.card) (hu : u ∈ U)
    (h : v ∈ nb E X z) : ¬ E u v := by
  intro ev
  obtain ⟨vx,zv⟩ := mem_nb.mp h
  have zt : z ∉ U := fun q => g.irr _ (mem_R.mp (uz q))
  have uz' : E u z := g.sym (mem_R.mp (uz hu))
  have du : (U.erase u).card+1=U.card := card_erase_add_one hu
  have vc : 3 ≤ (W.erase v).card := by
    by_cases t : v ∈ W
    · have := card_erase_add_one t
      omega
    rw [erase_eq_of_notMem t]
    omega
  have vu := g.part.other vx
  have zX : z ∉ X := fun q => g.ind _ q _ vx zv
  have p : U.erase u ⊆ R E u \ {z,v} := by
    intro a ha
    obtain ⟨au,aU⟩ := mem_erase.mp ha
    exact mem_sdiff.mpr ⟨mem_R.mpr (red _ hu _ aU au.symm),by
      simp [show a ≠ z from fun e => zt (e ▸ aU),show a ≠ v from fun e => vu (e ▸ ut aU)]⟩
  have q : W.erase v ⊆ R E u \ {z,v} := by
    intro b hb
    obtain ⟨bv,bW⟩ := mem_erase.mp hb
    exact mem_sdiff.mpr ⟨mem_R.mpr (join _ hu _ bW),by
      simp [show b ≠ z from fun e => zX (e ▸ wx bW),bv]⟩
  exact g.noR u ⟨z,mem_R.mpr uz',v,mem_R.mpr ev,fun a => g.irr _ (a ▸ zv),zv,
    join_only (j:=3) g.irr p q (join.weaken (erase_subset _ _) (erase_subset _ _)) (by omega) vc⟩
end Tight
end
end FanShort.Switch

