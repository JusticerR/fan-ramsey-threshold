import ShortPool

/-! Four isolates cannot have the stated blue extension property. This proves Lemma 5. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


namespace Pool
variable (g : Pool E n Z Y I)
include g

theorem leaf (m : Mat E Z 2) (hy : y ∈ Y) (hi : i ∈ I) (e : ¬ E y i) :
    (nb E Y y).card ≤ 1 := by
  by_contra bad
  have d := Disjoint.mono (nb_sub E Y y) (erase_subset i Z) g.part.apart.symm
  have mz : Mat E (Z.erase i) 2 := by
    apply mat_mono (active_mat g.sym m Subset.rfl)
    intro v hv
    refine mem_erase.mpr ⟨?_,(mem_active.mp hv).1⟩
    intro h
    subst v
    have c := (mem_active.mp hv).2
    rw [sep_nb g.sep hi,card_empty] at c
    omega
  apply g.noR y
  apply extend_by (j:=2) mz (nb_R E Y y)
    (toR (fun v hv => g.one y (g.part.flip.other hy) i hi e
      v (mem_erase.mp hv).2 (mem_erase.mp hv).1)) d (by omega)
  intro u hu
  have := g.rich ((nb_sub E Y y) hu)
  have := nb_erase E Z u i
  have := g.large
  omega

theorem locked (m : Mat E Z 2) (hy : y ∈ Y) (hi : i ∈ I) (e : ¬ E y i) :
    Must E Y 4 y := by
  intro mt
  have sz := g.cy
  have lo := g.lowY
  have hn := g.large
  have dy := g.leaf m hy hi e
  have ci : y ≠ i := fun h => g.part.flip.other hy (h.symm ▸ g.inc hi)
  apply g.noR i
  apply mat_mono (active_mat g.sym mt Subset.rfl)
  apply toR
  intro u hu
  obtain ⟨uy,uy'⟩ := mem_erase.mp (mem_active.mp hu).1
  by_contra bad
  have ui : ¬ E u i := fun h => bad (g.sym h)
  have no : ¬ E u y := fun h => (mem_sdiff.mp
    (discard_pair hy h (g.leaf m uy' hi ui) hu)).2 (by simp)
  have ub := mem_nb.mpr ⟨uy',show co E y u from ⟨uy.symm,fun h => no (g.sym h)⟩⟩
  have cb := colour_sum g.irr hy
  have er := card_erase_add_one ub
  have sub := Subset.trans (erase_subset u (nb (co E) Y y)) (nb_sub (co E) Y y)
  have mat := spare (k:=n-1) lo sub (by omega) (by omega)
  exact exclude_two (g.noB y) (by omega) (mem_B.mpr ⟨ci,e⟩ : i ∈ B E y)
    ((nb_B _ _ _) ub) ⟨fun q => g.part.other (g.inc hi) (q.symm ▸ uy'),bad⟩
    mat (Subset.trans (erase_subset _ _) (nb_B E Y y)) (fun h => g.part.other (g.inc hi) (sub h))
    (notMem_erase _ _)

theorem one_pair : ¬ Mat E Z 2 := by
  intro m
  obtain ⟨Q,qy,c,h,_⟩ := g.endpoints Subset.rfl g.matY
  have big := g.cy
  have := g.large
  apply no_four_leaves g.sym g.irr (g.all_active g.lowY (by omega))
    g.lowY (by omega) g.matY qy (g.many.trans c)
  · intro u hu
    obtain ⟨i,hi,e⟩ := h u hu
    exact g.leaf m (qy hu) hi e
  intro u hu
  obtain ⟨i,hi,e⟩ := h u hu
  exact g.locked m (qy hu) hi e

theorem impossible_pool : False := by
  have hn := g.large
  have cz := g.size
  have a := active_bound (m:=1) g.sym g.irr g.one_pair g.lowZ
  let J := Z \ active E Z
  have jz : J ⊆ Z := sdiff_subset
  have c : J.card + (active E Z).card = Z.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have sep : Sep E J Z := fun _ h => sep_of_not_active (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have b : Pool E n Z Y J := ⟨g.toFour,g.part,cz,jz,by omega,sep,g.sole_low cz jz sep g.lowZ⟩
  obtain ⟨P,py,cp,m⟩ := Exchange.Witness.pack g.matY
  obtain ⟨Q,qp,cq,_,e⟩ := b.endpoints py m
  have q := card_le_card qp
  have eq := eq_of_subset_of_card_le qp (by omega)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (active E Z).card by omega)
  exact g.noR u (mat_mono m (toR (fun v hv => g.sym (e v (eq.symm ▸ hv) u hu))))

end Pool

namespace Four
variable (g : Four E n)
include g

theorem no_isolates (c : Z.card = 2*n) (iz : I ⊆ Z) (many : 4 ≤ I.card)
    (iso : Sep E I Z) (one : Sole E Z I) : False :=
  Pool.impossible_pool (Y:=univ \ Z) ⟨g,halves Z,c,iz,many,iso,one⟩

theorem no_loose : NoLoose E n := by
  intro Z c a m
  have t := card_sdiff_add_card_eq_card (show active E Z ⊆ Z from filter_subset _ _)
  have sep : Sep E (Z \ active E Z) Z := fun _ h =>
    sep_of_not_active (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  exact g.no_isolates c sdiff_subset (by omega) sep (g.sole c sdiff_subset sep m)

theorem crowded (c : Z.card=2*n) (lo : Low E Z 3) : 2*n ≤ (active E Z).card+3 := by
  by_contra bad
  apply loose_low g.no_loose (by have := g.large; omega) c _ (by omega)
  exact fun x hx => le_trans (lo x hx) (by decide)
end Four
end
end FanShort.Switch

