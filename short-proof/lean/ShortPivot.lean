import ShortFirst

/-! The same edge obstruction handles both sizes of the light set. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


omit [Fintype V] [DecidableEq V] in
theorem sole_edge (vy : v ∈ Y) (xv : E x v) (leaf : (nb E Y x).card ≤ 1)
    (uy : u ∈ Y) (uv : u ≠ v) : ¬ E x u :=
  fun e => (not_lt_of_ge leaf) (one_lt_card.mpr ⟨u,mem_nb.mpr ⟨uy,e⟩,
    v,mem_nb.mpr ⟨vy,xv⟩,uv⟩)

omit [Fintype V] in
theorem sum_two (E : V → V → Prop) (d : Disjoint X L) (z : V) :
    (nb E (X ∪ L) z).card = (nb E X z).card + (nb E L z).card := by
  rw [← card_union_of_disjoint (Disjoint.mono (nb_sub E X z) (nb_sub E L z) d)]
  congr 1
  ext u
  simp only [mem_nb,mem_union]
  grind

namespace Four
variable (g : Four E n)
include g

theorem pivot (cs : S.card=2*n) (lo : Low E S 3) (all : active E S ⊆ R E x)
    (vout : v ∉ S) (xv : E x v) (many : 5 ≤ (nb E S v).card) :
    (S \ active E S).Nonempty ∧ ∀ i ∈ S \ active E S, ¬ E x i := by
  have a := g.crowded cs lo
  have hn := g.large
  have no : ¬ Mat E S 4 := fun m => g.noR x (mat_mono (active_mat g.sym m Subset.rfl) all)
  let C := nb E S v ∩ R E x
  have forced (u : V) (hu : u ∈ C) : Must E S 3 u := by
    intro m
    obtain ⟨uv,ux⟩ := mem_inter.mp hu
    obtain ⟨us,vu⟩ := mem_nb.mp uv
    have q := active_mat g.sym m Subset.rfl
    have r := Subset.trans (active_mono E (erase_subset u S)) all
    exact g.noR x (disjoint_add vu (fun h => vout (h.symm ▸ us)) (mem_R.mpr xv) ux q r
      (fun h => vout (mem_erase.mp (mem_active.mp h).1).2)
      (fun h => (mem_erase.mp (mem_active.mp h).1).1 rfl))
  have b := few_forced g.sym g.irr lo (by omega) no forced
  have nn : ¬ nb E S v ⊆ R E x := by
    intro t
    have q : nb E S v ⊆ C := fun _ h => mem_inter.mpr ⟨h,t h⟩
    have := card_le_card q
    omega
  obtain ⟨y,hy,yn⟩ := Finset.not_subset.mp nn
  let I := S \ active E S
  have ys := (mem_nb.mp hy).1
  have yi : y ∈ I := mem_sdiff.mpr ⟨ys,fun h => yn (all h)⟩
  have sep : Sep E I S := fun _ h => sep_of_not_active (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have see (i : V) (hi : i ∈ I) : E v i := by
    by_contra bad
    have t : active E S ⊆ C := by
      intro u hu
      have us := (mem_active.mp hu).1
      exact mem_inter.mpr ⟨mem_nb.mpr ⟨us,g.sole_low cs sdiff_subset sep lo
        v vout i hi bad u us (fun q => (mem_sdiff.mp hi).2 (q ▸ hu))⟩,all hu⟩
    have := card_le_card t
    omega
  refine ⟨⟨y,yi⟩,?_⟩
  intro i hi e
  have h := forced i (mem_inter.mpr
    ⟨mem_nb.mpr ⟨(mem_sdiff.mp hi).1,see i hi⟩,mem_R.mpr e⟩)
  have m : Mat E S 3 := by
    by_contra bad
    have := active_bound (m:=2) g.sym g.irr bad lo
    omega
  apply h
  exact mat_mono (active_mat g.sym m Subset.rfl) (fun _ u =>
    mem_erase.mpr ⟨fun q => (mem_sdiff.mp hi).2 (q ▸ u),(mem_active.mp u).1⟩)
end Four
end
end FanShort.Switch

