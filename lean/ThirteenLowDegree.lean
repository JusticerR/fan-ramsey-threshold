import ThirteenLowBase
import CorePeel

/-! The twelve-vertex side has minimum red degree at least two. -/
namespace Fan.Tiny13.Board
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z A B T : Finset V} {y u z v w : V}
variable (g : Board E s Y Z)
include g

theorem scarce (hz : z ∈ Z) (small : (nb E Z z).card ≤ 1)
    (mat : Mat E (Z.erase z) 3) : False := by
  let k := (nb E Z z).card + 1
  have hk : k ≤ 2 := by unfold k; omega
  let P := nb (co E) Y z
  let Q := nb (co E) Z z
  have cut : Disjoint P Q := Disjoint.mono (nb_sub _ _ _) (nb_sub _ _ _) g.sep
  have c := colour_balance E hz
  have cz := g.cz
  have opt (v) (hv : v ∈ P) : k ≤ (nb (co E) Q v).card := by
    obtain ⟨vy,zv⟩ := mem_nb.mp hv
    have vz : z ∈ nb (co E) Z v := mem_nb.mpr ⟨hz,g.flip zv⟩
    have sat := g.saturated vy hz (g.flip zv) mat
    have d := g.saturated_low vy sat
    have t : 3 ≤ (nb E Y v).card := by
      by_contra bad
      have sub : (nb (co E) Z v).erase z ⊆ nb E Z z := by
        intro w hw
        obtain ⟨ne,hw⟩ := mem_erase.mp hw
        exact mem_nb.mpr ⟨(mem_nb.mp hw).1,g.clique vy (by omega) vz hw ne.symm⟩
      have t := card_le_card sub
      have r := card_erase_add_one vz
      omega
    have u := inter_est (nb_sub (co E) Z z) (nb_sub (co E) Z v)
    unfold Q
    rw [codeg]
    omega
  apply g.blue
  refine ⟨z,g.zs hz,?_⟩
  rw [← Nat.sub_add_cancel (show k ≤ 6 by omega)]
  refine blue_mixed_match (m:=4) (nb_mono _ g.ys z) (nb_mono _ g.zs z) cut (by omega)
    (by unfold k Q at *; omega) ?_ (g.demand hz) opt
  intro v hv
  exact lt_of_le_of_lt (card_le_card (nb_mono E (nb_sub _ _ _) v)) (g.lz v (mem_nb.mp hv).1)

theorem nonisolated (mat : Mat E Z 3) (hz : z ∈ Z) : 1 ≤ (nb E Z z).card := by
  by_contra bad
  obtain ⟨T,tz,ct,mt⟩ := pack mat
  apply g.scarce hz (by omega)
  refine mat_mono mt ?_
  intro i ih
  refine mem_erase.mpr ⟨?_,tz ih⟩
  intro e
  subst i
  obtain ⟨w,wt,_,zw,_⟩ := Core.peel (k:=2) g.sym ct mt ih
  exact bad (card_pos.mpr ⟨w,mem_nb.mpr ⟨tz wt,zw⟩⟩)

theorem two (mat : Mat E Z 3) (z) (hz : z ∈ Z) : 2 ≤ (nb E Z z).card := by
  by_contra bad
  apply g.scarce hz (by omega)
  by_contra no
  let R := Z.erase z
  have rz : R ⊆ Z := erase_subset _ _
  have cap : (active E R).card ≤ (3+1)*2 :=
    active_bound (d:=3) (m:=2) g.sym g.irr no (fun v hv =>
      le_trans (card_le_card (nb_mono E rz v)) (Nat.le_of_lt_succ (g.lz v (rz hv))))
  have off : R \ active E R ⊆ nb E Z z := by
    intro v hv
    obtain ⟨vr,na⟩ := mem_sdiff.mp hv
    obtain ⟨w,hw⟩ := card_pos.mp (g.nonisolated mat (rz vr))
    obtain ⟨wz,vw⟩ := mem_nb.mp hw
    by_cases e : w = z
    · subst w
      exact mem_nb.mpr ⟨rz vr,g.sym vw⟩
    have nz : w ∈ R := mem_erase.mpr ⟨e,wz⟩
    exact False.elim (na (mem_active.mpr ⟨vr,card_pos.mpr ⟨w,mem_nb.mpr ⟨nz,vw⟩⟩⟩))
  have h := card_le_card off
  have r := le_card_sdiff (active E R) R
  have c : R.card + 1 = Z.card := card_erase_add_one hz
  have size := g.cz
  omega

theorem four (mat : Mat E Z 3) : Mat E Z 4 :=
  matching_from_degrees (k:=3) g.sym g.irr (by decide) g.lz (g.two mat)
    (by rw [g.cz]; decide)

#print axioms four
end Fan.Tiny13.Board
