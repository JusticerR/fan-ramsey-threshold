import TenHigh
import TightBalance

namespace Fan
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}

theorem ten_not_high (hs : Sym E) (hi : Irr E) (size : s.card = 41)
    (red : ¬ Has E s 5) (blue : ¬ Has (co E) s 10)
    (hd : ∀ x ∈ s, 19 ≤ (nb E s x).card) : False := by
  obtain ⟨Y,ys,cy,iy,iz⟩ := ten_high hs hi size red blue hd
  let Z := s \ Y
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint Y Z := disjoint_left.mpr (fun _ h hz => (mem_sdiff.mp hz).2 h)
  have cz : Z.card = 20 := by unfold Z; rw [card_sdiff_of_subset ys,size,cy]
  have many (z) (hz : z ∈ Z) (w) (hw : w ∈ Z) :
      2*5 ≤ (nb E Y z ∩ nb E Y w).card + (nb E Z z).card := by
    have c := inter_est (nb_sub E Y z) (nb_sub E Y w)
    have a := hd z (zs hz)
    have b := hd w (zs hw)
    have l := iz w hw
    have p := outside_count E s Y z
    have q := outside_count E s Y w
    unfold Z at *
    omega
  have mt := Witness.exists_match hs hi (by decide) (by decide) (by decide)
    blue ys (by omega) iy
  have loss_bound (y) (hy : y ∈ Y) : (nb (co E) Z y).card ≤ 5 := by
    have a := hd y (ys hy)
    have q := outside_count E s Y y
    have l := iy y hy
    have v := loss (E:=E) (disjoint_left.mp sep hy)
    unfold Z at *
    omega
  have c := cost_adaptive hs (by decide) ys zs sep red blue (by omega)
    many iz loss_bound mt
  omega

#print axioms ten_not_high
end Fan
