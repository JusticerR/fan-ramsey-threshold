import ShortWide

/-! Counting distinct endpoints that miss isolated vertices, for short clique deficits. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


variable {b : ℕ}

namespace Wide
variable (g : Wide E m n s b X T L H)
include g

theorem missing (cl : L.card=s) (sm : s ≤ 2) : False := by
  have hn := g.graph.linear
  have hm := g.blades
  have hp := g.positive
  have := g.size
  have := g.sides
  have := g.ct
  have cz : (X ∪ L).card = 2*n := by rw [card_union_of_disjoint g.xL]; omega
  have h := g.enough g.sparseH (by omega) g.scale
  obtain ⟨P,ph,cp,mt⟩ := Exchange.Witness.pack h
  have d := Disjoint.mono Subset.rfl ph g.cut.apart
  obtain ⟨I,ix,e,ci⟩ := outside_iso g.sym (fun y hy => g.light_degree hy)
  have c : 2*m ≤ I.card := by
    have := Nat.mul_le_mul_right (m-1) (show L.card ≤ 2 by omega)
    omega
  have iz := Subset.trans ix (show X ⊆ X ∪ L from subset_union_left)
  have sep : Sep E I (X ∪ L) := by
    intro i hi u hu
    rcases mem_union.mp hu with a|a
    · exact g.ind _ (ix hi) _ a
    exact e _ hi _ a
  have sole : Sole E (X ∪ L) I := by
    apply g.sole cz iz sep
    intro Q qz cq
    have := card_le_card (show L ∩ Q ⊆ L from inter_subset_left)
    exact clique_budget g.ind g.xL qz (by omega) (fun _ h => g.light_degree h)
      (by omega) (by omega)
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < L.card by omega)
  have lz : l ∈ X ∪ L := mem_union_right _ hl
  have miss := cross_misses g.red mt (disjoint_left.mp d lz)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nb (co E) P l).card by omega)
  obtain ⟨yp,ly⟩ := mem_nb.mp hy
  have cap : I.card*1 ≤ (P.erase y).card*1 := by
    apply double_count (symblue g.sym) _
      (fun v hv => sole.bound iz (disjoint_left.mp d.symm (mem_erase.mp hv).2))
    intro i hi
    have r := cross_misses g.red mt (disjoint_left.mp d (iz hi))
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (nb (co E) P i).card by omega)
    obtain ⟨up,iu⟩ := mem_nb.mp hu
    have li : l ≠ i := fun q => disjoint_left.mp g.xL (ix hi) (q ▸ hl)
    have ul := sole u (disjoint_left.mp d.symm up) i hi (symblue g.sym iu).2 l lz li
    have uy : u ≠ y := fun q => (symblue g.sym ly).2 (q ▸ ul)
    exact card_pos.mpr ⟨u,mem_nb.mpr ⟨mem_erase.mpr ⟨uy,up⟩,iu⟩⟩
  have := card_erase_add_one yp
  omega

theorem three : 3 ≤ s := by
  by_contra bad
  have sm : s ≤ 2 := by omega
  have lt : L.card < s := by
    have := g.rangeL
    by_contra b
    exact g.missing (by omega) sm
  have := g.ct
  have := g.sides
  have := g.graph.line8
  have := g.blades
  have := g.size
  obtain ⟨Y,yh,cy⟩ := exists_subset_card_eq (show 2*n+2 ≤ H.card by omega)
  have h := g.graph.six_more (g.sparseH.mono yh) cy
  have w : Mat E T (m+s) := survive h (by
    rw [sdiff_eq_empty_iff_subset.mpr (Subset.trans yh g.ht),card_empty]
    omega)
  have := g.clique_limit g.part g.ind g.size g.fit w
  omega
end Wide
end
end FanShort.Switch

