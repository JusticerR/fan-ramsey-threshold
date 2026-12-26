import ShortOppose

/-! A uniform criterion for sparsity outside a large blue clique. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


namespace Near
variable (g : Near E m n s X T L H)
include g

theorem red_rectangle (hz : z ∈ H) (big : m ≤ (nb E T z).card) :
    ∃ A ⊆ nb E X z, ∃ D ⊆ nb E T z, Sep E A D ∧ A.Nonempty ∧ D.Nonempty ∧
      (R E z).card + 1 ≤ A.card+D.card+m := by
  have d := Disjoint.mono (nb_sub E X z) (nb_sub E T z) g.part.apart
  obtain ⟨A,ap,D,dq,e,c⟩ := rectangle (k:=m) d (g.heavy _ hz)
    (fun p => g.noR z (p.into (nb_R E X z) (nb_R E T z)))
  have := g.heavy _ hz
  have := card_le_card ap
  have := card_le_card dq
  rw [g.part.split] at c
  have := g.part.split E z
  exact ⟨A,ap,D,dq,e,card_pos.mp (by omega),card_pos.mp (by omega),c⟩

theorem dense_side {p : ℕ} (over : X.card < 2*p)
    (floor : ∀ z, p+d+m ≤ (R E z).card+1)
    (limit : ∀ z ∈ H, ∀ A ⊆ nb E X z, ∀ D ⊆ nb E T z,
      Sep E A D → A.Nonempty → (R E z).card+1 ≤ A.card+D.card+m → D.card ≤ d) :
    (∀ z ∈ H, p ≤ (nb E X z).card) ∧ Low E H (m-1) := by
  have rich (z : V) (hz : z ∈ H) : p ≤ (nb E X z).card := by
    have := floor z
    have := g.part.split E z
    by_cases b : m ≤ (nb E T z).card
    · obtain ⟨A,ap,D,dq,e,an,_,c⟩ := g.red_rectangle hz b
      have := limit _ hz A ap D dq e an c
      have := card_le_card ap
      omega
    omega
  refine ⟨rich,?_⟩
  intro z hz
  have sub := nb_mono E g.ht z
  by_contra bad
  have ct := card_le_card sub
  obtain ⟨A,ap,D,dq,e,an,_,c⟩ := g.red_rectangle hz (by omega)
  have := limit _ hz A ap D dq e an c
  have := floor z
  have dis : Disjoint (nb E H z) D := by
    apply disjoint_left.mpr
    intro v hv vd
    have hv' := rich _ (nb_sub _ _ _ hv)
    have ax := Subset.trans ap (nb_sub E X z)
    have t : Disjoint A (nb E X v) :=
      disjoint_left.mpr fun u hu r => e u hu v vd (g.sym (mem_nb.mp r).2)
    have b := card_le_card (union_subset ax (nb_sub E X v))
    rw [card_union_of_disjoint t] at b
    omega
  have b := card_le_card (union_subset sub dq)
  rw [card_union_of_disjoint dis] at b
  have := card_le_card ap
  have := g.part.split E z
  omega
end Near

namespace Tight
variable (g : Tight E n s X T L H)
include g

theorem tiny (ap : A ⊆ nb E X z) (dq : D ⊆ nb E T z) (blue : Sep E A D)
    (an : A.Nonempty) (sum : (R E z).card+1 ≤ A.card+D.card+4) : D.card ≤ s-1 := by
  by_contra bad
  have ax := Subset.trans ap (nb_sub E X z)
  have dt := Subset.trans dq (nb_sub E T z)
  have hn := g.large
  have s1 := g.start
  have s2 := g.stop
  have := g.size
  have := g.minimum z
  obtain ⟨x,xa⟩ := an
  have h5 := (card_le_card (miss_sub (Disjoint.mono ax dt g.part.apart) blue xa dt)).trans
    (g.max_five (ax xa))
  have ca := g.common ax dt (by omega) blue
  obtain ⟨U,ud,W,wx,red,cu,cw⟩ := g.reverse_rectangle ax dt blue xa (by omega)
  have ut := Subset.trans ud dt
  have uz := Subset.trans ud (Subset.trans dq (nb_R E T z))
  have clique : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → E a b :=
    fun _ a _ b => g.red_D ax dt blue (by omega) (by omega) (ud a) (ud b)
  have sep : Sep E U (nb E X z) := fun _ a _ b =>
    g.no_corner ut uz wx red clique (by omega) (by omega) a b
  have cp := g.common (nb_sub E X z) ut (by omega) (sep.flip g.sym)
  have := g.part.split E z
  have := card_le_card ap
  have m := clique_match (j:=2) g.irr clique (by decide) (by omega)
  let Q := nb E T z \ U
  have d := Disjoint.mono (nb_sub E X z)
    (Subset.trans (show Q ⊆ nb E T z from sdiff_subset) (nb_sub E T z)) g.part.apart
  have k : Cross E (nb E X z) Q 2 := by
    apply greedy d (by omega)
    intro v hv
    have b := g.max_five (nb_sub _ _ _ hv)
    have c := outside_sum E (show v ∉ nb E T z from
      fun t => g.part.other (nb_sub E X z hv) (nb_sub E T z t))
    have a := card_le_card (nb_mono (co E) (nb_sub E T z) v)
    have f : nb E (nb E T z) v ⊆ nb E Q v := by
      intro w hw
      obtain ⟨wt,vw⟩ := mem_nb.mp hw
      exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨wt,fun u => sep w u v hv (g.sym vw)⟩,vw⟩
    have := card_le_card f
    omega
  have qu := Subset.trans (show Q ⊆ nb E T z from sdiff_subset) (nb_R E T z)
  have dis : Disjoint (nb E X z ∪ Q) U := disjoint_union_left.mpr
    ⟨Disjoint.mono (nb_sub E X z) ut g.part.apart,
      disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2⟩
  exact g.noR z (merge m (k.into subset_union_left subset_union_right)
    uz (union_subset (nb_R E X z) qu) dis.symm)

theorem sparseH : (∀ z ∈ H, 2*n-6 ≤ (nb E X z).card) ∧ Low E H 3 := by
  have := g.size
  have := g.large
  have := g.start
  exact g.dense_side (d:=s-1) (by omega) (fun z => by have := g.minimum z; omega)
    (fun _ _ _ a _ b => g.tiny a b)
end Tight
end
end FanShort.Switch

