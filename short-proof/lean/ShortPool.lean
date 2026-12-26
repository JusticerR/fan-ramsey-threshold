import ShortPairs

/-! Four isolates force both sides of the cut to be subcubic. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


structure Pool (E : V → V → Prop) (n : ℕ) (Z Y I : Finset V) extends Four E n where
  part : Parts Z Y
  size : Z.card = 2*n
  inc : I ⊆ Z
  many : 4 ≤ I.card
  sep : Sep E I Z
  one : Sole E Z I

omit [Fintype V] [DecidableEq V] in
theorem Sep.weaken (s : Sep E P Q) (ap : A ⊆ P) (dq : D ⊆ Q) : Sep E A D :=
  fun _ a _ b => s _ (ap a) _ (dq b)

omit [Fintype V] [DecidableEq V] in
theorem Joined.weaken (s : Joined E P Q) (ap : A ⊆ P) (dq : D ⊆ Q) : Joined E A D :=
  fun _ a _ b => s _ (ap a) _ (dq b)

omit [Fintype V] [DecidableEq V] in
theorem miss_sub (d : Disjoint P Q) (s : Sep E P Q) (xp : x ∈ P) (qy : Q ⊆ Y) :
    Q ⊆ nb (co E) Y x :=
  fun v hv => mem_nb.mpr ⟨qy hv,fun h => disjoint_left.mp d (h ▸ xp) hv,s x xp v hv⟩

omit [DecidableEq V] in
theorem nb_R (E : V → V → Prop) (S : Finset V) (x : V) : nb E S x ⊆ R E x :=
  nb_mono E (subset_univ S) x

omit [DecidableEq V] in
theorem nb_B (E : V → V → Prop) (S : Finset V) (x : V) : nb (co E) S x ⊆ B E x :=
  nb_mono (co E) (subset_univ S) x

namespace Pool
variable (g : Pool E n Z Y I)
include g

theorem cy : Y.card = 2*n+1 := by
  have := g.part.count
  have := g.size
  have := g.order
  omega

theorem outside (h : i ∈ I) : (nb (co E) Y i).card ≤ 3 := by
  have c := g.part.split E i
  rw [sep_nb g.sep h,card_empty] at c
  have := g.floor i
  have := outside_sum E (g.part.other (g.inc h))
  have := g.cy
  omega

theorem tight (ok : I ⊆ R E y) : (nb E Y y).card ≤ 3 := by
  by_contra bad
  have d := Disjoint.mono (nb_sub E Y y) g.inc g.part.apart.symm
  obtain ⟨A,ap,D,di,s,c⟩ := rectangle (E:=E) (k:=4) d (by omega)
    (fun m => g.noR y (m.into (nb_R _ _ _) ok))
  have a := card_le_card ap
  have b := card_le_card di
  have := g.many
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < D.card by omega)
  have e := Disjoint.mono ap di d
  have c1 := (card_le_card (miss_sub e s hu di)).trans
    (g.one.bound g.inc (g.part.flip.other ((nb_sub E Y y) (ap hu))))
  have c2 := (card_le_card (miss_sub e.symm (s.flip g.sym) hv
    (Subset.trans ap (nb_sub E Y y)))).trans (g.outside (di hv))
  omega

theorem rich (h : y ∈ Y) : 2*n ≤ (nb E Z y).card+5 := by
  by_cases ok : I ⊆ R E y
  · have int := g.tight ok
    have := g.part.split E y
    have := g.floor y
    omega
  obtain ⟨i,hi,m⟩ := Finset.not_subset.mp ok
  have t : Z.erase i ⊆ nb E Z y := by
    intro v hv
    obtain ⟨vi,vz⟩ := mem_erase.mp hv
    exact mem_nb.mpr ⟨vz,g.one y (g.part.flip.other h) i hi (fun e => m (mem_R.mpr e)) v vz vi⟩
  have := card_le_card t
  have := card_erase_add_one (g.inc hi)
  have := g.size
  omega

theorem lowY : Low E Y 3 := by
  intro y hy
  by_contra bad
  have ok : ¬ I ⊆ R E y := by
    exact fun h => bad (g.tight h)
  obtain ⟨i,hi,m⟩ := Finset.not_subset.mp ok
  have d := Disjoint.mono (nb_sub E Y y) (erase_subset i Z) g.part.apart.symm
  apply g.noR y
  apply Cross.into (P:=nb E Y y) (Q:=Z.erase i) _ (nb_R E Y y)
    (toR (fun v hv => g.one y (g.part.flip.other hy) i hi (fun e => m (mem_R.mpr e))
      v (mem_erase.mp hv).2 (mem_erase.mp hv).1))
  apply greedy d (by omega)
  intro u hu
  have := g.rich ((nb_sub E Y y) hu)
  have := nb_erase E Z u i
  have := g.large
  omega

theorem matY : Mat E Y 4 :=
  g.enough g.lowY g.cy.symm.le (by have := g.large; omega)

theorem endpoints (py : P ⊆ Y) (m : Mat E P 4) :
    ∃ Q ⊆ P, I.card ≤ Q.card ∧ (∀ y ∈ Q, ∃ i ∈ I, ¬ E y i) ∧
      Joined E Q (active E Z) := by
  let Q := P.filter fun y => ∃ i ∈ I, ¬ E y i
  have qp : Q ⊆ P := filter_subset _ _
  have q (y : V) (h : y ∈ Q) := (mem_filter.mp h).2
  refine ⟨Q,qp,?_,q,?_⟩
  · have l (i : V) (h : i ∈ I) : 1 ≤ (nb (co E) Q i).card := by
      have no : ¬ P ⊆ R E i := fun sub => g.noR i (mat_mono m sub)
      obtain ⟨y,hy,miss⟩ := Finset.not_subset.mp no
      have ne : i ≠ y := fun e => g.part.other (g.inc h) (e.symm ▸ py hy)
      have v : ¬ E i y := fun e => miss (mem_R.mpr e)
      exact card_pos.mpr ⟨y,mem_nb.mpr ⟨mem_filter.mpr ⟨hy,i,h,fun e => v (g.sym e)⟩,ne,v⟩⟩
    simpa only [Nat.mul_one] using double_count (symblue g.sym) l
      (fun y h => g.one.bound g.inc (g.part.flip.other (py (qp h))))
  intro y h z hz
  obtain ⟨i,hi,e⟩ := q y h
  have ne : z ≠ i := by
    intro eq
    subst z
    have c := (mem_active.mp hz).2
    rw [sep_nb g.sep hi,card_empty] at c
    omega
  exact g.one y (g.part.flip.other (py (qp h))) i hi e z (mem_active.mp hz).1 ne

theorem lowZ : Low E Z 3 := by
  obtain ⟨Q,qy,c,_,e⟩ := g.endpoints Subset.rfl g.matY
  intro z hz
  by_contra bad
  have za := mem_active.mpr ⟨hz,show 0 < (nb E Z z).card by omega⟩
  have d := Disjoint.mono (nb_sub E Z z) qy g.part.apart
  apply g.noR z
  apply Cross.into (P:=nb E Z z) (Q:=Q) _ (nb_R E Z z)
    (toR (fun v hv => g.sym (e v hv z za)))
  apply greedy d (by omega)
  intro u hu
  obtain ⟨uz,zu⟩ := mem_nb.mp hu
  have ua := mem_active.mpr ⟨uz,card_pos.mpr ⟨z,mem_nb.mpr ⟨hz,g.sym zu⟩⟩⟩
  exact g.many.trans (c.trans (card_le_card (seen (e.flip g.sym) ua)))

end Pool
end
end FanShort.Switch

