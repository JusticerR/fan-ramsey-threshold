import ShortForced

/-! Two-set counts and the obstruction to missing an isolate twice. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


omit [DecidableEq V] [Fintype V] in
theorem double_count (hs : Sym E) (l : ∀ u ∈ P, a ≤ (nb E Q u).card)
    (h : ∀ v ∈ Q, (nb E P v).card ≤ d) : P.card*a ≤ Q.card*d := by
  calc
    _ = ∑ _ ∈ P, a := by simp
    _ ≤ ∑ x ∈ P, (nb E Q x).card := sum_le_sum l
    _ = ∑ y ∈ Q, (nb E P y).card := degree_switch hs P Q
    _ ≤ ∑ _ ∈ Q, d := sum_le_sum h
    _ = _ := by simp

omit [Fintype V] in
theorem two_out (xz : x ∈ Z) (yz : y ∈ Z) (xy : x ≠ y) :
    (Z \ {x,y}).card+2=Z.card := by
  have c := card_sdiff_add_card_eq_card (insert_subset xz (singleton_subset_iff.mpr yz))
  rw [card_insert_of_notMem (by simp [xy]),card_singleton] at c
  exact c

omit [Fintype V] in
theorem exclude_two (no : ¬ Mat (co E) U n) (big : 0 < n) (xu : x ∈ U)
    (yu : y ∈ U) (xy : co E x y) (p : Mat (co E) S (n-1))
    (sub : S ⊆ U) (xs : x ∉ S) (ys : y ∉ S) : False := by
  apply no
  have a : Mat (co E) U (n-1+1) := by
    refine ⟨x,xu,y,yu,xy.1,xy,mat_mono p ?_⟩
    intro v hv
    exact mem_sdiff.mpr ⟨sub hv,by simp [show v ≠ x from fun e => xs (e ▸ hv),
      show v ≠ y from fun e => ys (e ▸ hv)]⟩
  rwa [Nat.sub_add_cancel big] at a

omit [Fintype V] in
theorem nb_erase (E : V → V → Prop) (S : Finset V) (x y : V) :
    (nb E S x).card ≤ (nb E (S.erase y) x).card + 1 := by
  have c := narrow E S {y} x
  simpa only [sdiff_singleton_eq_erase,card_singleton] using c

omit [DecidableEq V] [Fintype V] in
theorem seen (e : Joined E P Q) (xP : x ∈ P) : Q ⊆ nb E Q x :=
  fun _ h => mem_nb.mpr ⟨h,e _ xP _ h⟩

omit [Fintype V] [DecidableEq V] in
theorem cap_misses (d : Disjoint P Q) (s : Sep E P Q) (xp : x ∈ P) :
    Q.card ≤ (nb (co E) Q x).card := by
  apply card_le_card
  exact fun v hv => mem_nb.mpr ⟨hv,fun q => disjoint_left.mp d (q ▸ xp) hv,s x xp v hv⟩

structure Parts (Z Y : Finset V) : Prop where
  apart : Disjoint Z Y
  cover : Z ∪ Y = univ

theorem halves (Z : Finset V) : Parts Z (univ \ Z) :=
  ⟨disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 h,by ext x; simp⟩

namespace Parts
variable (p : Parts Z Y)
include p
theorem flip : Parts Y Z := ⟨p.apart.symm,by rw [union_comm,p.cover]⟩
theorem count : Z.card + Y.card = Fintype.card V := by
  rw [← card_union_of_disjoint p.apart,p.cover,card_univ]
theorem split (E : V → V → Prop) (v : V) :
    (nb E Z v).card+(nb E Y v).card=(R E v).card := by
  have d := Disjoint.mono (nb_sub E Z v) (nb_sub E Y v) p.apart
  rw [← card_union_of_disjoint d]
  congr 1
  ext w
  have := mem_union.mp (show w ∈ Z ∪ Y by rw [p.cover]; exact mem_univ _)
  simp only [mem_union,mem_nb]
  grind
theorem other (xz : x ∈ Z) : x ∉ Y := disjoint_left.mp p.apart xz
theorem remaining (xz : x ∉ Z) : x ∈ Y :=
  (mem_union.mp (show x ∈ Z ∪ Y by rw [p.cover]; exact mem_univ _)).resolve_left xz
end Parts

def Sole (E : V → V → Prop) (Z I : Finset V) :=
  ∀ y ∉ Z, ∀ x ∈ I, ¬ E y x → ∀ z ∈ Z, z ≠ x → E y z

omit [Fintype V] [DecidableEq V] in
theorem Sole.bound (one : Sole E Z I) (iz : I ⊆ Z) (yout : y ∉ Z) :
    (nb (co E) I y).card ≤ 1 := by
  by_contra bad
  obtain ⟨u,hu,v,hv,d⟩ := one_lt_card.mp (lt_of_not_ge bad)
  obtain ⟨ui,_,a⟩ := mem_nb.mp hu
  obtain ⟨vi,_,b⟩ := mem_nb.mp hv
  exact b (one y yout u ui a v (iz vi) d.symm)

namespace Frame
variable (g : Frame E m n)
include g

theorem protect (xi : x ∈ Z) (iso : ∀ v ∈ Z, ¬ E x v) (yn : y ∉ Z) (yx : ¬ E y x)
    (vz : v ∈ Z) (vx : v ≠ x) (mat : Mat (co E) (Z \ {x,v}) (n-1)) : E y v := by
  by_contra bad
  have := g.large
  apply exclude_two (g.noB x) (by omega)
    (mem_B.mpr ⟨fun q => yn (q ▸ xi),fun h => yx (g.sym h)⟩ : y ∈ B E x)
    (mem_B.mpr ⟨vx.symm,iso v vz⟩) ⟨fun q => yn (q.symm ▸ vz),bad⟩ mat _ _ _
  · apply toB
    intro w hw
    have wz := (mem_sdiff.mp hw).1
    exact ⟨fun q => (mem_sdiff.mp hw).2 (by simp [q]),iso _ wz⟩
  · exact fun h => yn (mem_sdiff.mp h).1
  · simp

theorem sole (c : Z.card=2*n) (iz : I ⊆ Z) (iso : Sep E I Z)
    (mat : ∀ P ⊆ Z, P.card+2=2*n → Mat (co E) P (n-1)) : Sole E Z I := by
  intro y yn x xi yx v vz vx
  exact g.protect (iz xi) (iso x xi) yn yx vz vx
    (mat _ sdiff_subset ((two_out (iz xi) vz vx.symm).trans c))

theorem sole_low (c : Z.card=2*n) (iz : I ⊆ Z) (iso : Sep E I Z)
    (lo : Low E Z (m-1)) : Sole E Z I := by
  have := g.large
  exact g.sole c iz iso fun _ p cp => spare lo p (by omega) (by omega)
end Frame
end
end FanShort.Switch

