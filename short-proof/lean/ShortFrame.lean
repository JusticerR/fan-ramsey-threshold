import ShortMatch

/-! Reusable local estimates in a hypothetical red-blue colouring. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


structure Frame (E : V → V → Prop) (m n : ℕ) : Prop where
  sym : Sym E
  irr : Irr E
  large : m+2 ≤ n
  order : Fintype.card V = 4*n+1
  red : ¬ Has E univ m
  blue : ¬ Has (co E) univ n

structure Four (E : V → V → Prop) (n : ℕ) extends Frame E 4 n where
  floor : ∀ x, 2*n ≤ (R E x).card+2

omit [Fintype V] in
theorem Low.mono (lo : Low E S d) (a : U ⊆ S) : Low E U d := fun x hx =>
  (card_le_card (nb_mono E a x)).trans (lo _ (a hx))

omit [Fintype V] in
theorem narrow (E : V → V → Prop) (S T : Finset V) (x : V) :
    (nb E S x).card ≤ (nb E (S \ T) x).card + T.card :=
  le_trans (outside_count E S T x) (Nat.add_le_add_left (card_le_card (nb_sub E T x)) _)

omit [Fintype V] in
theorem outside_sum (E : V → V → Prop) (hx : x ∉ S) :
    (nb E S x).card+(nb (co E) S x).card=S.card := by
  have e : nb E S x ∪ nb (co E) S x = S := by
    ext y
    simp only [mem_union,mem_nb,co]
    grind
  have d : Disjoint (nb E S x) (nb (co E) S x) := disjoint_left.mpr fun _ a b =>
    (mem_nb.mp b).2.2 (mem_nb.mp a).2
  rw [← card_union_of_disjoint d,e]

omit [Fintype V] in
theorem degree_drop (sub : U ⊆ S) (E : V → V → Prop) (x : V) :
    (nb E S x).card + U.card ≤ (nb E U x).card + S.card := by
  have := outside_count E S U x
  have := card_le_card (nb_sub E (S \ U) x)
  have := card_sdiff_add_card_eq_card sub
  omega

omit [Fintype V] in
omit [DecidableEq V] in
theorem sep_nb (sep : Sep E P Q) (xp : x ∈ P) : nb E Q x = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hv => sep x xp _ (mem_nb.mp hv).1 (mem_nb.mp hv).2

omit [Fintype V] in
omit [DecidableEq V] in
theorem ind_low (sep : Sep E S S) : Low E S 0 :=
  fun _ hx => by rw [sep_nb sep hx,card_empty]

omit [Fintype V] in
omit [DecidableEq V] in
theorem sep_of_not_active (ys : y ∈ S) (inactive : y ∉ active E S) :
    ∀ z ∈ S, ¬ E y z := fun z hz e =>
  inactive (mem_active.mpr ⟨ys,card_pos.mpr ⟨z,mem_nb.mpr ⟨hz,e⟩⟩⟩)

omit [Fintype V] in
omit [DecidableEq V] in
theorem no_of_zero (c : (nb E U x).card = 0) : ∀ y ∈ U, ¬ E x y :=
  fun y hy e => notMem_empty y (card_eq_zero.mp c ▸ (mem_nb.mpr ⟨hy,e⟩ : y ∈ nb E U x))

omit [Fintype V] in
theorem active_mat (hs : Sym E) (m : Mat E T k) (sub : T ⊆ S) :
    Mat E (active E S) k := by
  induction k generalizing T with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,ut,v,vt,uv,e,r⟩ := m
    have u' := sub ut
    have v' := sub vt
    obtain ⟨A,at',ca,ma⟩ := Exchange.Witness.pack r
    have s : A ⊆ S := Subset.trans at' (Subset.trans sdiff_subset sub)
    refine ⟨u,mem_active.mpr ⟨u',card_pos.mpr ⟨v,mem_nb.mpr ⟨v',e⟩⟩⟩,
      v,mem_active.mpr ⟨v',card_pos.mpr ⟨u,mem_nb.mpr ⟨u',hs e⟩⟩⟩,uv,e,mat_mono ma ?_⟩
    intro a ha
    have pos : 0 < (nb E S a).card := by
      cases k with
      | zero => rw [card_eq_zero.mp ca] at ha; simp at ha
      | succ k =>
        obtain ⟨b,hb,_,ab,_⟩ := peel hs ca ma ha
        exact card_pos.mpr ⟨b,mem_nb.mpr ⟨s hb,ab⟩⟩
    exact mem_sdiff.mpr ⟨mem_active.mpr ⟨s ha,pos⟩,(mem_sdiff.mp (at' ha)).2⟩

omit [DecidableEq V] in
theorem toR (h : ∀ v ∈ S, E x v) : S ⊆ R E x := fun _ a => mem_R.mpr (h _ a)
omit [DecidableEq V] in
theorem toB (h : ∀ v ∈ S, co E x v) : S ⊆ B E x := fun _ a => mem_B.mpr (h _ a)

theorem degree_sum (hi : Irr E) (order : Fintype.card V = 4*n+1) (x : V) :
    (R E x).card + (B E x).card = 4*n := by
  have c := colour_sum hi (mem_univ x)
  rw [card_univ,order] at c
  unfold R B
  omega

omit [Fintype V] in
theorem spare (lo : Low E S d) (ps : P ⊆ S) (sz : 2*k ≤ P.card)
    (big : d+1 ≤ k) : Mat (co E) P k :=
  blue_match_general big sz (fun _ hp => Nat.lt_succ_of_le ((lo.mono ps) _ hp))

omit [Fintype V] in
theorem complete (lo : Low E S d) (ps : P ⊆ S) (cv : P.card+k=2*n)
    (dis : Disjoint Q P) (g : Cross (co E) Q P k) (qs : Q ⊆ U) (pu : P ⊆ U)
    (big : d+1+k ≤ n) : Mat (co E) U n := by
  have m := cross_join (j:=n-k) dis g qs pu (fun T tp ct =>
    spare lo (Subset.trans tp ps) (by omega) (by omega))
  rwa [Nat.sub_add_cancel (show k ≤ n by omega)] at m

omit [Fintype V] in
theorem extend_by (K : Mat E Q k) (ps : P ⊆ S) (qs : Q ⊆ S)
    (d : Disjoint P Q) (many : j ≤ P.card)
    (rich : ∀ v ∈ P, 2*k+j ≤ (nb E Q v).card) :
    Mat E S (k+j) := by
  obtain ⟨A,aq,ca,ma⟩ := Exchange.Witness.pack K
  have cut := Subset.trans (show Q \ A ⊆ Q from sdiff_subset) qs
  have g := greedy (E:=E) (Disjoint.mono Subset.rfl
    (show Q \ A ⊆ Q from sdiff_subset) d) many (by
      intro v hv
      have := narrow E Q A v
      have := rich v hv
      omega)
  obtain ⟨B,bp,C,cq,_,_,m⟩ := g
  refine merge m ma (union_subset (Subset.trans bp ps) (Subset.trans cq cut)) (Subset.trans aq qs) ?_
  apply disjoint_left.mpr
  intro u hu au
  rcases mem_union.mp hu with ub|uc
  · exact disjoint_left.mp d (bp ub) (aq au)
  exact (mem_sdiff.mp (cq uc)).2 au

namespace Frame
variable (h : Frame E m n)
include h

theorem noB (x : V) : ¬ Mat (co E) (B E x) n := fun mt => h.blue ⟨x,mem_univ _,mt⟩
theorem noR (x : V) : ¬ Mat E (R E x) m := fun mt => h.red ⟨x,mem_univ _,mt⟩

theorem sparse_blue (lo : Low E S (m-1)) (x : V) :
    (nb (co E) S x).card < 2*n := by
  by_contra bad
  have := h.large
  exact h.noB x (mat_mono (spare lo (nb_sub (co E) S x) (by omega) (by omega))
    (nb_mono _ (subset_univ _) x))

theorem sparse_min (lo : Low E S (m-1)) (xs : x ∈ S) :
    S.card ≤ 2*n + (nb E S x).card := by
  have := colour_sum h.irr xs
  have := h.sparse_blue lo x
  omega

theorem all_active (lo : Low E S (m-1)) (big : 2*n+1 ≤ S.card) : active E S = S := by
  apply Subset.antisymm (filter_subset _ _)
  intro x hx
  have := h.sparse_min lo hx
  exact mem_active.mpr ⟨hx,by omega⟩

theorem enough (lo : Low E S (m-1)) (big : 2*n+1 ≤ S.card)
    (hq : m*(m-1) ≤ 2*n) : Mat E S m := by
  by_contra bad
  cases m with
  | zero => exact bad True.intro
  | succ k =>
    have c := active_bound (m:=k) h.sym h.irr bad lo
    rw [h.all_active lo big] at c
    simp only [Nat.succ_sub_one] at c hq
    omega

end Frame
end
end FanShort.Switch

