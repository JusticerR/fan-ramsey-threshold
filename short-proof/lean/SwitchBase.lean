import SwitchCore

/-! Counting and matching operations for the interchange of two centres.
The inputs are the conclusions on cliques and isolated vertices of Lemmas 5–6.
No result giving a Ramsey number is invoked. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {S T U P Q : Finset V} {x y z : V} {n k j : ℕ}

def Joined (E : V → V → Prop) (P Q : Finset V) : Prop :=
  ∀ u ∈ P, ∀ v ∈ Q, E u v
def Sep (E : V → V → Prop) (P Q : Finset V) : Prop :=
  ∀ u ∈ P, ∀ v ∈ Q, ¬ E u v
def Low (E : V → V → Prop) (S : Finset V) (d : ℕ) : Prop :=
  ∀ u ∈ S, (nb E S u).card ≤ d

omit [DecidableEq V] in
theorem Joined.flip (h : Joined E P Q) (hs : Sym E) : Joined E Q P :=
  fun v hv u hu => hs (h u hu v hv)

omit [DecidableEq V] in
theorem Sep.flip (h : Sep E P Q) (hs : Sym E) : Sep E Q P :=
  fun v hv u hu e => h u hu v hv (hs e)

omit [DecidableEq V] in
theorem Joined.apart (h : Joined E P Q) (hi : Irr E) : Disjoint P Q :=
  disjoint_left.mpr fun u up uq => hi u (h u up u uq)

theorem join_match (hi : Irr E) (ps : P ⊆ S) (qs : Q ⊆ S) (all : Joined E P Q)
    (pc : j ≤ P.card) (qc : j+2*k ≤ Q.card) (mq : Mat E Q k) : Mat E S (k+j) := by
  induction j generalizing P Q S with
  | zero => exact mat_mono mq qs
  | succ j ih =>
    obtain ⟨A,aq,ca,ma⟩ := Exchange.Witness.pack mq
    obtain ⟨u,up⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨v,vq,va⟩ := exists_mem_notMem_of_card_lt_card (show A.card < Q.card by omega)
    have dis := disjoint_left.mp (all.apart hi)
    have uv : u ≠ v := fun h => dis up (h.symm ▸ vq)
    have left : P.erase u ⊆ S \ {u,v} := by
      intro a ha
      obtain ⟨au,ap⟩ := mem_erase.mp ha
      exact mem_sdiff.mpr ⟨ps ap,by simp [au,show a ≠ v from fun e => dis ap (e.symm ▸ vq)]⟩
    have right : Q.erase v ⊆ S \ {u,v} := by
      intro a ha
      obtain ⟨av,aq⟩ := mem_erase.mp ha
      exact mem_sdiff.mpr ⟨qs aq,by simp [av,show a ≠ u from fun e => dis (e.symm ▸ up) aq]⟩
    have rest : Joined E (P.erase u) (Q.erase v) := fun a ha b hb =>
      all a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
    have c := card_erase_add_one up
    have d := card_erase_add_one vq
    exact ⟨u,ps up,v,qs vq,uv,all u up v vq,ih left right rest (by omega) (by omega)
      (mat_mono ma (fun a ha => mem_erase.mpr ⟨fun h => va (h ▸ ha),aq ha⟩))⟩

theorem join_only (hi : Irr E) (ps : P ⊆ S) (qs : Q ⊆ S) (all : Joined E P Q)
    (pc : j ≤ P.card) (qc : j ≤ Q.card) : Mat E S j := by
  simpa using join_match (k:=0) hi ps qs all pc (by omega) True.intro

theorem free_missing (hi : Irr E) (mt : Mat E (S \ U) k)
    (sub : U ⊆ S) (no : ¬ Mat E S (k+1)) : Sep E U U := by
  intro x hx y hy e
  exact no ⟨x,sub hx,y,sub hy,fun d => hi y (d ▸ e),e,mat_mono mt (by
    intro v hv
    have h := (mem_sdiff.mp hv).2
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,by simp only [mem_insert,mem_singleton]; grind⟩)⟩

theorem small_low (hi : Irr E) (c : S.card ≤ k+1) : Low E S k := by
  intro u hu
  have sub : nb E S u ⊆ S.erase u := fun v hv =>
    mem_erase.mpr ⟨fun h => hi u (h ▸ (mem_nb.mp hv).2),(mem_nb.mp hv).1⟩
  have := card_le_card sub
  have := card_erase_add_one hu
  omega

theorem support_low (hi : Irr E) (c : (active E S).card ≤ k+1) (hs : Sym E) : Low E S k := by
  intro u hu
  by_cases h : 0 < (nb E S u).card
  · have sub : nb E S u ⊆ nb E (active E S) u := by
      intro v hv
      obtain ⟨vs,uv⟩ := mem_nb.mp hv
      exact mem_nb.mpr ⟨mem_active.mpr ⟨vs,card_pos.mpr ⟨u,mem_nb.mpr ⟨hu,hs uv⟩⟩⟩,uv⟩
    exact (card_le_card sub).trans (small_low hi c u (mem_active.mpr ⟨hu,h⟩))
  omega

variable [Fintype V]

abbrev R (E : V → V → Prop) (x : V) := nb E univ x
abbrev B (E : V → V → Prop) (x : V) := nb (co E) univ x

omit [DecidableEq V] in
@[simp] theorem mem_R : y ∈ R E x ↔ E x y := by simp [R]
omit [DecidableEq V] in
@[simp] theorem mem_B : y ∈ B E x ↔ co E x y := by simp [B]

structure Data (E : V → V → Prop) (n : ℕ) : Prop where
  sym : Sym E
  irr : Irr E
  large : 6 ≤ n
  order : Fintype.card V = 4*n+1
  red : ¬ Has E univ 4
  blue : ¬ Has (co E) univ n
  floor : ∀ x, 2*n ≤ (R E x).card+1
  clique : ∀ I, Sep E I I → I.card+4 ≤ 2*n
  iso : ∀ Y, Y.card = 2*n → Low E Y 4 → (active E Y).card + 4 ≤ 2*n → False

namespace Data
variable (h : Data E n)
include h

theorem nomat (x : V) : ¬ Mat E (R E x) 4 :=
  fun m => h.red ⟨x,mem_univ _,m⟩

theorem degree (x : V) : (R E x).card + (B E x).card = 4*n := by
  have eq : R E x ∪ B E x = (univ : Finset V).erase x := by
    ext y
    simp only [mem_union,mem_R,co,mem_erase,mem_univ,and_true]
    have := h.irr x
    grind
  have dis : Disjoint (R E x) (B E x) := disjoint_left.mpr
    fun _ a b => (mem_B.mp b).2 (mem_R.mp a)
  have e := card_union_of_disjoint dis
  rw [eq,card_erase_of_mem (mem_univ _),card_univ,h.order] at e
  omega

theorem forbid (d : Disjoint U P) (s : Sep E U P) (card : U.card+P.card=2*n)
    (small : P.card ≤ 5) (low : Low E U 4) (inactive : (active E U).card+4 ≤ U.card) :
    False := by
  have a (x) (hx : x ∈ U) : nb E (U ∪ P) x ⊆ nb E U x := by
    intro y hy
    obtain ⟨yp,e⟩ := mem_nb.mp hy
    exact mem_nb.mpr ⟨(mem_union.mp yp).resolve_right fun y' => s x hx y y' e,e⟩
  have b (x) (hx : x ∈ P) : nb E (U ∪ P) x ⊆ nb E P x := by
    intro y hy
    obtain ⟨yp,e⟩ := mem_nb.mp hy
    exact mem_nb.mpr ⟨(mem_union.mp yp).resolve_left fun y' => s y y' x hx (h.sym e),e⟩
  apply h.iso (U ∪ P) ((card_union_of_disjoint d).trans card)
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact (card_le_card (a x hx)).trans (low x hx)
    exact (card_le_card (b x hx)).trans (small_low h.irr small x hx)
  · have sub : active E (U ∪ P) ⊆ active E U ∪ P := by
      intro x hx
      obtain ⟨hx,dx⟩ := mem_active.mp hx
      rcases mem_union.mp hx with hx|hx
      · exact mem_union_left _ (mem_active.mpr ⟨hx,lt_of_lt_of_le dx (card_le_card (a x hx))⟩)
      exact mem_union_right _ hx
    have := (card_le_card sub).trans (card_union_le _ _)
    omega

theorem inside_bound (bs : U ⊆ B E x) (i : S ⊆ U) (sep : Sep E S S) :
    S.card+5 ≤ 2*n := by
  have z (u) (hu : u ∈ S) : co E x u := mem_B.mp (bs (i hu))
  have c := h.clique (insert x S) (by
    intro u hu0 v hv0
    rcases mem_insert.mp hu0 with rfl|hu <;> rcases mem_insert.mp hv0 with rfl|hv
    · exact h.irr _
    · exact (z _ hv).2
    · exact fun e => (z _ hu).2 (h.sym e)
    exact sep _ hu _ hv)
  rw [card_insert_of_notMem (show x ∉ S from fun v => (z x v).1 rfl)] at c
  omega

end Data
end
end FanShort.Switch

