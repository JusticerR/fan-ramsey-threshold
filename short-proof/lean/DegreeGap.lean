import SwitchCore

/-! A fan-free graph above the common-neighbour threshold cannot have small order. -/
namespace FanShort
open Finset Fan FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {A : V → V → Prop}
variable {k D : ℕ} {S : V → Finset V} {x y : V}

private theorem comp_size (hi : Irr A) (v : V) :
    (ng A v).card+(ng (co A) v).card+1=Fintype.card V := by
  have eq : ng A v ∪ ng (co A) v = (univ : Finset V).erase v := by
    ext u
    simp only [ng,mem_nb,mem_union,mem_erase,co,mem_univ]
    have := hi v
    grind
  have d : Disjoint (ng A v) (ng (co A) v) :=
    disjoint_left.mpr fun _ a b => (mem_nb.mp b).2.2 (mem_nb.mp a).2
  rw [← card_union_of_disjoint d,eq,card_erase_add_one (mem_univ _),card_univ]

private theorem tiny_order (hs : Sym A) (hi : Irr A) (hk : 3 ≤ k)
    (free : ¬ Has A univ (k+1)) (order : 2*k+3 ≤ Fintype.card V)
    (deg : ∀ x, D ≤ (ng A x).card) (t1 : Fintype.card V + 4*k ≤ 3*D) :
    2*k+3 ≤ D := by
  by_contra bad
  have cap (x : V) : (ng A x).card ≤ 2*k+1 := by
    by_contra large
    apply free
    refine ⟨x,mem_univ _,?_⟩
    change Mat A (ng A x) (k+1)
    have q : Mat (co (co A)) (ng A x) (k+1) := by
      apply blue_match_general (m:=k+1) le_rfl (by omega)
      intro u _
      have a := card_le_card (nb_mono (co A) (subset_univ (ng A x)) u)
      have b := comp_size hi u
      have h := deg u
      change (nb (co A) (ng A x) u).card ≤ (ng (co A) u).card at a
      omega
    rwa [Switch.double_co hi] at q
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have := cap x
  have := deg x
  have one (v : V) : (ng (co A) v).card = 1 := by
    have := comp_size hi v
    have := cap v
    have := deg v
    omega
  have act : active (co A) univ = univ := by
    apply eq_univ_of_forall
    intro v
    exact mem_active.mpr ⟨mem_univ _,show 0 < (ng (co A) v).card by rw [one]; decide⟩
  have no : ¬ Mat (co A) univ (k+1+1) := by
    intro m
    obtain ⟨_,_,c,_⟩ := LocalDegree.unused m
    rw [card_univ] at c
    omega
  have b := active_bound (d:=1) (Switch.symblue hs) (Switch.irrblue A) no
    (fun v _ => (one v).le)
  rw [act,card_univ] at b
  omega

private theorem equal_case (hs : Sym A) (hi : Irr A) (free : ¬ Has A univ (k+1))
    (deg : ∀ x, D ≤ (ng A x).card) (t1 : Fintype.card V + 4*k ≤ 3*D)
    (lo : 2*k+3 ≤ D) (up : D ≤ 3*k) (x : V) :
    (ng A x).card = 3*k ∧ Fintype.card V = 5*k ∧
    ∃ I ⊆ ng A x, I.card=2*k ∧ ∀ y ∈ I, ∀ z ∉ I, A y z := by
  have no : ¬ Mat A (ng A x) (k+1) := fun m => free ⟨x,mem_univ _,m⟩
  obtain ⟨I,ix,j,b,e⟩ := peel_all no
  have c := card_sdiff_add_card_eq_card ix
  have := deg x
  have count (v : V) : I.card+D ≤ Fintype.card V + (nb A I v).card := by
    have u := inter_est (subset_univ I) (subset_univ (ng A v))
    have q : I ∩ ng A v = nb A I v := by ext; simp [ng]
    rw [q,card_univ] at u
    have := deg v
    omega
  have exists_zero : ∃ v ∈ I, (nb A I v).card=0 := by
    by_contra bad
    have act : active A I = I := by
      apply Subset.antisymm (filter_subset _ _)
      intro v hv
      exact mem_active.mpr ⟨hv,Nat.pos_of_ne_zero (fun t => bad ⟨v,hv,t⟩)⟩
    obtain ⟨v,vi⟩ := card_pos.mp (show 0 < I.card by omega)
    have eq := (Switch.support_degree hs hi e (show v ∈ active A I by rwa [act])).2
    rw [act] at eq
    have := count v
    omega
  obtain ⟨v,_,a⟩ := exists_zero
  have := count v
  have j0 : j=0 := by omega
  subst j
  refine ⟨by omega,by omega,I,ix,by omega,?_⟩
  intro y hy z hz
  have d : Disjoint (ng A y) I := by
    apply disjoint_left.mpr
    intro u hu ui
    have a := (mem_nb.mp hu).2
    exact e.top ⟨y,hy,u,ui,fun h => hi u (h ▸ a),a,True.intro⟩
  have eq : ng A y ∪ I = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint d]
    have q := card_le_univ (ng A y ∪ I)
    rw [card_union_of_disjoint d] at q
    have := deg y
    omega
  have zy := (mem_union.mp (show z ∈ ng A y ∪ I by rw [eq];exact mem_univ _)).resolve_right hz
  exact (mem_nb.mp zy).2

theorem degree_gap (hs : Sym A) (hi : Irr A) (hk : 3 ≤ k)
    (free : ¬ Has A univ (k+1)) (order : 2*k+3 ≤ Fintype.card V)
    (deg : ∀ x, D ≤ (ng A x).card) (t1 : Fintype.card V + 4*k ≤ 3*D) :
    3*k < D := by
  have lo := tiny_order hs hi hk free order deg t1
  by_contra bad
  have local' := equal_case hs hi free deg t1 lo (Nat.le_of_not_gt bad)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨_,sz,I,_,ci,bl⟩ := local' x
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨_,_,J,jy,cj,br⟩ := local' y
  have d : Disjoint I J := by
    have all : univ \ I ⊆ ng A y := fun _ h =>
      mem_nb.mpr ⟨mem_univ _,bl _ hy _ (mem_sdiff.mp h).2⟩
    have eq := eq_of_subset_of_card_le all (by
      rw [card_sdiff_of_subset (subset_univ I),card_univ,(local' y).1]
      omega)
    exact disjoint_left.mpr fun u ui uj => (mem_sdiff.mp (show u ∈ univ \ I by
      rw [eq]; exact jy uj)).2 ui
  have q := card_union_of_disjoint d
  have p := card_sdiff_add_card_eq_card (subset_univ (I ∪ J))
  rw [card_univ] at p
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (univ \ (I ∪ J)).card by omega)
  have v : I ∪ J ⊆ ng A z := by
    intro a ha
    apply mem_nb.mpr
    refine ⟨mem_univ _,hs ?_⟩
    exact (mem_union.mp ha).elim
      (fun ai => bl _ ai _ (fun h => (mem_sdiff.mp hz).2 (mem_union_left _ h)))
      (fun aj => br _ aj _ (fun h => (mem_sdiff.mp hz).2 (mem_union_right _ h)))
  have := card_le_card v
  have := (local' z).1
  omega
end
end FanShort

