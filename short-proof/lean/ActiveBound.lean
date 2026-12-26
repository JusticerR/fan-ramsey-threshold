import Sparse
import MinDeg

/-!
For a graph of maximum degree at most d and matching number at most m,
at most (d+1)m vertices have positive degree. The estimate is attained by
m disjoint stars of order d+1 when d is positive. This gives a general
incidence inequality for Ramsey problems involving fans.
-/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}
  {m d : ℕ}

noncomputable def active (E : V → V → Prop) (s : Finset V) : Finset V :=
  s.filter (fun x => 0 < (nb E s x).card)

omit [DecidableEq V] in
theorem mem_active {x : V} : x ∈ active E s ↔ x ∈ s ∧ 0 < (nb E s x).card :=
  mem_filter

/-- A matching uses only vertices of positive degree. -/
private theorem mat_support (h : Mat E s m) (sym : Sym E) :
    Mat E (active E s) m := by
  induction m generalizing s with
  | zero => exact True.intro
  | succ m ih =>
    obtain ⟨a,ha,b,hb,dab,ab,rest⟩ := h
    have ha' : a ∈ active E s :=
      mem_active.mpr ⟨ha,card_pos.mpr ⟨b,mem_nb.mpr ⟨hb,ab⟩⟩⟩
    have hb' : b ∈ active E s :=
      mem_active.mpr ⟨hb,card_pos.mpr ⟨a,mem_nb.mpr ⟨ha,sym ab⟩⟩⟩
    refine ⟨a,ha',b,hb',dab,ab,mat_mono (ih rest) ?_⟩
    intro x hx
    obtain ⟨hx,dx⟩ := mem_active.mp hx
    obtain ⟨hx,nx⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_active.mpr ⟨hx,lt_of_lt_of_le dx
      (card_le_card (nb_mono E sdiff_subset x))⟩,nx⟩

private theorem drop_edge (sym : Sym E) (irr : Irr E)
    (no : ¬ Mat E s (m+2)) (deg : ∀ x ∈ s, (nb E s x).card ≤ d)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (ab : E a b)
    (rest : Mat E (s \ {a,b}) m) :
    (active E s).card ≤ (active E (s \ {a,b})).card + d + 1 := by
  let U := active E (s \ {a,b})
  let R := insert a (insert b U)
  let L := active E s \ R
  have outside {x} (hx : x ∈ L) : x ∈ s ∧ x ≠ a ∧ x ≠ b ∧ x ∉ U := by
    have h0 : x ∈ active E s ∧ x ∉ R := mem_sdiff.mp hx
    have h1 := (mem_active.mp h0.1).1
    simp only [R,mem_insert] at h0
    grind
  have incident {x} (hx : x ∈ L) : E a x ∨ E b x := by
    obtain ⟨sx,xa,xb,nx⟩ := outside hx
    obtain ⟨z,hz⟩ := card_pos.mp (mem_active.mp (mem_sdiff.mp hx).1).2
    obtain ⟨sz,xz⟩ := mem_nb.mp hz
    have zx := sym xz
    by_contra h
    apply nx
    exact mem_active.mpr ⟨mem_sdiff.mpr ⟨sx,by simp [xa,xb]⟩,
      card_pos.mpr ⟨z,mem_nb.mpr ⟨mem_sdiff.mpr ⟨sz,by
        simp only [mem_insert,mem_singleton]; grind⟩,xz⟩⟩⟩
  have contra {x y} (hx : x ∈ L) (hy : y ∈ L)
      (ax : E a x) (by' : E b y) (xy : x ≠ y) : False := by
    have ex := outside hx
    have ey := outside hy
    have nab : a ≠ b := by intro e; subst b; exact irr a ab
    apply no
    refine ⟨a,ha,x,ex.1,Ne.symm ex.2.1,ax,b,?_,y,?_,Ne.symm ey.2.2.1,by',
      mat_mono (mat_support rest sym) ?_⟩
    · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    · intro z hz
      have zu : z ∈ U := hz
      have z0 := (mem_active.mp hz).1
      simp only [mem_sdiff,mem_insert,mem_singleton] at z0 ⊢
      grind
  have cost : L.card + 1 ≤ d := by
    by_cases h : ∃ x ∈ L, E a x
    · obtain ⟨x,hx,ax⟩ := h
      have bb : b ∉ L := fun hh => (outside hh).2.2.1 rfl
      rw [← card_insert_of_notMem bb]
      apply le_trans _ (deg a ha)
      apply card_le_card
      intro y hy
      rcases mem_insert.mp hy with rfl|hyl
      · exact mem_nb.mpr ⟨hb,ab⟩
      apply mem_nb.mpr
      refine ⟨(outside hyl).1,?_⟩
      by_cases e : x = y
      · exact e ▸ ax
      exact (incident hyl).resolve_right (fun by' => contra hx hyl ax by' e)
    · have aa : a ∉ L := fun hh => (outside hh).2.1 rfl
      rw [← card_insert_of_notMem aa]
      apply le_trans _ (deg b hb)
      apply card_le_card
      intro y hy
      rcases mem_insert.mp hy with rfl|hyl
      · exact mem_nb.mpr ⟨ha,sym ab⟩
      exact mem_nb.mpr ⟨(outside hyl).1,
        (incident hyl).resolve_left (fun ay => h ⟨y,hyl,ay⟩)⟩
  have le : (active E s).card - R.card ≤ L.card := le_card_sdiff _ _
  have cardR : R.card ≤ (U.card + 1) + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)
  change (active E s).card ≤ U.card + d + 1
  omega

theorem active_bound (sym : Sym E) (irr : Irr E) (no : ¬ Mat E s (m+1))
    (deg : ∀ x ∈ s, (nb E s x).card ≤ d) :
    (active E s).card ≤ (d+1)*m := by
  induction m generalizing s with
  | zero =>
    by_contra bad
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (active E s).card by omega)
    obtain ⟨hx,dx⟩ := mem_active.mp hx
    obtain ⟨y,hy⟩ := card_pos.mp dx
    obtain ⟨hy,xy⟩ := mem_nb.mp hy
    have ne : x ≠ y := by intro e; subst y; exact irr x xy
    exact no ⟨x,hx,y,hy,ne,xy,True.intro⟩
  | succ m ih =>
    rw [Nat.mul_succ]
    by_cases k : Mat E s (m+1)
    · obtain ⟨a,ha,b,hb,ne,ab,rest⟩ := k
      have h : ¬ Mat E (s \ {a,b}) (m+1) := fun mh => no ⟨a,ha,b,hb,ne,ab,mh⟩
      have d' (x) (hx : x ∈ s \ ({a,b} : Finset V)) :
          (nb E (s \ {a,b}) x).card ≤ d :=
        le_trans (card_le_card (nb_mono E sdiff_subset x)) (deg x (mem_sdiff.mp hx).1)
      have lower := ih h d'
      have step := drop_edge sym irr no deg ha hb ab rest
      omega
    · exact (ih k deg).trans (Nat.le_add_right _ _)

omit [DecidableEq V] in
theorem count_pairs_bound (l r : Finset V) (p : V → V → Prop) {a b : ℕ}
    (rows : ∀ x ∈ l, a ≤ (r.filter (p x)).card)
    (cols : ∀ y ∈ r, (l.filter (fun x => p x y)).card ≤ b) :
    l.card * a ≤ r.card * b := by
  calc
    l.card * a = ∑ _x ∈ l, a := (sum_const_nat (by intros; rfl)).symm
    _ ≤ ∑ x ∈ l, ∑ y ∈ r, if p x y then (1 : ℕ) else 0 := by
      apply sum_le_sum
      intro x hx
      rw [sum_ind]
      exact rows x hx
    _ = ∑ y ∈ r, ∑ x ∈ l, if p x y then (1 : ℕ) else 0 := sum_comm
    _ ≤ ∑ _y ∈ r, b := by
      apply sum_le_sum
      intro y hy
      rw [sum_ind l (fun x => p x y)]
      exact cols y hy
    _ = r.card * b := sum_const_nat (by intros; rfl)

theorem centre_bound (hs : Sym E) (hi : Irr E) (red : ¬ Has E s (m+1))
    (sub : t ⊆ s) {a : ℕ}
    (enough : (s \ t).card * ((d+1)*m) < t.card * a)
    (out : ∀ y ∈ t, ∀ z ∈ t, E y z → a ≤ (nb E (s \ t) y ∩ nb E (s \ t) z).card)
    (hd : ∀ y ∈ t, (nb E t y).card ≤ d) :
    ∃ y ∈ t, (nb E t y).card = 0 := by
  by_contra h
  let p (y x : V) := y ∈ nb E t x ∧ 0 < (nb E (nb E t x) y).card
  apply Nat.not_le.mpr enough
  apply count_pairs_bound t (s \ t) p
  · intro y hy
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero (fun hh => h ⟨y,hy,hh⟩))
    obtain ⟨hz,eyz⟩ := mem_nb.mp hz
    apply le_trans (out y hy z hz eyz)
    apply card_le_card
    intro x hx
    obtain ⟨hy',hz'⟩ := mem_inter.mp hx
    obtain ⟨hx,eyx⟩ := mem_nb.mp hy'
    have ezx := (mem_nb.mp hz').2
    exact (filt_iff _ (p y) x).mpr ⟨hx,mem_nb.mpr ⟨hy,hs eyx⟩,
      card_pos.mpr ⟨z,mem_nb.mpr ⟨mem_nb.mpr ⟨hz,hs ezx⟩,eyz⟩⟩⟩
  · intro x hx
    have hx' := (mem_sdiff.mp hx).1
    have mm : ¬ Mat E (nb E t x) (m+1) :=
      fun mh => red ⟨x,hx',mat_mono mh (nb_mono E sub x)⟩
    have deg (y) (hy : y ∈ nb E t x) : (nb E (nb E t x) y).card ≤ d :=
      le_trans (card_le_card (nb_mono E (nb_sub E t x) y)) (hd y (mem_nb.mp hy).1)
    refine le_trans (card_le_card ?_) (active_bound hs hi mm deg)
    intro y hy
    exact mem_active.mpr ((filt_iff _ (fun z => p z x) y).mp hy).2

#print axioms active_bound
#print axioms centre_bound

theorem centre_general (hs : Sym E) (hi : Irr E) {m : ℕ} (hm : 2 ≤ m)
    (red : ¬ Has E s m) (sub : t ⊆ s) (big : (s \ t).card < t.card)
    (out : ∀ y ∈ t, ∀ z ∈ t, m*(m-1) ≤ (nb E (s \ t) y ∩ nb E (s \ t) z).card)
    (hd : ∀ y ∈ t, (nb E t y).card < m) :
    ∃ y ∈ t, (nb E t y).card = 0 := by
  refine centre_bound (m := m-1) (d := m-1) (a := m*(m-1)) hs hi ?_ sub ?_
    (fun y hy z hz _ => out y hy z hz) (fun y hy => by have := hd y hy; omega)
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact Nat.mul_lt_mul_of_pos_right big (Nat.mul_pos (by omega) (by omega))

private theorem subtract_pair {a b : V} (ha : a ∈ s) (hb : b ∈ s)
    (ne : a ≠ b) (x : V) :
    (nb E s x).card = (nb E (s \ {a,b}) x).card +
      (if E x a then 1 else 0) + (if E x b then 1 else 0) := by
  have na : a ∉ nb E (s \ {a,b}) x := by simp
  have nb' : b ∉ nb E (s \ {a,b}) x := by simp
  by_cases xa : E x a
  · by_cases xb : E x b
    · have h : nb E s x = insert b (insert a (nb E (s \ {a,b}) x)) := by
        ext z
        simp only [mem_insert,mem_nb,mem_sdiff,mem_singleton]
        grind
      rw [h,card_insert_of_notMem (by simp [ne.symm,nb']),card_insert_of_notMem na,
        ite_eq_left xa,ite_eq_left xb]
    · have h : nb E s x = insert a (nb E (s \ {a,b}) x) := by
        ext z
        simp only [mem_insert,mem_nb,mem_sdiff,mem_singleton]
        grind
      simp only [h,card_insert_of_notMem na,ite_eq_left xa,ite_eq_right xb,Nat.add_zero]
  · by_cases xb : E x b
    · have h : nb E s x = insert b (nb E (s \ {a,b}) x) := by
        ext z
        simp only [mem_insert,mem_nb,mem_sdiff,mem_singleton]
        grind
      simp only [h,card_insert_of_notMem nb',ite_eq_right xa,ite_eq_left xb,Nat.add_zero]
    · have h : nb E s x = nb E (s \ {a,b}) x := by
        ext z
        simp only [mem_insert,mem_nb,mem_sdiff,mem_singleton]
        grind
      simp only [h,ite_eq_right xa,ite_eq_right xb,Nat.add_zero]

/-- Each pair in a maximum blue matching accounts for at least two red
incidences to any two distinct uncovered vertices. -/
private theorem exposed_count {k : ℕ} {u : Finset V} {x y : V}
    (hu : u ⊆ s) (hx : x ∈ u) (hy : y ∈ u) (xy : x ≠ y)
    (h : Mat (co E) (s \ u) k) (no : ¬ Mat (co E) s (k+1)) :
    2*s.card ≤ (nb E s x).card + (nb E s y).card + 2*k + 2 := by
  induction k generalizing s with
  | zero =>
    have all (z) (hz : z ∈ s) : s.erase z ⊆ nb E s z := by
      intro w hw
      obtain ⟨wz,ws⟩ := mem_erase.mp hw
      refine mem_nb.mpr ⟨ws,?_⟩
      by_contra zw
      exact no ⟨z,hz,w,ws,Ne.symm wz,⟨Ne.symm wz,zw⟩,True.intro⟩
    have cx := card_le_card (all x (hu hx))
    have cy := card_le_card (all y (hu hy))
    rw [card_erase_of_mem (hu hx)] at cx
    rw [card_erase_of_mem (hu hy)] at cy
    omega
  | succ k ih =>
    obtain ⟨a,ha,b,hb,ab,eab,rest⟩ := h
    obtain ⟨sa,au⟩ := mem_sdiff.mp ha
    obtain ⟨sb,bu⟩ := mem_sdiff.mp hb
    have xs := hu hx
    have ys := hu hy
    have not_both : (E x a ∨ E y b) ∧ (E x b ∨ E y a) := by
      constructor
      · by_contra bad
        apply no
        refine ⟨x,xs,a,sa,by grind,⟨by grind,by grind⟩,y,?_,b,?_,
          by grind,⟨by grind,by grind⟩, mat_mono rest ?_⟩
        · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
        · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
        · intro w hw
          simp only [mem_sdiff,mem_insert,mem_singleton] at hw ⊢
          grind
      · by_contra bad
        apply no
        refine ⟨x,xs,b,sb,by grind,⟨by grind,by grind⟩,y,?_,a,?_,
          by grind,⟨by grind,by grind⟩, mat_mono rest ?_⟩
        · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
        · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
        · intro w hw
          simp only [mem_sdiff,mem_insert,mem_singleton] at hw ⊢
          grind
    have sub : u ⊆ s \ ({a,b} : Finset V) := by
      intro w hw
      exact mem_sdiff.mpr ⟨hu hw,by simp only [mem_insert,mem_singleton]; grind⟩
    have rest' : Mat (co E) ((s \ {a,b}) \ u) k := by
      apply mat_mono rest
      intro z hz
      simp only [mem_sdiff] at hz ⊢
      grind
    have no' : ¬ Mat (co E) (s \ {a,b}) (k+1) := fun m => no ⟨a,sa,b,sb,ab,eab,m⟩
    have step := ih sub rest' no'
    have sz := le_card_sdiff ({a,b} : Finset V) s
    have small : ({a,b} : Finset V).card ≤ 2 := card_le_two
    have toll : 2 ≤ (if E x a then 1 else 0) + (if E y b then 1 else 0) +
        (if E x b then 1 else 0) + (if E y a then 1 else 0) := by
      split_ifs <;> grind
    rw [subtract_pair sa sb ab x,subtract_pair sa sb ab y]
    omega

theorem blue_match_general {m n : ℕ} (hn : m ≤ n) (hc : 2*n ≤ t.card)
    (hd : ∀ x ∈ t, (nb E t x).card < m) : Mat (co E) t n := by
  by_contra h
  obtain ⟨k,hk,mk,no⟩ := LocalDegree.getMax h
  obtain ⟨u,hu,sz,mat⟩ := LocalDegree.unused mk
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < u.card by omega)
  have count := exposed_count hu hx hy xy mat no
  have dx := hd x (hu hx)
  have dy := hd y (hu hy)
  omega

theorem finish_blue_general (hs : Sym E) (hi : Irr E) {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2*m ≤ n) (sub : t ⊆ s) (big : 2*n+1 ≤ t.card)
    (hd : ∀ y ∈ t, (nb E t y).card < m)
    (isol : ∃ y ∈ t, (nb E t y).card = 0) : Has (co E) s n := by
  clear hs hi hm
  obtain ⟨y,hy,iso⟩ := isol
  have b : t.erase y ⊆ nb (co E) s y := by
    intro z hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    refine mem_nb.mpr ⟨sub hz,Ne.symm hne,?_⟩
    intro e
    have c := card_pos.mpr (show (nb E t y).Nonempty from ⟨z,mem_nb.mpr ⟨hz,e⟩⟩)
    omega
  have size : 2*n ≤ (t.erase y).card := by rw [card_erase_of_mem hy]; omega
  have low (z) (hz : z ∈ t.erase y) : (nb E (t.erase y) z).card < m :=
    lt_of_le_of_lt (card_le_card (nb_mono E (erase_subset _ _) z)) (hd z (mem_erase.mp hz).2)
  exact ⟨y,sub hy,mat_mono (blue_match_general (by omega) size low) b⟩

#print axioms centre_general
#print axioms blue_match_general
#print axioms finish_blue_general
end Fan
