import FromEight
/-! Bounding the number of nonisolates in a graph of maximum degree and matching
number at most two, then counting incidences with that improved bound. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V}

/-- Either end of a fixed matching edge sees at most one exposed vertex.
If the two endpoints see distinct exposed vertices, one can augment. -/
private theorem one_exposed (hs : Sym E) (hi : Irr E) (h : ¬ Mat E s 3)
    (hd : ∀ x ∈ s, (nb E s x).card ≤ 2)
    {a b c d : V} (ha : a ∈ s) (hb : b ∈ s) (ab : E a b)
    (hc : c ∈ s) (he : d ∈ s) (cd : E c d)
    (ca : c ∉ ({a,b} : Finset V)) (da : d ∉ ({a,b} : Finset V))
    (ht : t ⊆ s \ {a,b,c,d}) :
    (nb E t a ∪ nb E t b).card ≤ 1 := by
  have neq {u v : V} (e : E u v) : u ≠ v := by
    intro eq; subst v; exact hi u e
  have small {u v x y : V} (hu : u ∈ s) (hv : v ∈ s)
      (uv : E u v) (hx : x ∈ s) (hy : y ∈ s) (xv : x ≠ v) (yv : y ≠ v)
      (xy : x ≠ y) (ex : E u x) (ey : E u y) : False :=
    Nat.not_lt.mpr (hd u hu) (two_lt_card.mpr
      ⟨x,mem_nb.mpr ⟨hx,ex⟩,y,mem_nb.mpr ⟨hy,ey⟩,v,mem_nb.mpr ⟨hv,uv⟩,xy,xv,yv⟩)
  have aug {x y : V} (hx : x ∈ t) (hy : y ∈ t) (xy : x ≠ y)
      (ax : E a x) (by' : E b y) : False := by
    have xx := ht hx
    have yy := ht hy
    have nab := neq ab
    simp only [mem_sdiff,mem_insert,mem_singleton] at ca da xx yy
    apply h
    refine ⟨a,ha,x,xx.1,neq ax,ax, b,?_, y,?_,neq by',by', c,?_,d,?_,neq cd,cd,True.intro⟩ <;>
      simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
  by_contra bad
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (Nat.lt_of_not_ge bad)
  simp only [mem_union,mem_nb] at hx hy
  have xx := ht (hx.elim And.left And.left)
  have yy := ht (hy.elim And.left And.left)
  simp only [mem_sdiff,mem_insert,mem_singleton] at xx yy
  rcases hx with ⟨hx,ex⟩ | ⟨hx,ex⟩ <;> rcases hy with ⟨hy,ey⟩ | ⟨hy,ey⟩
  · exact small ha hb ab xx.1 yy.1 (by grind) (by grind) xy ex ey
  · exact aug hx hy xy ex ey
  · exact aug hy hx (Ne.symm xy) ey ex
  · exact small hb ha (hs ab) xx.1 yy.1 (by grind) (by grind) xy ex ey

theorem six_active (hs : Sym E) (hi : Irr E) (h : ¬ Mat E s 3)
    (hd : ∀ x ∈ s, (nb E s x).card ≤ 2) :
    (s.filter (fun x => 0 < (nb E s x).card)).card ≤ 6 := by
  let H := s.filter (fun x => 0 < (nb E s x).card)
  by_contra bad
  have big : 6 < H.card := Nat.lt_of_not_ge bad
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  obtain ⟨b,hb⟩ := Finset.card_pos.mp da
  obtain ⟨hb,eab⟩ := mem_nb.mp hb
  have ba := hs eab
  have bound : (nb E s a ∪ nb E s b).card ≤ 4 :=
    (card_union_le _ _).trans (Nat.add_le_add (hd a ha) (hd b hb))
  obtain ⟨c,hc,hout⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt bound
    (show 4 < H.card by omega))
  obtain ⟨hc,dc⟩ := mem_filter.mp hc
  obtain ⟨d,hd'⟩ := Finset.card_pos.mp dc
  obtain ⟨hd',ecd⟩ := mem_nb.mp hd'
  have dc' := hs ecd
  simp only [mem_union,mem_nb] at hout
  have ca : c ∉ ({a,b} : Finset V) := by simp only [mem_insert,mem_singleton]; grind
  have de : d ∉ ({a,b} : Finset V) := by simp only [mem_insert,mem_singleton]; grind
  let U := H \ {a,b,c,d}
  have us : U ⊆ s \ {a,b,c,d} := by
    intro x hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,n⟩
  have p := one_exposed hs hi h hd ha hb eab hc hd' ecd ca de us
  have q : (nb E U c ∪ nb E U d).card ≤ 1 := by
    simp only [mem_insert,mem_singleton] at ca de
    apply one_exposed hs hi h hd hc hd' ecd ha hb eab
    · simp only [mem_insert,mem_singleton]; grind
    · simp only [mem_insert,mem_singleton]; grind
    · intro x hx
      have tx := us hx
      simp only [mem_sdiff,mem_insert,mem_singleton] at tx ⊢
      grind
  have sub : U ⊆ (nb E U a ∪ nb E U b) ∪ (nb E U c ∪ nb E U d) := by
    intro x hx
    have xs := us hx
    obtain ⟨y,hy⟩ := card_pos.mp (mem_filter.mp (mem_sdiff.mp hx).1).2
    obtain ⟨hy,exy⟩ := mem_nb.mp hy
    have eyx := hs exy
    by_contra no
    simp only [mem_union,mem_nb] at no
    simp only [mem_sdiff,mem_insert,mem_singleton] at xs ca de
    have inequ {u v : V} (e : E u v) : u ≠ v := by
      intro eq; subst v; exact hi u e
    apply h
    refine ⟨a,ha,b,hb,inequ eab,eab,c,?_,d,?_,inequ ecd,ecd,
      x,?_,y,?_,inequ exy,exy,True.intro⟩ <;>
       simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
  have last := le_trans (card_le_card sub) (card_union_le _ _)
  have diff := le_card_sdiff ({a,b,c,d} : Finset V) H
  have four : ({a,b,c,d} : Finset V).card ≤ 4 := card_le_four
  change U.card ≥ H.card - ({a,b,c,d} : Finset V).card at diff
  omega

theorem count_pairs6 (l r : Finset V) (p : V → V → Prop)
    (a : ∀ x ∈ l, 6 ≤ (r.filter (p x)).card)
    (b : ∀ y ∈ r, (l.filter (fun x => p x y)).card ≤ 6) :
    l.card ≤ r.card := by
  have hv : l.card * 6 ≤ r.card * 6 := by
    calc
      l.card * 6 = ∑ _x ∈ l, (6 : ℕ) := (sum_const_nat (by intros; rfl)).symm
      _ ≤ ∑ x ∈ l, ∑ y ∈ r, if p x y then (1 : ℕ) else 0 := by
        apply sum_le_sum
        intro x hx
        rw [sum_ind]
        exact a x hx
      _ = ∑ y ∈ r, ∑ x ∈ l, if p x y then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ _y ∈ r, (6 : ℕ) := by
        apply sum_le_sum
        intro y hy
        rw [sum_ind l (fun x => p x y)]
        exact b y hy
      _ = r.card * 6 := sum_const_nat (by intros; rfl)
  omega

theorem centre6 (hs : Sym E) (hi : Irr E) (red : ¬ Has E s 3) (sub : t ⊆ s)
    (big : (s \ t).card < t.card)
    (out : ∀ y ∈ t, ∀ z ∈ t, 6 ≤ (nb E (s \ t) y ∩ nb E (s \ t) z).card)
    (hd : ∀ y ∈ t, (nb E t y).card ≤ 2) :
    ∃ y ∈ t, (nb E t y).card = 0 := by
  by_contra h
  let p (y x : V) := y ∈ nb E t x ∧ 0 < (nb E (nb E t x) y).card
  apply Nat.not_le.mpr big
  apply count_pairs6 t (s \ t) p
  · intro y hy
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero (fun hh => h ⟨y,hy,hh⟩))
    obtain ⟨hz,eyz⟩ := mem_nb.mp hz
    apply le_trans (out y hy z hz)
    apply card_le_card
    intro x hx
    obtain ⟨hy',hz'⟩ := mem_inter.mp hx
    obtain ⟨hx,eyx⟩ := mem_nb.mp hy'
    have ezx := (mem_nb.mp hz').2
    exact (filt_iff _ (p y) x).mpr ⟨hx,mem_nb.mpr ⟨hy,hs eyx⟩,
      card_pos.mpr ⟨z,mem_nb.mpr ⟨mem_nb.mpr ⟨hz,hs ezx⟩,eyz⟩⟩⟩
  · intro x hx
    have hx' := (mem_sdiff.mp hx).1
    have mm : ¬ Mat E (nb E t x) 3 :=
      fun m => red ⟨x,hx',mat_mono m (nb_mono E sub x)⟩
    have deg (y) (hy : y ∈ nb E t x) : (nb E (nb E t x) y).card ≤ 2 :=
      le_trans (card_le_card (nb_mono E (nb_sub E t x) y)) (hd y (mem_nb.mp hy).1)
    refine le_trans (card_le_card ?_) (six_active hs hi mm deg)
    intro y hy
    exact mem_filter.mpr ((filt_iff _ (fun z => p z x) y).mp hy).2

#print axioms six_active
#print axioms centre6
end Fan
