import Base

/-! Two local degree estimates for graphs with no matching of size three. -/
namespace Fan
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}

omit [DecidableEq V] in
private theorem adj_ne (hi : Irr E) {x y : V} (e : E x y) : x ≠ y := by
  intro he
  exact hi _ (he ▸ e)

private theorem mk_three (hi : Irr E) {a b c d x y : V}
    (ha : a ∈ s) (hb : b ∈ s) (hab : E a b)
    (hc : c ∈ s) (hd : d ∈ s) (hcd : E c d)
    (hx : x ∈ s) (hy : y ∈ s) (hxy : E x y)
    (hc' : c ∉ ({a,b} : Finset V)) (hd' : d ∉ ({a,b} : Finset V))
    (hx' : x ∉ ({a,b,c,d} : Finset V)) (hy' : y ∉ ({a,b,c,d} : Finset V)) :
    Mat E s 3 := by
  have hc0 : c ∈ s \ {a,b} := mem_sdiff.mpr ⟨hc,hc'⟩
  have hd0 : d ∈ s \ {a,b} := mem_sdiff.mpr ⟨hd,hd'⟩
  have rest (w : V) (hw : w ∈ s) (hw' : w ∉ ({a,b,c,d} : Finset V)) :
      w ∈ (s \ {a,b}) \ {c,d} := by
    simp only [mem_sdiff, mem_insert, mem_singleton] at *
    grind
  exact ⟨a,ha,b,hb,adj_ne hi hab,hab,c,hc0,d,hd0,adj_ne hi hcd,hcd,
    x,rest x hx hx',y,rest y hy hy',adj_ne hi hxy,hxy,True.intro⟩

/-- A point of degree at least three whose neighbours are covered by two
pairs sees both ends of one pair and sees at least one end of each pair. -/
private theorem full_pair {a b c d x : V}
    (h : 3 ≤ (nb E s x).card) (hf : nb E s x ⊆ {a,b,c,d}) :
    (E x a ∧ E x b ∨ E x c ∧ E x d) ∧ (E x a ∨ E x b) ∧ (E x c ∨ E x d) := by
  obtain ⟨u,hu,v,hv,w,hw,hne⟩ := Finset.two_lt_card.mp h
  have hu' := hf hu
  have hv' := hf hv
  have hw' := hf hw
  simp only [mem_nb, mem_insert, mem_singleton] at hu hv hw hu' hv' hw'
  grind


private theorem augment (hi : Irr E) {a b c d x y : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (hcd : E c d)
    (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) (hab : a ≠ b)
    (hc' : c ∉ ({a,b} : Finset V)) (hd' : d ∉ ({a,b} : Finset V))
    (hx' : x ∉ ({a,b,c,d} : Finset V)) (hy' : y ∉ ({a,b,c,d} : Finset V))
    (ex : E x a ∧ E x b) (ey : E y a ∨ E y b) : Mat E s 3 := by
  simp only [mem_insert,mem_singleton] at hc' hd' hx' hy'
  rcases ey with ya | yb
  · apply mk_three hi hc hd hcd hx hb ex.2 hy ha ya <;>
      simp only [mem_insert,mem_singleton] <;> grind
  · apply mk_three hi hc hd hcd hx ha ex.1 hy hb yb <;>
      simp only [mem_insert,mem_singleton] <;> grind

/-- A graph with matching number at most two has at most five vertices
of degree at least three. If there were six, greedily choose two
independent edges and augment one with the two remaining vertices. -/
theorem few_high (_hs : Sym E) (hi : Irr E) (h : ¬ Mat E s 3) :
    (s.filter (fun x => 3 ≤ (nb E s x).card)).card ≤ 5 := by
  let H := s.filter (fun x => 3 ≤ (nb E s x).card)
  by_contra bad
  have big : 5 < H.card := Nat.lt_of_not_ge bad
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (nb E s a).card by omega)
  obtain ⟨hb,eab⟩ := mem_nb.mp hb
  obtain ⟨c,hc,hc'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < H.card from lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨hc,dc⟩ := mem_filter.mp hc
  obtain ⟨d,hd,hd'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < (nb E s c).card from lt_of_le_of_lt card_le_two dc)
  obtain ⟨hd,ecd⟩ := mem_nb.mp hd
  have hxy : 1 < (H \ {a,b,c,d}).card := by
    have hh := le_card_sdiff ({a,b,c,d} : Finset V) H
    have hh' : ({a,b,c,d} : Finset V).card ≤ 4 := card_le_four
    omega
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hxy
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  obtain ⟨hx,dx⟩ := mem_filter.mp hx
  obtain ⟨hy,dy⟩ := mem_filter.mp hy
  have cover {w : V} (hw : w ∈ s) (hw' : w ∉ ({a,b,c,d} : Finset V)) :
      nb E s w ⊆ {a,b,c,d} := by
    intro z hz
    obtain ⟨hz,ewz⟩ := mem_nb.mp hz
    by_contra hz'
    exact h (mk_three hi ha hb eab hc hd ecd hw hz ewz hc' hd' hw' hz')
  have px := full_pair dx (cover hx hx')
  have py := full_pair dy (cover hy hy')
  apply h
  rcases px.1 with left | right
  · exact augment hi ha hb hc hd ecd hx hy hne (adj_ne hi eab) hc' hd' hx' hy' left py.2.1
  · simp only [mem_insert,mem_singleton] at hc' hd' hx' hy'
    apply augment hi hc hd ha hb eab hx hy hne (adj_ne hi ecd) _ _ _ _ right py.2.2 <;>
      simp only [mem_insert,mem_singleton] <;> grind

/-- Outside the union of the neighbourhoods of an edge, every incident
edge is disjoint from that edge. -/
private theorem away_edge (hs : Sym E) {a b x y : V}
    (hx : x ∈ s) (eab : E a b) (exy : E x y)
    (hout : x ∉ nb E s a ∪ nb E s b) :
    x ∉ ({a,b} : Finset V) ∧ y ∉ ({a,b} : Finset V) := by
  simp only [mem_union,mem_nb] at hout
  have hba := hs eab
  have hyx := hs exy
  simp only [mem_insert,mem_singleton]
  grind

/-- Two independent edges cover all non-isolates by the union of the
four endpoint neighbourhoods. -/
theorem few_active_eight (hs : Sym E) (hi : Irr E) (h : ¬ Mat E s 3)
    (hd : ∀ x ∈ s, (nb E s x).card ≤ 2) :
    (s.filter (fun x => 0 < (nb E s x).card)).card ≤ 8 := by
  let H := s.filter (fun x => 0 < (nb E s x).card)
  by_contra bad
  have big : 8 < H.card := Nat.lt_of_not_ge bad
  have bound {u v : V} (hu : u ∈ s) (hv : v ∈ s) :
      (nb E s u ∪ nb E s v).card ≤ 4 :=
    (card_union_le _ _).trans (Nat.add_le_add (hd u hu) (hd v hv))
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  obtain ⟨b,hb⟩ := Finset.card_pos.mp da
  obtain ⟨hb,eab⟩ := mem_nb.mp hb
  obtain ⟨c,hc,hout⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (bound ha hb) (show 4 < H.card by omega))
  obtain ⟨hc,dc⟩ := mem_filter.mp hc
  obtain ⟨d,hd'⟩ := Finset.card_pos.mp dc
  obtain ⟨hd',ecd⟩ := mem_nb.mp hd'
  obtain ⟨hc0,hd0⟩ := away_edge hs hc eab ecd hout
  obtain ⟨x,hx,hout'⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add (bound ha hb) (bound hc hd'))) big)
  obtain ⟨hx,dx⟩ := mem_filter.mp hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp dx
  obtain ⟨hy,exy⟩ := mem_nb.mp hy
  have pab := away_edge hs hx eab exy (fun hx' => hout' (mem_union.mpr (.inl hx')))
  have pcd := away_edge hs hx ecd exy (fun hx' => hout' (mem_union.mpr (.inr hx')))
  simp only [mem_insert,mem_singleton] at pab pcd
  apply h
  apply mk_three hi ha hb eab hc hd' ecd hx hy exy hc0 hd0 <;>
    simp only [mem_insert,mem_singleton] <;> grind

theorem few_active (hs : Sym E) (hi : Irr E) (h : ¬ Mat E s 3)
    (hd : ∀ x ∈ s, (nb E s x).card ≤ 2) :
    (s.filter (fun x => 0 < (nb E s x).card)).card ≤ 12 :=
  (few_active_eight hs hi h hd).trans (by decide)

#print axioms few_active_eight
#print axioms few_active

#print axioms few_high
end
end Fan
