import Gate
namespace Fan
open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s t P Q : Finset V} {n m : ℕ}

/-- Greedily match m vertices of P into a disjoint Q when each has
at least m choices. The ambient vertex set may be larger. -/
theorem across (subP : P ⊆ s) (subQ : Q ⊆ s) (sep : Disjoint P Q)
    (pc : m ≤ P.card) (deg : ∀ x ∈ P, m ≤ (nb E Q x).card) : Mat E s m := by
  induction m generalizing P Q s with
  | zero => trivial
  | succ m ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) (deg x hx))
    obtain ⟨hy,e⟩ := mem_nb.mp hy
    have diff (a) (ha : a ∈ P) (b) (hb : b ∈ Q) : a ≠ b := by
      rintro rfl
      exact disjoint_left.mp sep ha hb
    refine ⟨x,subP hx,y,subQ hy,diff x hx y hy,e,?_⟩
    apply ih (P := P.erase x) (Q := Q.erase y)
    · intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      exact mem_sdiff.mpr ⟨subP hz,by simpa using And.intro ne (diff z hz y hy)⟩
    · intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      exact mem_sdiff.mpr ⟨subQ hz,by simpa using And.intro (diff x hx z hz).symm ne⟩
    · exact Disjoint.mono (erase_subset _ _) (erase_subset _ _) sep
    · rw [card_erase_of_mem hx]; omega
    · intro z hz
      have b := deg z (mem_erase.mp hz).2
      have cut : nb E Q z ⊆ insert y (nb E (Q.erase y) z) := by
        intro w hw
        obtain ⟨hw,e'⟩ := mem_nb.mp hw
        by_cases q : w = y
        · exact mem_insert.mpr (Or.inl q)
        · exact mem_insert.mpr (Or.inr (mem_nb.mpr ⟨mem_erase.mpr ⟨q,hw⟩,e'⟩))
      have a := le_trans (card_le_card cut) (card_insert_le y _)
      omega

theorem margin {x : V} (X : Finset V) :
    (nb E s x).card ≤ (nb E (s \ X) x).card + X.card :=
  le_trans (outside_count E s X x) (Nat.add_le_add_left (card_le_card (nb_sub E X x)) _)

theorem many_outside (red : ¬ Has E s m) (sub : t ⊆ s)
    (out : ∀ y ∈ t, ∀ z ∈ t, m ≤ (nb E (s \ t) y ∩ nb E (s \ t) z).card) :
    ∀ y ∈ t, (nb E t y).card < m := by
  intro y hy
  by_contra bad
  apply red
  refine ⟨y,sub hy,?_⟩
  apply across (nb_mono E sub y) (nb_mono E (sdiff_subset (s := s) (t := t)) y)
  · apply disjoint_left.mpr
    intro z hz hn
    exact (mem_sdiff.mp (mem_nb.mp hn).1).2 (mem_nb.mp hz).1
  · omega
  · intro z hz
    rw [codeg]
    exact out y hy z (mem_nb.mp hz).1

namespace Gate
variable (g : Gate E s t n)
include g

theorem small_right {P Q : Finset V} (subP : P ⊆ t) (subQ : Q ⊆ s \ t)
    (pass : 3 ≤ P.card) (ban : ¬ Mat E (P ∪ Q) 3) : Q.card ≤ 6 := by
  by_contra h
  apply ban
  apply across (subset_union_left (s₁ := P) (s₂ := Q)) (subset_union_right (s₁ := P) (s₂ := Q))
  · exact disjoint_left.mpr (fun _ hp hq => (mem_sdiff.mp (subQ hq)).2 (subP hp))
  · exact pass
  · intro x hx
    have := g.many x (subP hx) subQ
    omega

private theorem force3 {P Q : Finset V} (subP : P ⊆ t) (subQ : Q ⊆ s \ t)
    {a b c p q r : V} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hp : p ∈ Q) (hq : q ∈ Q) (hr : r ∈ Q)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (e : E a p) (f : E b q) (k : E c r) : Mat E (P ∪ Q) 3 := by
  have sep (x) (hx : x ∈ P) (y) (hy : y ∈ Q) : x ≠ y := by
    rintro rfl
    exact (mem_sdiff.mp (subQ hy)).2 (subP hx)
  have aq := sep a ha q hq
  have bp := sep b hb p hp
  have cp := sep c hc p hp
  have cq := sep c hc q hq
  have ar := sep a ha r hr
  have br := sep b hb r hr
  refine ⟨a,mem_union_left _ ha,p,mem_union_right _ hp,sep a ha p hp,e,
    b,?_,q,?_,sep b hb q hq,f,c,?_,r,?_,sep c hc r hr,k,True.intro⟩ <;>
    simp only [mem_sdiff,mem_insert,mem_singleton,mem_union] <;> grind

theorem block3 {P Q : Finset V} (subP : P ⊆ t) (subQ : Q ⊆ s \ t)
    (pc : 5 ≤ P.card) (qc : 5 ≤ Q.card) : Mat E (P ∪ Q) 3 := by
  obtain ⟨a,ha,p,hp,ap⟩ := g.rectangle subP subQ (by omega) (by omega)
  have ps : P.erase a ⊆ t := Subset.trans (erase_subset _ _) subP
  have qs : Q.erase p ⊆ s \ t := Subset.trans (erase_subset _ _) subQ
  have pe : 4 ≤ (P.erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b,hb,q,hq,bq⟩ := g.rectangle ps qs pe (by rw [card_erase_of_mem hp]; omega)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨qp,hq⟩ := mem_erase.mp hq
  let W := Q \ {p,q}
  have ws : W ⊆ s \ t := Subset.trans sdiff_subset subQ
  have wc : 3 ≤ W.card := by
    have j := le_card_sdiff ({p,q} : Finset V) Q
    have l : ({p,q} : Finset V).card ≤ 2 := card_le_two
    unfold W; omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (P \ {a,b}).card by
    have j := le_card_sdiff ({a,b} : Finset V) P
    have l : ({a,b} : Finset V).card ≤ 2 := card_le_two
    omega)
  obtain ⟨hc,cn⟩ := mem_sdiff.mp hc
  simp only [mem_insert,mem_singleton,not_or] at cn
  have cd := g.many c (subP hc) subQ
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nb E Q c).card by omega)
  obtain ⟨hw,cw⟩ := mem_nb.mp hw
  by_cases wp : w = p
  · subst w
    obtain ⟨d,hd,r,hr,dr⟩ := g.rectangle (Subset.trans (erase_subset b P) subP) ws
      (by rw [card_erase_of_mem hb]; omega) wc
    obtain ⟨db,hd⟩ := mem_erase.mp hd
    obtain ⟨hr,rn⟩ := mem_sdiff.mp hr
    simp only [mem_insert,mem_singleton,not_or] at rn
    by_cases da : d = a
    · subst d
      exact g.force3 subP subQ hc hb ha hp hq hr cn.2 cn.1 ba qp.symm (Ne.symm rn.1) (Ne.symm rn.2) cw bq dr
    · exact g.force3 subP subQ ha hb hd hp hq hr ba.symm (Ne.symm da) (Ne.symm db) qp.symm (Ne.symm rn.1) (Ne.symm rn.2) ap bq dr
  by_cases wq : w = q
  · subst w
    obtain ⟨d,hd,r,hr,dr⟩ := g.rectangle ps ws pe wc
    obtain ⟨da,hd⟩ := mem_erase.mp hd
    obtain ⟨hr,rn⟩ := mem_sdiff.mp hr
    simp only [mem_insert,mem_singleton,not_or] at rn
    by_cases db : d = b
    · subst d
      exact g.force3 subP subQ ha hc hb hp hq hr (Ne.symm cn.1) ba.symm cn.2 qp.symm (Ne.symm rn.1) (Ne.symm rn.2) ap cw dr
    · exact g.force3 subP subQ ha hb hd hp hq hr ba.symm (Ne.symm da) (Ne.symm db) qp.symm (Ne.symm rn.1) (Ne.symm rn.2) ap bq dr
  exact g.force3 subP subQ ha hb hc hp hq hw ba.symm (Ne.symm cn.1) (Ne.symm cn.2) qp.symm (Ne.symm wp) (Ne.symm wq) ap bq cw

end Gate
end Fan
