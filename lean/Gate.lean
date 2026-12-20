import FromEight
/-! For a blue clique two vertices short of the fan threshold, any three
external vertices have at most three common blue neighbours in the clique. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t : Finset V} {n : ℕ}

structure Gate (E : V → V → Prop) (s t : Finset V) (n : ℕ) : Prop where
  sym : Sym E
  irr : Irr E
  red : ¬ Has E s 3
  blue : ¬ Has (co E) s n
  large : 6 ≤ n
  size : s.card = 4*n+1
  sub : t ⊆ s
  ct : t.card = 2*n-2
  cl : ∀ a ∈ t, ∀ b ∈ t, ¬ E a b

namespace Gate
variable (g : Gate E s t n)
include g

theorem rectangle {P Q : Finset V} (hp : P ⊆ t) (hq : Q ⊆ s \ t)
    (pc : 4 ≤ P.card) (qc : 3 ≤ Q.card) :
    ∃ x ∈ P, ∃ y ∈ Q, E x y := by
  by_contra bad
  have hxy (x) (hx : x ∈ P) (y) (hy : y ∈ Q) : co E x y := by
    refine ⟨?_, fun h => bad ⟨x,hx,y,hy,h⟩⟩
    intro h
    exact (mem_sdiff.mp (hq hy)).2 (h ▸ hp hx)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
  have size := card_erase_of_mem hx
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < (P.erase x).card by omega)
  obtain ⟨p,pQ,q,qQ,r,rQ,pq,pr,qr⟩ := two_lt_card.mp qc
  have hp0 := hq pQ
  have hq0 := hq qQ
  have hr0 := hq rQ
  have inQ (v) (hv : v ∈ Q) : v ∈ nb (co E) s x :=
    mem_nb.mpr ⟨(mem_sdiff.mp (hq hv)).1, hxy x hx v hv⟩
  have inT (v) (hv : v ∈ t) (ne : v ≠ x) : v ∈ nb (co E) s x :=
    mem_nb.mpr ⟨g.sub hv,ne.symm,g.cl _ (hp hx) _ hv⟩
  obtain ⟨ax,ap⟩ := mem_erase.mp ha
  obtain ⟨bx,bp⟩ := mem_erase.mp hb
  obtain ⟨cx,cp⟩ := mem_erase.mp hc
  have at' := hp ap
  have bt := hp bp
  have ct := hp cp
  have an := inT a at' ax
  have bn := inT b bt bx
  have cn := inT c ct cx
  have pn := inQ p pQ
  have qn := inQ q qQ
  have rn := inQ r rQ
  have a_p := hxy a ap p pQ
  have b_q := hxy b bp q qQ
  have c_r := hxy c cp r rQ
  let rest := t \ {x,a,b,c}
  have hn := g.large
  have big : 2*(n-3) ≤ rest.card := by
    have l := le_card_sdiff ({x,a,b,c} : Finset V) t
    have k : ({x,a,b,c} : Finset V).card ≤ 4 := card_le_four
    have eq := g.ct
    unfold rest
    omega
  have sparse (y) (hy : y ∈ rest) : (nb E rest y).card ≤ 2 := by
    have no : nb E rest y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hz,e⟩ := mem_nb.mp hz
      exact g.cl y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1 e
    simp [no]
  have m := blue_match g.sym g.irr (by omega : 3 ≤ n-3) big sparse
  have inside : rest ⊆ ((nb (co E) s x \ {a,p}) \ {b,q}) \ {c,r} := by
    intro z hz
    obtain ⟨zt,zn⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton] at zn
    have k := inT z zt (by grind)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hp0 hq0 hr0 ⊢
    grind
  apply g.blue
  refine ⟨x,g.sub (hp hx),?_⟩
  rw [← Nat.sub_add_cancel (show 3 ≤ n by omega)]
  refine ⟨a,an,p,pn,a_p.1,a_p,b,?_,q,?_,b_q.1,b_q,c,?_,r,?_,c_r.1,c_r,mat_mono m inside⟩ <;>
    simp only [mem_sdiff,mem_insert,mem_singleton] at hp0 hq0 hr0 ⊢ <;> grind

theorem fewLow :
    ((s \ t).filter (fun z => (nb E t z).card ≤ 2)).card ≤ 2 := by
  by_contra bad
  let L := (s \ t).filter (fun z => (nb E t z).card ≤ 2)
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < L.card from Nat.lt_of_not_ge bad)
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  obtain ⟨hb,db⟩ := mem_filter.mp hb
  obtain ⟨hc,dc⟩ := mem_filter.mp hc
  have k : ({a,b,c} : Finset V) ⊆ s \ t := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    grind
  have k3 : 3 ≤ ({a,b,c} : Finset V).card :=
    two_lt_card.mpr ⟨a,by simp,b,by simp,c,by simp,ab,ac,bc⟩
  let P := t \ (nb E t a ∪ nb E t b ∪ nb E t c)
  have pp : 4 ≤ P.card := by
    have h := card_union_le (nb E t a) (nb E t b)
    have j := card_union_le (nb E t a ∪ nb E t b) (nb E t c)
    have l := le_card_sdiff (nb E t a ∪ nb E t b ∪ nb E t c) t
    have h1 := g.large
    have h2 := g.ct
    unfold P
    omega
  obtain ⟨x,hx,y,hy,e⟩ := g.rectangle sdiff_subset k pp k3
  have f := g.sym e
  simp only [mem_sdiff, mem_union, mem_nb, mem_insert, mem_singleton] at hx hy
  grind

theorem misses (x) (hx : x ∈ t) : ((s \ t) \ nb E (s \ t) x).card ≤ 4 := by
  have b := min_strong g.sym g.irr g.red g.blue g.large g.size x (g.sub hx)
  have a : nb E s x ⊆ nb E (s \ t) x := by
    intro z hz
    obtain ⟨hz,e⟩ := mem_nb.mp hz
    exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨hz,fun h => g.cl x hx z h e⟩,e⟩
  have c := card_le_card a
  have d := card_sdiff_add_card_eq_card (nb_sub E (s \ t) x)
  have h := card_sdiff_add_card_eq_card g.sub
  have sz := g.size
  have tc := g.ct
  omega

theorem many (x) (hx : x ∈ t) {Q : Finset V} (hQ : Q ⊆ s \ t) :
    Q.card ≤ (nb E Q x).card + 4 := by
  have cut : Q \ nb E Q x ⊆ (s \ t) \ nb E (s \ t) x := by
    intro z hz
    obtain ⟨hz,h⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨hQ hz, fun e => h (mem_nb.mpr ⟨hz,(mem_nb.mp e).2⟩)⟩
  have c := card_le_card cut
  have d := card_sdiff_add_card_eq_card (nb_sub E Q x)
  have f := g.misses x hx
  omega

end Gate
end Fan
