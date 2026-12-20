import Cut
import Local

/-! A link without a three-edge matching can contain at most two
vertices of degree five or larger. If there are two, they cover its edges. -/
namespace Fan
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
variable {x y z : V}

noncomputable def heavy (E : V → V → Prop) (s : Finset V) (x : V) : Finset V :=
  (nb E s x).filter (fun y => 5 ≤ (nb E (nb E s x) y).card)

private theorem greedy_pair (hi : Irr E) {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (da : 5 ≤ (nb E s a).card) (db : 5 ≤ (nb E s b).card)
    (hy : y ∈ s) (hz : z ∈ s) (eyz : E y z)
    (hya : y ≠ a) (hyb : y ≠ b) (hza : z ≠ a) (hzb : z ≠ b) : Mat E s 3 := by
  obtain ⟨u,hu,nu⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,z,b} : Finset V).card < (nb E s a).card from
      lt_of_le_of_lt card_le_three (by omega))
  obtain ⟨v,hv,nv⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,z,a,u} : Finset V).card < (nb E s b).card from
      lt_of_le_of_lt card_le_four db)
  obtain ⟨hu,eau⟩ := mem_nb.mp hu
  obtain ⟨hv,ebv⟩ := mem_nb.mp hv
  have hyz : y ≠ z := by intro e; exact hi _ (e ▸ eyz)
  have hau : a ≠ u := by intro e; exact hi _ (e ▸ eau)
  have hbv : b ≠ v := by intro e; exact hi _ (e ▸ ebv)
  simp only [mem_insert,mem_singleton] at nu nv
  refine ⟨y,hy,z,hz,hyz,eyz,a,?_,u,?_,hau,eau,b,?_,v,?_,hbv,ebv,True.intro⟩ <;>
    simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind

theorem heavy_two (_hs : Sym E) (hi : Irr E) (hn : ¬ Has E s 3) (hx : x ∈ s) :
    (heavy E s x).card ≤ 2 := by
  by_contra h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp (Nat.lt_of_not_ge h)
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  obtain ⟨hb,db⟩ := mem_filter.mp hb
  obtain ⟨hc,dc⟩ := mem_filter.mp hc
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < (nb E (nb E s x) c).card from
      lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨hz,ecz⟩ := mem_nb.mp hz
  simp only [mem_insert,mem_singleton] at nz
  exact hn ⟨x,hx,greedy_pair hi ha hb hab da db hc hz ecz hac.symm hbc.symm
    (by grind) (by grind)⟩

theorem saturated (_hs : Sym E) (hi : Irr E) (hn : ¬ Has E s 3) (hx : x ∈ s)
    (hd : 2 ≤ (heavy E s x).card)
    (hy : y ∈ nb E s x) (hz : z ∈ nb E s x)
    (hy' : y ∉ heavy E s x) (hz' : z ∉ heavy E s x) : ¬ E y z := by
  intro eyz
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hd
  have hya : y ≠ a := fun e => hy' (e.symm ▸ ha)
  have hyb : y ≠ b := fun e => hy' (e.symm ▸ hb)
  have hza : z ≠ a := fun e => hz' (e.symm ▸ ha)
  have hzb : z ≠ b := fun e => hz' (e.symm ▸ hb)
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  obtain ⟨hb,db⟩ := mem_filter.mp hb
  exact hn ⟨x,hx,greedy_pair hi ha hb hab da db hy hz eyz hya hyb hza hzb⟩

#print axioms heavy_two
#print axioms saturated
end
end Fan
