import NearSide
/-! Greedy matching with two reserved vertices. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s t W : Finset V}
variable {x y z a b c d e : V} {m n : ℕ}
namespace FanSide

namespace Link

theorem two_last {k : ℕ} (sub : t ⊆ W) (size : t.card = k+2)
    (ha : a ∈ t) (hb : b ∈ t) (ab : a ≠ b)
    (da : k+2 ≤ (nb E W a \ t).card) (db : k+1 ≤ (nb E W b \ t).card)
    (other : ∀ z ∈ t, k ≤ (nb E W z \ t).card) : Mat E W (k+2) := by
  induction k generalizing t W with
  | zero =>
    obtain ⟨v,hv⟩ := card_pos.mp db
    obtain ⟨hv,nt⟩ := mem_sdiff.mp hv
    obtain ⟨hv,ev⟩ := mem_nb.mp hv
    obtain ⟨u,hu,uv⟩ := exists_mem_ne da v
    obtain ⟨hu,nu⟩ := mem_sdiff.mp hu
    obtain ⟨hu,eu⟩ := mem_nb.mp hu
    have aw := sub ha
    have bw := sub hb
    refine ⟨b,bw,v,hv,by grind,ev,a,?_,u,?_,by grind,eu,trivial⟩ <;>
      simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
  | succ k ih =>
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (t \ {a,b}).card by
      have := le_card_sdiff ({a,b} : Finset V) t
      have small : ({a,b} : Finset V).card ≤ 2 := card_le_two
      omega)
    obtain ⟨hp,np⟩ := mem_sdiff.mp hp
    simp only [mem_insert,mem_singleton] at np
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (nb E W p \ t).card by have := other p hp; omega)
    obtain ⟨hq,nq⟩ := mem_sdiff.mp hq
    obtain ⟨hq,e⟩ := mem_nb.mp hq
    have sub' : t.erase p ⊆ W \ {p,q} := by
      intro u hu
      obtain ⟨up,hu⟩ := mem_erase.mp hu
      refine mem_sdiff.mpr ⟨sub hu,?_⟩
      simp only [mem_insert,mem_singleton]
      grind
    have keep (z) : (nb E W z \ t).card ≤ (nb E (W \ {p,q}) z \ t.erase p).card + 1 := by
      have cut : (nb E W z \ t) \ {q} ⊆ nb E (W \ {p,q}) z \ t.erase p := by
        intro v hv
        simp only [mem_sdiff,mem_nb,mem_insert,mem_singleton,mem_erase] at hv ⊢
        grind
      have u := card_le_card cut
      have w := le_card_sdiff ({q} : Finset V) (nb E W z \ t)
      rw [card_singleton] at w
      omega
    have tsize := card_erase_add_one hp
    refine ⟨p,sub hp,q,hq,by grind,e,ih sub' (by omega) (mem_erase.mpr ⟨by grind,ha⟩)
      (mem_erase.mpr ⟨by grind,hb⟩) (by have := keep a; omega) (by have := keep b; omega) ?_⟩
    intro z hz
    have old := other z (mem_erase.mp hz).2
    have := keep z
    omega


#print axioms two_last
end Link
end FanSide
end Fan
