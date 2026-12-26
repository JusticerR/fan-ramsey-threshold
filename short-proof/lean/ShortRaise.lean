import ShortFew

/-! Excluding the last small-degree configurations, including the five-blade exception. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


variable {b : ℕ}

namespace Wide
variable (g : Wide E m n s b X T L H)
include g

theorem high : High E m n := by
  intro v
  have := g.three
  have := g.limitS
  have := g.floor v
  omega

theorem cliqueside (hx : x ∈ X) : (nb E (X ∪ L) x).card ≤ L.card := by
  rw [sum_two E g.xL,sep_nb g.ind hx,card_empty,zero_add]
  exact card_le_card (nb_sub E L x)

theorem crude (vz : v ∈ X ∪ L) : (nb E (X ∪ L) v).card+2 ≤ m+L.card := by
  rcases mem_union.mp vz with h|h
  · have := g.cliqueside h
    have := g.blades
    omega
  have := g.light _ h
  have := colour_sum g.irr h
  rw [sum_two E g.xL]
  omega

theorem ordinary (few : L.card ≤ 4) : False := by
  have := g.three
  have := g.small
  have := g.graph.line8
  have := g.blades
  have := g.size
  have := g.ct
  have := g.sides
  have sz := card_union_of_disjoint g.xL
  apply g.graph.cut g.high g.cut _ g.sparseH
  intro z hz
  by_contra bad
  have zl : z ∈ L := (mem_union.mp hz).resolve_left fun h => by
    have := g.cliqueside h
    omega
  have := g.crude hz
  have := g.cut.split E z
  have := g.high z
  have dis := Disjoint.mono (nb_sub E (X ∪ L) z) (nb_sub E H z) g.cut.apart
  obtain ⟨A,ap,D,dq,e,c⟩ := rectangle (E:=E) (k:=m) dis (by omega)
    (fun p => g.noR z (p.into (nb_R _ _ _) (nb_R _ _ _)))
  have := card_le_card ap
  have := card_le_card dq
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < D.card by omega)
  have az := Subset.trans ap (nb_sub E (X ∪ L) z)
  have dh := Subset.trans dq (nb_sub E H z)
  have d := Disjoint.mono az dh g.cut.apart
  have missH (a : V) (ha : a ∈ A) :
      D.card + 2*n+3 ≤ H.card + (nb E (X ∪ L) a).card + m := by
    have := g.cut.split E a
    have := g.high a
    have := sum_colours E H a
    have := card_le_card (miss_sub d e ha dh)
    omega
  by_cases al : A ⊆ L
  · have s : A ⊆ L.erase z := fun w h =>
      mem_erase.mpr ⟨fun q => g.irr z (q ▸ (mem_nb.mp (ap h)).2),al h⟩
    have := card_le_card s
    have := card_erase_add_one zl
    have := missH u hu
    have := g.crude (az hu)
    omega
  obtain ⟨a,ha,na⟩ := Finset.not_subset.mp al
  have ax := (mem_union.mp (az ha)).resolve_right na
  have := missH a ha
  have := g.cliqueside ax
  have := g.high v
  have := g.sparseH v (dh hv)
  have := g.cut.split E v
  have := sum_colours E (X ∪ L) v
  have := card_le_card (miss_sub d.symm (e.flip g.sym) hv az)
  omega

theorem exception (eq : m=5) (s4 : s=4) (cl : L.card=5) : False := by
  subst m s
  have := g.size
  have := g.graph.linear
  have a : Cross E L X 5 := by
    by_contra bad
    obtain ⟨A,al,D,dx,e,c⟩ := rectangle g.xL.symm cl.ge bad
    have := card_le_card al
    have := card_le_card dx
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by omega)
    have dis : Disjoint (nb E X v) D := disjoint_left.mpr fun _ h hu =>
      e _ hv _ hu (mem_nb.mp h).2
    have u := card_le_card (union_subset (nb_sub E X v) dx)
    rw [card_union_of_disjoint dis] at u
    have := g.reaches _ (g.lt (al hv))
    have cnt : D.card*1 ≤ (L \ A).card*4 := by
      apply double_count g.sym _
        (fun w hw => (card_le_card (nb_mono E dx w)).trans
          (g.light_degree (mem_sdiff.mp hw).1))
      intro w hw
      have := g.missL (dx hw)
      have := outside_sum E (disjoint_left.mp g.xL (dx hw))
      obtain ⟨l,hh⟩ := card_pos.mp (show 0 < (nb E L w).card by omega)
      obtain ⟨ll,wl⟩ := mem_nb.mp hh
      exact card_pos.mpr ⟨l,mem_nb.mpr ⟨mem_sdiff.mpr
        ⟨ll,fun h => e _ h _ hw (g.sym wl)⟩,wl⟩⟩
    have := card_sdiff_add_card_eq_card al
    omega
  have t : (X ∪ L).card=2*n+1 := by rw [card_union_of_disjoint g.xL]; omega
  apply g.graph.cut_five g.high rfl g.cut t g.sparseH (a.into subset_union_right subset_union_left)
  intro y hy
  have := g.crude hy
  omega

theorem reject : False := by
  rcases g.rangeL with h|⟨m5,s4,c⟩
  · exact g.ordinary (h.trans g.small)
  exact g.exception m5 s4 c
end Wide

namespace Large
variable (g : Large E m n)
include g

theorem strong_floor (x : V) : 2*n+4 ≤ (R E x).card+m := by
  by_contra bad
  obtain ⟨v,_,min⟩ := exists_min_image (univ : Finset V) (fun v => (R E v).card)
    ⟨x,mem_univ x⟩
  have := min x (mem_univ x)
  obtain ⟨_,_,_,_,_,_,q⟩ := g.critical (x:=v) (by omega) (fun w => min w (mem_univ w))
  exact q.reject
end Large
end
end FanShort.Switch

