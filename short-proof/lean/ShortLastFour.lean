import ShortPivot

/-! The case of four light vertices. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


namespace Tight
variable (g : Tight E n 3 X T L H)
include g

theorem light_degree (hl : l ∈ L) : (nb E X l).card ≤ 3 :=
  Nat.le_of_lt_succ (g.light l hl)

theorem select_leaf (cl : L.card=4) (px : P ⊆ X) (cp : 7 ≤ P.card) :
    ∃ x ∈ P, ∃ v ∈ L, E x v ∧ (nb E L x).card ≤ 1 := by
  have small : ∃ x ∈ P, (nb E L x).card ≤ 1 := by
    by_contra bad
    have cap : P.card*2 ≤ L.card*3 := double_count g.sym (by
      intro y hy
      by_contra b
      exact bad ⟨y,hy,by omega⟩) (fun y hy =>
        (card_le_card (nb_mono E px y)).trans (g.light_degree hy))
    omega
  obtain ⟨x,hx,b⟩ := small
  have := g.missL (px hx)
  have := outside_sum E (disjoint_left.mp g.xL (px hx))
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (nb E L x).card by omega)
  exact ⟨x,hx,v,(mem_nb.mp hv).1,(mem_nb.mp hv).2,b⟩

theorem last_cross (cl : L.card=4) (vl : v ∈ L) : Cross E (L.erase v) X 3 := by
  have := card_erase_add_one vl
  apply g.cover_three (erase_subset _ _) (by omega)
  intro I ix sep
  have sub : I ⊆ nb E X v := by
    intro a ha
    have seen := g.missL (ix ha)
    have split := outside_sum E (disjoint_left.mp g.xL (ix ha))
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nb E L a).card by omega)
    obtain ⟨wl,aw⟩ := mem_nb.mp hw
    have eq : w=v := Classical.byContradiction fun ne => sep a ha _ (mem_erase.mpr ⟨ne,wl⟩) aw
    exact mem_nb.mpr ⟨ix ha,eq ▸ g.sym aw⟩
  exact (card_le_card sub).trans (g.light_degree vl)

theorem last_sees (cl : L.card=4) (hx : x ∈ X) (vl : v ∈ L) (xv : E x v)
    (leaf : (nb E L x).card ≤ 1) (yh : y ∈ H) (miss : ¬ E x y) :
    ∀ w ∈ X ∪ L, w ≠ x → w ≠ v → E y w := by
  let Z := X ∪ L
  have cz : Z.card=2*n+1 := by
    unfold Z
    rw [card_union_of_disjoint g.xL]
    have := g.size
    omega
  have hn := g.large
  have xz : x ∈ Z := mem_union_left _ hx
  have yz := g.cut.flip.other yh
  have xb (w : V) (wz : w ∈ Z) (wx : w ≠ x) (wv : w ≠ v) : co E x w := by
    refine ⟨wx.symm,?_⟩
    rcases mem_union.mp wz with a|a
    · exact g.ind x hx w a
    exact sole_edge vl xv leaf a wv
  intro w wz wx wv
  by_contra b
  have orig : (nb (co E) Z x).card+1=2*n := by
    have c := colour_sum g.irr xz
    have a : (nb E Z x).card = (nb E L x).card := by
      unfold Z
      rw [sum_two E g.xL,sep_nb g.ind hx,card_empty,zero_add]
    have p : 0 < (nb E L x).card := card_pos.mpr ⟨v,mem_nb.mpr ⟨vl,xv⟩⟩
    omega
  let P := (nb (co E) Z x).erase w
  have wb : w ∈ nb (co E) Z x := mem_nb.mpr ⟨wz,xb w wz wx wv⟩
  have pc : P.card+2=2*n := by
    have := card_erase_add_one wb
    unfold P
    omega
  have pz : P ⊆ Z := Subset.trans (erase_subset _ _) (nb_sub _ _ _)
  have lp : L ∩ P ⊆ L.erase v := by
    intro u hu
    obtain ⟨ul,up⟩ := mem_inter.mp hu
    exact mem_erase.mpr ⟨fun h => (mem_nb.mp (mem_erase.mp up).2).2.2 (h.symm ▸ xv),ul⟩
  have := card_le_card lp
  have := card_erase_add_one vl
  have m := clique_budget (k:=n-1) g.ind g.xL pz (by omega)
    (fun _ h => g.light_degree h) (by omega) (by omega)
  exact exclude_two (g.noB x) (by omega)
    (mem_B.mpr ⟨fun q => yz (q ▸ xz),miss⟩ : y ∈ B E x)
    (nb_B E Z x wb) ⟨fun q => yz (q.symm ▸ wz),b⟩ m
    (Subset.trans (erase_subset _ _) (nb_B E Z x)) (fun h => yz (pz h)) (notMem_erase _ _)

theorem last_active (cl : L.card=4) (hx : x ∈ X) (vl : v ∈ L) (xv : E x v)
    (leaf : (nb E L x).card ≤ 1) : active E H ⊆ R E x := by
  apply toR
  intro y ha
  by_contra miss
  obtain ⟨yh,pos⟩ := mem_active.mp ha
  obtain ⟨u,hu⟩ := card_pos.mp pos
  obtain ⟨uh,yu⟩ := mem_nb.mp hu
  have all := g.last_sees cl hx vl xv leaf yh miss
  have xn := disjoint_left.mp g.xL hx
  have vn := disjoint_left.mp g.xL.symm vl
  obtain ⟨A,al,D,dx,_,cd,m⟩ := g.last_cross cl vl
  have hn := g.large
  have := g.sparseH.1 u uh
  have := nb_erase E X u x
  have := narrow E (X.erase x) D u
  obtain ⟨b,hb⟩ := card_pos.mp
    (show 0 < (nb E (X.erase x \ D) u).card by omega)
  obtain ⟨be,ub⟩ := mem_nb.mp hb
  obtain ⟨bx,bd⟩ := mem_sdiff.mp be
  obtain ⟨ne,bX⟩ := mem_erase.mp bx
  have yb := all b (mem_union_left _ bX) ne (fun q => vn (q ▸ bX))
  have az : A ∪ D ⊆ X ∪ L := by rw [union_comm]; exact union_subset_union dx (Subset.trans al (erase_subset _ _))
  have inactive : x ∉ active E (A ∪ D) := by
    intro a
    obtain ⟨w,hw⟩ := card_pos.mp (mem_active.mp a).2
    obtain ⟨wa,xw⟩ := mem_nb.mp hw
    rcases mem_union.mp wa with l|d
    · exact sole_edge vl xv leaf (mem_erase.mp (al l)).2 (mem_erase.mp (al l)).1 xw
    exact g.ind _ hx _ (dx d) xw
  have vt : v ∉ A ∪ D := fun h => (mem_union.mp h).elim
    (fun a => (mem_erase.mp (al a)).1 rfl) (fun d => vn (dx d))
  have tt : active E (A ∪ D) ⊆ R E y := by
    apply toR
    intro w hw
    have q := (mem_active.mp hw).1
    exact all w (az q) (fun e => inactive (e ▸ hw)) (fun e => vt (e ▸ q))
  have bu : b ∉ A ∪ D := fun h => (mem_union.mp h).elim
    (fun a => disjoint_left.mp g.xL bX (mem_erase.mp (al a)).2) bd
  exact g.noR y (disjoint_add ub (fun e => g.cut.flip.other uh (e.symm ▸ mem_union_left _ bX))
    (mem_R.mpr yu) (mem_R.mpr yb) (active_mat g.sym m Subset.rfl) tt
    (fun h => g.cut.flip.other uh (az (mem_active.mp h).1))
    (fun h => bu (mem_active.mp h).1))

theorem no_last : L.card ≠ 4 := by
  intro cl
  have hn := g.large
  have := g.ct
  have := g.sides
  have := g.size
  have c : H.card=2*n := by omega
  have consequence (x : V) (hx : x ∈ X) (v : V) (vl : v ∈ L) (xv : E x v)
      (leaf : (nb E L x).card ≤ 1) :=
    g.toFrame.four.pivot c g.sparseH.2 (g.last_active cl hx vl xv leaf)
      (disjoint_left.mp g.dis vl) xv (by have := g.high_L vl; omega)
  obtain ⟨x,hx,v,vl,xv,leaf⟩ := g.select_leaf cl (Subset.refl X) (by omega)
  obtain ⟨i,hi⟩ := (consequence x hx v vl xv leaf).1
  obtain ⟨ih,ia⟩ := mem_sdiff.mp hi
  have deg := g.cut.split E i
  have zero := sep_of_not_active ih ia
  have z : (nb E H i).card=0 := by
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun _ a => zero _ (mem_nb.mp a).1 (mem_nb.mp a).2
  rw [sum_two E g.xL] at deg
  have := g.minimum i
  have := card_le_card (nb_sub E L i)
  obtain ⟨w,hw,l,hl,wl,ll⟩ := g.select_leaf cl (nb_sub E X i) (by omega)
  exact (consequence w (mem_nb.mp hw).1 l hl wl ll).2 _ hi (g.sym (mem_nb.mp hw).2)
end Tight
end
end FanShort.Switch

