import TinyFloorNine
import TinyFloorTip

/-! The independent nine-set case. A leaf outside H sees every active
vertex of H. Its unique neighbour outside H must then belong to no
edge from an exposed active vertex. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s X H L F P Q : Finset V}
  {x y z w : V}

namespace TinyTip

/-- With no isolates, deleting either endpoint of a certain matched
    pair leaves a 3-matching. This rules out a five-element set
    covered by every 3-matching. -/
theorem exposed_five (hs : Sym E) (hi : Irr E)
    (ch : H.card = 12) (mat : Mat E H 3) (no : ¬ Mat E H 4)
    (low : ∀ h ∈ H, (nb E H h).card < 4) (all : ∀ h ∈ H, 1 ≤ (nb E H h).card)
    (cf : 5 ≤ F.card)
    (cov : ∀ v ∈ F, ¬ Mat E (H.erase v) 3) : False := by
  obtain ⟨P,ph,cp,mp⟩ := Witness.pack mat
  have fp : F ⊆ P := by
    intro v hv
    by_contra h
    exact cov v hv (mat_mono mp (fun i ih => mem_erase.mpr
      ⟨fun e => h (e ▸ ih),ph ih⟩))
  let U := H \ P
  have us : U ⊆ H := sdiff_subset
  have cu : U.card = 6 := by unfold U; rw [card_sdiff_of_subset ph]; omega
  have get (u) (hu : u ∈ U) : ∃ b ∈ P, E u b := by
    obtain ⟨b,hb⟩ := card_pos.mp (all u (us hu))
    obtain ⟨h,e⟩ := mem_nb.mp hb
    refine ⟨b,?_,e⟩
    by_contra bad
    apply no
    have n := (mem_sdiff.mp hu).2
    refine ⟨u,us hu,b,h,fun eq => hi _ (eq ▸ e),e,mat_mono mp ?_⟩
    intro v hv
    refine mem_sdiff.mpr ⟨ph hv,?_⟩
    simp only [mem_insert,mem_singleton]
    grind
  have shift (u) (hu : u ∈ U) (b) (hb : b ∈ P) (a) (ha : a ∈ P)
      (ab : a ≠ b) (ub : E u b) (rest : Mat E (P \ {a,b}) 2) : a ∉ F := by
    intro af
    have n := (mem_sdiff.mp hu).2
    have ne : u ≠ a := fun eq => n (eq.symm ▸ ha)
    apply cov a af
    refine ⟨u,mem_erase.mpr ⟨ne,us hu⟩,b,mem_erase.mpr ⟨ab.symm,ph hb⟩,
      fun eq => hi _ (eq ▸ ub),ub,mat_mono rest ?_⟩
    intro v hv
    obtain ⟨vp,off⟩ := mem_sdiff.mp hv
    have vs := ph vp
    simp only [mem_sdiff,mem_erase,mem_insert,mem_singleton] at off ⊢
    grind
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨b,hb,ub⟩ := get _ hu
  obtain ⟨a,ha,ba,e,rem⟩ := Core.peel (k:=2) hs cp mp hb
  have na := shift u hu b hb a ha ba.symm ub (by rw [pair_comm]; exact rem)
  have high : P \ {b,a} ⊆ F := by
    have eq : insert a F = P := by
      apply eq_of_subset_of_card_le (insert_subset ha fp)
      rw [card_insert_of_notMem na]; omega
    intro i h
    obtain ⟨ip,ni⟩ := mem_sdiff.mp h
    rw [← eq] at ip
    exact (mem_insert.mp ip).resolve_left (by simp only [mem_insert,mem_singleton] at ni; grind)
  have ct : (P \ {b,a}).card = 2*(1+1) := by
    have := NineCeiling.del2 hb ha ba
    omega
  have both : U ⊆ nb E H b ∪ nb E H a := by
    intro v hv
    obtain ⟨d,dp,vd⟩ := get _ hv
    by_cases small : d ∈ ({b,a} : Finset V)
    · rcases mem_insert.mp small with rfl|h
      · exact mem_union_left _ (mem_nb.mpr ⟨us hv,hs vd⟩)
      obtain rfl := mem_singleton.mp h
      exact mem_union_right _ (mem_nb.mpr ⟨us hv,hs vd⟩)
    have dd := mem_sdiff.mpr ⟨dp,small⟩
    obtain ⟨j,hj,dj,f,r⟩ := Core.peel (k:=1) hs ct rem dd
    have rest : Mat E (P \ {j,d}) 2 := by
      refine ⟨b,?_,a,?_,ba,e,mat_mono r ?_⟩
      · simp only [mem_sdiff,mem_insert,mem_singleton] at hj small ⊢
        grind
      · simp only [mem_sdiff,mem_insert,mem_singleton] at hj small ⊢
        grind
      intro i h
      simp only [mem_sdiff,mem_insert,mem_singleton] at h ⊢
      grind
    exact False.elim (shift v hv d dp j (mem_sdiff.mp hj).1 dj.symm vd rest (high hj))
  have larger : insert a U ⊆ nb E H b ∪ nb E H a :=
    insert_subset (mem_union_left _ (mem_nb.mpr ⟨ph ha,e⟩)) both
  have c := le_trans (card_le_card larger) (card_union_le _ _)
  rw [card_insert_of_notMem (show a ∉ U from fun h => (mem_sdiff.mp h).2 ha)] at c
  have h1 := low a (ph ha)
  have h2 := low b (ph hb)
  omega

/-- If x sees every active vertex of H, then no exposed vertex of H
    is simultaneously red-adjacent to x and its neighbour w. -/
theorem veto (hs : Sym E) (red : ¬ Has E s 4)
    (sub : H ⊆ s) (xs : x ∈ s) (ws : w ∈ s) (wn : w ∉ H) (xw : E x w)
    (full : ∀ a ∈ H, ∀ b ∈ H, E a b → E x a)
    (z) (hz : z ∈ nb E H w ∩ nb E H x) (mt : Mat E (H.erase z) 3) : False := by
  obtain ⟨h,wz⟩ := mem_nb.mp (mem_inter.mp hz).1
  have xz := (mem_nb.mp (mem_inter.mp hz).2).2
  obtain ⟨P,pt,pc,pm⟩ := Witness.pack mt
  apply red
  refine ⟨x,xs,w,mem_nb.mpr ⟨ws,xw⟩,z,mem_nb.mpr ⟨sub h,xz⟩,
    fun e => wn (e.symm ▸ h),wz,mat_mono pm ?_⟩
  intro a ha
  obtain ⟨b,hb,_,ab,_⟩ := Core.peel (k:=2) hs pc pm ha
  obtain ⟨ne,ah⟩ := mem_erase.mp (pt ha)
  have aw : a ≠ w := fun e => wn (e ▸ ah)
  exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨sub ah,full a ah b (mem_erase.mp (pt hb)).2 ab⟩,
    by simp [aw,ne]⟩

theorem single_hit (hs : Sym E) (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (sub : H ⊆ s) (ch : H.card = 12) (low : ∀ h ∈ H, (nb E H h).card < 4)
    (mat : Mat E H 3) (xs : x ∈ s) (ws : w ∈ s) (wn : w ∉ H) (xw : E x w)
    (full : ∀ a ∈ H, ∀ b ∈ H, E a b → E x a)
    (dx : 9 ≤ (nb E H x).card)
    (hz : z ∈ H) (iso : ∀ v ∈ H, ¬ E z v) : ¬ E x z := by
  have nx := veto hs red sub xs ws wn xw full
  obtain ⟨P,ph,pc,pm⟩ := Witness.pack mat
  have inP : nb E H w ∩ nb E H x ⊆ P := by
    intro a ha
    by_contra n
    exact nx a ha (mat_mono pm (fun v hv => mem_erase.mpr ⟨fun e => n (e ▸ hv),ph hv⟩))
  have hit : E w z := by
    have cut := TenCase.near_clique hs (by decide : 6 ≤ 6) blue sub ch
      (fun h hh => lt_trans (low h hh) (by decide))
      (singleton_subset_iff.mpr hz) (fun a h => by obtain rfl := mem_singleton.mp h; exact iso)
      (mem_sdiff.mpr ⟨ws,wn⟩)
    rcases cut with f|f
    · exact (mem_nb.mp (f (mem_singleton_self z))).2
    have c := inter_est (nb_sub E H w) (nb_sub E H x)
    have d := card_le_card inP
    omega
  intro e
  have zp := inP (mem_inter.mpr ⟨mem_nb.mpr ⟨hz,hit⟩,mem_nb.mpr ⟨hz,e⟩⟩)
  obtain ⟨j,hj,_,r,_⟩ := Core.peel (k:=2) hs pc pm zp
  exact iso j (ph hj) r

namespace Board
variable (g : Board E s X L)
include g

theorem finish (no : Sev.NoSide E s 13)
    (high : ∀ y ∈ s \ (X ∪ L), 6 ≤ (nb E X y).card)
    (low : ∀ y ∈ s \ (X ∪ L), (nb E (s \ (X ∪ L)) y).card < 4) : False := by
  let Z := X ∪ L
  let H := s \ Z
  have zs : Z ⊆ s := union_subset g.xs (Subset.trans g.ls sdiff_subset)
  have cz : Z.card = 13 := by unfold Z; rw [card_union_of_disjoint g.sep,g.xc,g.lc]
  have ch : H.card = 12 := by unfold H; rw [card_sdiff_of_subset zs,g.size,cz]
  have hs : H ⊆ s := sdiff_subset
  have mat : Mat E H 3 := g.three no low
  let I := X.filter (fun x => (nb E L x).card = 1)
  have ci : 6 ≤ I.card := g.leaves
  have iz : I ⊆ Z := Subset.trans (filter_subset _ _) subset_union_left
  have tip (x) (hx : x ∈ I) :
      ∃ w ∈ L, E x w ∧ 9 ≤ (nb E H x).card ∧ ∀ a ∈ H, ∀ b ∈ H, E a b → E x a := by
    obtain ⟨h,c⟩ := mem_filter.mp hx
    obtain ⟨w,r⟩ := card_eq_one.mp c
    obtain ⟨hw,e⟩ := mem_nb.mp (show w ∈ nb E L x by simp [r])
    refine ⟨w,hw,e,?_,fun a ha b hb ab =>
      Classical.byContradiction (fun n => g.active w hw h r ha n hb ab (high b hb))⟩
    have sub : nb E Z x ⊆ nb E L x := by
      intro u hu
      obtain ⟨v,f⟩ := mem_nb.mp hu
      exact mem_nb.mpr ⟨(mem_union.mp v).resolve_left (fun j => g.cl x h u j f),f⟩
    have t := g.deg x (g.xs h)
    have p := card_le_card sub
    have r := outside_count E s Z x
    change (nb E L x).card = 1 at c
    unfold H; omega
  have ws (w) (hw : w ∈ L) := (mem_sdiff.mp (g.ls hw)).1
  have wn (w) (hw : w ∈ L) : w ∉ H := fun h => (mem_sdiff.mp h).2 (mem_union_right _ hw)
  have all (z) (hz : z ∈ H) : 1 ≤ (nb E H z).card := by
    by_contra small
    have iso (v) (hv : v ∈ H) (e : E z v) : False :=
      small (card_pos.mpr ⟨v,mem_nb.mpr ⟨hv,e⟩⟩)
    have sub : nb E Z z ⊆ Z \ I := by
      intro x hx
      obtain ⟨h,e⟩ := mem_nb.mp hx
      refine mem_sdiff.mpr ⟨h,fun ix => ?_⟩
      obtain ⟨w,hw,xw,dx,act⟩ := tip x ix
      exact single_hit g.sym g.red g.blue hs ch low mat (zs h) (ws w hw) (wn w hw) xw act dx hz iso
        (g.sym e)
    have a := card_le_card sub
    rw [card_sdiff_of_subset iz] at a
    have t := g.deg z (hs hz)
    have p : (nb E s z).card ≤ (nb E H z).card + (nb E Z z).card := outside_count E s Z z
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨w,hw,xw,dx,act⟩ := tip x hx
  have count : 5 ≤ (nb E H w).card := by
    have sub : nb E Z w ⊆ nb E X w ∪ L.erase w := by
      intro i h
      obtain ⟨h,e⟩ := mem_nb.mp h
      rcases mem_union.mp h with j|j
      · exact mem_union_left _ (mem_nb.mpr ⟨j,e⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨by rintro rfl; exact g.irr _ e,j⟩)
    have p := le_trans (card_le_card sub) (card_union_le _ _)
    have l := g.lc
    have a := card_erase_add_one hw
    have r := g.nt w hw
    have t := g.deg w (ws w hw)
    have q := outside_count E s Z w
    unfold H; omega
  apply exposed_five g.sym g.irr ch mat (g.nofour high) low all count
  intro z hz
  have zh := (mem_nb.mp hz).1
  obtain ⟨v,hv⟩ := card_pos.mp (all z zh)
  have nz := act z zh v (mem_nb.mp hv).1 (mem_nb.mp hv).2
  exact veto g.sym g.red hs (zs (iz hx)) (ws w hw) (wn w hw) xw act z
    (mem_inter.mpr ⟨hz,mem_nb.mpr ⟨zh,nz⟩⟩)
end Board
end TinyTip

theorem no_clique9 (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (no : Sev.NoSide E s 13)
    (xs : X ⊆ s) (xc : 9 ≤ X.card) (cl : ∀ a ∈ X, ∀ b ∈ X, ¬ E a b) : False := by
  obtain ⟨R,rx,rc⟩ := exists_subset_card_eq xc
  have rs := Subset.trans rx xs
  have empty (a) (ha : a ∈ R) (b) (hb : b ∈ R) := cl a (rx ha) b (rx hb)
  obtain ⟨L,ls,lc,nt,high,low⟩ := six_nine_reduction hs hi size red blue dg no rs rc empty
  exact (show TinyTip.Board E s R L from
    ⟨hs,hi,size,red,blue,dg,rs,rc,empty,ls,lc,nt⟩).finish no high low

#print axioms no_clique9
end Fan
