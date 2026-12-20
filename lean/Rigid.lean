import GeneralMin
import Rich

/-! The structure of a matching obstruction one vertex below the upper bound.
    Each matched edge supplies an endpoint missing at most one anchor.
    With enough such endpoints, two different exceptions yield a fan. -/
namespace Fan
open Finset LocalDegree
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s u t A W R : Finset V} {n m : ℕ} {a b p q z w : V}

namespace Rigidity
open Uniform

private theorem mateRich {z : V} (hu : u ⊆ s) (hm : ¬ Mat (co E) s (n+2))
    (all : ∀ p ∈ s \ u, ∀ w, MissAt E u p w → w = z)
    {a b : V} (ha : a ∈ s \ u) (hb : b ∈ s \ u) (dne : a ≠ b)
    (m : Mat (co E) ((s \ u) \ {a,b}) n) : MissAt E u a z := by
  obtain ⟨has, hna⟩ := mem_sdiff.mp ha
  obtain ⟨hbs, hnb⟩ := mem_sdiff.mp hb
  intro x hx dx
  by_contra hax
  apply dx
  apply all b hb
  intro y hy dy
  by_contra hby
  apply hm
  have hys := hu hy
  have hxs := hu hx
  refine ⟨a, has, x, hxs, by grind, ⟨by grind, hax⟩,
          b, ?_, y, ?_, by grind, ⟨by grind, hby⟩, shrink m ?_⟩
  · simp only [mem_sdiff, mem_insert, mem_singleton]; grind
  · simp only [mem_sdiff, mem_insert, mem_singleton]; grind
  · intro w hw
    simp only [mem_sdiff, mem_insert, mem_singleton] at hw ⊢
    grind

private theorem allRich {z : V} (hu : u ⊆ s) (hc : s.card = 2*n + u.card)
    (h : Mat (co E) (s \ u) n) (hm : ¬ Mat (co E) s (n+1))
    (all : ∀ p ∈ s \ u, ∀ w, MissAt E u p w → w = z) :
    ∀ p ∈ s \ u, MissAt E u p z := by
  induction n generalizing s with
  | zero =>
    intro p hp
    have hp' := card_pos.mpr (show (s \ u).Nonempty from ⟨p, hp⟩)
    rw [card_sdiff_of_subset hu] at hp'
    omega
  | succ k ih =>
    rw [Mat] at h
    obtain ⟨a, ha, b, hb, dne, e, m⟩ := h
    intro p hp
    by_cases hpa : p = a
    · rw [hpa]; exact mateRich hu hm all ha hb dne m
    by_cases hpb : p = b
    · rw [hpb]
      apply mateRich hu hm all hb ha dne.symm
      rw [pair_comm b a]
      exact m
    obtain ⟨has, hna⟩ := mem_sdiff.mp ha
    obtain ⟨hbs, hnb⟩ := mem_sdiff.mp hb
    have hs : ({a,b} : Finset V) ⊆ s := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      grind
    apply ih (s := s \ {a,b}) _ _ _ _ _ p
    · simp only [mem_sdiff, mem_insert, mem_singleton] at hp ⊢; grind
    · intro x hx
      have hxs := hu hx
      simp only [mem_sdiff, mem_insert, mem_singleton]; grind
    · rw [card_sdiff_of_subset hs]
      have hpq : ({a,b} : Finset V).card = 2 := by simp [dne]
      omega
    · apply shrink m
      intro x hx
      simp only [mem_sdiff] at hx ⊢; grind
    · exact fun mex => hm ⟨a, has, b, hbs, dne, e, mex⟩
    · intro q hq
      apply all
      simp only [mem_sdiff] at hq ⊢; grind

/- Greedily match every vertex of W to an anchor it sees. Save the two
   vertices p,q with distinct exceptions for the end. Their two remaining
   choices can always be paired in one of the two possible orders. -/
private theorem fill (sa : A ⊆ s) (sw : W ⊆ s) (sep : Disjoint A W)
    (ac : m + 2 ≤ A.card) (wc : W.card = m)
    (rich : ∀ x ∈ W, ∃ v, MissAt E A x v)
    (ps : p ∈ s) (qs : q ∈ s) (pa : p ∉ A) (qa : q ∉ A)
    (pw : p ∉ W) (qw : q ∉ W) (pq : p ≠ q)
    (rp : MissAt E A p z) (rq : MissAt E A q w) (zw : z ≠ w) :
    Mat E s (m+2) := by
  induction m generalizing A W s with
  | zero =>
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have as' := sa ha
    have bs := sa hb
    by_cases good : a ≠ z ∧ b ≠ w
    · refine ⟨p,ps,a,as',by grind,rp a ha good.1,
        q,?_,b,?_,by grind,rq b hb good.2,True.intro⟩ <;>
        simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
    · refine ⟨p,ps,b,bs,by grind,rp b hb (by grind),
        q,?_,a,?_,by grind,rq a ha (by grind),True.intro⟩ <;>
        simp only [mem_sdiff,mem_insert,mem_singleton] <;> grind
  | succ m ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
    obtain ⟨v,hv⟩ := rich x hx
    obtain ⟨y,hy,yv⟩ := exists_mem_ne (show 1 < A.card by omega) v
    have ny := disjoint_left.mp sep hy
    have nx := disjoint_right.mp sep hx
    rw [Mat]
    refine ⟨x,sw hx,y,sa hy,by grind,hv y hy yv,?_⟩
    apply ih (A := A.erase y) (W := W.erase x)
    · intro a ha
      obtain ⟨ay,aa⟩ := mem_erase.mp ha
      exact mem_sdiff.mpr ⟨sa aa,by simp only [mem_insert,mem_singleton]; grind⟩
    · intro a ha
      obtain ⟨ax,aw⟩ := mem_erase.mp ha
      exact mem_sdiff.mpr ⟨sw aw,by simp only [mem_insert,mem_singleton]; grind⟩
    · exact Disjoint.mono (erase_subset _ _) (erase_subset _ _) sep
    · rw [card_erase_of_mem hy]; omega
    · rw [card_erase_of_mem hx]; omega
    · intro r hr
      obtain ⟨u,hu⟩ := rich r (mem_erase.mp hr).2
      exact ⟨u,fun i hi => hu i (mem_erase.mp hi).2⟩
    · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    · exact fun h => pa (mem_erase.mp h).2
    · exact fun h => qa (mem_erase.mp h).2
    · exact fun h => pw (mem_erase.mp h).2
    · exact fun h => qw (mem_erase.mp h).2
    · exact fun i hi => rp i (mem_erase.mp hi).2
    · exact fun i hi => rq i (mem_erase.mp hi).2

private theorem differ (hs : Sym E) (hu : u ⊆ s) (cu : u.card = m+1)
    (cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b)
    (sub : R ⊆ s \ u) (rc : m ≤ R.card) (hm : 2 ≤ m)
    (rich : ∀ x ∈ R, ∃ v ∈ u, MissAt E u x v)
    (hp : p ∈ s \ u) (hq : q ∈ s \ u) (pq : p ≠ q)
    (rp : MissAt E u p z) (rq : MissAt E u q w) (zw : z ≠ w) : Has E s m := by
  classical
  have enough : m-2 ≤ (R \ {p,q}).card := by
    have h := le_card_sdiff ({p,q} : Finset V) R
    have c : ({p,q} : Finset V).card ≤ 2 := card_le_two
    omega
  obtain ⟨W,ws,cw⟩ := exists_subset_card_eq enough
  have inR : W ⊆ R := fun _ h => (mem_sdiff.mp (ws h)).1
  let f := fun x => if hx : x ∈ R then Classical.choose (rich x hx) else x
  have ff (x : V) (hx : x ∈ W) : MissAt E u x (f x) := by
    simp only [f,dite_eq_left (inR hx)]
    exact (Classical.choose_spec (rich x (inR hx))).2
  have small : (insert z (insert w (W.image f))).card < u.card := by
    have one := card_insert_le z (insert w (W.image f))
    have two := card_insert_le w (W.image f)
    have three := card_image_le (s := W) (f := f)
    omega
  obtain ⟨c,hc,nc⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,not_or] at nc
  have sa : u.erase c ⊆ nb E s c := by
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact mem_nb.mpr ⟨hu hx,cl c hc x hx ne.symm⟩
  have sw : W ⊆ nb E s c := by
    intro x hx
    have nf : c ≠ f x := fun e => nc.2.2 (mem_image.mpr ⟨x,hx,e.symm⟩)
    exact mem_nb.mpr ⟨(mem_sdiff.mp (sub (inR hx))).1,hs (ff x hx c hc nf)⟩
  have sep : Disjoint (u.erase c) W :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (sub (inR hy))).2 (mem_erase.mp hx).2
  have pp : p ∉ W := fun h => (mem_sdiff.mp (ws h)).2 (by simp)
  have qq : q ∉ W := fun h => (mem_sdiff.mp (ws h)).2 (by simp)
  obtain ⟨ps,pu⟩ := mem_sdiff.mp hp
  obtain ⟨qs,qu⟩ := mem_sdiff.mp hq
  refine ⟨c,hu hc,?_⟩
  rw [← Nat.sub_add_cancel hm]
  exact fill sa sw sep (by rw [card_erase_of_mem hc]; omega) cw
    (fun x hx => ⟨f x,fun i hi => ff x hx i (mem_erase.mp hi).2⟩)
    (mem_nb.mpr ⟨ps,hs (rp c hc nc.1)⟩) (mem_nb.mpr ⟨qs,hs (rq c hc nc.2.1)⟩)
    (fun h => pu (mem_erase.mp h).2) (fun h => qu (mem_erase.mp h).2)
    pp qq pq (fun i hi => rp i (mem_erase.mp hi).2) (fun i hi => rq i (mem_erase.mp hi).2) zw

private theorem common (hs : Sym E) (hu : u ⊆ s) (cu : u.card = m+1)
    (cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b) (hr : ¬ Has E s m)
    (sub : R ⊆ s \ u) (rc : m ≤ R.card) (hm : 2 ≤ m)
    (rich : ∀ x ∈ R, ∃ v ∈ u, MissAt E u x v) :
    ∃ z ∈ u, ∀ x ∈ s \ u, ∀ w, MissAt E u x w → w = z := by
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (show 1 < R.card by omega)
  obtain ⟨z,hz,rp⟩ := rich p hp
  obtain ⟨w,_,rq⟩ := rich q hq
  have wz : w = z := by
    by_contra d
    exact hr (differ hs hu cu cl sub rc hm rich (sub hq) (sub hp) pq.symm rq rp d)
  subst w
  refine ⟨z,hz,?_⟩
  intro x hx w rx
  by_contra d
  by_cases eq : x = p
  · exact hr (differ hs hu cu cl sub rc hm rich hx (sub hq) (by grind) rx rq d)
  · exact hr (differ hs hu cu cl sub rc hm rich hx (sub hp) eq rx rp d)

/- Once m anchors are red-universal, any further red edge yields a fan:
   use that edge, and match the other m-1 anchors to outside vertices. -/
private theorem rest_blue (hs : Sym E) (hi : Irr E) (hr : ¬ Has E s m)
    (hm : 1 ≤ m) (sub : A ⊆ s) (ac : A.card = m) (size : m+1 ≤ (s \ A).card)
    (all : ∀ a ∈ A, ∀ x ∈ s, x ≠ a → E a x) :
    ∀ x ∈ s \ A, ∀ y ∈ s \ A, ¬ E x y := by
  intro x hx y hy xy
  have ne : x ≠ y := fun e => hi _ (e ▸ xy)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨xs,xa⟩ := mem_sdiff.mp hx
  obtain ⟨ys,ya⟩ := mem_sdiff.mp hy
  have n (w : V) (ws : w ∈ s) (wa : w ≠ a) : w ∈ nb E s a :=
    mem_nb.mpr ⟨ws,all a ha w ws wa⟩
  let W := (s \ A) \ {x,y}
  have wc : m-1 ≤ W.card := by
    have j := le_card_sdiff ({x,y} : Finset V) (s \ A)
    have k : ({x,y} : Finset V).card ≤ 2 := card_le_two
    unfold W
    omega
  apply hr
  refine ⟨a,sub ha,?_⟩
  rw [← Nat.sub_add_cancel hm,Mat]
  refine ⟨x,n x xs (by grind),y,n y ys (by grind),ne,xy,?_⟩
  apply across (P := A.erase a) (Q := W)
  · intro z hz
    obtain ⟨za,hz⟩ := mem_erase.mp hz
    exact mem_sdiff.mpr ⟨n z (sub hz) za,by simp only [mem_insert,mem_singleton]; grind⟩
  · intro z hz
    obtain ⟨hz,neq⟩ := mem_sdiff.mp hz
    obtain ⟨zs,za⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨n z zs (by grind),neq⟩
  · exact disjoint_left.mpr fun _ hz hw =>
      (mem_sdiff.mp (mem_sdiff.mp hw).1).2 (mem_erase.mp hz).2
  · rw [card_erase_of_mem ha,ac]
  · intro b hb
    have ba := (mem_erase.mp hb).2
    apply le_trans wc
    apply card_le_card
    intro z hz
    obtain ⟨zs,za⟩ := mem_sdiff.mp (mem_sdiff.mp hz).1
    exact mem_nb.mpr ⟨hz,all b ba z zs (by grind)⟩

theorem conclude (hs : Sym E) (hi : Irr E) (hm : 2 ≤ m) (hn : m+1 ≤ n)
    (hc : s.card = 2*n+m-1) (h : ¬ Mat (co E) s n) (hr : ¬ Has E s m)
    (mat : Mat (co E) s (n-1)) :
    ∃ t ⊆ s, 2*n-1 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  obtain ⟨u,hu,cu,mu⟩ := unused mat
  have c : u.card = m+1 := by omega
  have cp : u.Nonempty := card_pos.mp (by omega)
  have hn' : ¬ Mat (co E) s (n-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have cl : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → E a b :=
    fun _ ha _ hb => red hu mu hn' ha hb
  obtain ⟨R,sub,rc,rich⟩ := selected hu cp mu hn'
  obtain ⟨z,hz,hz'⟩ := common hs hu c cl hr sub (by omega) hm rich
  have ins := allRich hu (by omega) mu hn' hz'
  have a : u.erase z ⊆ s := Subset.trans (erase_subset _ _) hu
  have b : (u.erase z).card = m := by rw [card_erase_of_mem hz,c]; omega
  have k := card_sdiff_of_subset a
  refine ⟨s \ u.erase z, sdiff_subset, by omega,
    rest_blue hs hi hr (by omega) a b (by omega) ?_⟩
  intro i h₁ j h₂ d
  obtain ⟨iz,iu⟩ := mem_erase.mp h₁
  by_cases ju : j ∈ u
  · exact cl i iu j ju d.symm
  · exact hs (ins j (mem_sdiff.mpr ⟨h₂,ju⟩) i iu iz)

end Rigidity

/-- One vertex below the red fan versus blue matching bound, deleting
    m red-universal vertices leaves a blue clique of order 2n−1. -/
theorem rigid (hs : Sym E) (hi : Irr E) (hm : 3 ≤ m)
    (hn : 5*m ≤ 2*n+1) (hc : s.card = 2*n+m-1)
    (h : ¬ Mat (co E) s n) (hr : ¬ Has E s m) :
    ∃ t ⊆ s, 2*n-1 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  apply Rigidity.conclude hs hi (by omega) (by omega) hc h hr
  by_contra bad
  exact hr (Uniform.force_aux hs (by omega) (by omega) (by omega) bad)

#print axioms rigid
end Fan
