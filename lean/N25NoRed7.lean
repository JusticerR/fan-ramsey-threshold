import TinyFloor
import SevFill
namespace Fan
open Finset
open scoped Classical
open Witness
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s K : Finset V}
namespace SevenRed
theorem handshake (hs : Sym E) (hi : Irr E) (s : Finset V) :
    ∃ k : ℕ, (∑ x ∈ s, (nb E s x).card) = 2*k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k, hk⟩ := ih
    have self : nb E (insert a s) a = nb E s a := by
      ext x
      simp only [mem_nb, mem_insert]
      have := hi a
      grind
    have step (x : V) : (nb E (insert a s) x).card =
        (nb E s x).card + (if E a x then 1 else 0) := by
      by_cases h : E a x
      · have h' := hs h
        have pos : nb E (insert a s) x = insert a (nb E s x) := by
          ext z
          simp only [mem_nb, mem_insert]
          grind
        have na : a ∉ nb E s x := fun m => ha (mem_nb.mp m).1
        rw [pos, card_insert_of_notMem na, ite_eq_left h]
      · have h' : ¬ E x a := fun hxa => h (hs hxa)
        have neg : nb E (insert a s) x = nb E s x := by
          ext z
          simp only [mem_nb, mem_insert]
          grind
        rw [neg, ite_eq_right h, add_zero]
    have inc : (∑ x ∈ s, if E a x then 1 else 0 : ℕ) = (nb E s a).card := by
      rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), Nat.mul_one]
      rfl
    refine ⟨k + (nb E s a).card, ?_⟩
    rw [sum_insert ha, self, sum_congr rfl (fun x _ => step x), sum_add_distrib, hk, inc]
    omega


end SevenRed

set_option maxHeartbeats 1400000 in
theorem n25_no_red7 (hs : Sym E) (hi : Irr E) (size : s.card = 25) (red : ¬ Has E s 4)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card) (ks : K ⊆ s) (ck : K.card = 7)
    (cl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → E a b) : False := by
  let T := s \ K
  have ct : T.card = 18 := by unfold T; rw [card_sdiff_of_subset ks,size,ck]
  have out (a) (ha : a ∈ K) : 5 ≤ (nb E T a).card := by
    have sub : nb E K a ⊆ K.erase a := fun _ h =>
      mem_erase.mpr ⟨by rintro rfl; exact hi _ (mem_nb.mp h).2,(mem_nb.mp h).1⟩
    have r := card_le_card sub
    rw [card_erase_of_mem ha] at r
    have g := dg a (ks ha)
    have t := outside_count E s K a
    unfold T; omega
  have same {a b c u v : V} (ka : a ∈ K) (kb : b ∈ K) (kc : c ∈ K)
      (ab : a ≠ b) (ac : a ≠ c) (tu : u ∈ T) (tv : v ∈ T) (uv : u ≠ v)
      (au : E a u) (av : E a v) (ub : E u b) (vc : E v c) : b = c := by
    by_contra bc
    let P := K \ {a,b,c}
    have pc : 2*2 ≤ P.card := by
      have := le_card_sdiff ({a,b,c} : Finset V) K
      have : ({a,b,c} : Finset V).card ≤ 3 := card_le_three
      unfold P
      omega
    have mt := Uniform.clique_matching pc (fun x hx y hy => cl x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)
    obtain ⟨us,unk⟩ := mem_sdiff.mp tu
    obtain ⟨vs,vnk⟩ := mem_sdiff.mp tv
    have dif (x) (hx : x ∈ K) : x ≠ u ∧ x ≠ v :=
      ⟨fun e => unk (e ▸ hx),fun e => vnk (e ▸ hx)⟩
    apply red
    refine ⟨a,ks ka,u,mem_nb.mpr ⟨us,au⟩,b,mem_nb.mpr ⟨ks kb,cl a ka b kb ab⟩,(dif b kb).1.symm,ub,
      v,mem_sdiff.mpr ⟨mem_nb.mpr ⟨vs,av⟩,by simp [uv.symm,(dif b kb).2.symm]⟩,
      c,mem_sdiff.mpr ⟨mem_nb.mpr ⟨ks kc,cl a ka c kc ac⟩,by simp [(dif c kc).1,Ne.symm bc]⟩,
      (dif c kc).2.symm,vc,mat_mono mt ?_⟩
    intro x hx
    obtain ⟨xk,h⟩ := mem_sdiff.mp hx
    have g := dif x xk
    simp only [mem_insert,mem_singleton] at h
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_nb.mpr ⟨ks xk,cl a ka x xk (by grind)⟩,
      by simp [g.1]; grind⟩,by simp [g.2]; grind⟩
  let S := T.filter (fun v => 2 ≤ (nb E K v).card)
  let G := K.filter (fun a => (nb E S a).card ≤ 1)
  have st : S ⊆ T := filter_subset _ _
  have gk : G ⊆ K := filter_subset _ _
  have pair (a) (ka : a ∈ K) (u) (hu : u ∈ nb E S a) :
      ∃ b ∈ K, a ≠ b ∧ E u b := by
    have r : 1 < (nb E K u).card := (mem_filter.mp (mem_nb.mp hu).1).2
    obtain ⟨b,hb,ne⟩ := exists_mem_ne r a
    exact ⟨b,(mem_nb.mp hb).1,ne.symm,(mem_nb.mp hb).2⟩
  have big (u) (hu : u ∈ S) (h : 3 ≤ (nb E K u).card) : nb E K u ⊆ G := by
    intro a ak
    obtain ⟨ka,ua⟩ := mem_nb.mp ak
    apply mem_filter.mpr
    refine ⟨ka,?_⟩
    by_contra bad
    obtain ⟨v,hv,ne⟩ := exists_mem_ne (show 1 < (nb E S a).card by omega) u
    obtain ⟨b,kb,ab,vb⟩ := pair a ka v hv
    have small : nb E K u ⊆ ({a,b} : Finset V) := by
      intro c hc
      by_cases e : c = a
      · exact mem_insert.mpr (.inl e)
      have eq := same ka (mem_nb.mp hc).1 kb (Ne.symm e) ab (st hu) (st (mem_nb.mp hv).1)
        ne.symm (hs ua) (mem_nb.mp hv).2 (mem_nb.mp hc).2 vb
      simp [eq]
    have k := le_trans (card_le_card small) card_le_two
    omega
  have upper : (∑ u ∈ S, (nb E K u).card) ≤ S.card*2 + G.card*1 := by
    have a : (∑ v ∈ G, (nb E S v).card) ≤ G.card*1 := by
      rw [← sum_const_nat (s:=G) (m:=1) (f:=fun _ => 1) (by intros; rfl)]
      exact sum_le_sum fun v hv => (mem_filter.mp hv).2
    rw [degree_switch hs] at a
    apply le_trans _ (Nat.add_le_add_left a _)
    rw [← sum_const_nat (s:=S) (m:=2) (f:=fun _ => 2) (by intros; rfl),← sum_add_distrib]
    apply sum_le_sum
    intro u hu
    by_cases e : 3 ≤ (nb E K u).card
    · have f : nb E K u ⊆ nb E G u := fun _ h => mem_nb.mpr ⟨big u hu e h,(mem_nb.mp h).2⟩
      have := card_le_card f
      omega
    omega
  have mono : (∑ u ∈ T \ S, (nb E K u).card) ≤ (T \ S).card*1 := by
    rw [← sum_const_nat (s:=T \ S) (m:=1) (f:=fun _ => 1) (by intros; rfl)]
    exact sum_le_sum fun u hu => Nat.le_of_not_gt fun t =>
      (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,t⟩)
  have priv := bill_lower (a:=4) G K (fun a => (nb E (T \ S) a).card) gk (by
    intro a ha
    have t := out a (gk ha)
    have k := outside_count E T S a
    have m : (nb E S a).card ≤ 1 := (mem_filter.mp ha).2
    omega)
  rw [degree_switch hs] at priv
  have cnt := bill_lower K K (fun a => (nb E T a).card) (Subset.refl _) out
  rw [degree_switch hs,← sum_sdiff st] at cnt
  have c := card_sdiff_add_card_eq_card st
  have ng : G.card = 0 := by omega
  have good (a) (ha : a ∈ K) : 2 ≤ (nb E S a).card := by
    by_contra bad
    have h : a ∈ G := mem_filter.mpr ⟨ha,by omega⟩
    have := card_pos.mpr (show G.Nonempty from ⟨a,h⟩)
    omega
  let F := fun a b => a ≠ b ∧ ∃ u ∈ S, E a u ∧ E b u
  have fs : Sym F := by
    rintro a b ⟨ab,u,hu,au,bu⟩
    exact ⟨ab.symm,u,hu,bu,au⟩
  have fi : Irr F := fun _ h => h.1 rfl
  have one (a) (ha : a ∈ K) : (nb F K a).card = 1 := by
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (good a ha)
    obtain ⟨b,kb,ab,ub⟩ := pair a ha u hu
    obtain ⟨c,kc,ac,vc⟩ := pair a ha v hv
    obtain ⟨us,au⟩ := mem_nb.mp hu
    obtain ⟨vs,av⟩ := mem_nb.mp hv
    have eq := same ha kb kc ab ac (st us) (st vs) ne au av ub vc
    subst c
    apply card_eq_one.mpr
    refine ⟨b,?_⟩
    ext w
    rw [mem_singleton,mem_nb]
    constructor
    · rintro ⟨kw,aw,r,rs,ar,wr⟩
      by_cases h : r = u
      · subst r
        exact same ha kw kb aw ab (st us) (st vs) ne ar av (hs wr) vc
      exact same ha kw kb aw ab (st rs) (st us) h ar au (hs wr) ub
    rintro rfl
    exact ⟨kb,ab,u,us,au,hs ub⟩
  obtain ⟨k,p⟩ := SevenRed.handshake fs fi K
  rw [sum_const_nat one,ck] at p
  omega

#print axioms n25_no_red7
end Fan
