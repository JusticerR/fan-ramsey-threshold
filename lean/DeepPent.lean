import DeepPentPath

/-! A fan-free graph against a deficient matching in the complementary
    graph has a large independent set. -/
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s S T U : Finset V} {x y z : V} {m n k : ℕ}
namespace Deep

theorem stars (hs : Sym E) (hi : Irr E) (red : ¬ Has E S m)
    (big : 4*m ≤ S.card+3) (hm : 5 ≤ m) (hz : z ∈ S)
    (large : m ≤ (region E S z).card) (hx : x ∈ S \ region E S z)
    (iso : region E S x = {x}) :
    ∃ t ⊆ S, S.card + (S \ region E S z).card ≤ t.card+2*m ∧
      ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  let T := region E S z
  let W := S \ T
  have ts : T ⊆ S := reg_sub _ _ _
  have sz : W.card + T.card = S.card := card_sdiff_add_card_eq_card ts
  have wt : Disjoint W T := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have xw : x ∈ W := hx
  have xs : x ∈ S := (mem_sdiff.mp hx).1
  have all (v) (hv : v ∈ S) (vn : v ≠ x) : E x v :=
    outgoing xs hv (by rw [iso]; simpa using vn)
  have cross (v) (hv : v ∈ W) (w) (hw : w ∈ T) : E v w := by
    apply hs
    exact outgoing (ts hw) (mem_sdiff.mp hv).1
      (fun h => (mem_sdiff.mp hv).2 (close_region hs hz w hw h))
  have tn : T ⊆ nb E S x := fun w hw => mem_nb.mpr ⟨ts hw,cross x xw w hw⟩
  have wn : W.erase x ⊆ nb E S x := by
    intro v hv
    obtain ⟨vn,hv⟩ := mem_erase.mp hv
    exact mem_nb.mpr ⟨(mem_sdiff.mp hv).1,all v (mem_sdiff.mp hv).1 vn⟩
  have sp := Disjoint.mono_left (erase_subset x W) wt
  have wc := card_erase_add_one xw
  have small : (W.erase x).card < m := by
    by_contra bad
    exact red ⟨x,xs,complete_match wn tn sp (Nat.le_of_not_lt bad) large
      (fun v h => cross v (mem_erase.mp h).2)⟩
  have limit : ¬ Mat E T (m - (W.erase x).card) := by
    intro mt
    obtain ⟨P,pt,cp,mp⟩ := Witness.pack mt
    have cnt : (W.erase x).card ≤ (T \ P).card := by
      have := card_sdiff_add_card_eq_card pt
      omega
    have mate := complete_match (show W.erase x ⊆ W.erase x ∪ (T \ P) from subset_union_left)
      subset_union_right (Disjoint.mono_right sdiff_subset sp) (le_refl _) cnt
      (E:=E) (fun v hv w hw => cross v (mem_erase.mp hv).2 w (mem_sdiff.mp hw).1)
    have sep : Disjoint P (W.erase x ∪ (T \ P)) := by
      apply disjoint_left.mpr
      intro v vp h
      rcases mem_union.mp h with h|h
      · exact disjoint_left.mp sp h (pt vp)
      exact (mem_sdiff.mp h).2 vp
    have mt' := Witness.join mp mate (Subset.trans pt tn)
      (union_subset wn (Subset.trans sdiff_subset tn)) sep
    rw [Nat.add_sub_of_le small.le] at mt'
    exact red ⟨x,xs,mt'⟩
  obtain ⟨j,hj,mj,no⟩ := LocalDegree.getMax limit
  obtain ⟨t,tt,ct,mt⟩ := LocalDegree.unused mj
  refine ⟨t,Subset.trans tt ts,?_,?_⟩
  · change S.card + W.card ≤ t.card + 2*m
    omega
  intro a ha b hb ab
  have ne : a ≠ b := fun e => hi _ (e ▸ ab)
  apply no
  refine ⟨a,tt ha,b,tt hb,ne,ab,mat_mono mt ?_⟩
  intro v hv
  simp only [mem_sdiff,mem_insert,mem_singleton] at hv ⊢
  grind

theorem free_bound (hi : Irr E) (hm : 5 ≤ m) (red : ¬ Has E S m)
    (f : Free E S U k) (cu : m ≤ U.card+1) (total : 5*m ≤ S.card + U.card) :
    ∃ t ⊆ S, S.card + U.card ≤ t.card+2*m+1 ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  have up := f.upper (by omega) red
  have big : 4*m ≤ S.card+3 := by
    by_contra bad
    have cnt := card_sdiff_add_card_eq_card f.us
    have c := f.ct
    have no : ¬ Mat (co E) S (max m (k+1)) :=
      fun h => f.no (Witness.shrink (B:=S) h (by simp))
    exact red (sharp_force f.sym (by omega) (le_max_left _ _) (by omega) no)
  obtain ⟨z,hz,large⟩ := long_region f.sym (by omega) big red
  obtain ⟨x,hx,iso⟩ := f.one_single (by omega : 5 ≤ m) red (by omega) hz large
  have outside := f.out_count hz
  have sub : U \ region E S z ⊆ S \ region E S z := sdiff_subset_sdiff f.us (Subset.refl _)
  obtain ⟨t,ts,ct,cl⟩ := stars f.sym hi red big hm hz large (sub hx) iso
  have q := card_le_card sub
  exact ⟨t,ts,by omega,cl⟩

end Deep
open Deep

theorem deficient_clique (hs : Sym E) (hi : Irr E) (hm : 5 ≤ m)
    (hc : 2*n+m ≤ s.card+3) (ht : 5*m+2*n ≤ 2*s.card+2)
    (hr : ¬ Has E s m) (hb : ¬ Mat (co E) s n) :
    ∃ t ⊆ s, 2*s.card+1 ≤ t.card+2*n+2*m ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  cases n with
  | zero => exact False.elim (hb trivial)
  | succ n =>
    obtain ⟨S,ss,k,sz,no,ex⟩ := peel_down hb
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have mat := mat_mono (ex x hx) (erase_subset _ _)
    obtain ⟨U,us,cu,mt⟩ := LocalDegree.unused mat
    have card : (S \ U).card = 2*k := by rw [card_sdiff_of_subset us]; omega
    have f : Free E S U k := ⟨hs,us,card,mt,no,ex⟩
    have sub := card_le_card ss
    obtain ⟨t,ts,c,cl⟩ := free_bound hi hm (fun h => hr (has_mono h ss)) f (by omega) (by omega)
    exact ⟨t,Subset.trans ts ss,by omega,cl⟩

theorem third_rigid (hs : Sym E) (hi : Irr E) (hm : 5 ≤ m) (hn : 2*m ≤ n)
    (hc : s.card = 2*n+m-3) (hr : ¬ Has E s m) (hb : ¬ Mat (co E) s n) :
    ∃ t ⊆ s, 2*n-5 ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ E a b := by
  obtain ⟨t,ts,c,cl⟩ := deficient_clique hs hi hm (by omega) (by omega) hr hb
  exact ⟨t,ts,by omega,cl⟩

#print axioms deficient_clique
#print axioms third_rigid
end Fan
