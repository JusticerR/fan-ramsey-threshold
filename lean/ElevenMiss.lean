import MaxFourBlue
import N25NoRed7

/-!
A missing blue four-matching on eight of the vertices forces every
active vertex into the eight and forces a red clique of order five.
-/
namespace Fan
open Finset Witness
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Z T I : Finset V} {i y v : V}

namespace Eleven

theorem obstruction (hs : Sym E) (hi : Irr E)
    (tz : T ⊆ Z) (ct : 8 ≤ T.card)
    (low : ∀ z ∈ Z, (nb E Z z).card ≤ 4) (nm : ¬ Mat E Z 3)
    (no : ¬ Mat (co E) T 4) :
    (active E Z).card = 5 ∧ active E Z ⊆ T ∧
    ∀ a ∈ active E Z, ∀ b ∈ active E Z, a ≠ b → E a b := by
  let K := active E Z
  have cap : K.card ≤ 5 := by
    by_contra bad
    exact no (MaxFour.blue_four hs hi tz ct (by unfold K at bad; omega) low nm)
  have big : ∃ x ∈ T, 4 ≤ (nb E T x).card := by
    by_contra! bad
    exact no (blue_match_general (by decide : 4 ≤ 4) ct bad)
  obtain ⟨x,xt,dx⟩ := big
  have xz := tz xt
  have sub : insert x (nb E T x) ⊆ K := by
    refine insert_subset (mem_active.mpr ⟨xz,lt_of_lt_of_le (by omega : 0 < (nb E T x).card)
      (card_le_card (nb_mono E tz x))⟩) ?_
    intro a ha
    obtain ⟨at',xa⟩ := mem_nb.mp ha
    exact mem_active.mpr ⟨tz at',card_pos.mpr ⟨x,mem_nb.mpr ⟨xz,hs xa⟩⟩⟩
  have cc : 5 ≤ (insert x (nb E T x)).card := by
    rw [card_insert_of_notMem (show x ∉ nb E T x from fun h => hi x (mem_nb.mp h).2)]
    omega
  have ck : K.card = 5 := by have := card_le_card sub; omega
  have kt : K ⊆ T := by
    rw [← eq_of_subset_of_card_le sub (by omega)]
    exact insert_subset xt (nb_sub _ _ _)
  refine ⟨ck,kt,?_⟩
  intro a ha b hb ne
  by_contra bad
  let P := K \ {a,b}
  let Q := T \ K
  have cp : 3 ≤ P.card := by
    have := le_card_sdiff ({a,b} : Finset V) K
    have : ({a,b} : Finset V).card ≤ 2 := card_le_two
    unfold P
    omega
  have cq : 3 ≤ Q.card := by
    have := le_card_sdiff K T
    unfold Q
    omega
  have ps : P ⊆ T \ {a,b} := sdiff_subset_sdiff kt (Subset.refl _)
  have qs : Q ⊆ T \ {a,b} := sdiff_subset_sdiff (Subset.refl _)
    (insert_subset ha (singleton_subset_iff.mpr hb))
  have sep : Disjoint P Q := disjoint_left.mpr
    (fun _ p q => (mem_sdiff.mp q).2 (mem_sdiff.mp p).1)
  apply no
  refine ⟨a,kt ha,b,kt hb,ne,⟨ne,bad⟩,across ps qs sep cp ?_⟩
  intro r hr
  apply le_trans cq
  apply card_le_card
  intro u hu
  have rz := tz (kt (mem_sdiff.mp hr).1)
  have uz := tz (mem_sdiff.mp hu).1
  exact mem_nb.mpr ⟨hu,fun e => disjoint_left.mp sep hr (e.symm ▸ hu),
    fun e => (mem_sdiff.mp hu).2
      (mem_active.mpr ⟨uz,card_pos.mpr ⟨r,mem_nb.mpr ⟨rz,hs e⟩⟩⟩)⟩

theorem extend_clique (hs : Sym E)
    (cl : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → E a b) (link : ∀ a ∈ T, E y a) :
    ∀ a ∈ insert y T, ∀ b ∈ insert y T, a ≠ b → E a b := by
  intro a ha b hb ne
  rcases mem_insert.mp ha with ay|at'
  · rcases mem_insert.mp hb with by'|bt
    · exact False.elim (ne (ay.trans by'.symm))
    · exact ay.symm ▸ link b bt
  · rcases mem_insert.mp hb with by'|bt
    · exact hs (by'.symm ▸ link a at')
    · exact cl a at' b bt ne

end Eleven

theorem eleven_single (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card)
    (zs : Z ⊆ s) (cz : Z.card = 11)
    (low : ∀ z ∈ Z, (nb E Z z).card ≤ 4)
    (nm : ¬ Mat E Z 3)
    (hy : y ∈ s \ Z) (hv : v ∈ s \ Z) (ne : y ≠ v)
    (iz : i ∈ Z) (iso : ∀ z ∈ Z, ¬ E i z)
    (yi : ¬ E y i) (vi : ¬ E v i) (dy : (nb E Z y).card ≤ 8) :
    10 ≤ (nb E Z v).card := by
  by_contra bad
  obtain ⟨ys,yz⟩ := mem_sdiff.mp hy
  obtain ⟨vs,vz⟩ := mem_sdiff.mp hv
  let R := Z.erase i
  have rz : R ⊆ Z := erase_subset _ _
  have cr : R.card = 10 := by unfold R; rw [card_erase_of_mem iz,cz]
  have nr : R ⊆ nb (co E) s i := by
    intro j jh
    obtain ⟨ji,jz⟩ := mem_erase.mp jh
    exact mem_nb.mpr ⟨zs jz,ji.symm,iso j jz⟩
  have yn : y ∈ nb (co E) s i :=
    mem_nb.mpr ⟨ys,fun e => yz (e ▸ iz),fun e => yi (hs e)⟩
  have vn : v ∈ nb (co E) s i :=
    mem_nb.mpr ⟨vs,fun e => vz (e ▸ iz),fun e => vi (hs e)⟩
  have yr : y ∉ R := fun h => yz (rz h)
  have vr : v ∉ R := fun h => vz (rz h)
  have yv : E y v := by
    by_contra e
    have d (u) (hu : u ∈ R) : (nb E R u).card < 5 :=
      Nat.lt_succ_of_le (le_trans (card_le_card (nb_mono E rz u)) (low _ (rz hu)))
    apply blue
    refine ⟨i,zs iz,y,yn,v,vn,ne,⟨ne,e⟩,mat_mono
      (blue_match_general (by decide : 5 ≤ 5) (by omega : 2*5 ≤ R.card) d) ?_⟩
    intro j jh
    refine mem_sdiff.mpr ⟨nr jh,?_⟩
    simp only [mem_insert,mem_singleton]; grind
  let P := nb (co E) R y
  let W := nb (co E) R v
  let K := active E Z
  have pr : P ⊆ R := nb_sub _ _ _
  have wr : W ⊆ R := nb_sub _ _ _
  have cp : 2 ≤ P.card := by
    have c := loss (E:=E) yr
    have d := card_le_card (nb_mono E rz y)
    unfold P
    omega
  have cw : 1 ≤ W.card := by
    have c := loss (E:=E) vr
    have d := card_le_card (nb_mono E rz v)
    unfold W
    omega
  have force (a) (pa : a ∈ P) (b) (wb : b ∈ W) (ab : a ≠ b) :
      K.card = 5 ∧ K ⊆ R \ {a,b} ∧ ∀ j ∈ K, ∀ k ∈ K, j ≠ k → E j k := by
    have ct : 8 ≤ (R \ {a,b}).card := by
      have t := le_card_sdiff ({a,b} : Finset V) R
      have b : ({a,b} : Finset V).card ≤ 2 := card_le_two
      omega
    apply Eleven.obstruction hs hi (Subset.trans sdiff_subset rz) ct low nm
    intro m
    have ar := pr pa
    have br := wr wb
    have bn := nr br
    have ya := (mem_nb.mp pa).2
    have vb := (mem_nb.mp wb).2
    apply blue
    refine ⟨i,zs iz,y,yn,a,nr ar,ya.1,ya,v,?_,b,?_,vb.1,vb,mat_mono m ?_⟩
    · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    · intro j jh
      have jr := (mem_sdiff.mp jh).1
      have jn := nr jr
      simp only [mem_sdiff,mem_insert,mem_singleton] at jh ⊢
      grind
  have avoid (b) (wb : b ∈ W) : b ∉ K := by
    obtain ⟨a,pa,ab⟩ := exists_mem_notMem_of_card_lt_card
      (show ({b} : Finset V).card < P.card by rw [card_singleton]; omega)
    have h := (force a pa b wb (by simpa using ab)).2.1
    intro bk
    exact (mem_sdiff.mp (h bk)).2 (by simp)
  obtain ⟨b,wb⟩ := card_pos.mp cw
  obtain ⟨a,pa,ab⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b} : Finset V).card < P.card by rw [card_singleton]; omega)
  obtain ⟨ck,kt,cl⟩ := force a pa b wb (by simpa using ab)
  have kr : K ⊆ R := Subset.trans kt sdiff_subset
  have vk (j) (jh : j ∈ K) : E v j := by
    by_contra no
    exact avoid j (mem_nb.mpr ⟨kr jh,by grind,no⟩) jh
  have yk (j) (jh : j ∈ K) : E y j := by
    by_contra no
    have jr := kr jh
    have jp : j ∈ P := mem_nb.mpr ⟨jr,by grind,no⟩
    have jb : j ≠ b := fun e => avoid b wb (e ▸ jh)
    have t := (force j jp b wb jb).2.1
    exact (mem_sdiff.mp (t jh)).2 (by simp)
  have link (j) (hj : j ∈ insert v K) : E y j := by
    rcases mem_insert.mp hj with rfl|h
    · exact yv
    · exact yk j h
  have kz := Subset.trans kr rz
  have ks := Subset.trans kz zs
  apply n25_no_red7 hs hi size red dg (insert_subset ys (insert_subset vs ks)) _
    (Eleven.extend_clique hs (Eleven.extend_clique hs cl vk) link)
  rw [card_insert_of_notMem (by simp [ne,show y ∉ K from fun h => yz (kz h)]),
    card_insert_of_notMem (show v ∉ K from fun h => vz (kz h)),ck]

theorem eleven_miss (hs : Sym E) (hi : Irr E) (size : s.card = 25)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (dg : ∀ x ∈ s, 11 ≤ (nb E s x).card)
    (zs : Z ⊆ s) (cz : Z.card = 11)
    (low : ∀ z ∈ Z, (nb E Z z).card ≤ 4)
    (iz : I ⊆ Z) (_ci : 5 ≤ I.card) (iso : ∀ i ∈ I, ∀ z ∈ Z, ¬ E i z)
    (nm : ¬ Mat E Z 3) (hy : y ∈ s \ Z) (hv : v ∈ s \ Z) (ne : y ≠ v)
    (ii : i ∈ I) (yi : ¬ E y i) (vi : ¬ E v i) (dy : (nb E Z y).card ≤ 8) :
    10 ≤ (nb E Z v).card :=
  eleven_single hs hi size red blue dg zs cz low nm hy hv ne (iz ii) (iso i ii) yi vi dy

#print axioms eleven_miss
end Fan
