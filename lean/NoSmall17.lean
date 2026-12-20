import SmallLeaf
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s Y Z : Finset V} {y z : V}
open Witness
namespace Small17

theorem charge (hs : Sym E) (hi : Irr E) (size : s.card = 33)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 8)
    (dg : ∀ x ∈ s, 15 ≤ (nb E s x).card)
    (ys : Y ⊆ s) (cy : Y.card = 17) (low : ∀ y ∈ Y, (nb E Y y).card < 4)
    (pos : ∀ v ∈ Y, 1 ≤ (nb E Y v).card) : ¬ Mat E Y 6 := by
  intro mat
  let Z := s \ Y
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint Y Z := disjoint_left.mpr (fun _ h hz => (mem_sdiff.mp hz).2 h)
  have cz : Z.card = 16 := by unfold Z; rw [card_sdiff_of_subset ys]; omega
  have bound (y) (hy : y ∈ Y) : (nb (co E) Z y).card ≤ (nb E Y y).card + 1 := by
    have l := loss (E:=E) (disjoint_left.mp sep hy)
    have g := dg y (ys hy)
    have k := outside_count E s Y y
    unfold Z at *
    omega
  have ne7 : ¬ Mat E Y 7 := by
    intro m7
    have q := basic_cost (k:=3) (b:=4) hs ys zs sep red
      (fun y hy => by have := low y hy; have := bound y hy; omega) m7
    omega
  obtain ⟨U,uy,cu,mu⟩ := LocalDegree.unused mat
  have inc := exposed_incidence_bound hs hi (by decide : 4 ≤ 4) low uy mu ne7
  rw [degree_switch hs Y U] at inc
  obtain ⟨a,au,da⟩ : ∃ a ∈ U, (nb E Y a).card ≤ 2 := by
    by_contra bad
    have p : U.card*3 ≤ ∑ u ∈ U, (nb E Y u).card := by
      rw [← sum_const_nat (s:=U) (f:=fun _ => 3) (m:=3) (by intros; rfl)]
      exact sum_le_sum fun u hu => Nat.lt_of_not_ge fun h => bad ⟨u,hu,h⟩
    omega
  obtain ⟨b,bh⟩ := card_pos.mp (pos a (uy au))
  obtain ⟨by',ab⟩ := mem_nb.mp bh
  have ne : a ≠ b := fun h => hi _ (h ▸ ab)
  have r5 : Mat E (Y \ {a,b}) 5 := by
    apply shrink mu
    have sub : (Y \ U) \ (Y \ {a,b}) ⊆ ({b} : Finset V) := by
      intro v hv
      simp only [mem_sdiff,mem_insert,mem_singleton] at hv ⊢
      grind
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨D,dt,dc,dm⟩ := pack r5
  let T := insert a (insert b D)
  have ty : T ⊆ Y := insert_subset (uy au) (insert_subset by' (Subset.trans dt sdiff_subset))
  have ct : T.card ≤ 12 := by
    have := card_insert_le a (insert b D)
    have := card_insert_le b D
    unfold T; omega
  have at' : a ∈ T := mem_insert_self _ _
  have tm : Mat E T 6 := by
    refine ⟨a,at',b,mem_insert_of_mem (mem_insert_self _ _),ne,ab,mat_mono dm ?_⟩
    intro x hx
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hx),(mem_sdiff.mp (dt hx)).2⟩
  have row : Z.card*3 ≤ ∑ z ∈ Z, (nb (co E) T z).card := by
    rw [← sum_const_nat (s:=Z) (f:=fun _ => 3) (m:=3) (by intros; rfl)]
    apply sum_le_sum
    intro z hz
    have r := basic_need ys zs sep hz red ty tm
    omega
  have symc : Sym (co E) := fun _ _ h => ⟨h.1.symm,fun e => h.2 (hs e)⟩
  rw [degree_switch symc Z T,← add_sum_erase T _ at'] at row
  have col : (∑ y ∈ T.erase a, (nb (co E) Z y).card) ≤ (T.erase a).card * 4 := by
    rw [← sum_const_nat (s:=T.erase a) (f:=fun _ => 4) (m:=4) (by intros; rfl)]
    apply sum_le_sum
    intro y hy
    have h := ty (mem_erase.mp hy).2
    have := low y h
    have := bound y h
    omega
  have := bound a (uy au)
  have := card_erase_add_one at'
  omega

end Small17

theorem no_small17 (hs : Sym E) (hi : Irr E) (size : s.card = 33)
    (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 8)
    (dg : ∀ x ∈ s, 15 ≤ (nb E s x).card)
    (ys : Y ⊆ s) (cy : Y.card = 17) (low : ∀ y ∈ Y, (nb E Y y).card < 4) : False := by
  let Z := s \ Y
  have zs : Z ⊆ s := sdiff_subset
  have sep : Disjoint Y Z := disjoint_left.mpr (fun _ h hz => (mem_sdiff.mp hz).2 h)
  have cz : Z.card = 16 := by unfold Z; rw [card_sdiff_of_subset ys]; omega
  have pos (y) (hy : y ∈ Y) : 1 ≤ (nb E Y y).card := by
    by_contra bad
    exact blue (finish_blue_general hs hi (by decide : 2 ≤ 4) (by decide) ys (by omega)
      low ⟨y,hy,by omega⟩)
  have no := Small17.charge hs hi size red blue dg ys cy low pos
  obtain ⟨k,hk,mk,nu⟩ := LocalDegree.getMax no
  obtain ⟨U,uy,cu,mu⟩ := LocalDegree.unused mk
  have inc := exposed_incidence_bound hs hi (by decide : 4 ≤ 4) low uy mu nu
  rw [degree_switch hs Y U] at inc
  let L := U.filter (fun v => (nb E Y v).card = 1)
  have ly : L ⊆ Y := Subset.trans (filter_subset _ _) uy
  have cl : 4 ≤ L.card := by
    have q : U.card * 2 ≤ ∑ v ∈ U,
        ((nb E Y v).card + if (nb E Y v).card = 1 then 1 else 0) := by
      rw [← sum_const_nat (s:=U) (f:=fun _ => 2) (m:=2) (by intros; rfl)]
      apply sum_le_sum
      intro v hv
      have := pos v (uy hv)
      split <;> omega
    rw [sum_add_distrib,sum_ind U (fun v => (nb E Y v).card=1)] at q
    unfold L
    omega
  have all (y) (hy : y ∈ L) (z) (hz : z ∈ Z) : E y z :=
    Small17.leaf hs hi red blue ys cy low pos (ly hy) (mem_filter.mp hy).2 hz
  have dz (z) (hz : z ∈ Z) : (nb E Z z).card < 4 := by
    by_contra bad
    apply red
    refine ⟨z,zs hz,across (P:=L) (Q:=nb E Z z) ?_ (nb_mono E zs z)
      (Disjoint.mono ly (nb_sub _ _ _) sep) cl ?_⟩
    · intro y hy
      exact mem_nb.mpr ⟨ys (ly hy),hs (all y hy z hz)⟩
    intro y hy
    refine le_trans (Nat.le_of_not_lt bad) (card_le_card ?_)
    intro x hx
    exact mem_nb.mpr ⟨hx,all y hy x (mem_nb.mp hx).1⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < L.card by omega)
  have nm : ¬ Mat E Z (2+1) := by
    intro m3
    apply red
    have many (w) (hw : w ∈ Y) : 2*4 ≤ (nb E Z y ∩ nb E Z w).card+1 := by
      have l := low w hw
      have b := dg w (ys hw)
      have c := outside_count E s Y w
      have f : nb E Z w ⊆ nb E Z y ∩ nb E Z w := fun _ h =>
        mem_inter.mpr ⟨mem_nb.mpr ⟨(mem_nb.mp h).1,all y hy _ (mem_nb.mp h).1⟩,h⟩
      have := card_le_card f
      unfold Z at *
      omega
    have dy := (mem_filter.mp hy).2
    apply lift_red zs ys sep.symm (ly hy) (by omega) many
    rw [dy]
    exact mat_mono m3 (fun x hx => mem_nb.mpr ⟨hx,all y hy x hx⟩)
  have act := active_bound (d:=3) hs hi nm (fun z hz => Nat.le_of_lt_succ (dz z hz))
  have sA : active E Z ⊆ Z := fun _ h => (mem_active.mp h).1
  apply EightFloor.near16 hs hi size red blue zs cz (fun z hz => by have := dz z hz; omega)
    (I:=Z \ active E Z) sdiff_subset (by rw [card_sdiff_of_subset sA]; omega)
  intro u hu v hv e
  exact (mem_sdiff.mp hu).2 (mem_active.mpr ⟨(mem_sdiff.mp hu).1,
    card_pos.mpr ⟨v,mem_nb.mpr ⟨hv,e⟩⟩⟩)

#print axioms no_small17
end Fan
