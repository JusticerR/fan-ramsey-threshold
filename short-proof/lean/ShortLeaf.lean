import ShortFrame

/-! Removing a compulsory leaf and its neighbour creates no new isolate. -/
namespace FanShort.Switch
open Fan Finset FanRevision FanRevision.Exchange
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {S T U P Q A W C J : Finset V} {x y z r v l : V} {a n k j : ℕ}

variable {X Y Z D I L H M : Finset V} {m s d : ℕ} {u v w i : V}


def Must (E : V → V → Prop) (S : Finset V) (k : ℕ) (u : V) :=
  ¬ Mat E (S.erase u) k

theorem present (m : Mat E P k) (p : P ⊆ S) (f : Must E S k x) : x ∈ P := by
  by_contra bad
  apply f
  exact mat_mono m (fun v hv => mem_erase.mpr ⟨fun a => bad (a ▸ hv),p hv⟩)

theorem drop_one (m : Mat E S (k+1)) (v : V) : Mat E (S.erase v) k := by
  apply survive m
  have d : S \ S.erase v ⊆ {v} := by
    intro y hy
    simp only [mem_erase,mem_sdiff,mem_singleton] at hy ⊢
    grind
  have := card_le_card d
  rw [card_singleton] at this
  omega

theorem discard_pair (ys : y ∈ S) (xy : E x y)
    (leaf : (nb E S x).card ≤ 1) : active E (S.erase y) ⊆ S \ {x,y} := by
  intro u hu
  obtain ⟨uy',a⟩ := mem_active.mp hu
  obtain ⟨uy,us⟩ := mem_erase.mp uy'
  have ux : u ≠ x := by
    intro eq
    subst u
    obtain ⟨v,vx⟩ := card_pos.mp a
    obtain ⟨vy',xv⟩ := mem_nb.mp vx
    obtain ⟨vy,vs⟩ := mem_erase.mp vy'
    have : 1 < (nb E S x).card := one_lt_card.mpr ⟨v,mem_nb.mpr ⟨vs,xv⟩,y,mem_nb.mpr ⟨ys,xy⟩,vy⟩
    omega
  exact mem_sdiff.mpr ⟨us,by simp [ux,uy]⟩

theorem remove_leaf (hs : Sym E) (hi : Irr E) (act : active E S = S)
    (m : Mat E S (k+1)) (xs : x ∈ S) (forced : Must E S (k+1) x)
    (leaf : (nb E S x).card ≤ 1) :
    ∃ T ⊆ S, T.card+2 = S.card ∧ active E T = T ∧ Mat E T k ∧ ¬ Mat E T (k+1) ∧
      ∀ v ∈ T, Must E S (k+1) v → Must E T k v := by
  have pos := (mem_active.mp (show x ∈ active E S from act.symm ▸ xs)).2
  obtain ⟨y,hy⟩ := card_pos.mp pos
  obtain ⟨ys,xy⟩ := mem_nb.mp hy
  have d : x ≠ y := fun t => hi y (t ▸ xy)
  let T := S \ {x,y}
  have ts : T ⊆ S := sdiff_subset
  have xn : x ∉ T := by simp [T]
  have yn : y ∉ T := by simp [T]
  have tm : Mat E T k := mat_mono (active_mat hs (drop_one m y) Subset.rfl)
    (discard_pair ys xy leaf)
  refine ⟨T,ts,?_,?_,tm,fun z => xn (present z ts forced),?_⟩
  · have c := card_sdiff_add_card_eq_card (insert_subset xs (singleton_subset_iff.mpr ys))
    rw [card_insert_of_notMem (by simp [d]),card_singleton] at c
    exact c
  · apply Subset.antisymm (filter_subset _ _)
    intro u ut
    by_contra bad
    have ua := mem_active.mp (show u ∈ active E S from act.symm ▸ ts ut)
    obtain ⟨v,hv⟩ := card_pos.mp ua.2
    obtain ⟨vs,uv⟩ := mem_nb.mp hv
    have no : v ∉ T := fun vt => sep_of_not_active ut bad _ vt uv
    have ux : u ≠ x := fun q => xn (q ▸ ut)
    have uy : u ≠ y := fun q => yn (q ▸ ut)
    have vx : v ≠ x := by
      intro q
      subst v
      have : 1 < (nb E S x).card := one_lt_card.mpr
        ⟨u,mem_nb.mpr ⟨ts ut,hs uv⟩,y,mem_nb.mpr ⟨ys,xy⟩,uy⟩
      omega
    have vy : v=y := Classical.byContradiction fun ne => no (mem_sdiff.mpr ⟨vs,by simp [vx,ne]⟩)
    subst v
    apply forced
    refine ⟨u,mem_erase.mpr ⟨ux,ts ut⟩,y,mem_erase.mpr ⟨d.symm,ys⟩,uy,uv,
      mat_mono (active_mat hs tm Subset.rfl) ?_⟩
    intro w hw
    have wt := (mem_active.mp hw).1
    have wx : w ≠ x := fun q => xn (q ▸ wt)
    have wy : w ≠ y := fun q => yn (q ▸ wt)
    have wu : w ≠ u := fun q => bad (q ▸ hw)
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨wx,ts wt⟩,by simp [wu,wy]⟩
  intro v vt f w
  apply f
  have vx : v ≠ x := fun q => xn (q ▸ vt)
  have vy : v ≠ y := fun q => yn (q ▸ vt)
  refine ⟨x,mem_erase.mpr ⟨vx.symm,xs⟩,y,mem_erase.mpr ⟨vy.symm,ys⟩,d,xy,mat_mono w ?_⟩
  intro u hu
  obtain ⟨uv,ut⟩ := mem_erase.mp hu
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨uv,ts ut⟩,(mem_sdiff.mp ut).2⟩

theorem no_four_leaves (hs : Sym E) (hi : Irr E) (act : active E S = S)
    (lo : Low E S 3) (big : 13 ≤ S.card) (m : Mat E S 4)
    (sub : P ⊆ S) (pc : 4 ≤ P.card) (leaf : ∀ u ∈ P, (nb E S u).card ≤ 1)
    (forced : ∀ u ∈ P, Must E S 4 u) : False := by
  obtain ⟨x,xp⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨T,ts,ct,a,t,_,f⟩ := remove_leaf (k:=3) hs hi act m (sub xp) (forced x xp) (leaf x xp)
  have := inter_est sub ts
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (P ∩ T).card by omega)
  obtain ⟨yp,yt⟩ := mem_inter.mp hy
  obtain ⟨U,ut,cu,b,_,no,_⟩ := remove_leaf (k:=2) hs hi a t yt
    (f y yt (forced y yp)) ((card_le_card (nb_mono E ts y)).trans (leaf y yp))
  have bound := active_bound (m:=2) hs hi no (lo.mono (Subset.trans ut ts))
  rw [b] at bound
  omega

end
end FanShort.Switch

