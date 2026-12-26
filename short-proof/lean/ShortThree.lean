import ShortLastFour

/-! Selecting an uncovered clique vertex and counting its misses in the heavy part. -/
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

theorem three_size (cl : L.card=3) : H.card=2*n+1 ∧ (X ∪ L).card=2*n := by
  have := g.size
  have := g.ct
  have := g.sides
  rw [card_union_of_disjoint g.xL]
  omega

theorem triple (cl : L.card=3) : Cross E L X 3 := by
  have sz := (g.three_size cl).2
  have hn := g.large
  apply g.cover_three Subset.rfl cl
  intro I ix s
  by_contra bad
  have sep : Sep E I (X ∪ L) := by
    intro i hi a ha
    rcases mem_union.mp ha with l|l
    · exact g.ind _ (ix hi) _ l
    exact s _ hi _ l
  have sub := Subset.trans ix (show X ⊆ X ∪ L from subset_union_left)
  apply g.toFrame.four.no_isolates sz sub (by omega) sep
  apply g.sole sz sub sep
  intro P ps cp
  have := card_le_card (show L ∩ P ⊆ L from inter_subset_left)
  exact clique_budget g.ind g.xL ps (by omega) (fun _ h => g.light_degree h) (by omega) (by omega)

theorem witness (cl : L.card=3) :
    ∃ z ∈ X, (nb E L z).card ≤ 1 ∧ Mat E ((X ∪ L).erase z) 3 := by
  obtain ⟨A,al,D,dx,_,cd,m⟩ := g.triple cl
  have := g.size
  have := g.large
  have := card_sdiff_add_card_eq_card dx
  have ex : ∃ z ∈ X \ D, (nb E L z).card ≤ 1 := by
    by_contra bad
    have c : (X \ D).card*2 ≤ L.card*3 := double_count g.sym (by
      intro z hz
      by_contra b
      exact bad ⟨z,hz,by omega⟩)
      (fun v hv => (card_le_card (nb_mono E sdiff_subset v)).trans (g.light_degree hv))
    omega
  obtain ⟨z,hz,cap⟩ := ex
  obtain ⟨zx,zd⟩ := mem_sdiff.mp hz
  refine ⟨z,zx,cap,mat_mono m ?_⟩
  intro w hw
  rcases mem_union.mp hw with h|h
  · exact mem_erase.mpr ⟨fun e => disjoint_left.mp g.xL zx (e ▸ al h),mem_union_right _ (al h)⟩
  exact mem_erase.mpr ⟨fun e => zd (e ▸ h),mem_union_left _ (dx h)⟩

theorem zdeg (hx : x ∈ X) : (nb E (X ∪ L) x).card = (nb E L x).card := by
  rw [sum_two E g.xL,sep_nb g.ind hx,card_empty,zero_add]

theorem four_pairs (cl : L.card=3) : Mat E H 4 := by
  have := g.large
  exact g.enough g.sparseH.2 (g.three_size cl).1.ge (by omega)

theorem endpoints_in_H (cl : L.card=3) (hx : x ∈ X) (cap : (nb E L x).card ≤ 1) :
    (nb E L x).card+1 ≤ (nb (co E) H x).card := by
  by_contra bad
  have d := disjoint_left.mp g.xH hx
  have a := cross_misses g.red (g.four_pairs cl) d
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (nb E L x).card by omega)
  obtain ⟨vl,xv⟩ := mem_nb.mp hv
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nb (co E) H x).card by omega)
  obtain ⟨yh,xy⟩ := mem_nb.mp hy
  have sub : H.erase y ⊆ R E x := by
    apply toR
    intro w hw
    obtain ⟨wy,wh⟩ := mem_erase.mp hw
    by_contra b
    have : 1 < (nb (co E) H x).card := one_lt_card.mpr
      ⟨w,mem_nb.mpr ⟨wh,fun e => d (e.symm ▸ wh),b⟩,y,hy,wy⟩
    omega
  have := card_erase_add_one yh
  have := (g.three_size cl).1
  have := g.large
  have := g.high_L vl
  have := nb_erase E H v y
  have p := g.toFrame.four.pivot (S:=H.erase y) (by omega) (g.sparseH.2.mono (erase_subset _ _))
    (Subset.trans (filter_subset _ _) sub)
    (fun h => disjoint_left.mp g.dis vl (mem_erase.mp h).2) xv (by omega)
  obtain ⟨i,hi⟩ := p.1
  exact p.2 i hi (mem_R.mp (sub (mem_sdiff.mp hi).1))

theorem heavy_choices (uh : u ∈ H) : 2*n ≤ (nb E (X ∪ L) u).card+4 := by
  have := g.cut.split E u
  have := g.minimum u
  have := g.sparseH.2 u uh
  omega

theorem many_misses (cl : L.card=3) (hx : x ∈ X) (m : Mat E ((X ∪ L).erase x) 3)
    (yh : y ∈ H) (miss : co E x y) :
    (nb E H y).card+1 ≤ (nb (co E) (X ∪ L) y).card := by
  let Z := X ∪ L
  let d := (nb E H y).card
  let Q := nb E Z y
  let W := nb (co E) Z y
  have c := (g.three_size cl).2
  have h := (g.three_size cl).1
  have hn := g.large
  have lo : d ≤ 3 := g.sparseH.2 y yh
  have upper : H.card ≤ 2*n+d := g.sparse_min g.sparseH.2 yh
  have yz := g.cut.flip.other yh
  have zw : x ∈ W := mem_nb.mpr ⟨mem_union_left _ hx,symblue g.sym miss⟩
  have qz : Q ⊆ Z := nb_sub _ _ _
  have ph : nb E H y ⊆ H := nb_sub _ _ _
  by_contra bad
  have b : W.card ≤ d := Nat.le_of_lt_succ (Nat.lt_of_not_ge bad)
  have loss : Z.erase x \ Q ⊆ W.erase x := by
    intro i hi
    obtain ⟨je,nq⟩ := mem_sdiff.mp hi
    obtain ⟨ix,iz⟩ := mem_erase.mp je
    exact mem_erase.mpr ⟨ix,mem_nb.mpr ⟨iz,fun e => yz (e.symm ▸ iz),
      fun e => nq (mem_nb.mpr ⟨iz,e⟩)⟩⟩
  have := card_le_card loss
  have := card_erase_add_one zw
  have ml := survive (j:=4-d) (Q:=Q) m (by change 4-d+(Z.erase x \ Q).card ≤ 3; omega)
  have sum : (4-d)+d=4 := by omega
  apply g.noR y
  rw [← sum]
  apply extend_by ml (nb_R E H y) (nb_R E Z y) (Disjoint.mono ph qz g.cut.apart.symm) le_rfl
  intro u hu
  have := g.heavy_choices (ph hu)
  have sz : Q.card+W.card = Z.card := outside_sum E yz
  have := degree_drop qz E u
  unfold Z at *
  change 2*(4-d)+d ≤ (nb E Q u).card
  omega
end Tight
end
end FanShort.Switch

