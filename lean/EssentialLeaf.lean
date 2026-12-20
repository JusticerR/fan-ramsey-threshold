import NearSix
import CorePeel
namespace Fan
open Finset
open scoped Classical
open Witness
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
  {s Y Z A B I H T U R : Finset V} {a b c d z v : V}
namespace LastLeaf

theorem unique (hy : (nb E Y a).card = 1) (u : b ∈ Y) (v : c ∈ Y)
    (e : E a b) (f : E a c) : b = c := by
  by_contra ne
  have h := one_lt_card.mpr (show ∃ x ∈ nb E Y a, ∃ y ∈ nb E Y a, x ≠ y from
    ⟨b,mem_nb.mpr ⟨u,e⟩,c,mem_nb.mpr ⟨v,f⟩,ne⟩)
  omega

theorem essential (hs : Sym E) (red : ¬ Has E s 4) (blue : ¬ Has (co E) s 6)
    (ys : Y ⊆ s) (cy : Y.card = 13) (low : ∀ v ∈ Y, (nb E Y v).card < 4)
    {y : V} (hy : y ∈ Y) (dy : (nb E Y y).card = 1) (hz : z ∈ s \ Y)
    (bad : ¬ E y z) (others : ∀ v ∈ Y, ¬ E v z → (nb E Y v).card = 1)
    (ty : T ⊆ Y) (mt : Mat E T 4) : y ∈ T := by
  have hzy : z ≠ y := fun h => (mem_sdiff.mp hz).2 (h ▸ hy)
  have miss : co E y z := ⟨hzy.symm,bad⟩
  let B := nb (co E) Y z
  have bs : B ⊆ Y := nb_sub _ _ _
  have inside : B.erase y ⊆ nb E Y y := by
    intro b hb
    obtain ⟨ne,bb⟩ := mem_erase.mp hb
    have by' := bs bb
    refine mem_nb.mpr ⟨by',?_⟩
    by_contra no
    let R := (Y.erase y) \ nb E Y y
    have cr : 2*5 ≤ (R.erase b).card := by
      have c1 := card_erase_add_one hy
      have c2 := le_card_sdiff (nb E Y y) (Y.erase y)
      have br : b ∈ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,by'⟩,fun h => no (mem_nb.mp h).2⟩
      have c3 := card_erase_add_one br
      unfold R at *
      omega
    have rt : R.erase b ⊆ Y := fun _ h => (mem_erase.mp (mem_sdiff.mp (mem_erase.mp h).2).1).2
    have mr := blue_match_general (E:=E) (by decide : 4 ≤ 5) cr (fun x hx =>
      lt_of_le_of_lt (card_le_card (nb_mono E rt x)) (low x (rt hx)))
    apply blue
    refine ⟨y,ys hy,z,mem_nb.mpr ⟨(mem_sdiff.mp hz).1,miss⟩,
      b,mem_nb.mpr ⟨ys by',ne.symm,no⟩,(mem_nb.mp bb).2.1,(mem_nb.mp bb).2,mat_mono mr ?_⟩
    intro x hx
    have xy := rt hx
    have xs := ys xy
    have nz : x ≠ z := fun h => (mem_sdiff.mp hz).2 (h ▸ xy)
    simp only [R,mem_erase,mem_sdiff,mem_nb,mem_insert,mem_singleton,co] at hx ⊢
    grind

  obtain ⟨P,pt,cp,mp⟩ := pack mt
  have py := Subset.trans pt ty
  by_contra nt
  have q : ¬ P ⊆ nb E s z := fun f => red ⟨z,(mem_sdiff.mp hz).1,mat_mono mp f⟩
  obtain ⟨x,hx,off⟩ := not_subset.mp q
  have xn : ¬ E z x := fun e => off (mem_nb.mpr ⟨ys (py hx),e⟩)
  have nz : x ≠ y := fun e => nt (e ▸ pt hx)
  have zy : z ≠ x := fun e => (mem_sdiff.mp hz).2 (e.symm ▸ py hx)
  have xb : x ∈ B := mem_nb.mpr ⟨py hx,zy,xn⟩
  have yx := (mem_nb.mp (inside (mem_erase.mpr ⟨nz,xb⟩))).2
  have dx := others x (py hx) (fun e => xn (hs e))
  obtain ⟨w,hw,_,xw,_⟩ := Core.peel (k:=3) hs cp mp hx
  exact nt ((unique dx (py hw) hy xw (hs yx)) ▸ pt hw)

set_option maxHeartbeats 1500000 in
theorem two_essential (hs : Sym E) (hi : Irr E)
    (cy : Y.card = 13) (low : ∀ v ∈ Y, (nb E Y v).card < 4)
    (pos : ∀ v ∈ Y, 1 ≤ (nb E Y v).card)
    (hy : H ⊆ Y) (hc : 3 ≤ H.card)
    (leaves : ∀ a ∈ H, (nb E Y a).card = 1)
    (forced : ∀ {T : Finset V}, T ⊆ Y → Mat E T 4 → H ⊆ T)
    (match4 : Mat E Y 4) : False := by
  obtain ⟨T,ty,ct,mt⟩ := pack match4
  have ht := forced ty mt
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨b,hb,ab,eab,m3⟩ := Core.peel (k:=3) hs ct mt (ht ha)
  have first : ({a,b} : Finset V) ⊆ T := insert_subset (ht ha) (singleton_subset_iff.mpr hb)
  have g : ({a,b} : Finset V).card = 2 := by simp [ab]
  have c3 : (T \ {a,b}).card = 6 := by rw [card_sdiff_of_subset first,g]; omega
  obtain ⟨c,hc',nc⟩ := exists_mem_notMem_of_card_lt_card (show ({a,b} : Finset V).card < H.card by omega)
  have q : c ∈ T \ {a,b} := mem_sdiff.mpr ⟨ht hc',nc⟩
  obtain ⟨d,hd,cd,ecd,m2⟩ := Core.peel (k:=2) hs c3 m3 q
  have second : ({c,d} : Finset V) ⊆ T \ {a,b} := insert_subset q (singleton_subset_iff.mpr hd)
  let D := ({a,b,c,d} : Finset V)
  let R := Y \ D
  have ry : R ⊆ Y := sdiff_subset
  have cr : 9 ≤ R.card := by
    have k : D.card ≤ 4 := card_le_four
    have u := le_card_sdiff D Y
    unfold R
    omega
  have no : ¬ Mat E R (2+1) := by
    intro r3
    have sub : insert a (insert b R) ⊆ Y := insert_subset (hy ha) (insert_subset (ty hb) ry)
    have k := forced sub (show Mat E (insert a (insert b R)) 4 from
      ⟨a,by simp,b,by simp,ab,eab,mat_mono r3 (by
        intro w hw
        simp only [R,D,mem_sdiff,mem_insert,mem_singleton] at hw ⊢
        grind)⟩) hc'
    simp only [R,D,mem_sdiff,mem_insert,mem_singleton] at nc k
    grind
  have bound := active_bound (d:=3) hs hi no (fun v hv =>
    le_trans (card_le_card (nb_mono E ry v)) (Nat.le_of_lt_succ (low v (ry hv))))
  obtain ⟨v,hv,off⟩ := exists_mem_notMem_of_card_lt_card (show (active E R).card < R.card by omega)
  have iso (w) (hw : w ∈ R) (e : E v w) : False :=
    off (mem_active.mpr ⟨hv,card_pos.mpr ⟨w,mem_nb.mpr ⟨hw,e⟩⟩⟩)
  have mr : Mat E R 2 := mat_mono m2 (by
    intro w hw
    have wy := ty (mem_sdiff.mp (mem_sdiff.mp hw).1).1
    simp only [R,D,mem_sdiff,mem_insert,mem_singleton] at hw ⊢
    grind)
  obtain ⟨P,pr,cp,mp⟩ := pack mr
  have vp : v ∉ P := by
    intro k
    obtain ⟨u,hu,_,e,_⟩ := Core.peel (k:=1) hs cp mp k
    exact iso _ (pr hu) e
  have vy := ry hv
  have vn := (mem_sdiff.mp hv).2
  have dy := ty (mem_sdiff.mp hd).1
  have bn := (mem_sdiff.mp hd).2
  have ay := hy ha
  have by' := ty hb
  have cy' := hy hc'
  have free (w) (hw : w ∈ P) : w ∉ D ∧ w ≠ v :=
    ⟨(mem_sdiff.mp (pr hw)).2,fun e => vp (e ▸ hw)⟩
  obtain ⟨w,hw⟩ := card_pos.mp (pos v vy)
  obtain ⟨wy,ev⟩ := mem_nb.mp hw
  have wd : w ∈ D := Classical.byContradiction fun h => iso w (mem_sdiff.mpr ⟨wy,h⟩) ev
  have py := Subset.trans pr ry
  have vn' : v ≠ w := by rintro rfl; exact hi _ ev
  simp only [D,mem_insert,mem_singleton] at wd vn nc bn free
  rcases wd with wa|wb|wc|wd'
  · subst w
    have eq := unique (leaves _ ha) vy by' (hs ev) eab
    grind
  · subst w
    have mk : Mat E (Y.erase a) 4 := by
      refine ⟨v,?_,b,?_,vn',ev,c,?_,d,?_,cd,ecd,mat_mono mp ?_⟩
      all_goals try (intro u hu; have := free u hu; have := py hu)
      all_goals simp only [mem_erase,mem_sdiff,mem_insert,mem_singleton] <;> grind
    exact notMem_erase _ _ (forced (erase_subset _ _) mk ha)
  · subst w
    have eq := unique (leaves _ hc') vy dy (hs ev) ecd
    grind
  · subst w
    have mk : Mat E (Y.erase c) 4 := by
      refine ⟨v,?_,d,?_,vn',ev,a,?_,b,?_,ab,eab,mat_mono mp ?_⟩
      all_goals try (intro u hu; have := free u hu; have := py hu)
      all_goals simp only [mem_erase,mem_sdiff,mem_insert,mem_singleton] <;> grind
    exact notMem_erase _ _ (forced (erase_subset _ _) mk hc')

#print axioms two_essential
end LastLeaf
end Fan
