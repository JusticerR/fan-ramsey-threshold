import Witness
import Balanced12

/-! A matching argument for links. After peeling essential vertices,
two vertices have at most 2r+1 neighbours in total, where r is the
remaining matching number. -/
namespace Fan.Core
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop}
variable {s t A T : Finset V} {x y z : V} {k : ℕ}

theorem peel (hs : Sym E) (ct : T.card = 2*(k+1)) (mt : Mat E T (k+1)) (h : x ∈ T) :
    ∃ y ∈ T, x ≠ y ∧ E x y ∧ Mat E (T \ {x,y}) k := by
  induction k generalizing T with
  | zero =>
    obtain ⟨a,ha,b,hb,ne,ab,_⟩ := mt
    have eq : ({a,b} : Finset V) = T := eq_of_subset_of_card_le
      (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [card_insert_of_notMem (by simp [ne]),card_singleton]; omega)
    rw [← eq] at h
    rcases mem_insert.mp h with rfl | h
    · exact ⟨b,hb,ne,ab,trivial⟩
    obtain rfl := mem_singleton.mp h
    exact ⟨a,ha,ne.symm,hs ab,trivial⟩
  | succ k ih =>
    obtain ⟨a,ha,b,hb,ne,ab,rest⟩ := mt
    by_cases e : x = a
    · subst x; exact ⟨b,hb,ne,ab,rest⟩
    by_cases f : x = b
    · subst x; exact ⟨a,ha,ne.symm,hs ab,by rw [pair_comm]; exact rest⟩
    have sz : (T \ {a,b}).card = 2*(k+1) := by
      rw [card_sdiff_of_subset (insert_subset ha (singleton_subset_iff.mpr hb)),
        card_insert_of_notMem (by simp [ne]),card_singleton]
      omega
    obtain ⟨y,hy,xy,ey,m⟩ := ih sz rest (mem_sdiff.mpr ⟨h,by simp [e,f]⟩)
    obtain ⟨hy,ny⟩ := mem_sdiff.mp hy
    simp only [mem_insert,mem_singleton] at ny
    refine ⟨y,hy,xy,ey,a,?_,b,?_,ne,ab,mat_mono m ?_⟩
    · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    · simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    · intro v hv
      simp only [mem_sdiff,mem_insert,mem_singleton] at hv ⊢
      grind

/-- Increase a matching by one while keeping every previously matched vertex. -/
theorem extend_match (hs : Sym E) (sub : A ⊆ s) (ca : A.card = 2*k)
    (ma : Mat E A k) (ms : Mat E s (k+1)) :
    ∃ T ⊆ s, A ⊆ T ∧ T.card = 2*(k+1) ∧ Mat E T (k+1) := by
  induction k generalizing s A with
  | zero =>
    obtain ⟨T,ts,ct,mt⟩ := Witness.pack ms
    rw [card_eq_zero.mp ca]
    exact ⟨T,ts,empty_subset _,ct,mt⟩
  | succ k ih =>
    obtain ⟨P,ps,cp,mp⟩ := Witness.pack ms
    obtain ⟨u,up,ua⟩ := exists_mem_notMem_of_card_lt_card (show A.card < P.card by omega)
    obtain ⟨v,vp,uv,e,m⟩ := peel hs cp mp up
    have us := ps up
    have vs := ps vp
    by_cases va : v ∈ A
    · obtain ⟨w,wa,vw,ew,ma'⟩ := peel hs ca ma va
      have sub' : A \ {v,w} ⊆ s \ {u,v} := by
        intro i hi
        have is := sub (mem_sdiff.mp hi).1
        simp only [mem_sdiff,mem_insert,mem_singleton] at hi ⊢
        grind
      have cards : (A \ {v,w}).card = 2*k := by
        rw [card_sdiff_of_subset (insert_subset va (singleton_subset_iff.mpr wa)),
          card_insert_of_notMem (by simp [vw]),card_singleton]
        omega
      obtain ⟨R,rs,ar,cr,mr⟩ := ih sub' cards ma' (mat_mono m
        (sdiff_subset_sdiff ps (Subset.refl _)))
      have vr : v ∉ R := fun h => (mem_sdiff.mp (rs h)).2 (by simp)
      have ur : u ∉ R := fun h => (mem_sdiff.mp (rs h)).2 (by simp)
      have rs' := Subset.trans rs (show s \ {u,v} ⊆ s from sdiff_subset)
      by_cases wr : w ∈ R
      · refine ⟨insert u (insert v R),insert_subset us (insert_subset vs rs'),?_,?_,
          u,by simp,v,by simp,uv,e,mat_mono mr ?_⟩
        · intro i hi
          by_cases h : i ∈ ({v,w} : Finset V)
          · simp only [mem_insert,mem_singleton] at h ⊢; grind
          exact mem_insert_of_mem (mem_insert_of_mem (ar (mem_sdiff.mpr ⟨hi,h⟩)))
        · rw [card_insert_of_notMem (by simp [ur,uv]),card_insert_of_notMem vr]; omega
        · intro i hi
          simp only [mem_sdiff,mem_insert,mem_singleton]; grind
      · refine ⟨insert v (insert w R),insert_subset vs (insert_subset (sub wa) rs'),?_,?_,
          v,by simp,w,by simp,vw,ew,mat_mono mr ?_⟩
        · intro i hi
          by_cases h : i ∈ ({v,w} : Finset V)
          · simp only [mem_insert,mem_singleton] at h ⊢; grind
          exact mem_insert_of_mem (mem_insert_of_mem (ar (mem_sdiff.mpr ⟨hi,h⟩)))
        · rw [card_insert_of_notMem (by simp [vr,vw]),card_insert_of_notMem wr]; omega
        · intro i hi
          simp only [mem_sdiff,mem_insert,mem_singleton]; grind
    refine ⟨insert u (insert v A),insert_subset us (insert_subset vs sub),
      fun _ h => mem_insert_of_mem (mem_insert_of_mem h),?_,u,by simp,v,by simp,uv,e,mat_mono ma ?_⟩
    · rw [card_insert_of_notMem (by simp [ua,uv]),card_insert_of_notMem va]; omega
    · intro i hi
      simp only [mem_sdiff,mem_insert,mem_singleton]; grind


theorem covered (hi : Irr E) (no : ¬ Mat E s (k+1)) (ts : T ⊆ s)
    (mt : Mat E T k) (hx : x ∈ s) (xt : x ∉ T) : nb E s x ⊆ T := by
  intro v hv
  obtain ⟨vs,e⟩ := mem_nb.mp hv
  by_contra vt
  apply no
  refine ⟨x,hx,v,vs,fun h => hi _ (h ▸ e),e,mat_mono mt ?_⟩
  intro i h
  refine mem_sdiff.mpr ⟨ts h,?_⟩
  simp only [mem_insert,mem_singleton]; grind

theorem together (hs : Sym E) (hi : Irr E) (no : ¬ Mat E s (k+1))
    (ex : ∀ x ∈ s, Mat E (s.erase x) k) (hx : x ∈ s) (hy : y ∈ s) (xy : E x y) :
    (nb E s x ∪ nb E s y).card ≤ 2*k+1 := by
  obtain ⟨T,t0,ct,mt⟩ := Witness.pack (ex x hx)
  have ts := Subset.trans t0 (erase_subset x s)
  have cx := covered hi no ts mt hx (fun h => (mem_erase.mp (t0 h)).1 rfl)
  have yt := cx (mem_nb.mpr ⟨hy,xy⟩)
  cases k with
  | zero =>
    rw [card_eq_zero.mp ct] at yt
    simp at yt
  | succ k =>
    obtain ⟨w,wt,yw,e,m⟩ := peel hs ct mt yt
    have q : T \ {y,w} ⊆ s.erase y := by
      intro v hv
      refine mem_erase.mpr ⟨?_,ts (mem_sdiff.mp hv).1⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at hv; grind
    have c : (T \ {y,w}).card = 2*k := by
      rw [card_sdiff_of_subset (insert_subset yt (singleton_subset_iff.mpr wt)),
        card_insert_of_notMem (by simp [yw]),card_singleton]
      omega
    obtain ⟨R,r0,tr,cr,mr⟩ := extend_match hs q c m (ex y hy)
    have cy := covered hi no (Subset.trans r0 (erase_subset y s)) mr hy
      (fun h => (mem_erase.mp (r0 h)).1 rfl)
    have wr := cy (mem_nb.mpr ⟨ts wt,e⟩)
    have both : nb E s x ∪ nb E s y ⊆ insert y R := by
      intro v hv
      rcases mem_union.mp hv with h | h
      · by_cases hz : v ∈ ({y,w} : Finset V)
        · simp only [mem_insert,mem_singleton] at hz ⊢; grind
        exact mem_insert_of_mem (tr (mem_sdiff.mpr ⟨cx h,hz⟩))
      exact mem_insert_of_mem (cy h)
    have b := le_trans (card_le_card both) (card_insert_le _ _)
    omega

structure Profile (E : V → V → Prop) (s A : Finset V) (k : ℕ) : Prop where
  sub : A ⊆ s
  cap : A.card ≤ k
  degree : ∀ x ∈ s, x ∉ A → (nb E s x).card + A.card ≤ 2*k
  edge : ∀ x ∈ s, x ∉ A → ∀ y ∈ s, y ∉ A → E x y →
    (nb E s x ∪ nb E s y).card + A.card ≤ 2*k+1

theorem profile (hs : Sym E) (hi : Irr E) (no : ¬ Mat E s (k+1)) :
    ∃ A, Profile E s A k := by
  induction k generalizing s with
  | zero =>
    refine ⟨∅,empty_subset _,by simp,?_,?_⟩
    · intro x hx _
      have p := covered (T:=∅) hi no (empty_subset _) trivial hx (by simp)
      have := card_le_card p
      simp at this ⊢
      exact this
    · intro x hx _ y hy _ e
      exact False.elim (no ⟨x,hx,y,hy,fun h => hi _ (h ▸ e),e,trivial⟩)
  | succ k ih =>
    by_cases ex : ∀ v ∈ s, Mat E (s.erase v) (k+1)
    · refine ⟨∅,empty_subset _,by simp,?_,?_⟩
      · intro x hx _
        obtain ⟨T,ts,ct,mt⟩ := Witness.pack (ex x hx)
        have h := card_le_card (covered hi no (Subset.trans ts (erase_subset x s)) mt hx
          (fun h => (mem_erase.mp (ts h)).1 rfl))
        rw [card_empty]
        omega
      · intro x hx _ y hy _ e
        rw [card_empty]
        exact together hs hi no ex hx hy e
    push Not at ex
    obtain ⟨v,hv,bad⟩ := ex
    obtain ⟨A,p⟩ := ih bad
    have av : v ∉ A := fun h => (mem_erase.mp (p.sub h)).1 rfl
    have c := p.cap
    have sub (x) : nb E s x ⊆ insert v (nb E (s.erase v) x) := by
      intro w hw
      simp only [mem_nb,mem_insert,mem_erase] at hw ⊢; grind
    refine ⟨insert v A,insert_subset hv (Subset.trans p.sub (erase_subset _ _)),?_,?_,?_⟩
    · rw [card_insert_of_notMem av]; omega
    · intro x hx nx
      simp only [mem_insert] at nx
      have d := p.degree x (mem_erase.mpr ⟨by grind,hx⟩) (by grind)
      have e := le_trans (card_le_card (sub x)) (card_insert_le _ _)
      rw [card_insert_of_notMem av]; omega
    · intro x hx nx y hy ny xy
      simp only [mem_insert] at nx ny
      have d := p.edge x (mem_erase.mpr ⟨by grind,hx⟩) (by grind) y
        (mem_erase.mpr ⟨by grind,hy⟩) (by grind) xy
      have together : nb E s x ∪ nb E s y ⊆
          insert v (nb E (s.erase v) x ∪ nb E (s.erase v) y) := by
        intro w hw
        simp only [mem_nb,mem_insert,mem_erase,mem_union] at hw ⊢; grind
      have b := le_trans (card_le_card together) (card_insert_le _ _)
      rw [card_insert_of_notMem av]; omega

#print axioms profile
end Fan.Core
