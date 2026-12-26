import Twelve
namespace Fan
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V} {k : ℕ}

/-- A list of disjoint pairs indexed by Fin k, all with endpoints in s. -/
def IndexedPairs (E : V → V → Prop) (s : Finset V) (k : ℕ) : Prop :=
  ∃ a b : Fin k → V, Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ ∀ i, a i ∈ s ∧ b i ∈ s ∧ E (a i) (b i)

theorem indexed_pairs : Mat E s k ↔ IndexedPairs E s k := by
  induction k generalizing s with
  | zero =>
    exact ⟨fun _ => ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ => trivial⟩
  | succ k ih =>
    constructor
    · rintro ⟨x,hx,y,hy,ne,e,m⟩
      obtain ⟨a,b,ia,ib,ab,c⟩ := ih.mp m
      have av (i) : a i ≠ x ∧ a i ≠ y := by
        have h := (mem_sdiff.mp (c i).1).2
        simp only [mem_insert,mem_singleton] at h
        tauto
      have bv (i) : b i ≠ x ∧ b i ≠ y := by
        have h := (mem_sdiff.mp (c i).2.1).2
        simp only [mem_insert,mem_singleton] at h
        tauto
      refine ⟨Fin.cons x a,Fin.cons y b,?_,?_,?_,?_⟩
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp only [Fin.cons_zero,Fin.cons_succ]
        · exact fun _ => trivial
        · exact fun h => False.elim ((av _).1 h.symm)
        · exact fun h => False.elim ((av _).1 h)
        · exact fun h => congrArg Fin.succ (ia h)
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp only [Fin.cons_zero,Fin.cons_succ]
        · exact fun _ => trivial
        · exact fun h => False.elim ((bv _).2 h.symm)
        · exact fun h => False.elim ((bv _).2 h)
        · exact fun h => congrArg Fin.succ (ib h)
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp only [Fin.cons_zero,Fin.cons_succ]
        · exact ne
        · exact (bv _).1.symm
        · exact (av _).2
        · exact ab _ _
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨hx,hy,e⟩
        | succ i => exact ⟨(mem_sdiff.mp (c i).1).1,(mem_sdiff.mp (c i).2.1).1,(c i).2.2⟩
    rintro ⟨a,b,ia,ib,ab,c⟩
    refine ⟨a 0,(c 0).1,b 0,(c 0).2.1,ab 0 0,(c 0).2.2,ih.mpr ?_⟩
    refine ⟨fun i => a i.succ,fun i => b i.succ,fun _ _ h => Fin.succ_injective _ (ia h),
      fun _ _ h => Fin.succ_injective _ (ib h),fun i j => ab i.succ j.succ,?_⟩
    intro i
    refine ⟨mem_sdiff.mpr ⟨(c i.succ).1,?_⟩,mem_sdiff.mpr ⟨(c i.succ).2.1,?_⟩,(c i.succ).2.2⟩
    · simp only [mem_insert,mem_singleton]
      exact fun h => h.elim (fun t => Fin.succ_ne_zero _ (ia t)) (ab _ _)
    · simp only [mem_insert,mem_singleton]
      exact fun h => h.elim (fun t => ab _ _ t.symm) (fun t => Fin.succ_ne_zero _ (ib t))

/-- Explicit spokes and pair edges of a fan, with 2*k+1 distinct vertices. -/
def FanCopy (E : V → V → Prop) (s : Finset V) (k : ℕ) : Prop :=
  ∃ x ∈ s, ∃ a b : Fin k → V, Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ ∀ i, a i ∈ s ∧ b i ∈ s ∧ x ≠ a i ∧ x ≠ b i ∧
      E x (a i) ∧ E x (b i) ∧ E (a i) (b i)

theorem has_iff_copy (hi : Irr E) : Has E s k ↔ FanCopy E s k := by
  constructor
  · rintro ⟨x,hx,m⟩
    obtain ⟨a,b,ia,ib,ab,c⟩ := indexed_pairs.mp m
    refine ⟨x,hx,a,b,ia,ib,ab,fun i => ?_⟩
    obtain ⟨u,eu⟩ := mem_nb.mp (c i).1
    obtain ⟨v,ev⟩ := mem_nb.mp (c i).2.1
    exact ⟨u,v,fun e => hi x (e.symm ▸ eu),fun e => hi x (e.symm ▸ ev),eu,ev,(c i).2.2⟩
  rintro ⟨x,hx,a,b,ia,ib,ab,c⟩
  refine ⟨x,hx,indexed_pairs.mpr ⟨a,b,ia,ib,ab,fun i => ?_⟩⟩
  obtain ⟨u,v,_,_,eu,ev,e⟩ := c i
  exact ⟨mem_nb.mpr ⟨u,eu⟩,mem_nb.mpr ⟨v,ev⟩,e⟩

#print axioms has_iff_copy
end Fan
