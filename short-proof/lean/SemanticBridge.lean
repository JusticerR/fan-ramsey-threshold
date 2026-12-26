import StandardFan
import ExplicitFan

/-! Equivalence with the proof project's relation-based encoding. -/
namespace WindmillAudit
open Finset
variable {k m n N : ℕ}

private def place {V : Type} (x : V) (a b : Fin k → V) : Vertex k → V
  | none => x
  | some (i,false) => a i
  | some (i,true) => b i

theorem standard_copy {V : Type} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph.IsContained (windmill k) G ↔ Fan.FanCopy G.Adj univ k := by
  constructor
  · rintro ⟨f⟩
    let a := fun i => f (some (i,false))
    let b := fun i => f (some (i,true))
    have inj : Function.Injective (fun v => f v) := f.injective'
    refine ⟨f none,mem_univ _,a,b,?_,?_,?_,?_⟩
    · intro i j h
      exact congrArg Prod.fst (Option.some.inj (inj h))
    · intro i j h
      exact congrArg Prod.fst (Option.some.inj (inj h))
    · intro i j h
      have := congrArg Prod.snd (Option.some.inj (inj h))
      exact Bool.false_ne_true this
    · intro i
      refine ⟨mem_univ _,mem_univ _,fun h => ?_,fun h => ?_,?_,?_,?_⟩
      · cases inj h
      · cases inj h
      · exact f.toHom.map_adj (show (windmill k).Adj none (some (i,false)) from True.intro)
      · exact f.toHom.map_adj (show (windmill k).Adj none (some (i,true)) from True.intro)
      · exact f.toHom.map_adj (show (windmill k).Adj (some (i,false)) (some (i,true)) from
          ⟨rfl,Bool.false_ne_true⟩)
  rintro ⟨x,_,a,b,ia,ib,ab,h⟩
  have xa (i) := (h i).2.2.1
  have xb (i) := (h i).2.2.2.1
  have sa (i) := (h i).2.2.2.2.1
  have sb (i) := (h i).2.2.2.2.2.1
  have rim (i) := (h i).2.2.2.2.2.2
  have inj : Function.Injective (place x a b) := by
    rintro (_|⟨i,_|_⟩) (_|⟨j,_|_⟩) e
    · rfl
    · exact (xa j e).elim
    · exact (xb j e).elim
    · exact (xa i e.symm).elim
    · exact congrArg (fun u => some (u,false)) (ia e)
    · exact (ab i j e).elim
    · exact (xb i e.symm).elim
    · exact (ab j i e.symm).elim
    · exact congrArg (fun u => some (u,true)) (ib e)
  have maps : ∀ ⦃u v : Vertex k⦄, edges u v → G.Adj (place x a b u) (place x a b v) := by
    rintro (_|⟨i,_|_⟩) (_|⟨j,_|_⟩) e
    · exact False.elim e
    · exact sa j
    · exact sb j
    · exact (sa i).symm
    · exact (e.2 rfl).elim
    · obtain rfl := e.1
      exact rim i
    · exact (sb i).symm
    · obtain rfl := e.1
      exact (rim i).symm
    · exact (e.2 rfl).elim
  exact ⟨⟨⟨place x a b,fun h => maps h⟩,inj⟩⟩

theorem graph_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    SimpleGraph.IsContained (windmill k) G ↔ Fan.Has G.Adj univ k :=
  (standard_copy G).trans (Fan.has_iff_copy (fun v => G.loopless.irrefl v)).symm

theorem all_graphs_iff : AtOrder m n N ↔ Fan.Forces N m n := by
  constructor
  · intro h E hs hi
    let G : SimpleGraph (Fin N) := ⟨E,⟨fun _ _ e => hs e⟩,⟨hi⟩⟩
    exact (h G).imp (graph_iff G).mp (graph_iff Gᶜ).mp
  intro h G
  have s : Fan.Sym G.Adj := fun ⦃_ _⦄ e => e.symm
  have i : Fan.Irr G.Adj := fun v => G.loopless.irrefl v
  exact (h G.Adj s i).imp (graph_iff G).mpr (graph_iff Gᶜ).mpr

theorem least_order_iff : RamseyEq m n N ↔ Fan.Exact m n N := by
  constructor
  · rintro ⟨yes,least⟩
    refine ⟨all_graphs_iff.mp yes,fun v lt yes' => ?_⟩
    exact Nat.not_le_of_lt lt (least (all_graphs_iff.mpr yes'))
  rintro ⟨yes,bad⟩
  refine ⟨all_graphs_iff.mpr yes,?_⟩
  intro v hv
  exact Nat.le_of_not_lt fun lt => bad v lt (all_graphs_iff.mp hv)

theorem swap_order : AtOrder m n N ↔ AtOrder n m N := by
  have aux {p q : ℕ} (h : AtOrder p q N) : AtOrder q p N := by
    intro G
    have e := (h Gᶜ).symm
    rwa [compl_compl] at e
  exact ⟨aux, aux⟩

theorem swap_parameters : RamseyEq m n N ↔ RamseyEq n m N := by
  unfold RamseyEq
  have eq : {v : ℕ | AtOrder m n v} = {v : ℕ | AtOrder n m v} :=
    Set.ext fun v => swap_order
  rw [eq]

#print axioms standard_copy
#print axioms least_order_iff
end WindmillAudit
