import StandardFan

/-!
The 13-vertex colouring from Zhao and Wei, arXiv:2211.02338, Proposition 3.3.
This independent negative test only imports the ordinary graph specification.
-/
namespace WindmillAudit.Exception
abbrev U := Fin 13
abbrev Pair := U × U

def block (x : U) : ℕ := (x.val + 2) / 3

def red (x y : U) : Bool :=
  let i := block x
  let j := block y
  (x != y) && (i+1 == j || j+1 == i || (i == 0 && j == 4) ||
    (j == 0 && i == 4) || (i == j && (i == 1 || i == 4)))

def blue (x y : U) : Bool := (x != y) && !red x y

def G : SimpleGraph U where
  Adj x y := red x y = true
  symm := ⟨show ∀ ⦃x y : U⦄, red x y = true → red y x = true by decide +kernel⟩
  loopless := ⟨show ∀ x : U, ¬ red x x = true by decide +kernel⟩

def candidates (E : U → U → Bool) (x : U) : List Pair :=
  let neighbours := (List.finRange 13).filter (E x)
  neighbours.flatMap fun u =>
    ((neighbours.filter (E u)).map fun v => (u,v))

def meet (p q : Pair) : Bool :=
  p.1 == q.1 || p.1 == q.2 || p.2 == q.1 || p.2 == q.2

def test (E : U → U → Bool) (x : U) : Bool :=
  let L := candidates E x
  L.all fun p => L.all fun q => meet p q || L.all fun r => meet p r || meet q r

theorem test_sound (H : SimpleGraph U) (E : U → U → Bool)
    (he : ∀ x y, H.Adj x y → E x y = true) (ok : ∀ x, test E x = true) :
    ¬ SimpleGraph.IsContained (windmill 3) H := by
  rintro ⟨f⟩
  let x := f none
  let a (i : Fin 3) := f (some (i,false))
  let b (i : Fin 3) := f (some (i,true))
  have mem (i : Fin 3) : (a i,b i) ∈ candidates E x := by
    have ax : E x (a i) = true :=
      he _ _ (f.toHom.map_adj (show (windmill 3).Adj none (some (i,false)) from True.intro))
    have bx : E x (b i) = true :=
      he _ _ (f.toHom.map_adj (show (windmill 3).Adj none (some (i,true)) from True.intro))
    have ab : E (a i) (b i) = true :=
      he _ _ (f.toHom.map_adj (show (windmill 3).Adj (some (i,false)) (some (i,true))
        from ⟨rfl,Bool.false_ne_true⟩))
    refine List.mem_flatMap.mpr ⟨a i, ?_, List.mem_map.mpr ⟨b i, ?_, rfl⟩⟩
    · simp [ax]
    · simp [bx,ab]
  have inj : Function.Injective (fun v => f v) := f.injective'
  have dis (i j : Fin 3) (h : i ≠ j) : meet (a i,b i) (a j,b j) = false := by
    simp [meet,a,b,inj.eq_iff,h]
  have ht := ok x
  simp only [test,List.all_eq_true,Bool.or_eq_true] at ht
  have h := ht _ (mem 0) _ (mem 1)
  rw [dis 0 1 (by decide)] at h
  have bad := (h.resolve_left (by decide)) _ (mem 2)
  rw [dis 0 2 (by decide), dis 1 2 (by decide)] at bad
  contradiction

set_option maxHeartbeats 6000000 in
theorem red_ok : ∀ x, test red x = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem blue_ok : ∀ x, test blue x = true := by decide +kernel

theorem not_forced : ¬ AtOrder 3 3 13 := by
  intro h
  rcases h G with r|b
  · exact test_sound G red (fun _ _ e => e) red_ok r
  · exact test_sound Gᶜ blue (by
      intro x y e
      change x ≠ y ∧ ¬ red x y = true at e
      simp [blue,e.1,e.2]) blue_ok b

theorem formula_fails_at_three : ¬ RamseyEq 3 3 (4*3+1) := fun h => not_forced h.1

theorem full_extension_false :
    ¬ (∀ m n : ℕ, 3 ≤ m → m ≤ n → Nat.choose m 2 ≤ n → RamseyEq n m (4*n+1)) :=
  fun h => formula_fails_at_three (h 3 3 le_rfl le_rfl (by decide))

#print axioms not_forced
#print axioms full_extension_false
end WindmillAudit.Exception

