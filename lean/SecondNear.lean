import ShortBridge
import SixCore
import FiveCore
namespace Fan
open Finset

theorem six_sixteen : Exact 6 16 65 := by
  apply exact_general (n := 16) (by decide)
  intro E hs hi
  by_cases red : Has E univ 6
  · exact Or.inl red
  right
  by_contra blue
  apply short_on hs hi (.inr ⟨rfl,rfl⟩) (card_fin _) red blue
  intro hd x y hx hy
  exact six_triangle hs hi (card_fin _) red (fun z hz => by have := hd z hz; omega) hx hy

#print axioms six_sixteen


theorem five_twelve : Exact 5 12 49 := by
  apply exact_general (n := 12) (by decide)
  intro E hs hi
  by_cases red : Has E univ 5
  · exact Or.inl red
  right
  by_contra blue
  apply short_on hs hi (.inl ⟨rfl,rfl⟩) (card_fin _) red blue
  intro hd x y hx hy
  exact five_short_triangle hs hi (card_fin _) red (fun z hz => by have := hd z hz; omega) hx hy

#print axioms five_twelve
end Fan
