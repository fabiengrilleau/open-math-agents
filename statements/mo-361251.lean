import Mathlib

/-!
# Discriminant mod 8, all degrees
If `f, g ∈ ℤ[X]` are monic of the same degree, have the same reduction in `𝔽₂[X]`,
and the discriminant of `f` is odd, their discriminants agree modulo 8.
This is the full statement asked in the source, with no restriction on the degree.
The source asks for an elementary proof; that methodological requirement is not
a proposition in Lean.

Source: https://mathoverflow.net/questions/361251

The earlier statement covered only degree two. Generalization submitted by @fabiengrilleau.
-/

namespace OMA.S_mo_361251

open Polynomial

theorem main : ∀ f g : ℤ[X], f.Monic → g.Monic → f.natDegree = g.natDegree →
    f.map (Int.castRingHom (ZMod 2)) = g.map (Int.castRingHom (ZMod 2)) →
    Odd f.discr → f.discr ≡ g.discr [ZMOD 8] := by sorry

end OMA.S_mo_361251
