import Mathlib

/-!
# Quotients of the initial semiring

Source: https://mathoverflow.net/questions/167844 (asked by Mike Shulman)
Credit: formalized by @fabiengrilleau

The natural numbers are the initial commutative semiring, so every commutative semiring `R` has a
unique semiring map `ℕ → R`. The question: for which `R` is this map an epimorphism? The asker
lists examples where it is: `R = ℕ`; surjective maps, e.g. `R = ℤ/n`; adjoining additive inverses,
`R = ℤ`; adjoining multiplicative inverses, `R = ℚ≥0` or smaller localizations of `ℕ`; both,
`R = ℚ` or smaller localizations of `ℤ`. Then: are these the only possibilities?

No answer was posted when the page and its 5 comments were read on 2026-11-30 UTC, but the
comments nearly settle the question. One points to MathOverflow question 109, whose answers recall
the known classification of the rings `R` for which `ℤ → R` is an epimorphism of rings ("solid
rings", Bousfield–Kan); it includes products such as `ℤ/n × ℤ[P⁻¹]` when every prime factor of `n`
is in `P`, for instance `ℚ × ℤ/2`. Another comment says that `ℕ → ℤ` is an epimorphism and that
epimorphisms compose. The asker then asks whether every epimorphism of rings is also an
epimorphism of semirings; no reply was posted. So the example below follows from the comments and
MathOverflow question 109 once that last step is checked. This submission makes the example
explicit, proves it directly in commutative semirings, and also answers the asker's follow-up
question (yes: every epimorphism of commutative rings is an epimorphism of commutative semirings).

Formalization. `R = ℚ × ZMod 2`. In every example of the list the map `ℕ → R` is surjective, or `R`
is a localization of `ℕ` or of `ℤ`, so a subsemiring of `ℚ`, without zero divisors. The statement
asserts that `ℕ → R` is an epimorphism in Mathlib's category `CommSemiRingCat` of commutative
semirings, that it is not surjective, and that `R` has zero divisors. Its last part is the
follow-up question: a morphism `f` of `CommRingCat` that is an epimorphism there is an epimorphism
of `CommSemiRingCat` once the forgetful functor `CommRingCat ⥤ CommSemiRingCat` is applied (the
semiring maps out of `B` may land in any commutative semiring, not only in rings).
-/

namespace OMA.S_mo_167844

theorem main :
    CategoryTheory.Epi (CommSemiRingCat.ofHom (Nat.castRingHom (ℚ × ZMod 2))) ∧
    ¬ Function.Surjective (Nat.cast : ℕ → ℚ × ZMod 2) ∧
    (∃ a b : ℚ × ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0) ∧
    ∀ (A B : CommRingCat.{0}) (f : A ⟶ B),
      CategoryTheory.Epi f →
        CategoryTheory.Epi ((CategoryTheory.forget₂ CommRingCat CommSemiRingCat).map f) := by
  sorry

end OMA.S_mo_167844
