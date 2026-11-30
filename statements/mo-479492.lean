import Mathlib

/-!
# The dual of an exterior power and the exterior power of the dual

Source: https://mathoverflow.net/questions/479492 (asked by Cameron)
Credit: formalized by @fabiengrilleau

Let `k` be a commutative ring, `M` a `k`-module and `M^∨ = Hom_k(M, k)`. Several sources state a
canonical isomorphism `(Λ^*_k M)^∨ ≅ Λ^*_k (M^∨)` without conditions, while the proofs found by
the asker assume that `k` is a field and `M` is finite-dimensional. The asker writes:

  Which, if any, of these conditions are needed for the isomorphism?

No answer was posted when the page was read on 2026-11-30 UTC. In the comments, Tom Goodwillie
says that finite generation is needed even over a field, because the canonical map
`M^∨ ⊗ M^∨ → (M ⊗ M)^∨` is not surjective otherwise, and Z. M says that the linked MathOverflow
question gives the isomorphism for finite projective modules over any commutative ring. Another
comment suggests that the field case works for all vector spaces with a Hamel basis.

This statement is a partial answer, degree by degree. It uses Mathlib's canonical map
`exteriorPower.pairingDual R M n : ⋀^n (M^∨) → (⋀^n M)^∨`, which sends `f₁ ∧ ... ∧ fₙ` to the
linear form `v₁ ∧ ... ∧ vₙ ↦ det (fⱼ (vᵢ))`. It asserts:

* over any commutative ring `R`, if `M` is free and finitely generated, this map is bijective
  for every `n` (so the field condition is not needed; finite projective modules that are not
  free are not covered);
* over a field `K`, if `M` is not finite-dimensional, the map in degree `2` is not surjective.

So, over a field, finite generation cannot be dropped, as in Goodwillie's comment. The statement
for the whole exterior algebra (direct sum over all degrees) is not formalized. The proofs are
this submission's own.
-/

namespace OMA.S_mo_479492

theorem main :
    (∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
      [Module.Free R M] [Module.Finite R M] (n : ℕ),
      Function.Bijective (exteriorPower.pairingDual R M n)) ∧
    ∀ (K M : Type) [Field K] [AddCommGroup M] [Module K M],
      ¬ Module.Finite K M → ¬ Function.Surjective (exteriorPower.pairingDual K M 2) := by
  sorry

end OMA.S_mo_479492
