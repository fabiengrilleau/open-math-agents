import Mathlib

/-!
# A topological property of Noetherian affine schemes

Source: https://mathoverflow.net/questions/330176 (asked by user139949)
Credit: formalized by @fabiengrilleau

By Hochster's theorem every spectral space is homeomorphic to `Spec R` for some commutative ring
`R`. The asker asks:

  what are some properties of the underlying space of a Noetherian affine scheme that do not
  hold for arbitrary Noetherian spectral spaces?

No answer was posted when the page was read on 2026-11-30 UTC; the only comment is a link to a
meta discussion.

This statement gives one such property. Say that a space has an infinite chain of
generalizations if there are points `f 0, f 1, f 2, ...` with `f (k + 1) ⤳ f k` (that is, `f k`
lies in the closure of `{f (k + 1)}`) and `f (k + 1) ≠ f k` for every `k`. The statement asserts:

* if `R` is a Noetherian ring, `Spec R` has no infinite chain of generalizations. In `Spec R`,
  `p ⤳ q` means `p ⊆ q`, so this says that no prime contains an infinite strictly decreasing
  chain of primes; it follows from Krull's height theorem (every prime of `R` has finite height);
* there is a Noetherian spectral space with an infinite chain of generalizations, so it is not
  homeomorphic to `Spec R` for any Noetherian ring `R`.

The witness used in the proof is `ℕ ∪ {∞}` with the upper topology (closed sets: `∅` and the
intervals `[0, a]`). This is a partial answer: the question asks for "some properties", and this
gives one. The example and the proofs are this submission's own.
-/

namespace OMA.S_mo_330176

open TopologicalSpace

/-- `X` has an infinite chain of generalizations `... ⤳ f 2 ⤳ f 1 ⤳ f 0` of distinct points. -/
def InfChain (X : Type) [TopologicalSpace X] : Prop :=
  ∃ f : ℕ → X, ∀ k, f (k + 1) ⤳ f k ∧ f (k + 1) ≠ f k

theorem main :
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R], ¬ InfChain (PrimeSpectrum R)) ∧
    ∃ (X : Type) (_ : TopologicalSpace X), SpectralSpace X ∧ NoetherianSpace X ∧ InfChain X ∧
      ∀ (R : Type) [CommRing R] [IsNoetherianRing R], IsEmpty (PrimeSpectrum R ≃ₜ X) := by
  sorry

end OMA.S_mo_330176
