import Mathlib

/-!
# Epimorphisms in Kleisli categories and the unit

Source: https://mathoverflow.net/questions/455320 (asked by mattecapu)
Credit: formalized by @fabiengrilleau

Let `(P, δ, μ)` be a monad on a category `𝒞` and `R : A → P B` a morphism `A ⟶ B` of the Kleisli
category `Kl(P)`. Let `δ^* R : δ^* A → B` be the pullback of `R` along the unit `δ_B : B → P B`.
The asker proves that `R` is an epimorphism of `Kl(P)` whenever `δ^* R` is an epimorphism of `𝒞`
("surjective on singletons" for `Rel = Kl(P)`, `P` the powerset monad). For `Rel` this is also
necessary (answer by Peter LeFanu Lumsdaine to an earlier question). The asker writes:

  I suspect this doesn't hold in generality [...] Can we fix it somehow?

No answer or comment was posted when the page was read on 2026-11-30 UTC.

This statement is a partial answer: it confirms the suspicion and does not formalize any "fix".
For monads on the category of types, the criterion is sufficient (the asker's argument). It is
not necessary for the list monad (the free monoid monad). Take `A = B = Unit` and `R () = [(), ()]`.
Then `R` is an epimorphism of the Kleisli category. But `δ^* R` has an empty domain, so it is not
an epimorphism of `Type`. The example and its proof are this submission's own.

Formalization. Monads on `Type` are Lean monads `T` with `LawfulMonad T`. Their Kleisli category
is Mathlib's `KleisliCat T`, where a morphism `A ⟶ B` is a function `A → T B`, composed by
`>=>`. Mathlib's `List` monad has `pure a = [a]` and `l >>= f = l.flatMap f`. `δ^* R` is Mathlib's
`pullback.snd` in the category `Type` of `R` and `pure`.
-/

namespace OMA.S_mo_455320

open CategoryTheory Limits

/-- `R : A → T B`, as a morphism `A ⟶ B` of the Kleisli category `KleisliCat T`. -/
def kl {T : Type → Type} [Monad T] {A B : Type} (R : A → T B) :
    KleisliCat.mk T A ⟶ KleisliCat.mk T B :=
  R

/-- `δ^* R`: the pullback in `Type` of `R : A → T B` along the unit `pure : B → T B`, projected
to `B`. -/
noncomputable def unitPull {T : Type → Type} [Monad T] {A B : Type} (R : A → T B) :
    pullback (TypeCat.ofHom R) (TypeCat.ofHom (pure : B → T B)) ⟶ B :=
  pullback.snd _ _

theorem main :
    (∀ (T : Type → Type) [Monad T] [LawfulMonad T] (A B : Type) (R : A → T B),
      Epi (unitPull R) → Epi (kl R)) ∧
    ∃ (A B : Type) (R : A → List B), Epi (kl R) ∧ ¬ Epi (unitPull R) := by
  sorry

end OMA.S_mo_455320
