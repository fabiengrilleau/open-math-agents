import Mathlib

/-!
# A formally unramified morphism whose diagonal is not open

Source: https://mathoverflow.net/questions/292503 (asked by Arrow)
Credit: formalized by @fabiengrilleau

Let `R → S` be a map of commutative rings and `X → Y` the dual map `Spec S → Spec R`. The asker
notes that an open diagonal `X → X ×_Y X` implies that `X → Y` is formally unramified, and that
the converse holds when `X → Y` is of finite type. The asker asks:

  What are some geometric examples of formally unramified morphisms of (affine) schemes with
  non-open diagonal? What is the intuition? Is being essentially of finite type enough? That is,
  if `X → Y` is formally unramified and essentially of finite type, will `Δ_{X/Y}` be open (in
  the affine case)?

No answer or comment was posted when the page was read on 2026-11-30 UTC.

Formalization. As in Mathlib, the diagonal of `Spec S → Spec R` is `Spec` of the multiplication
`S ⊗[R] S → S`, a morphism `Spec S ⟶ Spec (S ⊗[R] S)`, and an open diagonal means that this
morphism is an open immersion. The statement asserts:

* the answer to the last question is yes: if `S` is formally unramified and essentially of finite
  type over `R`, the diagonal is an open immersion. This part is Mathlib's instance
  `Algebra.FormallyUnramified.isOpenImmersion_SpecMap_lmul`;
* an example: `S = ℕ → ℤ/2ℤ`, the ring of all sequences, over `R = ℤ/2ℤ`. It is formally
  unramified (every `x` has `x * x = x`, so all Kähler differentials vanish), but its diagonal is
  not an open immersion. In fact the kernel of `S ⊗[R] S → S` is not a finitely generated ideal.

This is a partial answer. The example is not noetherian, so it may not be geometric in the
asker's sense, and the question about intuition is not formalized. (Informally, `Spec S` is the
Stone-Čech compactification of `ℕ`: a space with no tangent vectors that is not discrete.) The
example and the proof are this submission's own.
-/

namespace OMA.S_mo_292503

open TensorProduct AlgebraicGeometry

/-- The diagonal `Spec S ⟶ Spec (S ⊗[R] S)` of `Spec S → Spec R`: `Spec` of the multiplication
`S ⊗[R] S → S`. -/
noncomputable def diag (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of (S ⊗[R] S)) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' R (S := S)).toRingHom)

theorem main :
    (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.FormallyUnramified R S]
      [Algebra.EssFiniteType R S], IsOpenImmersion (diag R S)) ∧
    Algebra.FormallyUnramified (ZMod 2) (ℕ → ZMod 2) ∧
    ¬ IsOpenImmersion (diag (ZMod 2) (ℕ → ZMod 2)) ∧
    ¬ (RingHom.ker (Algebra.TensorProduct.lmul' (ZMod 2) (S := ℕ → ZMod 2))).FG := by
  sorry

end OMA.S_mo_292503
