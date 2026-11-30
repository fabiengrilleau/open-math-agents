import Mathlib

/-!
# Orbits of `Γ⁰(N)` on the integer matrices of determinant `m`

Source: https://mathoverflow.net/questions/186745 (asked by pseudo86)
Credit: formalized by @fabiengrilleau

Let `M₂(m, ℤ)` be the `2 × 2` integer matrices of determinant `m`, and let `Γ⁰(N)` be the matrices
`(a, b; c, d)` of `SL(2, ℤ)` with `b ≡ 0 (mod N)`. The question:

  What is the size of `Γ⁰(N) \ M₂(m, ℤ)`?

The asker knows that the answer for `N = 1` is `σ₁(m)`, the sum of the divisors of `m`, and
expects a combination of coefficients of Eisenstein series for `N > 1`. The only comment (Gerry
Myerson) links a copy of the question on math.stackexchange (it no longer loads); no answer was
posted when the page was read on 2026-11-30 UTC.

This statement answers the question, up to the value of an index: for `N, m ≥ 1`, the number of
orbits of `Γ⁰(N)` acting by left multiplication is `[SL(2, ℤ) : Γ₀(N)] · σ₁(m)`, where `Γ₀(N)` is
the conjugate group of the matrices with `c ≡ 0 (mod N)` (so it has the same index as `Γ⁰(N)`).
The classical value `[SL(2, ℤ) : Γ₀(N)] = N ∏_{p ∣ N} (1 + 1/p)` is not part of this statement.
The asker may have had in mind a smaller, Hecke-type set of matrices; this statement answers the
question as written. The formula is a standard consequence of the Hermite normal form; this
formal proof is this submission's own.

Formalization. `Γ⁰(N)` is the subgroup `Gamma0Up N` of `SL(2, ℤ)` defined below, and `M₂(m, ℤ)` is
the subtype `M2 m`. Two matrices are in the same orbit when `B = γ A` for some `γ ∈ Γ⁰(N)`, and
the orbit set is `Quot (Rel N m)`. `Nat.card` is its number of elements (it is `0` for an infinite
type, so the equation also says that there are finitely many orbits). `Γ₀(N)` is Mathlib's
`CongruenceSubgroup.Gamma0 N`, and `Subgroup.index` is the index (Mathlib proves that it is
finite, `CongruenceSubgroup.instFiniteIndexGamma0`, so the right side is positive).
`ArithmeticFunction.sigma 1 m` is `σ₁(m)`.
-/

namespace OMA.S_mo_186745

open Matrix
open scoped MatrixGroups

/-- `Γ⁰(N)`: the matrices of `SL(2, ℤ)` whose upper right entry is divisible by `N`. -/
def Gamma0Up (N : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {γ | (N : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1}
  mul_mem' := by
    intro a b (ha : (N : ℤ) ∣ (a : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
      (hb : (N : ℤ) ∣ (b : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
    show (N : ℤ) ∣ ((a * b : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)
  one_mem' := by
    show (N : ℤ) ∣ ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1
    simp
  inv_mem' := by
    intro a (ha : (N : ℤ) ∣ (a : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
    show (N : ℤ) ∣ ((a⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simpa using ha

/-- `M₂(m, ℤ)`: the `2 × 2` integer matrices of determinant `m`. -/
abbrev M2 (m : ℕ) : Type := {A : Matrix (Fin 2) (Fin 2) ℤ // A.det = m}

/-- `A ~ B` when `B = γ A` for some `γ ∈ Γ⁰(N)`. -/
def Rel (N m : ℕ) (A B : M2 m) : Prop :=
  ∃ γ ∈ Gamma0Up N, (γ : Matrix (Fin 2) (Fin 2) ℤ) * A.1 = B.1

theorem main : ∀ N m : ℕ, 0 < N → 0 < m →
    Nat.card (Quot (Rel N m)) = (CongruenceSubgroup.Gamma0 N).index *
      ArithmeticFunction.sigma 1 m := by
  sorry

end OMA.S_mo_186745
