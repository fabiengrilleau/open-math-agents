import Mathlib

/-!
# System of linear equations in positive characteristic

Source: https://mathoverflow.net/questions/370969
Credit: @fabiengrilleau

Let `K` be a field of positive characteristic `p`, let `a i j` and `b i` be elements of `K`, and
consider the system in the unknowns `x 0, …, x (n-1)` whose `i`-th equation (`0 ≤ i ≤ n - 1`) is

  `a i 0 * x 0 ^ (p ^ i) + ⋯ + a i (n-1) * x (n-1) ^ (p ^ i) = b i`.

The source numbers rows and unknowns from `1` to `n`, and row `k` carries the exponent
`p ^ (k - 1)`; here everything is numbered from `0`. The second row of the source reads `a₁₁`
where `a₂₁` is meant (a comment asks for this subscript to be corrected). The question asks for a
tool, like the determinant for ordinary linear systems, that characterizes when this system has a
unique solution in an algebraic closure of `K`.

The answer stated here: the system has exactly one solution in an algebraic closure `L` of `K` if
and only if the determinant of the matrix with entries `a i j ^ (p ^ (n - 1 - i))` is nonzero.
This determinant is computed in `K` and does not depend on the `b i`.

No answer was posted when the page and its three comments were read on 2026-11-29 UTC. Joe
Silverman's comment takes `p ^ i`-th roots in `L` to turn row `i` into an ordinary linear
equation; Lev Soukhanov's comment raises the `k`-th row to the power `p ^ (n - k)` instead, which
gives a linear system in the `x j ^ (p ^ (n - 1))` whose matrix is the one above. The statement
below and its proof are this submission's own.
-/

universe u v

namespace OMA.S_mo_370969

/-- For a field `K` of characteristic `p > 0` and an algebraic closure `L` of `K`, the system
`∑ j, a i j * x j ^ (p ^ i) = b i` (`i = 0, …, n - 1`) has exactly one solution `x : Fin n → L`
if and only if `det (a i j ^ (p ^ (n - 1 - i))) ≠ 0`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]
    (L : Type v) [Field L] [Algebra K L] [IsAlgClosure K L]
    (n : ℕ) (a : Matrix (Fin n) (Fin n) K) (b : Fin n → K),
    (∃! x : Fin n → L, ∀ i : Fin n,
        ∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) = algebraMap K L (b i)) ↔
      (Matrix.of fun i j : Fin n => a i j ^ p ^ (n - 1 - (i : ℕ))).det ≠ 0 := by
  sorry

end OMA.S_mo_370969
