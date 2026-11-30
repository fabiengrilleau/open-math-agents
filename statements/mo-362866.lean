import Mathlib

/-!
# On variations of a claim due to Kaneko in terms of Lehmer means

Source: https://mathoverflow.net/questions/362866 (asked by user142929)
Credit: formalized by @fabiengrilleau

For positive reals `x₁, …, xₙ` and `-1 < q < 0`, the Lehmer mean is
`L_q(x₁, …, xₙ) = (x₁^q + ⋯ + xₙ^q) / (x₁^(q-1) + ⋯ + xₙ^(q-1))`, and `σ(n)` is the sum of the
divisors of `n`. Inspired by Kaneko's inequality (Lagarias, Amer. Math. Monthly 109 (2002)), the
asker believes that for real `-1 < q < 0` there is an integer `n₀ > 1` such that for all `n ≥ n₀`

  `σ(n) < exp(n / L_q(1, …, n)) · log(n / L_q(1, …, n))`,                                    (1)

and asks what can be proved: an inequality `(1)` for a specific `-1 < q < 0`, valid for all
`n ≥ n₀` with a suitable `n₀ > 1`, with `|q|` as small as possible.

No answer was posted on MathOverflow when the page and its comments were read on 2026-11-30 UTC.
The question is cross-posted on Mathematics Stack Exchange (question 3672588). There the accepted
partial answer by mathlove (answer 3697774) shows that the analogue of `(1)` fails for every
`0 < q < 1`. It also proves `n / L_q(1, …, n) → ∞` for every `-1 < q < 0`, through an explicit
lower bound asymptotic to `((q + 1) / (-q)) · n^(-q)`. That bound already gives `(1)` quickly
(`σ(n) ≤ n²`, and `exp` of a power of `n` beats `n³`), but the answer does not state `(1)`. This
submission states `(1)` for every `-1 < q < 0` (so `|q|` can be as small as wished) and formalizes
it in Lean; the growth bound it uses is the same idea as in mathlove's answer.

Formalization. `lehmer q n` is `L_q(1, …, n)`, with sums over `k ∈ Finset.Icc 1 n` and real
powers `(k : ℝ) ^ q`; `σ(n)` is Mathlib's `ArithmeticFunction.sigma 1 n`. The statement says that
for every real `q` with `-1 < q < 0` there is `n₀ > 1` such that `(1)` holds for all `n ≥ n₀`.
-/

namespace OMA.S_mo_362866

/-- The Lehmer mean `L_q(1, …, n) = (∑ k^q) / (∑ k^(q-1))`, both sums over `k = 1, …, n`. -/
noncomputable def lehmer (q : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ q) / ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (q - 1)

theorem main :
    ∀ q : ℝ, -1 < q → q < 0 → ∃ n₀ : ℕ, 1 < n₀ ∧ ∀ n ≥ n₀,
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) <
        Real.exp ((n : ℝ) / lehmer q n) * Real.log ((n : ℝ) / lehmer q n) := by
  sorry

end OMA.S_mo_362866
