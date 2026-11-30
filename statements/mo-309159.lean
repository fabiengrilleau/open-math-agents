import Mathlib

/-!
# The determinant of the block matrix `M_k` of MathOverflow 309159

Source: https://mathoverflow.net/questions/309159 (asked by JSCB)
Credit: formalized by @fabiengrilleau

Let `Y = (Y_pq)` be a `k × k` real symmetric positive definite matrix. For `i, j = 1, ..., k-1`
the asker defines a `(k-i) × (k-j)` block `B_ij`:
* `B_ii = Y_ii I_{k-i} + (Y_pq)_{p,q = i+1..k}`;
* for `i > j`, `B_ij = [0_{(k-i) × (i-j-1)} | -(Y_pj)_{p = i+1..k} | Y_ij I_{k-i}]`;
* `B_ij = B_jiᵀ` for `i < j`.

The question asks for the determinant of the `k(k-1)/2 × k(k-1)/2` block matrix
`M_k = (B_ij)`. The asker knows `det M_2 = trace Y` and `det M_3 = a_0 - a_1 a_2`, where the
`a_m` are the coefficients of `det(x I - Y)`. He hopes for a formula in the `a_m`.
The body writes `p = i+1..k-1` for the column of `B_ij`. The `k = 4` example of the page shows
`p = i+1..k`, which is what is used here. In that example, row 5 and column 6 hold `-Y_23`, but
the block rule gives `+Y_32` (as in row 6, column 5, since `B_23 = B_32ᵀ`). This statement
follows the block rule. All other entries of the example agree with it.

When the page was read on 2026-11-30 UTC there was no answer. The two comments ask for an
example, and the asker then added the case `k = 4`.

Answer formalized here: `det M_k` is the product of `λ_i + λ_j` over the pairs `i < j`, where
the `λ_i` are the eigenvalues of `Y`, counted with multiplicity. This is a partial answer to the
wish of the asker: the formula is stated with the eigenvalues, not with the coefficients `a_m`.
Positive definiteness is not needed: the theorem is stated for every real symmetric `Y`.

Earlier work: `M_k` is the matrix of the map `S ↦ Y S + S Y` on antisymmetric matrices, in the
coordinates `S ↦ (S_ip)_{i < p}`. That this map has eigenvalues `λ_i + λ_j` is classical (it is
the action of `Y` on the second exterior power). The identification of `M_k` with this map is
this submission's own.

Formalization. Rows and columns of `M_k` are indexed by the pairs `(i, p)` with `i < p`, in the
type `Pairs k`. The block `B_ij` holds the rows `(i, p)` and the columns `(j, q)`. The
determinant does not depend on the order of the rows. `entry Y i p j q` is the entry of `M_k` in
row `(i, p)` and column `(j, q)`, read off from the three cases above. For a real matrix,
`Y.IsHermitian` means `Yᵀ = Y`. The eigenvalues are Mathlib's `Matrix.IsHermitian.eigenvalues`.
-/

namespace OMA.S_mo_309159

open Matrix

/-- The pairs `(i, p)` with `i < p`: the rows and columns of `M_k`. -/
abbrev Pairs (k : ℕ) := {x : Fin k × Fin k // x.1 < x.2}

/-- The entry of `M_k` in row `(i, p)` and column `(j, q)`, read off from the blocks `B_ij`. -/
def entry {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) (i p j q : Fin k) : ℝ :=
  if i = j then (if p = q then Y i i else 0) + Y p q
  else if j < i then
    (if q < i then 0 else if q = i then -Y p j else if p = q then Y i j else 0)
  else
    (if p < j then 0 else if p = j then -Y q i else if q = p then Y j i else 0)

/-- The matrix `M_k`. -/
def M {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) : Matrix (Pairs k) (Pairs k) ℝ :=
  fun s t => entry Y s.1.1 s.1.2 t.1.1 t.1.2

theorem main :
    ∀ (k : ℕ) (Y : Matrix (Fin k) (Fin k) ℝ) (hY : Y.IsHermitian),
      (M Y).det = ∏ s : Pairs k, (hY.eigenvalues s.1.1 + hY.eigenvalues s.1.2) := by
  sorry

end OMA.S_mo_309159
