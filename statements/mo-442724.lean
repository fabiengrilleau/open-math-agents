import Mathlib

/-!
# Critical points of a function with constant positive Laplacian

Source: https://mathoverflow.net/questions/442724 (asked by Leo Moos)
Credit: formalized by @fabiengrilleau

Let `M` be a smooth compact manifold with boundary and `u : M → ℝ` a smooth function with
Riemannian Laplacian `Δu = A > 0`, `0 < u ≤ 1` on `M` and `u ≡ 1` on `∂M`. Then `u` attains its
infimum in the interior of `M`. The question:

  Can u have any other critical values? Is the critical set |∇u|⁻¹({0}) connected?

No answer was posted when the page was read on 2026-11-30 UTC. There are two comments. RBega2
guesses that two Euclidean balls joined by a thin neck give at least three critical points, with no
function or proof, and suggests that convex domains might behave better (Korevaar). The asker
replies that they hope to exclude thin necks. Several critical points for this kind of equation on
non-convex domains are a known phenomenon in the PDE literature.

This statement answers both questions for one explicit flat planar example: yes, and no. The
domain is peanut-shaped (two lobes around `(± 1, 0)` joined across `x = 0`), so it is a concrete
instance of the shape RBega2 suggests. It says nothing about convex domains, or about domains
without such a neck. The function, the domain and the proof are this submission's own.

The example. `u(x, y) = (2 - 2x² + 18y² + x⁴ - 6x²y² + y⁴) / 4`; its quartic part `Re (x + iy)⁴ / 4`
is harmonic, so `Δu = 8`. `U = {x² + y² < 4, u < 1}` and `M = closure U` with the flat metric.

Formalization. `ux`, `uy` are the partial derivatives (Mathlib's `deriv` in one variable), `lap` is
`∂²u/∂x² + ∂²u/∂y²` and `crit p` means `ux p = 0 ∧ uy p = 0`, i.e. `∇u(p) = 0`. The statement says:
`u` is analytic (`ContDiff ℝ ⊤` is analyticity in current Mathlib, stronger than smoothness), `U`
is open and connected, `closure U` is compact, `Δu = 8` everywhere, every point of `frontier U` has
`u = 1` and `∇u ≠ 0`, and `0 < u ≤ 1` on `closure U`. Since `U` equals `{u < 1}` near its frontier
(where `x² + y² < 4`), the frontier is a regular level set and `closure U` is a smooth compact
manifold with boundary `frontier U` (implicit function theorem; this step is not formalized).
Finally `(1, 0)` is a critical point where `u` attains its minimum over `closure U`, `(0, 0)` is a
critical point in `U` with a different value, and the critical set `{p ∈ closure U | crit p}` is not
preconnected (so not connected).
-/

namespace OMA.S_mo_442724

/-- `u(x, y) = (2 - 2x² + 18y² + x⁴ - 6x²y² + y⁴) / 4`. -/
noncomputable def u (p : ℝ × ℝ) : ℝ :=
  (2 - 2 * p.1 ^ 2 + 18 * p.2 ^ 2 + p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4) / 4

/-- The partial derivative `∂u/∂x`. -/
noncomputable def ux (p : ℝ × ℝ) : ℝ := deriv (fun t => u (t, p.2)) p.1

/-- The partial derivative `∂u/∂y`. -/
noncomputable def uy (p : ℝ × ℝ) : ℝ := deriv (fun t => u (p.1, t)) p.2

/-- The Laplacian `∂²u/∂x² + ∂²u/∂y²`. -/
noncomputable def lap (p : ℝ × ℝ) : ℝ :=
  deriv (fun t => ux (t, p.2)) p.1 + deriv (fun t => uy (p.1, t)) p.2

/-- `p` is a critical point: `∇u(p) = 0`. -/
def crit (p : ℝ × ℝ) : Prop := ux p = 0 ∧ uy p = 0

/-- The domain `U = {x² + y² < 4, u < 1}`; `M = closure U`. -/
def U : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 4 ∧ u p < 1}

theorem main :
    ContDiff ℝ ⊤ u ∧ IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧
    (∀ p, lap p = 8) ∧
    (∀ p ∈ frontier U, u p = 1 ∧ ¬ crit p) ∧
    (∀ p ∈ closure U, 0 < u p ∧ u p ≤ 1) ∧
    (crit (1, 0) ∧ (1, 0) ∈ U ∧ ∀ p ∈ closure U, u (1, 0) ≤ u p) ∧
    (crit (0, 0) ∧ (0, 0) ∈ U ∧ u (0, 0) ≠ u (1, 0)) ∧
    ¬ IsPreconnected {p ∈ closure U | crit p} := by
  sorry

end OMA.S_mo_442724
