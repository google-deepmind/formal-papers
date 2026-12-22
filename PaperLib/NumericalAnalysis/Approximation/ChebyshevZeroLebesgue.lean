module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2

import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.ZeroLebesgue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# First-Kind Chebyshev-Zero Lebesgue Constants

This module provides the endpoint Lebesgue value `Polynomial.Chebyshev.chebyshevZeroEndpoint`
$\mu_q = \frac{1}{q} \sum_{j=0}^{q-1} \cot\frac{(2j+1)\pi}{4q}$ and compatibility wrappers
delegating the first-kind Chebyshev-zero trigonometric basis identity, endpoint evaluation
$\lambda_n^{\mathrm{Cheb}}(1) = \mu_{n+1}$, logarithmic Lebesgue-constant bounds, and
operator-norm divergence $\|L_n^{\mathrm{Cheb}}\| \to +\infty$ to
`PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.ZeroLebesgue`.

## Main declarations

* `Polynomial.Chebyshev.mul_eval_basis_chebyshevZero_cos`: closed trigonometric formula for the
  first-kind Chebyshev-zero Lagrange cardinal basis.
* `Polynomial.Chebyshev.chebyshevZeroEndpoint`,
  `Polynomial.Chebyshev.lebesgueFunction_chebyshevZero_one_eq_endpoint`,
  `Polynomial.Chebyshev.chebyshevZeroEndpoint_le_lebesgueConstant`,
  `Polynomial.Chebyshev.two_div_pi_log_sub_le_chebyshevZeroEndpoint`,
  `Polynomial.Chebyshev.chebyshevZeroEndpoint_le_two_div_pi_log_add`: the endpoint Lebesgue value
  $\mu_q$, its exact equality with $\lambda_n^{\mathrm{Cheb}}(1)$, and two-sided
  $\frac{2}{\pi} \log q + O(1)$ bounds.
* `Polynomial.Chebyshev.lebesgueConstant_chebyshevZero_le_two_pi_add`,
  `Polynomial.Chebyshev.exists_lebesgueConstant_chebyshevZeroNode_le`,
  `Polynomial.Chebyshev.exists_norm_chebyshevZeroProjector_le`,
  `Polynomial.Chebyshev.tendsto_norm_chebyshevZero_atTop`: $O(\log(n + 1))$ upper bounds on
  $\Lambda_n^{\mathrm{Cheb}}$ and norm divergence $\|L_n^{\mathrm{Cheb}}\| \to +\infty$.

## References

* J.D. Mireles James, Francis Motta, Vincent Naudot, *State dependent delay maps: numerical
  algorithms and dynamics of projections*, arXiv:2211.09914 (2022) (source licensed under CC0
  1.0).
-/

public section

open Filter Set Topology
open scoped Polynomial Real

namespace Polynomial.Chebyshev

/-! ### Closed trigonometric basis formula and endpoint Lebesgue constant -/

/-- Closed trigonometric identity for the first-kind Chebyshev-zero Lagrange basis polynomials:
`(cos θ - x_j) * ℓ_j(cos θ) = ((-1)^j * sin θ_j * cos((n + 1) θ)) / (n + 1)`, where
`θ_j = (2j + 1)π / (2(n + 1))`. -/
theorem mul_eval_basis_chebyshevZero_cos (n : ℕ) (j : Fin (n + 1)) (θ : ℝ) :
    (Real.cos θ - chebyshevZeroNode n j) *
        (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos θ) =
      ((-1 : ℝ) ^ j.val *
        Real.sin (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))) *
        Real.cos (((n + 1 : ℕ) : ℝ) * θ)) / (n + 1 : ℝ) := by
  rw [mul_eval_basis_chebyshevZeroNode_cos n j θ]
  push_cast
  ring

/-- The endpoint Lebesgue value $\mu_q = \frac{1}{q} \sum_{j=0}^{q-1} \cot\frac{(2j+1)\pi}{4q}$
for the $q$-point first-kind Chebyshev zero grid (`0` when `q = 0`). -/
@[expose]
noncomputable def chebyshevZeroEndpoint (q : ℕ) : ℝ :=
  (q : ℝ)⁻¹ * ∑ j : Fin q,
    Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))) /
      Real.sin (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ)))

/-- Explicit trigonometric formula for `Polynomial.Chebyshev.chebyshevZeroEndpoint`. -/
theorem chebyshevZeroEndpoint_def (q : ℕ) :
    chebyshevZeroEndpoint q =
      (q : ℝ)⁻¹ * ∑ j : Fin q,
        Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))) /
          Real.sin (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))) :=
  rfl

/-- At `q = 0`, `chebyshevZeroEndpoint 0 = 0`. -/
@[simp, grind =]
theorem chebyshevZeroEndpoint_zero : chebyshevZeroEndpoint 0 = 0 := by
  simp [chebyshevZeroEndpoint]

/-- At `q = 1`, `chebyshevZeroEndpoint 1 = 1`. -/
@[simp, grind =]
theorem chebyshevZeroEndpoint_one : chebyshevZeroEndpoint 1 = 1 := by
  simp [chebyshevZeroEndpoint, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Cotangent form of `Polynomial.Chebyshev.chebyshevZeroEndpoint`. -/
theorem chebyshevZeroEndpoint_eq_sum_cot (q : ℕ) :
    chebyshevZeroEndpoint q =
      (q : ℝ)⁻¹ * ∑ j : Fin q,
        (Real.tan (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))))⁻¹ := by
  rw [chebyshevZeroEndpoint_def]
  refine congr_arg ((q : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Real.tan_eq_sin_div_cos, inv_div]

/-- Exact value of the first-kind Chebyshev Lebesgue function at the right endpoint `x = 1`:
`lebesgueFunction (-1) 1 (chebyshevZeroNode n) 1 = chebyshevZeroEndpoint (n + 1)`. -/
theorem lebesgueFunction_chebyshevZero_one_eq_endpoint (n : ℕ) :
    Lagrange.lebesgueFunction (-1) 1 (chebyshevZeroNode n) ⟨1, by norm_num⟩ =
      chebyshevZeroEndpoint (n + 1) := by
  rw [lebesgueFunction_chebyshevZeroNode_one, chebyshevZeroEndpoint_def, one_div]
  push_cast
  rfl

/-- The endpoint Lebesgue value bounds the full Chebyshev-zero Lebesgue constant from below. -/
theorem chebyshevZeroEndpoint_le_lebesgueConstant (n : ℕ) :
    chebyshevZeroEndpoint (n + 1) ≤ Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) := by
  rw [← lebesgueFunction_chebyshevZero_one_eq_endpoint n,
    lebesgueConstant_chebyshevZeroNode_eq_lebesgueFunction_one n]

/-- Logarithmic lower bound on the endpoint Lebesgue value:
for every $q \ge 1$, $\frac{2}{\pi} \log q - \frac{\pi}{4} \le \mu_q$. -/
theorem two_div_pi_log_sub_le_chebyshevZeroEndpoint {q : ℕ} (hq : 1 ≤ q) :
    (2 / Real.pi) * Real.log q - Real.pi / 4 ≤ chebyshevZeroEndpoint q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have h1 := log_le_lebesgueConstant_chebyshevZeroNode n
  rw [lebesgueConstant_chebyshevZeroNode_eq_lebesgueFunction_one n,
    lebesgueFunction_chebyshevZero_one_eq_endpoint n] at h1
  push_cast at h1 ⊢
  linarith [Real.pi_pos]

/-- Logarithmic upper bound on the endpoint Lebesgue value:
for every $q \ge 1$, $\mu_q \le \frac{2}{\pi} \log q + \frac{6}{\pi} + 1$. -/
theorem chebyshevZeroEndpoint_le_two_div_pi_log_add {q : ℕ} (hq : 1 ≤ q) :
    chebyshevZeroEndpoint q ≤ (2 / Real.pi) * Real.log q + 6 / Real.pi + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have h1 := lebesgueConstant_chebyshevZeroNode_le n
  rw [lebesgueConstant_chebyshevZeroNode_eq_lebesgueFunction_one n,
    lebesgueFunction_chebyshevZero_one_eq_endpoint n] at h1
  have hpi : 0 < 6 / Real.pi := div_pos (by norm_num) Real.pi_pos
  push_cast at h1 ⊢
  linarith

/-! ### Logarithmic upper and lower bounds on the Chebyshev-zero Lebesgue constant -/

/-- Explicit logarithmic upper bound on the first-kind Chebyshev-zero Lebesgue constant:
for every $n \in \mathbb{N}$, $\Lambda_n^{\mathrm{Cheb}} \le 2\pi + 6 + 3 \log(n + 1)$. -/
theorem lebesgueConstant_chebyshevZero_le_two_pi_add (n : ℕ) :
    Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) ≤
      2 * Real.pi + 6 + 3 * Real.log ((n + 1 : ℕ) : ℝ) := by
  have h1 := lebesgueConstant_chebyshevZeroNode_le n
  have hpi : 2 / Real.pi ≤ 3 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  push_cast
  nlinarith [Real.pi_pos]

/-- Logarithmic upper bound on the first-kind Chebyshev-zero Lebesgue constant with explicit
multiplicative constant. -/
theorem exists_lebesgueConstant_chebyshevZeroNode_le :
    ∃ C > 0, ∀ n : ℕ,
      Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) ≤
        C * (1 + Real.log (n + 1 : ℝ)) := by
  refine ⟨1, one_pos, fun n ↦ ?_⟩
  have h1 := lebesgueConstant_chebyshevZeroNode_le n
  have hpi : 2 / Real.pi ≤ 1 :=
    (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  nlinarith

/-- Logarithmic operator-norm bound for first-kind Chebyshev-zero interpolation:
there exists `C > 0` such that `‖chebyshevZeroProjector n‖ ≤ C * (1 + log (n + 1))`
for all `n : ℕ`. -/
theorem exists_norm_chebyshevZeroProjector_le :
    ∃ C > 0, ∀ n : ℕ, ‖chebyshevZeroProjector n‖ ≤ C * (1 + Real.log (n + 1 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_lebesgueConstant_chebyshevZeroNode_le
  refine ⟨C, hC, fun n ↦ ?_⟩
  rw [chebyshevZeroProjector_def, Lagrange.norm_nodalProjector_eq_lebesgueConstant
    (chebyshevZeroNode_mem_Icc n) (injective_chebyshevZeroNode n)]
  exact hbd n

/-- Unbounded growth of the first-kind Chebyshev-zero interpolation operator norm:
`‖chebyshevZeroProjector n‖ → +∞` as `n → ∞`. -/
theorem tendsto_norm_chebyshevZero_atTop :
    Tendsto (fun n ↦ ‖chebyshevZeroProjector n‖) atTop atTop :=
  tendsto_norm_chebyshevZeroProjector_atTop

end Polynomial.Chebyshev

end
