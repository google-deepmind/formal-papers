module

public import PaperLib.NumericalAnalysis.RootFinding.JetAsymptotics
public import PaperLib.NumericalAnalysis.RootFinding.SchroederBranch

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Two-Point Multipoint Root-Finding Methods and Schröder Root-Ratio Transfer

This module develops two-point iterative root-finding methods without memory for simple and
multiple analytic zeros, deriving exact fourth-order asymptotic Taylor jets, sharp weight-jet
conditions, asymptotic error constants, local ball contraction, and multiple-zero root-ratio
transfers:

1. **Newton's one-point method and predictor ratio jet (`newtonStep`)**: exact fourth-order Taylor
   jets of the Newton error `newtonStep f x - α` and the predictor-to-base ratio
   `f (newtonStep f x) / f x` at a simple zero `α`, quadratic asymptotic error constant `d₁`, and
   local quadratic ball convergence.
2. **Simple-zero two-point weight-function family (`twoPointWeightStep`)**: general fourth-order
   jet of `twoPointWeightStep p f x - α` in terms of `(d₁, d₂, d₃)` and `(p 0, p' 0, p'' 0)`,
   necessity and sufficiency of `p 0 = 1 ∧ deriv p 0 = 2` for fourth-order convergence across all
   simple-zero analytic functions, fourth-order asymptotic error constant
   `((-2 * d₁ * d₂ + (10 - p'' 0) * d₁ ^ 3) / 2)`, local quartic ball convergence, and King's
   one-parameter rational family `kingWeight`.
3. **Chun's reciprocal-weight two-point family (`chunStep`)**: global pointwise reduction
   `chunStep h f = twoPointWeightStep (fun u ↦ (h u)⁻¹) f`, general fourth-order jet under
   `h 0 = 1`, cubic error constant `(2 + h' 0) * d₁ ^ 2`, and sharp fourth-order convergence under
   `h 0 = 1 ∧ deriv h 0 = -2` with error constant `((-2 * d₁ * d₂ + (2 + h'' 0) * d₁ ^ 3) / 2)`.
4. **Multiple-zero Schröder step and two-point root-ratio transfer**: `schroederStep`, quadratic
   convergence and agreement with `newtonStep` on any analytic `m`-th root branch `F`, the
   branch-parametric step `schroederTwoPointBranchStep` and its local reduction to
   `twoPointWeightStep P F`, the fourth-order jet polynomial `schroederTwoPointJetPoly`, the
   canonical complex step `schroederTwoPointStep` with exact fourth-order `(S₂, S₃, S₄)` jet and
   error constant, sectorial agreement with the `α`-free `principalTwoPointStep` on `ℂ`, and full
   two-sided real neighborhood fourth-order convergence of `oddRealTwoPointStep` on `ℝ` for odd
   multiplicity `m`.

## Main declarations

All public declarations live in `namespace PaperLib.NumericalAnalysis`.

- **Newton's method**: `newtonStep`, `newtonStep_def`, `newtonStep_of_map_eq_zero`,
  `IsSimpleZero.hasJetAt_newtonStep_sub`, `IsSimpleZero.hasJetAt_newtonRatio`,
  `IsSimpleZero.hasAsymptoticErrorConst_newtonStep`,
  `IsSimpleZero.hasConvergenceOrderAt_newtonStep`,
  `IsSimpleZero.exists_ball_iterate_tendsto_newtonStep`.
- **Two-point weight-function family**: `twoPointWeightStep`, `twoPointWeightStep_def`,
  `twoPointWeightStep_of_map_eq_zero`, `IsSimpleZero.hasJetAt_twoPointWeightStep_sub`,
  `IsSimpleZero.hasAsymptoticErrorConst_twoPointWeightStep`,
  `IsSimpleZero.hasConvergenceOrderAt_twoPointWeightStep`,
  `IsSimpleZero.exists_ball_iterate_tendsto_twoPointWeightStep`,
  `forall_hasConvergenceOrderAt_twoPointWeightStep_iff`.
- **Chun's reciprocal-weight family**: `chunStep`, `chunStep_def`, `chunStep_of_map_eq_zero`,
  `chunStep_eq_twoPointWeightStep`, `IsSimpleZero.hasJetAt_chunStep_sub`,
  `IsSimpleZero.hasAsymptoticErrorConst_chunStep_three`,
  `IsSimpleZero.hasAsymptoticErrorConst_chunStep`, `IsSimpleZero.hasConvergenceOrderAt_chunStep`,
  `forall_hasConvergenceOrderAt_chunStep_iff`.
- **Multiple-zero Schröder & root-ratio two-point families**: `schroederStep`, `schroederStep_def`,
  `schroederStep_one_eq_newtonStep`, `schroederStep_of_map_eq_zero`,
  `schroederStep_eq_newtonStep_of_pow_eq`, `IsMultipleZero.hasAsymptoticErrorConst_schroederStep`,
  `IsMultipleZero.hasConvergenceOrderAt_schroederStep`, `schroederTwoPointBranchStep`,
  `schroederTwoPointBranchStep_def`, `schroederTwoPointBranchStep_eq_twoPointWeightStep`,
  `schroederTwoPointJetPoly`, `schroederTwoPointJetPoly_def`,
  `IsMultipleZero.hasJetAt_schroederTwoPointBranchStep_sub`, `schroederTwoPointStep`,
  `schroederTwoPointStep_def`, `IsMultipleZero.hasJetAt_schroederTwoPointStep_sub`,
  `IsMultipleZero.hasAsymptoticErrorConst_schroederTwoPointStep`,
  `IsMultipleZero.hasConvergenceOrderAt_schroederTwoPointStep`, `principalTwoPointStep`,
  `principalTwoPointStep_def`, `IsMultipleZero.principalTwoPointStep_one_eq_schroederTwoPointStep`,
  `IsMultipleZero.principalTwoPointStep_eq_schroederTwoPointStep_of_abs_arg_lt`,
  `oddRealTwoPointStep`, `oddRealTwoPointStep_def`,
  `IsMultipleZero.hasJetAt_oddRealTwoPointStep_sub`,
  `IsMultipleZero.hasAsymptoticErrorConst_oddRealTwoPointStep`,
  `IsMultipleZero.hasConvergenceOrderAt_oddRealTwoPointStep`, `kingWeight`,
  `IsSimpleZero.hasAsymptoticErrorConst_king`.

## References

* Miodrag S. Petkovic, Ljiljana D. Petkovic, *On root-ratio multipoint methods for finding
  multiple zeros of univariate functions*, arXiv:1809.09518 (2018) (source licensed under CC BY
  4.0).
-/

public section

open Asymptotics Filter Function Polynomial Topology

namespace PaperLib.NumericalAnalysis

/-! ### Degree-4 jet polynomial algebra helpers -/

section JetPolyHelpers

private noncomputable def jet4 {R : Type*} [Semiring R] (a₀ a₁ a₂ a₃ a₄ : R) : Polynomial R :=
  Polynomial.C a₀ + Polynomial.monomial 1 a₁ + Polynomial.monomial 2 a₂ +
    Polynomial.monomial 3 a₃ + Polynomial.monomial 4 a₄

private lemma coeff_jet4_zero {R : Type*} [Semiring R] (a₀ a₁ a₂ a₃ a₄ : R) :
    (jet4 a₀ a₁ a₂ a₃ a₄).coeff 0 = a₀ := by simp [jet4, coeff_monomial]

private lemma jet4_zero {R : Type*} [Semiring R] (a₁ a₂ a₃ a₄ : R) :
    jet4 0 a₁ a₂ a₃ a₄ = Polynomial.monomial 1 a₁ + Polynomial.monomial 2 a₂ +
      Polynomial.monomial 3 a₃ + Polynomial.monomial 4 a₄ := by simp [jet4]

private lemma jet4_zero_zero {R : Type*} [Semiring R] (a₂ a₃ a₄ : R) :
    jet4 0 0 a₂ a₃ a₄ =
      Polynomial.monomial 2 a₂ + Polynomial.monomial 3 a₃ + Polynomial.monomial 4 a₄ := by
  simp [jet4]

private lemma jet4_ext {R : Type*} [Semiring R] {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : R}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    jet4 a₀ a₁ a₂ a₃ a₄ = jet4 b₀ b₁ b₂ b₃ b₄ := by subst h₀ h₁ h₂ h₃ h₄; rfl

private lemma truncPoly_one_jet4 {R : Type*} [Semiring R] (a₀ a₁ a₂ a₃ a₄ : R) :
    truncPoly 1 (jet4 a₀ a₁ a₂ a₃ a₄) = Polynomial.C a₀ + Polynomial.monomial 1 a₁ := by
  simp [truncPoly_def, Finset.sum_range_succ, jet4, coeff_monomial]

private lemma truncPoly_two_jet4 {R : Type*} [Semiring R] (a₀ a₁ a₂ a₃ a₄ : R) :
    truncPoly 2 (jet4 a₀ a₁ a₂ a₃ a₄) =
      Polynomial.C a₀ + Polynomial.monomial 1 a₁ + Polynomial.monomial 2 a₂ := by
  simp [truncPoly_def, Finset.sum_range_succ, jet4, coeff_monomial]

private lemma jet4_sub {R : Type*} [Ring R] (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : R) :
    jet4 a₀ a₁ a₂ a₃ a₄ - jet4 b₀ b₁ b₂ b₃ b₄ =
      jet4 (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) (a₄ - b₄) := by
  simp only [jet4, map_sub]; abel

private lemma truncPoly_four_mul_jet4 {R : Type*} [CommRing R]
    (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : R) :
    truncPoly 4 (jet4 a₀ a₁ a₂ a₃ a₄ * jet4 b₀ b₁ b₂ b₃ b₄) =
      jet4 (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀)
        (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀)
        (a₀ * b₄ + a₁ * b₃ + a₂ * b₂ + a₃ * b₁ + a₄ * b₀) := by
  have hexpand : jet4 a₀ a₁ a₂ a₃ a₄ * jet4 b₀ b₁ b₂ b₃ b₄ =
      (monomial 0 a₀ + monomial 1 a₁ + monomial 2 a₂ + monomial 3 a₃ + monomial 4 a₄) *
        (monomial 0 b₀ + monomial 1 b₁ + monomial 2 b₂ + monomial 3 b₃ + monomial 4 b₄) := by
    simp only [jet4, monomial_zero_left]
  rw [hexpand, truncPoly_def]
  simp only [add_mul, mul_add, monomial_mul_monomial]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_add,
    coeff_monomial_apply, Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, add_zero]
  rw [monomial_zero_left]
  exact jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma truncPoly_mul_invJetPoly_eq {𝕜 : Type*} [Field 𝕜] (N : ℕ)
    {P Q B : Polynomial 𝕜} (hQ0 : Q.coeff 0 ≠ 0) (hQB : truncPoly N (Q * B) = 1) :
    truncPoly N (P * invJetPoly N Q) = truncPoly N (P * B) := by
  calc
    truncPoly N (P * invJetPoly N Q)
      = truncPoly N (P * invJetPoly N Q * truncPoly N (Q * B)) := by rw [hQB, mul_one]
    _ = truncPoly N (P * invJetPoly N Q * (Q * B)) := truncPoly_mul_right N _ _
    _ = truncPoly N (Q * invJetPoly N Q * (P * B)) := by congr 1; ring
    _ = truncPoly N (truncPoly N (Q * invJetPoly N Q) * (P * B)) :=
        (truncPoly_mul_left N _ _).symm
    _ = truncPoly N (P * B) := by rw [truncPoly_mul_invJetPoly N hQ0, one_mul]

private lemma inv_jet4_unit {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ : R) :
    truncPoly 4 (jet4 1 b₁ b₂ b₃ b₄ *
      jet4 1 (-b₁) (b₁ ^ 2 - b₂) (-b₁ ^ 3 + 2 * b₁ * b₂ - b₃)
        (b₁ ^ 4 - 3 * b₁ ^ 2 * b₂ + 2 * b₁ * b₃ + b₂ ^ 2 - b₄)) = 1 := by
  rw [truncPoly_four_mul_jet4, show (1 : Polynomial R) = jet4 1 0 0 0 0 by simp [jet4]]
  exact jet4_ext (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma HasJetAt.of_jet4_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : 𝕜}
    (hf : HasJetAt f α N (jet4 a₀ a₁ a₂ a₃ a₄))
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    HasJetAt f α N (jet4 b₀ b₁ b₂ b₃ b₄) := by rwa [← h₀, ← h₁, ← h₂, ← h₃, ← h₄]

private lemma taylorJetPoly_two_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] (p : 𝕜 → 𝕜) :
    taylorJetPoly p 0 2 = Polynomial.C (p 0) + Polynomial.monomial 1 (deriv p 0) +
      Polynomial.monomial 2 (iteratedDeriv 2 p 0 / 2) := by
  simp [taylorJetPoly_def, Finset.sum_range_succ, Nat.factorial]

private lemma taylorJetPoly_four_eq_jet4 {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (g : 𝕜 → 𝕜) (α : 𝕜) {c : ℕ → 𝕜}
    (hc : ∀ r ≤ 4, iteratedDeriv r g α / (r.factorial : 𝕜) = c r) :
    taylorJetPoly g α 4 = jet4 (c 0) (c 1) (c 2) (c 3) (c 4) := by
  rw [taylorJetPoly_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, monomial_zero_left]
  rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), hc 4 (by decide)]
  rfl

private lemma truncPoly_two_mul_quad {R : Type*} [CommRing R] (a₁ a₂ b₁ b₂ : R) :
    truncPoly 2 ((Polynomial.C 1 + Polynomial.monomial 1 a₁ + Polynomial.monomial 2 a₂) *
      (Polynomial.C 1 + Polynomial.monomial 1 (-b₁) + Polynomial.monomial 2 (b₁ ^ 2 - b₂))) =
      Polynomial.C 1 + Polynomial.monomial 1 (a₁ - b₁) +
        Polynomial.monomial 2 (a₂ - a₁ * b₁ + b₁ ^ 2 - b₂) := by
  rw [show Polynomial.C 1 + Polynomial.monomial 1 a₁ + Polynomial.monomial 2 a₂ =
      jet4 1 a₁ a₂ 0 0 by simp [jet4],
    show Polynomial.C 1 + Polynomial.monomial 1 (-b₁) + Polynomial.monomial 2 (b₁ ^ 2 - b₂) =
      jet4 1 (-b₁) (b₁ ^ 2 - b₂) 0 0 by simp [jet4],
    ← truncPoly_truncPoly_of_le (by decide : 2 ≤ 4), truncPoly_four_mul_jet4, truncPoly_two_jet4,
    mul_one, show 1 * -b₁ + a₁ * 1 = a₁ - b₁ by ring,
    show 1 * (b₁ ^ 2 - b₂) + a₁ * -b₁ + a₂ * 1 = a₂ - a₁ * b₁ + b₁ ^ 2 - b₂ by ring]

private lemma hasJetAt_div_two_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f g : 𝕜 → 𝕜} {a₁ a₂ b₁ b₂ : 𝕜}
    (hf : HasJetAt f 0 2 (Polynomial.C 1 + Polynomial.monomial 1 a₁ + Polynomial.monomial 2 a₂))
    (hg : HasJetAt g 0 2 (Polynomial.C 1 + Polynomial.monomial 1 b₁ + Polynomial.monomial 2 b₂)) :
    HasJetAt (fun u ↦ f u / g u) 0 2
      (Polynomial.C 1 + Polynomial.monomial 1 (a₁ - b₁) +
        Polynomial.monomial 2 (a₂ - a₁ * b₁ + b₁ ^ 2 - b₂)) := by
  have hQ0 : (Polynomial.C 1 + Polynomial.monomial 1 b₁ + Polynomial.monomial 2 b₂).coeff 0 ≠ 0 :=
    by simp [coeff_monomial]
  have hQB : truncPoly 2 ((Polynomial.C 1 + Polynomial.monomial 1 b₁ + Polynomial.monomial 2 b₂) *
      (Polynomial.C 1 + Polynomial.monomial 1 (-b₁) +
        Polynomial.monomial 2 (b₁ ^ 2 - b₂))) = 1 := by
    rw [truncPoly_two_mul_quad, sub_self, show b₂ - b₁ * b₁ + b₁ ^ 2 - b₂ = 0 by ring]; simp
  have hdiv := hf.div hg hQ0
  rwa [truncPoly_mul_invJetPoly_eq 2 hQ0 hQB, truncPoly_two_mul_quad] at hdiv

private lemma hasJetAt_add_C_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Φ : 𝕜 → 𝕜} {α : 𝕜} {N : ℕ} {P : Polynomial 𝕜} :
    HasJetAt Φ α N (Polynomial.C α + P) ↔ HasJetAt (fun x ↦ Φ x - α) α N P :=
  ⟨fun h ↦ by simpa only [add_sub_cancel_left] using h.sub (HasJetAt.const α α N),
   fun h ↦ HasJetAt.congr (Eventually.of_forall fun x ↦ add_sub_cancel α (Φ x))
     ((HasJetAt.const α α N).add h)⟩

private lemma hasAsymptoticErrorConst_of_hasJetAt_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Φ : 𝕜 → 𝕜} {α c : 𝕜} {N p : ℕ} {P : Polynomial 𝕜}
    (hΦ : HasJetAt (fun x ↦ Φ x - α) α N P) (hp1 : 1 ≤ p) (hpN : p ≤ N)
    (hc : P.coeff p = c) (hvan : ∀ j < p, P.coeff j = 0) :
    HasAsymptoticErrorConst Φ α p c := by
  have hjet : HasJetAt Φ α N (Polynomial.C α + P) := hasJetAt_add_C_iff.mpr hΦ
  have hp0 : p ≠ 0 := by lia
  rw [← hc, show P.coeff p = (Polynomial.C α + P).coeff p by simp [coeff_C, hp0]]
  refine hjet.hasAsymptoticErrorConst hp1 hpN (by simp [hvan 0 hp1]) fun j _ hjp ↦ ?_
  simp [coeff_C, show j ≠ 0 by lia, hvan j hjp]

private lemma hasAsymptoticErrorConst_four_of_monomial {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Φ : 𝕜 → 𝕜} {α a₂ a₃ a₄ c : 𝕜}
    (hΦ : HasJetAt (fun x ↦ Φ x - α) α 4
      (Polynomial.monomial 2 a₂ + Polynomial.monomial 3 a₃ + Polynomial.monomial 4 a₄))
    (h₂ : a₂ = 0) (h₃ : a₃ = 0) (h₄ : a₄ = c) :
    HasAsymptoticErrorConst Φ α 4 c := by
  rw [h₂, h₃, h₄, monomial_zero_right, monomial_zero_right, zero_add, zero_add] at hΦ
  exact hasAsymptoticErrorConst_of_hasJetAt_sub hΦ (by decide) le_rfl (by simp) fun j hj ↦ by
    simp [coeff_monomial, hj.ne']

end JetPolyHelpers

/-! ### 1. Newton's One-Point Method and Predictor Ratio Jet -/

section NewtonDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Single Newton iteration step `x - f x / deriv f x` for a scalar map `f : 𝕜 → 𝕜`. -/
noncomputable def newtonStep (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 := x - f x / deriv f x

/-- Unfolding equation for `newtonStep`. -/
theorem newtonStep_def (f : 𝕜 → 𝕜) (x : 𝕜) : newtonStep f x = x - f x / deriv f x := by rfl

@[simp, grind =]
theorem newtonStep_of_map_eq_zero {f : 𝕜 → 𝕜} {x : 𝕜} (hx : f x = 0) : newtonStep f x = x := by
  simp [newtonStep_def, hx]

/-- A simple zero `α` of `f` is a fixed point of `newtonStep f`. -/
theorem IsSimpleZero.newtonStep_self {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    newtonStep f α = α := newtonStep_of_map_eq_zero h.map_eq_zero

end NewtonDefs

section NewtonJets

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

private lemma hasJetAt_normalized_cofactor_four {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    HasJetAt (fun x ↦ multipleZeroCofactor f α 1 x / deriv f α) α 4
      (jet4 1 (simpleTaylorRatio f α 1) (simpleTaylorRatio f α 2)
        (simpleTaylorRatio f α 3) (simpleTaylorRatio f α 4)) := by
  have h1 : IsMultipleZero f α 1 := h.isMultipleZero_one
  have han : AnalyticAt 𝕜 (fun x ↦ multipleZeroCofactor f α 1 x / deriv f α) α :=
    h1.analyticAt_cofactor.div analyticAt_const h.deriv_ne_zero
  have hgα : multipleZeroCofactor f α 1 α = deriv f α := by simpa using h1.cofactor_apply_self
  have heq := taylorJetPoly_four_eq_jet4 (c := simpleTaylorRatio f α)
    (fun x ↦ multipleZeroCofactor f α 1 x / deriv f α) α fun r _ ↦ by
      rw [iteratedDeriv_div_const, div_div, mul_comm (deriv f α), ← hgα,
        h1.iteratedDeriv_cofactor_div r, multipleTaylorRatio_one_eq_simpleTaylorRatio]
  rw [simpleTaylorRatio_zero h.deriv_ne_zero] at heq
  exact heq ▸ HasJetAt.of_analyticAt han 4

private lemma hasJetAt_normalized_deriv_four {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    HasJetAt (fun x ↦ deriv f x / deriv f α) α 4
      (jet4 1 (2 * simpleTaylorRatio f α 1) (3 * simpleTaylorRatio f α 2)
        (4 * simpleTaylorRatio f α 3) (5 * simpleTaylorRatio f α 4)) := by
  have han : AnalyticAt 𝕜 (fun x ↦ deriv f x / deriv f α) α :=
    h.analyticAt.deriv.div analyticAt_const h.deriv_ne_zero
  have heq := taylorJetPoly_four_eq_jet4
    (c := fun r ↦ ((r + 1 : ℕ) : 𝕜) * simpleTaylorRatio f α r)
    (fun x ↦ deriv f x / deriv f α) α fun r _ ↦ by
      have hr_ne : (r.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hr1_ne : ((r + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      rw [iteratedDeriv_div_const, ← iteratedDeriv_succ', simpleTaylorRatio_def,
        Nat.factorial_succ, Nat.cast_mul]
      field_simp [hr_ne, hr1_ne, h.deriv_ne_zero]
  exact (heq ▸ HasJetAt.of_analyticAt han 4).of_jet4_eq
    (by simp [simpleTaylorRatio_zero h.deriv_ne_zero])
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

private lemma hasJetAt_newtonSlopeQuotient_four {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
    let d₃ := simpleTaylorRatio f α 3; let d₄ := simpleTaylorRatio f α 4
    HasJetAt (fun x ↦
      (deriv f x / deriv f α - multipleZeroCofactor f α 1 x / deriv f α) /
        (deriv f x / deriv f α)) α 4
      (jet4 0 d₁ (2 * (d₂ - d₁ ^ 2)) (3 * d₃ - 7 * d₁ * d₂ + 4 * d₁ ^ 3)
        (4 * d₄ - 10 * d₁ * d₃ - 6 * d₂ ^ 2 + 20 * d₁ ^ 2 * d₂ - 8 * d₁ ^ 4)) := by
  intro d₁ d₂ d₃ d₄
  have hD := hasJetAt_normalized_deriv_four h
  have hnum := hD.sub (hasJetAt_normalized_cofactor_four h)
  rw [jet4_sub] at hnum
  have hD0 : (jet4 (1 : 𝕜) (2 * d₁) (3 * d₂) (4 * d₃) (5 * d₄)).coeff 0 ≠ 0 := by
    rw [coeff_jet4_zero]; exact one_ne_zero
  have hdiv := hnum.div hD hD0
  rw [truncPoly_mul_invJetPoly_eq 4 hD0 (inv_jet4_unit (2 * d₁) (3 * d₂) (4 * d₃) (5 * d₄)),
    truncPoly_four_mul_jet4] at hdiv
  exact hdiv.of_jet4_eq (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma eventually_newtonStep_sub_eq_mul_quotient {f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) :
    (fun x ↦ newtonStep f x - α) =ᶠ[𝓝 α] fun x ↦ (x - α) *
      ((deriv f x / deriv f α - multipleZeroCofactor f α 1 x / deriv f α) /
        (deriv f x / deriv f α)) := by
  have h1 : IsMultipleZero f α 1 := h.isMultipleZero_one
  have hD_cont : ContinuousAt (fun x ↦ deriv f x / deriv f α) α :=
    h.analyticAt.deriv.continuousAt.div continuousAt_const h.deriv_ne_zero
  filter_upwards [hD_cont.eventually_ne (by rw [div_self h.deriv_ne_zero]; exact one_ne_zero)]
    with x hxD
  have hdfx : deriv f x ≠ 0 := fun h0 ↦ hxD (by simp [h0])
  have hfx : f x = (x - α) * multipleZeroCofactor f α 1 x := by
    simpa using h1.eq_pow_mul_cofactor x
  change newtonStep f x - α = (x - α) *
    ((deriv f x / deriv f α - multipleZeroCofactor f α 1 x / deriv f α) /
      (deriv f x / deriv f α))
  rw [newtonStep_def, hfx]; field_simp [h.deriv_ne_zero, hdfx]; ring

/-- Exact fourth-order asymptotic Taylor jet of the Newton error `newtonStep f x - α` at a simple
analytic zero `α`: `d₁ e^2 + 2(d₂ - d₁^2) e^3 + (3 d₃ - 7 d₁ d₂ + 4 d₁^3) e^4 + O(e^5)`. -/
theorem IsSimpleZero.hasJetAt_newtonStep_sub {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
    let d₃ := simpleTaylorRatio f α 3
    HasJetAt (fun x ↦ newtonStep f x - α) α 4
      (Polynomial.monomial 2 d₁ + Polynomial.monomial 3 (2 * (d₂ - d₁ ^ 2)) +
        Polynomial.monomial 4 (3 * d₃ - 7 * d₁ * d₂ + 4 * d₁ ^ 3)) := by
  intro d₁ d₂ d₃
  have hq := hasJetAt_newtonSlopeQuotient_four h; dsimp only at hq
  have hx : HasJetAt (fun x ↦ x - α) α 4 (jet4 0 1 0 0 0) := by
    simpa [jet4, Polynomial.monomial_one_one_eq_X] using HasJetAt.sub_const_self α 4
  have hprod := hx.mul hq; rw [truncPoly_four_mul_jet4] at hprod
  have hcongr := HasJetAt.congr (eventually_newtonStep_sub_eq_mul_quotient h).symm hprod
  rw [← jet4_zero_zero]
  exact hcongr.of_jet4_eq (by ring) (by ring) (by ring) (by ring) (by ring)

/-- Exact fourth-order asymptotic Taylor jet of the predictor-to-base ratio
`u(x) = f (newtonStep f x) / f x` at a simple analytic zero `α`:
`d₁ e + (2 d₂ - 3 d₁^2) e^2 + (3 d₃ - 10 d₁ d₂ + 8 d₁^3) e^3`
`+ (4 d₄ - 14 d₁ d₃ - 8 d₂^2 + 37 d₁^2 d₂ - 20 d₁^4) e^4 + O(e^5)`. -/
theorem IsSimpleZero.hasJetAt_newtonRatio {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
    let d₃ := simpleTaylorRatio f α 3; let d₄ := simpleTaylorRatio f α 4
    HasJetAt (fun x ↦ f (newtonStep f x) / f x) α 4
      (Polynomial.monomial 1 d₁ + Polynomial.monomial 2 (2 * d₂ - 3 * d₁ ^ 2) +
        Polynomial.monomial 3 (3 * d₃ - 10 * d₁ * d₂ + 8 * d₁ ^ 3) +
        Polynomial.monomial 4
          (4 * d₄ - 14 * d₁ * d₃ - 8 * d₂ ^ 2 + 37 * d₁ ^ 2 * d₂ - 20 * d₁ ^ 4)) := by
  intro d₁ d₂ d₃ d₄
  have h1 : IsMultipleZero f α 1 := h.isMultipleZero_one
  set F₁ : 𝕜 → 𝕜 := fun z ↦ multipleZeroCofactor f α 1 z / deriv f α
  set G : 𝕜 → 𝕜 := fun w ↦ F₁ (α + w)
  have hF₁_jet : HasJetAt F₁ α 4 (jet4 1 d₁ d₂ d₃ d₄) := hasJetAt_normalized_cofactor_four h
  have hG_jet1 : HasJetAt G 0 1 (Polynomial.C 1 + Polynomial.monomial 1 d₁) := by
    have hshift : HasJetAt G 0 1 (jet4 1 d₁ d₂ d₃ d₄) := by
      rw [hasJetAt_def]
      exact (((hasJetAt_def _ _ _ _).mp (hF₁_jet.of_le (by decide : 1 ≤ 4))).comp_tendsto
        (by simpa using (continuous_const.add continuous_id).tendsto (0 : 𝕜))).congr'
        (Eventually.of_forall fun w ↦ by simp [G]) (Eventually.of_forall fun w ↦ by simp)
    simpa only [truncPoly_one_jet4] using hasJetAt_truncPoly_iff.mpr hshift
  have hey3 : HasJetAt (fun x ↦ newtonStep f x - α) α 3
      (Polynomial.monomial 2 d₁ + Polynomial.monomial 3 (2 * (d₂ - d₁ ^ 2))) := by
    simpa [truncPoly_def, Finset.sum_range_succ, coeff_monomial, d₁, d₂, d₃] using
      hasJetAt_truncPoly_iff.mpr (h.hasJetAt_newtonStep_sub.of_le (by decide : 3 ≤ 4))
  have hGey : HasJetAt (fun x ↦ F₁ (newtonStep f x)) α 3
      (jet4 1 0 (d₁ ^ 2) (2 * d₁ * (d₂ - d₁ ^ 2)) 0) := by
    have hcomp := hey3.comp_of_vanish (v := 2) (by decide) (by decide)
      (fun j hj ↦ by simp [coeff_monomial, show 2 ≠ j by lia, show 3 ≠ j by lia])
      hG_jet1 (by decide)
    have hGey_raw : HasJetAt (fun x ↦ F₁ (newtonStep f x)) α 3
        ((Polynomial.C 1 + Polynomial.monomial 1 d₁).comp
          (Polynomial.monomial 2 d₁ + Polynomial.monomial 3 (2 * (d₂ - d₁ ^ 2)))) := by
      simpa only [G, add_sub_cancel, hasJetAt_truncPoly_iff] using hcomp
    have hpoly : (Polynomial.C 1 + Polynomial.monomial 1 d₁).comp
        (Polynomial.monomial 2 d₁ + Polynomial.monomial 3 (2 * (d₂ - d₁ ^ 2))) =
        jet4 1 0 (d₁ ^ 2) (2 * d₁ * (d₂ - d₁ ^ 2)) 0 := by
      simp only [add_comp, C_comp, monomial_comp, pow_one, mul_add, C_mul_monomial, jet4,
        monomial_zero_right, add_zero, ← add_assoc]
      rw [show d₁ * d₁ = d₁ ^ 2 by ring,
        show d₁ * (2 * (d₂ - d₁ ^ 2)) = 2 * d₁ * (d₂ - d₁ ^ 2) by ring]
    exact hpoly ▸ hGey_raw
  have hq := hasJetAt_newtonSlopeQuotient_four h; dsimp only at hq
  have hnum := hq.mul_of_vanish (v := 1) (by decide)
    (fun j hj ↦ by rw [Nat.lt_one_iff.mp hj, coeff_jet4_zero]) hGey (by decide)
  rw [truncPoly_four_mul_jet4] at hnum
  have hF₁0 : (jet4 (1 : 𝕜) d₁ d₂ d₃ d₄).coeff 0 ≠ 0 := by rw [coeff_jet4_zero]; exact one_ne_zero
  have hquot := HasJetAt.div_of_pow_mul (m := 1)
    (f := fun x ↦ f (newtonStep f x) / deriv f α) (g := fun x ↦ f x / deriv f α)
    (by
      filter_upwards [eventually_newtonStep_sub_eq_mul_quotient h] with x hxy
      have hfx : ∀ z, f z / deriv f α = (z - α) * F₁ z := fun z ↦ by
        rw [show f z = (z - α) * multipleZeroCofactor f α 1 z by
          simpa using h1.eq_pow_mul_cofactor z, mul_div_assoc]
      exact ⟨by rw [hfx (newtonStep f x), hxy, pow_one, mul_assoc],
        by simpa [pow_one] using hfx x⟩)
    hnum hF₁_jet hF₁0 (Or.inr (by simp [coeff_jet4_zero]))
  rw [show (fun x ↦ (f (newtonStep f x) / deriv f α) / (f x / deriv f α)) =
      fun x ↦ f (newtonStep f x) / f x from
        funext fun _ ↦ div_div_div_cancel_right₀ h.deriv_ne_zero _ _,
    truncPoly_mul_invJetPoly_eq 4 hF₁0 (inv_jet4_unit d₁ d₂ d₃ d₄),
    truncPoly_four_mul_jet4] at hquot
  rw [← jet4_zero]
  exact hquot.of_jet4_eq (by ring) (by ring) (by ring) (by ring) (by ring)

/-- Newton's method at a simple analytic zero `α` has quadratic asymptotic error constant
`d₁ = simpleTaylorRatio f α 1`. -/
theorem IsSimpleZero.hasAsymptoticErrorConst_newtonStep {f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) :
    HasAsymptoticErrorConst (newtonStep f) α 2 (simpleTaylorRatio f α 1) :=
  hasAsymptoticErrorConst_of_hasJetAt_sub h.hasJetAt_newtonStep_sub (by decide) (by decide)
    (by simp [coeff_monomial]) fun j hj ↦ by
      simp [coeff_monomial, show 2 ≠ j by lia, show 3 ≠ j by lia, show 4 ≠ j by lia]

/-- Newton's method at a simple analytic zero `α` achieves local convergence order at least `2`. -/
theorem IsSimpleZero.hasConvergenceOrderAt_newtonStep {f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) : HasConvergenceOrderAt (newtonStep f) α 2 :=
  h.hasAsymptoticErrorConst_newtonStep.hasConvergenceOrderAt

/-- Local ball invariance and quadratic convergence of Newton iterates `newtonStep f^[k] x₀ → α`
around a simple analytic zero `α`. -/
theorem IsSimpleZero.exists_ball_iterate_tendsto_newtonStep {f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀, ‖x₀ - α‖ < δ →
      (∀ k, ‖(newtonStep f)^[k] x₀ - α‖ < δ) ∧
      (∀ k, ‖(newtonStep f)^[k + 1] x₀ - α‖ ≤ C * ‖(newtonStep f)^[k] x₀ - α‖ ^ 2) ∧
      Filter.Tendsto (fun k ↦ (newtonStep f)^[k] x₀) Filter.atTop (𝓝 α) :=
  h.hasConvergenceOrderAt_newtonStep.exists_ball_iterate_tendsto (by decide)

end NewtonJets

/-! ### 2. Simple-Zero Two-Point Weight-Function Family -/

section TwoPointWeightDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Simple-zero two-point weight-function step `y - p (f y / f x) * (f y / deriv f x)` where
`y = newtonStep f x` and `p : 𝕜 → 𝕜` is a univariate weight function. -/
noncomputable def twoPointWeightStep (p f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  let y := newtonStep f x
  y - p (f y / f x) * (f y / deriv f x)

/-- Unfolding equation for `twoPointWeightStep`. -/
theorem twoPointWeightStep_def (p f : 𝕜 → 𝕜) (x : 𝕜) :
    twoPointWeightStep p f x =
      let y := newtonStep f x
      y - p (f y / f x) * (f y / deriv f x) := by rfl

@[simp, grind =]
theorem twoPointWeightStep_of_map_eq_zero (p : 𝕜 → 𝕜) {f : 𝕜 → 𝕜} {x : 𝕜} (hx : f x = 0) :
    twoPointWeightStep p f x = x := by simp [twoPointWeightStep_def, hx]

/-- A simple zero `α` of `f` is a fixed point of `twoPointWeightStep p f`. -/
theorem IsSimpleZero.twoPointWeightStep_self (p : 𝕜 → 𝕜) {f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) : twoPointWeightStep p f α = α :=
  twoPointWeightStep_of_map_eq_zero p h.map_eq_zero

end TwoPointWeightDefs

section TwoPointWeightJets

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

/-- Exact fourth-order asymptotic Taylor jet of the two-point weight-function error
`twoPointWeightStep p f x - α` at a simple analytic zero `α` for any weight `p` analytic at `0`. -/
theorem IsSimpleZero.hasJetAt_twoPointWeightStep_sub {p f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) (hp : AnalyticAt 𝕜 p 0) :
    let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
    let d₃ := simpleTaylorRatio f α 3
    let p₀ := p 0; let p₁ := deriv p 0; let p₂ := iteratedDeriv 2 p 0
    HasJetAt (fun x ↦ twoPointWeightStep p f x - α) α 4
      (Polynomial.monomial 2 (d₁ * (1 - p₀)) +
        Polynomial.monomial 3 (-2 * d₂ * (-1 + p₀) + d₁ ^ 2 * (-2 + 4 * p₀ - p₁)) +
        Polynomial.monomial 4 (1 / 2 * (-6 * d₃ * (-1 + p₀) +
          2 * d₁ * d₂ * (-7 + 14 * p₀ - 4 * p₁) +
          d₁ ^ 3 * (8 - 26 * p₀ + 14 * p₁ - p₂)))) := by
  intro d₁ d₂ d₃ p₀ p₁ p₂
  set d₄ := simpleTaylorRatio f α 4
  have hey : HasJetAt (fun x ↦ newtonStep f x - α) α 4
      (jet4 0 0 d₁ (2 * (d₂ - d₁ ^ 2)) (3 * d₃ - 7 * d₁ * d₂ + 4 * d₁ ^ 3)) := by
    rw [jet4_zero_zero]; exact h.hasJetAt_newtonStep_sub
  have hu : HasJetAt (fun x ↦ f (newtonStep f x) / f x) α 4
      (jet4 0 d₁ (2 * d₂ - 3 * d₁ ^ 2) (3 * d₃ - 10 * d₁ * d₂ + 8 * d₁ ^ 3)
        (4 * d₄ - 14 * d₁ * d₃ - 8 * d₂ ^ 2 + 37 * d₁ ^ 2 * d₂ - 20 * d₁ ^ 4)) := by
    rw [jet4_zero]; exact h.hasJetAt_newtonRatio
  have hx : HasJetAt (fun x ↦ x - α) α 4 (jet4 0 1 0 0 0) := by
    simpa [jet4, Polynomial.monomial_one_one_eq_X] using HasJetAt.sub_const_self α 4
  have hstep1 := hx.sub hey; rw [jet4_sub] at hstep1
  have hfy_df_ev : (fun x ↦ (f (newtonStep f x) / f x) *
      ((x - α) - (newtonStep f x - α))) =ᶠ[𝓝 α] fun x ↦ f (newtonStep f x) / deriv f x := by
    filter_upwards [eventually_nhdsWithin_iff.mp h.eventually_ne_zero_nhdsNE] with x hx_ne
    rcases eq_or_ne x α with rfl | hxα
    · simp [h.map_eq_zero]
    · rw [show (x - α) - (newtonStep f x - α) = f x / deriv f x by rw [newtonStep_def]; ring,
        div_mul_div_cancel₀ (hx_ne hxα)]
  have hfy_df : HasJetAt (fun x ↦ f (newtonStep f x) / deriv f x) α 4
      (jet4 0 0 d₁ (2 * d₂ - 4 * d₁ ^ 2) (3 * d₃ - 14 * d₁ * d₂ + 13 * d₁ ^ 3)) := by
    have hmul := hu.mul hstep1; rw [truncPoly_four_mul_jet4] at hmul
    exact HasJetAt.congr hfy_df_ev
      (hmul.of_jet4_eq (by ring) (by ring) (by ring) (by ring) (by ring))
  have hp_jet2 : HasJetAt p 0 2
      (Polynomial.C p₀ + Polynomial.monomial 1 p₁ + Polynomial.monomial 2 (p₂ / 2)) := by
    simpa only [taylorJetPoly_two_zero] using HasJetAt.of_analyticAt hp 2
  have hu2 : HasJetAt (fun x ↦ f (newtonStep f x) / f x) α 2
      (Polynomial.monomial 1 d₁ + Polynomial.monomial 2 (2 * d₂ - 3 * d₁ ^ 2)) := by
    simpa only [truncPoly_two_jet4, map_zero, zero_add] using
      hasJetAt_truncPoly_iff.mpr (hu.of_le (by decide : 2 ≤ 4))
  have hpu_jet2 : HasJetAt (fun x ↦ p (f (newtonStep f x) / f x)) α 2
      (jet4 p₀ (p₁ * d₁) (p₁ * (2 * d₂ - 3 * d₁ ^ 2) + p₂ / 2 * d₁ ^ 2) 0 0) := by
    have hcomp := hu2.comp_of_vanish (v := 1) (by decide) (by decide)
      (fun j hj ↦ by simp [Nat.lt_one_iff.mp hj, coeff_monomial]) hp_jet2 (by decide)
    have htr : truncPoly 2 ((Polynomial.C p₀ + Polynomial.monomial 1 p₁ +
          Polynomial.monomial 2 (p₂ / 2)).comp
        (Polynomial.monomial 1 d₁ + Polynomial.monomial 2 (2 * d₂ - 3 * d₁ ^ 2))) =
        Polynomial.C p₀ + Polynomial.monomial 1 (p₁ * d₁) +
          Polynomial.monomial 2 (p₁ * (2 * d₂ - 3 * d₁ ^ 2) + p₂ / 2 * d₁ ^ 2) := by
      rw [truncPoly_def]
      simp only [add_comp, C_comp, monomial_comp, pow_one, sq, mul_add, add_mul,
        monomial_mul_monomial, C_mul_monomial]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_add, coeff_C,
        coeff_monomial_apply, Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, add_zero,
        monomial_zero_left]
    rw [htr] at hcomp
    simpa [jet4] using hcomp
  have hcorr := hfy_df.mul_of_vanish (v := 2) (by decide)
    (fun j hj ↦ by
      rcases j with _ | _ | j
      · simp [coeff_jet4_zero]
      · simp [jet4, coeff_monomial]
      · lia) hpu_jet2 (by decide)
  rw [truncPoly_four_mul_jet4] at hcorr
  have hfinal := hey.sub (HasJetAt.congr (Eventually.of_forall fun _ ↦ mul_comm _ _) hcorr)
  rw [jet4_sub, show (fun x ↦ (newtonStep f x - α) -
      p (f (newtonStep f x) / f x) * (f (newtonStep f x) / deriv f x)) =
      fun x ↦ twoPointWeightStep p f x - α from
        funext fun x ↦ by rw [twoPointWeightStep_def]; dsimp; ring] at hfinal
  rw [← jet4_zero_zero]
  exact hfinal.of_jet4_eq (by ring) (by ring) (by ring) (by ring) (by ring)

/-- Under `p 0 = 1` and `deriv p 0 = 2`, the two-point weight-function method at a simple analytic
zero `α` has fourth-order asymptotic error constant
`((-2 * d₁ * d₂ + (10 - iteratedDeriv 2 p 0) * d₁ ^ 3) / 2)`. -/
theorem IsSimpleZero.hasAsymptoticErrorConst_twoPointWeightStep {p f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) (hp : AnalyticAt 𝕜 p 0) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2) :
    HasAsymptoticErrorConst (twoPointWeightStep p f) α 4
      ((-2 * simpleTaylorRatio f α 1 * simpleTaylorRatio f α 2 +
        (10 - iteratedDeriv 2 p 0) * simpleTaylorRatio f α 1 ^ 3) / 2) := by
  have hjet := h.hasJetAt_twoPointWeightStep_sub hp; dsimp only at hjet; rw [hp₀, hp₁] at hjet
  exact hasAsymptoticErrorConst_four_of_monomial hjet (by ring) (by ring) (by ring)

/-- Under `p 0 = 1` and `deriv p 0 = 2`, `twoPointWeightStep p f` achieves local convergence order
at least `4` at any simple analytic zero `α` of `f`. -/
theorem IsSimpleZero.hasConvergenceOrderAt_twoPointWeightStep {p f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) (hp : AnalyticAt 𝕜 p 0) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2) :
    HasConvergenceOrderAt (twoPointWeightStep p f) α 4 :=
  (h.hasAsymptoticErrorConst_twoPointWeightStep hp hp₀ hp₁).hasConvergenceOrderAt

/-- Local ball invariance and fourth-order convergence of `twoPointWeightStep p f` iterates around a
simple analytic zero `α` when `p 0 = 1` and `deriv p 0 = 2`. -/
theorem IsSimpleZero.exists_ball_iterate_tendsto_twoPointWeightStep {p f : 𝕜 → 𝕜} {α : 𝕜}
    (h : IsSimpleZero f α) (hp : AnalyticAt 𝕜 p 0) (hp₀ : p 0 = 1) (hp₁ : deriv p 0 = 2) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀, ‖x₀ - α‖ < δ →
      (∀ k, ‖(twoPointWeightStep p f)^[k] x₀ - α‖ < δ) ∧
      (∀ k, ‖(twoPointWeightStep p f)^[k + 1] x₀ - α‖ ≤
        C * ‖(twoPointWeightStep p f)^[k] x₀ - α‖ ^ 4) ∧
      Filter.Tendsto (fun k ↦ (twoPointWeightStep p f)^[k] x₀) Filter.atTop (𝓝 α) :=
  (h.hasConvergenceOrderAt_twoPointWeightStep hp hp₀ hp₁).exists_ball_iterate_tendsto (by decide)

/-- Sharpness characterization of fourth-order two-point weight functions: for `p` analytic at `0`,
`twoPointWeightStep p f` achieves local order at least `4` at `α` for every analytic `f` having a
simple zero at `α` if and only if `p 0 = 1` and `deriv p 0 = 2`. -/
theorem forall_hasConvergenceOrderAt_twoPointWeightStep_iff {p : 𝕜 → 𝕜} (α : 𝕜)
    (hp : AnalyticAt 𝕜 p 0) :
    (∀ f : 𝕜 → 𝕜, IsSimpleZero f α → HasConvergenceOrderAt (twoPointWeightStep p f) α 4) ↔
      p 0 = 1 ∧ deriv p 0 = 2 := by
  refine ⟨fun hall ↦ ?_, fun ⟨hp₀, hp₁⟩ f hf ↦
    hf.hasConvergenceOrderAt_twoPointWeightStep hp hp₀ hp₁⟩
  set f₀ : 𝕜 → 𝕜 := fun x ↦ (x - α) + (x - α) ^ 2
  have hf₀_an : AnalyticAt 𝕜 f₀ α :=
    (analyticAt_id.sub analyticAt_const).add ((analyticAt_id.sub analyticAt_const).pow 2)
  have hpoly : HasJetAt f₀ α 3 (Polynomial.monomial 1 1 + Polynomial.monomial 2 1) :=
    HasJetAt.congr (Eventually.of_forall fun x ↦ by simp [f₀])
      (HasJetAt.poly (Polynomial.monomial 1 1 + Polynomial.monomial 2 1) α 3)
  have htay := HasJetAt.of_analyticAt hf₀_an 3
  have hdf₀_α : deriv f₀ α = 1 := by
    simpa [coeff_monomial] using htay.coeff_eq hpoly (by decide : 1 ≤ 3)
  have hf₀ : IsSimpleZero f₀ α := ⟨hf₀_an, by simp [f₀], hdf₀_α ▸ one_ne_zero⟩
  have hd₁ : simpleTaylorRatio f₀ α 1 = 1 := by
    simpa [simpleTaylorRatio_def, hdf₀_α, coeff_monomial, Nat.factorial] using
      htay.coeff_eq hpoly (by decide : 2 ≤ 3)
  have hd₂ : simpleTaylorRatio f₀ α 2 = 0 := by
    simpa [simpleTaylorRatio_def, hdf₀_α, coeff_monomial, Nat.factorial] using
      htay.coeff_eq hpoly (by decide : 3 ≤ 3)
  have hjet3 := (hf₀.hasJetAt_twoPointWeightStep_sub hp).of_le (by decide : 3 ≤ 4)
  have hzero3 : HasJetAt (fun x ↦ twoPointWeightStep p f₀ x - α) α 3 0 := by
    rw [hasJetAt_def]; simpa using (hasConvergenceOrderAt_iff.mp (hall f₀ hf₀))
  have hc2 := hjet3.coeff_eq hzero3 (by decide : 2 ≤ 3)
  have hc3 := hjet3.coeff_eq hzero3 (by decide : 3 ≤ 3)
  simp only [coeff_add, coeff_monomial_apply, coeff_zero, Nat.reduceEqDiff, reduceIte, hd₁, hd₂]
    at hc2 hc3
  have hp₀ : p 0 = 1 := by linear_combination -hc2
  refine ⟨hp₀, ?_⟩
  rw [hp₀] at hc3; linear_combination -hc3

end TwoPointWeightJets

/-! ### 3. Chun's Reciprocal-Weight Two-Point Family -/

section ChunDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Chun's reciprocal-weight two-point step `y - f y / (h (f y / f x) * deriv f x)` where
`y = newtonStep f x` and `h : 𝕜 → 𝕜` is a reciprocal weight function. -/
noncomputable def chunStep (h f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  let y := newtonStep f x
  y - f y / (h (f y / f x) * deriv f x)

/-- Unfolding equation for `chunStep`. -/
theorem chunStep_def (h f : 𝕜 → 𝕜) (x : 𝕜) :
    chunStep h f x =
      let y := newtonStep f x
      y - f y / (h (f y / f x) * deriv f x) := by rfl

@[simp, grind =]
theorem chunStep_of_map_eq_zero (h : 𝕜 → 𝕜) {f : 𝕜 → 𝕜} {x : 𝕜} (hx : f x = 0) :
    chunStep h f x = x := by simp [chunStep_def, hx]

/-- Global pointwise identity identifying `chunStep h f` with
`twoPointWeightStep (fun u ↦ (h u)⁻¹) f` everywhere on `𝕜`. -/
theorem chunStep_eq_twoPointWeightStep (h f : 𝕜 → 𝕜) :
    chunStep h f = twoPointWeightStep (fun u ↦ (h u)⁻¹) f := by
  ext x; simp only [chunStep_def, twoPointWeightStep_def]
  rw [inv_mul_eq_div, div_div, mul_comm (deriv f x)]

@[simp, grind =]
theorem chunStep_apply_eq_twoPointWeightStep (h f : 𝕜 → 𝕜) (x : 𝕜) :
    chunStep h f x = twoPointWeightStep (fun u ↦ (h u)⁻¹) f x :=
  congrFun (chunStep_eq_twoPointWeightStep h f) x

end ChunDefs

section ChunJets

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

private lemma derivs_of_hasJetAt_two_zero {p : 𝕜 → 𝕜} {c₁ c₂ : 𝕜}
    (hp : AnalyticAt 𝕜 p 0)
    (hjet : HasJetAt p 0 2 (Polynomial.C 1 + Polynomial.monomial 1 c₁ +
      Polynomial.monomial 2 c₂)) :
    deriv p 0 = c₁ ∧ iteratedDeriv 2 p 0 = 2 * c₂ := by
  have htay : HasJetAt p 0 2
      (Polynomial.C (p 0) + Polynomial.monomial 1 (deriv p 0) +
        Polynomial.monomial 2 (iteratedDeriv 2 p 0 / 2)) :=
    taylorJetPoly_two_zero p ▸ HasJetAt.of_analyticAt hp 2
  have hc1 := htay.coeff_eq hjet (by decide : 1 ≤ 2)
  have hc2 := htay.coeff_eq hjet (by decide : 2 ≤ 2)
  simp only [coeff_add, coeff_C, coeff_monomial_apply, Nat.reduceEqDiff, reduceIte, add_zero,
    zero_add] at hc1 hc2
  exact ⟨hc1, by linear_combination 2 * hc2⟩

private lemma inv_weight_derivs_of_map_zero_eq_one {h : 𝕜 → 𝕜}
    (hh : AnalyticAt 𝕜 h 0) (hh₀ : h 0 = 1) :
    AnalyticAt 𝕜 (fun u ↦ (h u)⁻¹) 0 ∧ (h 0)⁻¹ = 1 ∧
      deriv (fun u ↦ (h u)⁻¹) 0 = -deriv h 0 ∧
      iteratedDeriv 2 (fun u ↦ (h u)⁻¹) 0 = 2 * deriv h 0 ^ 2 - iteratedDeriv 2 h 0 := by
  have hp : AnalyticAt 𝕜 (fun u ↦ (h u)⁻¹) 0 := hh.inv (hh₀ ▸ one_ne_zero)
  have h1_jet : HasJetAt (fun _ : 𝕜 ↦ (1 : 𝕜)) 0 2
      (Polynomial.C 1 + Polynomial.monomial 1 0 + Polynomial.monomial 2 0) := by
    simpa using HasJetAt.const (1 : 𝕜) 0 2
  have hh_jet : HasJetAt h 0 2
      (Polynomial.C 1 + Polynomial.monomial 1 (deriv h 0) +
        Polynomial.monomial 2 (iteratedDeriv 2 h 0 / 2)) := by
    simpa only [taylorJetPoly_two_zero, hh₀] using HasJetAt.of_analyticAt hh 2
  have hdiv : HasJetAt (fun u ↦ (h u)⁻¹) 0 2
      (Polynomial.C 1 + Polynomial.monomial 1 (0 - deriv h 0) +
        Polynomial.monomial 2 (0 - 0 * deriv h 0 + deriv h 0 ^ 2 - iteratedDeriv 2 h 0 / 2)) := by
    simpa only [one_div] using hasJetAt_div_two_zero h1_jet hh_jet
  obtain ⟨hd1, hd2⟩ := derivs_of_hasJetAt_two_zero hp hdiv
  exact ⟨hp, by simp [hh₀], by linear_combination hd1, by linear_combination hd2⟩

/-- Exact fourth-order asymptotic Taylor jet of Chun's method `chunStep h f x - α` at a simple
analytic zero `α` when `h` is analytic at `0` with `h 0 = 1`. -/
theorem IsSimpleZero.hasJetAt_chunStep_sub {h f : 𝕜 → 𝕜} {α : 𝕜}
    (hf : IsSimpleZero f α) (hh : AnalyticAt 𝕜 h 0) (hh₀ : h 0 = 1) :
    let d₁ := simpleTaylorRatio f α 1; let d₂ := simpleTaylorRatio f α 2
    let h₁ := deriv h 0; let h₂ := iteratedDeriv 2 h 0
    HasJetAt (fun x ↦ chunStep h f x - α) α 4
      (Polynomial.monomial 3 ((2 + h₁) * d₁ ^ 2) +
        Polynomial.monomial 4
          ((7 + 4 * h₁) * d₁ * d₂ - (9 + 7 * h₁ + h₁ ^ 2 - h₂ / 2) * d₁ ^ 3)) := by
  intro d₁ d₂ h₁ h₂
  obtain ⟨hp, hp₀, hp₁, hp₂⟩ := inv_weight_derivs_of_map_zero_eq_one hh hh₀
  have hjet := hf.hasJetAt_twoPointWeightStep_sub hp
  dsimp only at hjet; rw [← chunStep_eq_twoPointWeightStep, hp₀, hp₁, hp₂] at hjet
  convert hjet using 1
  rw [sub_self, mul_zero, monomial_zero_right, zero_add]
  congr 1 <;> congr 1 <;> ring

/-- When `h` is analytic at `0` with `h 0 = 1`, Chun's method `chunStep h f` at a simple zero `α`
has third-order asymptotic error constant `(2 + deriv h 0) * d₁ ^ 2`. -/
theorem IsSimpleZero.hasAsymptoticErrorConst_chunStep_three {h f : 𝕜 → 𝕜} {α : 𝕜}
    (hf : IsSimpleZero f α) (hh : AnalyticAt 𝕜 h 0) (hh₀ : h 0 = 1) :
    HasAsymptoticErrorConst (chunStep h f) α 3
      ((2 + deriv h 0) * simpleTaylorRatio f α 1 ^ 2) :=
  hasAsymptoticErrorConst_of_hasJetAt_sub (hf.hasJetAt_chunStep_sub hh hh₀)
    (by decide) (by decide) (by simp [coeff_monomial]) fun j hj ↦ by
      simp [coeff_monomial, show 3 ≠ j by lia, show 4 ≠ j by lia]

/-- Under `h 0 = 1` and `deriv h 0 = -2`, Chun's reciprocal-weight method `chunStep h f` at a
simple analytic zero `α` has fourth-order asymptotic error constant
`((-2 * d₁ * d₂ + (2 + iteratedDeriv 2 h 0) * d₁ ^ 3) / 2)`. -/
theorem IsSimpleZero.hasAsymptoticErrorConst_chunStep {h f : 𝕜 → 𝕜} {α : 𝕜}
    (hf : IsSimpleZero f α) (hh : AnalyticAt 𝕜 h 0) (hh₀ : h 0 = 1) (hh₁ : deriv h 0 = -2) :
    HasAsymptoticErrorConst (chunStep h f) α 4
      ((-2 * simpleTaylorRatio f α 1 * simpleTaylorRatio f α 2 +
        (2 + iteratedDeriv 2 h 0) * simpleTaylorRatio f α 1 ^ 3) / 2) := by
  obtain ⟨hp, hp₀, hp₁, hp₂⟩ := inv_weight_derivs_of_map_zero_eq_one hh hh₀
  rw [hh₁, neg_neg] at hp₁; rw [hh₁] at hp₂; rw [chunStep_eq_twoPointWeightStep]
  have hconst := hf.hasAsymptoticErrorConst_twoPointWeightStep hp hp₀ hp₁
  rw [hp₂] at hconst; convert hconst using 1; ring

/-- Under `h 0 = 1` and `deriv h 0 = -2`, Chun's reciprocal-weight method `chunStep h f` achieves
local convergence order at least `4` at any simple analytic zero `α` of `f`. -/
theorem IsSimpleZero.hasConvergenceOrderAt_chunStep {h f : 𝕜 → 𝕜} {α : 𝕜}
    (hf : IsSimpleZero f α) (hh : AnalyticAt 𝕜 h 0) (hh₀ : h 0 = 1) (hh₁ : deriv h 0 = -2) :
    HasConvergenceOrderAt (chunStep h f) α 4 :=
  (hf.hasAsymptoticErrorConst_chunStep hh hh₀ hh₁).hasConvergenceOrderAt

/-- Sharpness characterization of Chun's fourth-order reciprocal-weight family: for `h` analytic at
`0` with `h 0 ≠ 0`, `chunStep h f` achieves local order at least `4` at `α` for every analytic `f`
having a simple zero at `α` if and only if `h 0 = 1` and `deriv h 0 = -2`. -/
theorem forall_hasConvergenceOrderAt_chunStep_iff {h : 𝕜 → 𝕜} (α : 𝕜)
    (hh : AnalyticAt 𝕜 h 0) (hh_ne : h 0 ≠ 0) :
    (∀ f : 𝕜 → 𝕜, IsSimpleZero f α → HasConvergenceOrderAt (chunStep h f) α 4) ↔
      h 0 = 1 ∧ deriv h 0 = -2 := by
  simp_rw [chunStep_eq_twoPointWeightStep]
  rw [forall_hasConvergenceOrderAt_twoPointWeightStep_iff (p := fun u ↦ (h u)⁻¹) α (hh.inv hh_ne)]
  refine ⟨fun ⟨hp₀, hp₁⟩ ↦ ?_, fun ⟨hh₀, hh₁⟩ ↦ ?_⟩
  · have hh₀ : h 0 = 1 := inv_eq_one.mp hp₀
    obtain ⟨-, -, hdp, -⟩ := inv_weight_derivs_of_map_zero_eq_one hh hh₀
    rw [hdp] at hp₁
    exact ⟨hh₀, by linear_combination -hp₁⟩
  · obtain ⟨-, hp₀, hdp, -⟩ := inv_weight_derivs_of_map_zero_eq_one hh hh₀
    exact ⟨hp₀, by rw [hdp, hh₁]; ring⟩

end ChunJets

/-! ### 4. Multiple-Zero Schröder Step and Two-Point Root-Ratio Transfer -/

section SchroederStepDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Modified Newton (Schröder) one-point step `x - m * f x / deriv f x` for a root of known
multiplicity `m`. -/
noncomputable def schroederStep (m : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  x - (m : 𝕜) * f x / deriv f x

/-- Unfolding equation for `schroederStep`. -/
theorem schroederStep_def (m : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    schroederStep m f x = x - (m : 𝕜) * f x / deriv f x := by rfl

@[simp, grind =]
theorem schroederStep_one_eq_newtonStep (f : 𝕜 → 𝕜) : schroederStep 1 f = newtonStep f := by
  ext x; simp [schroederStep_def, newtonStep_def]

@[simp, grind =]
theorem schroederStep_of_map_eq_zero (m : ℕ) {f : 𝕜 → 𝕜} {x : 𝕜} (hx : f x = 0) :
    schroederStep m f x = x := by simp [schroederStep_def, hx]

/-- Branch-parametric multiple-zero two-point Schröder root-ratio step
`y - m * u * P u * (f x / deriv f x)` where `y = schroederStep m f x` and `u = F y / F x`. -/
noncomputable def schroederTwoPointBranchStep (m : ℕ) (P F f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  let y := schroederStep m f x
  let u := F y / F x
  y - (m : 𝕜) * u * P u * (f x / deriv f x)

/-- Unfolding equation for `schroederTwoPointBranchStep`. -/
theorem schroederTwoPointBranchStep_def (m : ℕ) (P F f : 𝕜 → 𝕜) (x : 𝕜) :
    schroederTwoPointBranchStep m P F f x =
      let y := schroederStep m f x
      let u := F y / F x
      y - (m : 𝕜) * u * P u * (f x / deriv f x) := by rfl

@[simp, grind =]
theorem schroederTwoPointBranchStep_of_map_eq_zero (m : ℕ) (P F : 𝕜 → 𝕜) {f : 𝕜 → 𝕜} {x : 𝕜}
    (hx : f x = 0) : schroederTwoPointBranchStep m P F f x = x := by
  simp [schroederTwoPointBranchStep_def, hx]

/-- Fourth-order asymptotic Taylor jet polynomial `(S₂, S₃, S₄)` of the multiple-zero two-point
Schröder root-ratio error at a root `α` of multiplicity `m`, in terms of the normalized Taylor
ratios `multipleTaylorRatio f α m r` (`r = 1, 2, 3`) and weight jet `(P 0, P' 0, P'' 0)`. -/
noncomputable def schroederTwoPointJetPoly (m : ℕ) (P f : 𝕜 → 𝕜) (α : 𝕜) : Polynomial 𝕜 :=
  let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
  let C₃ := multipleTaylorRatio f α m 3
  let P₀ := P 0; let P₁ := deriv P 0; let P₂ := iteratedDeriv 2 P 0
  Polynomial.monomial 2 ((C₁ - C₁ * P₀) / (m : 𝕜)) +
    Polynomial.monomial 3 ((-2 * C₂ * (m : 𝕜) * (-1 + P₀) +
      C₁ ^ 2 * (-1 + (m : 𝕜) * (-1 + P₀) + 3 * P₀ - P₁)) / (m : 𝕜) ^ 2) +
    Polynomial.monomial 4 (1 / (2 * (m : 𝕜) ^ 3) * (-6 * C₃ * (m : 𝕜) ^ 2 * (-1 + P₀) +
      2 * C₁ * C₂ * (m : 𝕜) * (-4 + 3 * (m : 𝕜) * (-1 + P₀) + 11 * P₀ - 4 * P₁) +
      C₁ ^ 3 * (2 - 13 * P₀ + 10 * P₁ +
        (m : 𝕜) * (4 - 2 * (m : 𝕜) * (-1 + P₀) - 11 * P₀ + 4 * P₁) - P₂)))

/-- Unfolding equation for `schroederTwoPointJetPoly`. -/
theorem schroederTwoPointJetPoly_def (m : ℕ) (P f : 𝕜 → 𝕜) (α : 𝕜) :
    schroederTwoPointJetPoly m P f α =
      let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
      let C₃ := multipleTaylorRatio f α m 3
      let P₀ := P 0; let P₁ := deriv P 0; let P₂ := iteratedDeriv 2 P 0
      Polynomial.monomial 2 ((C₁ - C₁ * P₀) / (m : 𝕜)) +
        Polynomial.monomial 3 ((-2 * C₂ * (m : 𝕜) * (-1 + P₀) +
          C₁ ^ 2 * (-1 + (m : 𝕜) * (-1 + P₀) + 3 * P₀ - P₁)) / (m : 𝕜) ^ 2) +
        Polynomial.monomial 4 (1 / (2 * (m : 𝕜) ^ 3) * (-6 * C₃ * (m : 𝕜) ^ 2 * (-1 + P₀) +
          2 * C₁ * C₂ * (m : 𝕜) * (-4 + 3 * (m : 𝕜) * (-1 + P₀) + 11 * P₀ - 4 * P₁) +
          C₁ ^ 3 * (2 - 13 * P₀ + 10 * P₁ +
            (m : 𝕜) * (4 - 2 * (m : 𝕜) * (-1 + P₀) - 11 * P₀ + 4 * P₁) - P₂))) := by rfl

end SchroederStepDefs

section SchroederBranchTransfer

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

/-- If `α` is a zero of `f` of multiplicity `m` and `F` is an analytic `m`-th root germ (`F^m = f`
near `α`), then `schroederStep m f` agrees with `newtonStep F` on a full neighborhood of `α`
(including at `x = α`). -/
theorem schroederStep_eq_newtonStep_of_pow_eq {F f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α)
    (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z) :
    ∀ᶠ x in 𝓝 α, schroederStep m f x = newtonStep F x := by
  have hFs : IsSimpleZero F α := hf.isSimpleZero_of_pow_eq hF hpow
  filter_upwards [hF.eventually_analyticAt,
    hF.deriv.continuousAt.eventually_ne hFs.deriv_ne_zero,
    hpow.eventually_nhds, eventually_nhdsWithin_iff.mp hFs.eventually_ne_zero_nhdsNE]
    with x hFx_an hdFx hpow_x hFx_ne
  rcases eq_or_ne x α with rfl | hxα
  · simp [hf.map_eq_zero, hFs.map_eq_zero]
  · rw [schroederStep_def, newtonStep_def,
      ← schroeder_div_deriv_eq hf.one_le hFx_an.differentiableAt hpow_x (hFx_ne hxα) hdFx]

/-- At a zero `α` of multiplicity `m ≥ 1`, the modified Newton step `schroederStep m f` has
quadratic asymptotic error constant `multipleTaylorRatio f α m 1 / m`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_schroederStep {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) :
    HasAsymptoticErrorConst (schroederStep m f) α 2
      (multipleTaylorRatio f α m 1 / (m : 𝕜)) := by
  set g := multipleZeroCofactor f α m
  set k : 𝕜 → 𝕜 := fun x ↦ (m : 𝕜) * g x + (x - α) * deriv g x
  have hm0 : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr h.ne_zero
  have hk_an : AnalyticAt 𝕜 k α :=
    (analyticAt_const.mul h.analyticAt_cofactor).add
      ((analyticAt_id.sub analyticAt_const).mul h.analyticAt_cofactor.deriv)
  have hk_α : k α = (m : 𝕜) * g α := by simp [k]
  have hk_ne : k α ≠ 0 := hk_α ▸ mul_ne_zero hm0 h.cofactor_ne_zero
  have hq_an : AnalyticAt 𝕜 (fun x ↦ deriv g x / k x) α :=
    h.analyticAt_cofactor.deriv.div hk_an hk_ne
  have hev : ∀ᶠ x in 𝓝 α, schroederStep m f x - α = (x - α) ^ 2 * (deriv g x / k x) := by
    filter_upwards [h.deriv_eq_pow_mul, hk_an.continuousAt.eventually_ne hk_ne] with x hdx hkx
    rcases eq_or_ne x α with rfl | hxα
    · simp [h.map_eq_zero]
    · have hfx := h.eq_pow_mul_cofactor x
      have hxm : (x - α) ^ m = (x - α) ^ (m - 1) * (x - α) := by
        rw [← pow_succ, Nat.sub_add_cancel h.one_le]
      have hpow_ne : (x - α) ^ (m - 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hxα)
      rw [schroederStep_def, hfx, hdx]
      change x - (m : 𝕜) * ((x - α) ^ m * g x) / ((x - α) ^ (m - 1) * k x) - α =
        (x - α) ^ 2 * (deriv g x / k x)
      rw [hxm, show (m : 𝕜) * ((x - α) ^ (m - 1) * (x - α) * g x) =
          (x - α) ^ (m - 1) * ((x - α) * ((m : 𝕜) * g x)) by ring,
        mul_div_mul_left _ _ hpow_ne]
      dsimp only [k] at hkx ⊢
      field_simp [hkx]
      ring
  have hq_val : deriv g α / k α = multipleTaylorRatio f α m 1 / (m : 𝕜) := by
    have hd1 := h.iteratedDeriv_cofactor_div 1
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul] at hd1
    rw [hk_α, ← hd1]; dsimp only [g]; field_simp [hm0, h.cofactor_ne_zero]
  have hq_bigO : (fun x ↦ deriv g x / k x - multipleTaylorRatio f α m 1 / (m : 𝕜)) =O[𝓝 α]
      (fun x ↦ x - α) := by
    simpa [taylorJetPoly_def, hq_val] using
      (hasJetAt_def _ _ _ _).mp (HasJetAt.of_analyticAt hq_an 0)
  rw [hasAsymptoticErrorConst_iff]
  refine ((isBigO_refl (fun x ↦ (x - α) ^ 2) (𝓝 α)).mul hq_bigO).congr' ?_
    (Eventually.of_forall fun _ ↦ by ring)
  filter_upwards [hev] with x hx; rw [hx]; ring

/-- At a zero `α` of multiplicity `m ≥ 1`, `schroederStep m f` achieves local convergence order at
least `2`. -/
theorem IsMultipleZero.hasConvergenceOrderAt_schroederStep {f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (h : IsMultipleZero f α m) : HasConvergenceOrderAt (schroederStep m f) α 2 :=
  h.hasAsymptoticErrorConst_schroederStep.hasConvergenceOrderAt

/-- If `α` is a zero of `f` of multiplicity `m` and `F` is an analytic `m`-th root germ (`F^m = f`
near `α`), then `schroederTwoPointBranchStep m P F f` agrees with `twoPointWeightStep P F` on a
full neighborhood of `α`. -/
theorem schroederTwoPointBranchStep_eq_twoPointWeightStep (P : 𝕜 → 𝕜) {F f : 𝕜 → 𝕜} {α : 𝕜}
    {m : ℕ} (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α)
    (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z) :
    ∀ᶠ x in 𝓝 α, schroederTwoPointBranchStep m P F f x = twoPointWeightStep P F x := by
  have hFs : IsSimpleZero F α := hf.isSimpleZero_of_pow_eq hF hpow
  filter_upwards [schroederStep_eq_newtonStep_of_pow_eq hf hF hpow,
    hF.eventually_analyticAt, hF.deriv.continuousAt.eventually_ne hFs.deriv_ne_zero,
    hpow.eventually_nhds, eventually_nhdsWithin_iff.mp hFs.eventually_ne_zero_nhdsNE]
    with x hy hFx_an hdFx hpow_x hFx_ne
  rcases eq_or_ne x α with rfl | hxα
  · simp [hf.map_eq_zero, hFs.map_eq_zero]
  · rw [schroederTwoPointBranchStep_def, twoPointWeightStep_def]; dsimp only; rw [hy]
    have hbridge := schroeder_two_point_div_deriv_eq (newtonStep F x) hf.one_le
      hFx_an.differentiableAt hpow_x (hFx_ne hxα) hdFx
    rw [show (m : 𝕜) * (F (newtonStep F x) / F x) * P (F (newtonStep F x) / F x) *
        (f x / deriv f x) = P (F (newtonStep F x) / F x) * (F (newtonStep F x) / deriv F x) by
      rw [hbridge]; ring]

/-- Exact fourth-order asymptotic Taylor jet `schroederTwoPointJetPoly m P f α` of
`schroederTwoPointBranchStep m P F f x - α` for any analytic `m`-th root branch `F` (`F^m = f`
near `α`) and weight `P` analytic at `0`. -/
theorem IsMultipleZero.hasJetAt_schroederTwoPointBranchStep_sub {P F f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α)
    (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z) (hP : AnalyticAt 𝕜 P 0) :
    HasJetAt (fun x ↦ schroederTwoPointBranchStep m P F f x - α) α 4
      (schroederTwoPointJetPoly m P f α) := by
  have hFs : IsSimpleZero F α := hf.isSimpleZero_of_pow_eq hF hpow
  have hjetF := hFs.hasJetAt_twoPointWeightStep_sub hP; dsimp only at hjetF
  have hev : (fun x ↦ twoPointWeightStep P F x - α) =ᶠ[𝓝 α]
      fun x ↦ schroederTwoPointBranchStep m P F f x - α :=
    (schroederTwoPointBranchStep_eq_twoPointWeightStep P hf hF hpow).mono fun _ hx ↦ by
      dsimp only; rw [hx]
  have hjet := HasJetAt.congr hev hjetF
  rw [hf.simpleTaylorRatio_one_of_pow_eq hFs hpow,
    hf.simpleTaylorRatio_two_of_pow_eq hFs hpow,
    hf.simpleTaylorRatio_three_of_pow_eq hFs hpow] at hjet
  have hm0 : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne_zero
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have h6 : (6 : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  rw [schroederTwoPointJetPoly_def]; dsimp only
  convert hjet using 1
  congr 1
  · congr 1
    · congr 1; field_simp [hm0]
    · congr 1; field_simp [hm0, h2]; ring
  · congr 1; field_simp [hm0, h2, h6]; ring

/-- Under `P 0 = 1` and `deriv P 0 = 2`, `schroederTwoPointBranchStep m P F f` has fourth-order
asymptotic error constant
`((-2 * m * C₁ * C₂ + C₁ ^ 3 * (9 + m - iteratedDeriv 2 P 0)) / (2 * m ^ 3))`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_schroederTwoPointBranchStep {P F f : 𝕜 → 𝕜}
    {α : 𝕜} {m : ℕ} (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α)
    (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z) (hP : AnalyticAt 𝕜 P 0)
    (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2) :
    let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
    HasAsymptoticErrorConst (schroederTwoPointBranchStep m P F f) α 4
      ((-2 * (m : 𝕜) * C₁ * C₂ + C₁ ^ 3 * (9 + (m : 𝕜) - iteratedDeriv 2 P 0)) /
        (2 * (m : 𝕜) ^ 3)) := by
  intro C₁ C₂
  have hjet := hf.hasJetAt_schroederTwoPointBranchStep_sub hF hpow hP
  rw [schroederTwoPointJetPoly_def] at hjet; dsimp only at hjet; rw [hP₀, hP₁] at hjet
  have hm0 : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne_zero
  exact hasAsymptoticErrorConst_four_of_monomial hjet (by ring) (by ring)
    (by field_simp [hm0]; ring)

/-- Under `P 0 = 1` and `deriv P 0 = 2`, `schroederTwoPointBranchStep m P F f` achieves local
convergence order at least `4` at `α`. -/
theorem IsMultipleZero.hasConvergenceOrderAt_schroederTwoPointBranchStep {P F f : 𝕜 → 𝕜}
    {α : 𝕜} {m : ℕ} (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α)
    (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z) (hP : AnalyticAt 𝕜 P 0)
    (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2) :
    HasConvergenceOrderAt (schroederTwoPointBranchStep m P F f) α 4 :=
  (hf.hasAsymptoticErrorConst_schroederTwoPointBranchStep hF hpow hP hP₀ hP₁).hasConvergenceOrderAt

end SchroederBranchTransfer

/-! ### 5. Canonical Complex Schröder Step, Principal-Root Step, and Real Odd-Root Step -/

section ComplexSchroederTwoPoint

/-- Canonical complex multiple-zero two-point Schröder root-ratio step instantiated on the
choice-free branch `schroederRoot f α m`. -/
noncomputable def schroederTwoPointStep (m : ℕ) (P f : ℂ → ℂ) (α x : ℂ) : ℂ :=
  schroederTwoPointBranchStep m P (schroederRoot f α m) f x

/-- Unfolding equation for `schroederTwoPointStep`. -/
theorem schroederTwoPointStep_def (m : ℕ) (P f : ℂ → ℂ) (α x : ℂ) :
    schroederTwoPointStep m P f α x =
      schroederTwoPointBranchStep m P (schroederRoot f α m) f x := by rfl

@[simp, grind =]
theorem schroederTwoPointStep_of_map_eq_zero (m : ℕ) (P : ℂ → ℂ) {f : ℂ → ℂ} (α : ℂ) {x : ℂ}
    (hx : f x = 0) : schroederTwoPointStep m P f α x = x := by simp [schroederTwoPointStep_def, hx]

/-- Branch-independence of `schroederTwoPointBranchStep`: any analytic `m`-th root germ `F`
(`F^m = f` near `α`) produces the exact same two-point iteration map near `α` as
`schroederTwoPointStep m P f α`. -/
theorem IsMultipleZero.eventually_schroederTwoPointBranchStep_eq {P F f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) (hF : AnalyticAt ℂ F α)
    (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z) :
    ∀ᶠ x in 𝓝 α, schroederTwoPointBranchStep m P F f x = schroederTwoPointStep m P f α x := by
  obtain ⟨U, hU_nhds, hdiv⟩ := h.exists_nhds_div_eq_div_schroederRoot hF hpow
  have hFs : IsSimpleZero F α := h.isSimpleZero_of_pow_eq hF hpow
  have hN_cont : ContinuousAt (newtonStep F) α :=
    continuousAt_id.sub (hF.continuousAt.div hF.deriv.continuousAt hFs.deriv_ne_zero)
  have hN_tendsto : Tendsto (newtonStep F) (𝓝 α) (𝓝 α) := by
    simpa [hFs.newtonStep_self] using hN_cont.tendsto
  filter_upwards [hU_nhds, schroederStep_eq_newtonStep_of_pow_eq h hF hpow,
    hN_tendsto.eventually hU_nhds] with x hxU hy hyU
  rw [schroederTwoPointBranchStep_def, schroederTwoPointStep_def, schroederTwoPointBranchStep_def]
  dsimp only
  rw [hdiv x hxU (schroederStep m f x) (hy ▸ hyU)]

/-- Exact fourth-order asymptotic Taylor jet `schroederTwoPointJetPoly m P f α` of
`schroederTwoPointStep m P f α x - α` in terms of the multiple-zero Taylor ratios `(C₁, C₂, C₃)`,
multiplicity `m`, and weight jet `(P 0, deriv P 0, iteratedDeriv 2 P 0)`. -/
theorem IsMultipleZero.hasJetAt_schroederTwoPointStep_sub {P f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) (hP : AnalyticAt ℂ P 0) :
    HasJetAt (fun x ↦ schroederTwoPointStep m P f α x - α) α 4
      (schroederTwoPointJetPoly m P f α) :=
  h.hasJetAt_schroederTwoPointBranchStep_sub h.analyticAt_schroederRoot h.schroederRoot_pow_eq hP

/-- Under `P 0 = 1` and `deriv P 0 = 2`, `schroederTwoPointStep m P f α` has fourth-order
asymptotic error constant
`((-2 * m * C₁ * C₂ + C₁ ^ 3 * (9 + m - iteratedDeriv 2 P 0)) / (2 * m ^ 3))`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_schroederTwoPointStep {P f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) (hP : AnalyticAt ℂ P 0) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2) :
    let C₁ := multipleTaylorRatio f α m 1
    let C₂ := multipleTaylorRatio f α m 2
    HasAsymptoticErrorConst (schroederTwoPointStep m P f α) α 4
      ((-2 * (m : ℂ) * C₁ * C₂ + C₁ ^ 3 * (9 + (m : ℂ) - iteratedDeriv 2 P 0)) /
        (2 * (m : ℂ) ^ 3)) :=
  h.hasAsymptoticErrorConst_schroederTwoPointBranchStep h.analyticAt_schroederRoot
    h.schroederRoot_pow_eq hP hP₀ hP₁

/-- Under `P 0 = 1` and `deriv P 0 = 2`, `schroederTwoPointStep m P f α` achieves local convergence
order at least `4` at a multiple zero `α` of multiplicity `m ≥ 1`. -/
theorem IsMultipleZero.hasConvergenceOrderAt_schroederTwoPointStep {P f : ℂ → ℂ} {α : ℂ} {m : ℕ}
    (h : IsMultipleZero f α m) (hP : AnalyticAt ℂ P 0) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2) :
    HasConvergenceOrderAt (schroederTwoPointStep m P f α) α 4 :=
  (h.hasAsymptoticErrorConst_schroederTwoPointStep hP hP₀ hP₁).hasConvergenceOrderAt

/-- Local ball invariance and fourth-order convergence of `schroederTwoPointStep m P f α` iterates
around a complex multiple zero `α` of multiplicity `m ≥ 1`. -/
theorem IsMultipleZero.exists_ball_iterate_tendsto_schroederTwoPointStep {P f : ℂ → ℂ} {α : ℂ}
    {m : ℕ} (h : IsMultipleZero f α m) (hP : AnalyticAt ℂ P 0)
    (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀, ‖x₀ - α‖ < δ →
      (∀ k, ‖(schroederTwoPointStep m P f α)^[k] x₀ - α‖ < δ) ∧
      (∀ k, ‖(schroederTwoPointStep m P f α)^[k + 1] x₀ - α‖ ≤
        C * ‖(schroederTwoPointStep m P f α)^[k] x₀ - α‖ ^ 4) ∧
      Filter.Tendsto (fun k ↦ (schroederTwoPointStep m P f α)^[k] x₀) Filter.atTop (𝓝 α) :=
  (h.hasConvergenceOrderAt_schroederTwoPointStep hP hP₀ hP₁).exists_ball_iterate_tendsto (by decide)

/-- `α`-free principal-root multiple-zero two-point step on `ℂ`, computing the root ratio via
`principalRoot m (f y / f x)` where `y = schroederStep m f x`. -/
noncomputable def principalTwoPointStep (m : ℕ) (P f : ℂ → ℂ) (x : ℂ) : ℂ :=
  let y := schroederStep m f x
  let u := principalRoot m (f y / f x)
  y - (m : ℂ) * u * P u * (f x / deriv f x)

/-- Unfolding equation for `principalTwoPointStep`. -/
theorem principalTwoPointStep_def (m : ℕ) (P f : ℂ → ℂ) (x : ℂ) :
    principalTwoPointStep m P f x =
      let y := schroederStep m f x
      let u := principalRoot m (f y / f x)
      y - (m : ℂ) * u * P u * (f x / deriv f x) := by rfl

@[simp, grind =]
theorem principalTwoPointStep_of_map_eq_zero (m : ℕ) (P : ℂ → ℂ) {f : ℂ → ℂ} {x : ℂ}
    (hx : f x = 0) : principalTwoPointStep m P f x = x := by simp [principalTwoPointStep_def, hx]

/-- At multiplicity `m = 1`, `principalTwoPointStep 1 P f` coincides identically with
`schroederTwoPointStep 1 P f α` everywhere on `ℂ` (and hence on `𝓝 α`). -/
theorem IsMultipleZero.principalTwoPointStep_one_eq_schroederTwoPointStep
    {f : ℂ → ℂ} {α : ℂ} (h : IsMultipleZero f α 1) (P : ℂ → ℂ) (x : ℂ) :
    principalTwoPointStep 1 P f x = schroederTwoPointStep 1 P f α x := by
  have hS : ∀ z, schroederRoot f α 1 z = f z := fun z ↦ by
    simpa using h.schroederRoot_pow_eq_apply z
  simp [principalTwoPointStep_def, schroederTwoPointStep_def, schroederTwoPointBranchStep_def, hS]

/-- Neighborhood form of the `m = 1` agreement between `principalTwoPointStep` and
`schroederTwoPointStep`. -/
theorem IsMultipleZero.eventually_principalTwoPointStep_one_eq_schroederTwoPointStep
    {f : ℂ → ℂ} {α : ℂ} (h : IsMultipleZero f α 1) (P : ℂ → ℂ) :
    ∀ᶠ x in 𝓝 α, principalTwoPointStep 1 P f x = schroederTwoPointStep 1 P f α x :=
  Eventually.of_forall (h.principalTwoPointStep_one_eq_schroederTwoPointStep P)

/-- Pointwise sectorial agreement on the half-open principal sector: whenever the Schröder root
ratio `w = schroederRoot f α m y / schroederRoot f α m x` satisfies `-π / m < arg w ≤ π / m`,
`principalTwoPointStep m P f x` equals `schroederTwoPointStep m P f α x`. -/
theorem IsMultipleZero.principalTwoPointStep_eq_schroederTwoPointStep_of_mem_sector
    {f : ℂ → ℂ} {α : ℂ} {m : ℕ} (h : IsMultipleZero f α m) (P : ℂ → ℂ) {x : ℂ}
    (hlo : -Real.pi / (m : ℝ) <
      Complex.arg (schroederRoot f α m (schroederStep m f x) / schroederRoot f α m x))
    (hhi : Complex.arg (schroederRoot f α m (schroederStep m f x) / schroederRoot f α m x) ≤
      Real.pi / (m : ℝ)) :
    principalTwoPointStep m P f x = schroederTwoPointStep m P f α x := by
  set y := schroederStep m f x
  have hpow : (schroederRoot f α m y / schroederRoot f α m x) ^ m = f y / f x :=
    schroeder_div_pow_eq (h.schroederRoot_pow_eq_apply y) (h.schroederRoot_pow_eq_apply x)
  have hu : principalRoot m (f y / f x) = schroederRoot f α m y / schroederRoot f α m x := by
    rw [← hpow]; exact principalRoot_pow_of_mem_sector h.one_le hlo hhi
  simp only [principalTwoPointStep_def, schroederTwoPointStep_def,
    schroederTwoPointBranchStep_def, y, hu]

/-- Pointwise open-sector agreement: whenever
`|Complex.arg (schroederRoot f α m y / schroederRoot f α m x)| < π / m` (which includes the zero
ratio `0`), `principalTwoPointStep m P f x` equals `schroederTwoPointStep m P f α x`. -/
theorem IsMultipleZero.principalTwoPointStep_eq_schroederTwoPointStep_of_abs_arg_lt
    {f : ℂ → ℂ} {α : ℂ} {m : ℕ} (h : IsMultipleZero f α m) (P : ℂ → ℂ) {x : ℂ}
    (harg : |Complex.arg (schroederRoot f α m (schroederStep m f x) /
      schroederRoot f α m x)| < Real.pi / (m : ℝ)) :
    principalTwoPointStep m P f x = schroederTwoPointStep m P f α x := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp harg
  exact h.principalTwoPointStep_eq_schroederTwoPointStep_of_mem_sector P
    (by rwa [neg_div]) hhi.le

end ComplexSchroederTwoPoint

section OddRealTwoPoint

/-- `α`-free signed odd-root multiple-zero two-point step on `ℝ`, computing the root ratio via
`oddRealRoot m (f y / f x)` where `y = schroederStep m f x`. -/
noncomputable def oddRealTwoPointStep (m : ℕ) (P f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let y := schroederStep m f x
  let u := oddRealRoot m (f y / f x)
  y - (m : ℝ) * u * P u * (f x / deriv f x)

/-- Unfolding equation for `oddRealTwoPointStep`. -/
theorem oddRealTwoPointStep_def (m : ℕ) (P f : ℝ → ℝ) (x : ℝ) :
    oddRealTwoPointStep m P f x =
      let y := schroederStep m f x
      let u := oddRealRoot m (f y / f x)
      y - (m : ℝ) * u * P u * (f x / deriv f x) := by rfl

@[simp, grind =]
theorem oddRealTwoPointStep_of_map_eq_zero (m : ℕ) (P : ℝ → ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hx : f x = 0) : oddRealTwoPointStep m P f x = x := by simp [oddRealTwoPointStep_def, hx]

private lemma analyticAt_oddRealRoot_comp {g : ℝ → ℝ} {α : ℝ} (m : ℕ)
    (hg : AnalyticAt ℝ g α) (hg0 : g α ≠ 0) :
    AnalyticAt ℝ (fun x ↦ oddRealRoot m (g x)) α := by
  rcases lt_or_gt_of_ne hg0 with hneg | hpos
  · have han : AnalyticAt ℝ (fun x ↦ -Real.exp (Real.log (-g x) * (1 / (m : ℝ)))) α :=
      (((hg.neg.log (neg_pos.mpr hneg)).mul analyticAt_const).rexp').neg
    refine han.congr ?_
    filter_upwards [hg.continuousAt.eventually (gt_mem_nhds hneg)] with x hx
    rw [oddRealRoot_of_neg hx, Real.rpow_def_of_pos (neg_pos.mpr hx)]
  · have han : AnalyticAt ℝ (fun x ↦ Real.exp (Real.log (g x) * (1 / (m : ℝ)))) α :=
      ((hg.log hpos).mul analyticAt_const).rexp'
    refine han.congr ?_
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hpos)] with x hx
    rw [oddRealRoot_of_nonneg hx.le, Real.rpow_def_of_pos hx]

private lemma oddRealSchroederBranch_props {f : ℝ → ℝ} {α : ℝ} {m : ℕ}
    (hm : Odd m) (h : IsMultipleZero f α m) (P : ℝ → ℝ) :
    let F : ℝ → ℝ := fun z ↦ (z - α) * oddRealRoot m (multipleZeroCofactor f α m z)
    AnalyticAt ℝ F α ∧ (∀ z, (F z) ^ m = f z) ∧
      oddRealTwoPointStep m P f = schroederTwoPointBranchStep m P F f := by
  intro F
  have hF_an : AnalyticAt ℝ F α :=
    (analyticAt_id.sub analyticAt_const).mul
      (analyticAt_oddRealRoot_comp m h.analyticAt_cofactor h.cofactor_ne_zero)
  have hF_pow : ∀ z, (F z) ^ m = f z := fun z ↦ by
    rw [mul_pow, pow_oddRealRoot hm, ← h.eq_pow_mul_cofactor z]
  refine ⟨hF_an, hF_pow, ?_⟩
  ext x; simp only [oddRealTwoPointStep_def, schroederTwoPointBranchStep_def]
  rw [show f (schroederStep m f x) / f x = (F (schroederStep m f x) / F x) ^ m by
    rw [div_pow, hF_pow, hF_pow], oddRealRoot_pow hm]

/-- Exact fourth-order asymptotic Taylor jet `schroederTwoPointJetPoly m P f α` of
`oddRealTwoPointStep m P f x - α` on the full real neighborhood `𝓝 α` for odd multiplicity `m`. -/
theorem IsMultipleZero.hasJetAt_oddRealTwoPointStep_sub {P f : ℝ → ℝ} {α : ℝ} {m : ℕ}
    (hm : Odd m) (h : IsMultipleZero f α m) (hP : AnalyticAt ℝ P 0) :
    HasJetAt (fun x ↦ oddRealTwoPointStep m P f x - α) α 4
      (schroederTwoPointJetPoly m P f α) := by
  obtain ⟨hF_an, hF_pow, hstep_eq⟩ := oddRealSchroederBranch_props hm h P
  rw [hstep_eq]
  exact h.hasJetAt_schroederTwoPointBranchStep_sub hF_an (Eventually.of_forall hF_pow) hP

/-- For odd multiplicity `m`, under `P 0 = 1` and `deriv P 0 = 2`, `oddRealTwoPointStep m P f`
achieves fourth-order asymptotic error constant
`((-2 * m * C₁ * C₂ + C₁ ^ 3 * (9 + m - iteratedDeriv 2 P 0)) / (2 * m ^ 3))` on `ℝ`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_oddRealTwoPointStep {P f : ℝ → ℝ} {α : ℝ} {m : ℕ}
    (hm : Odd m) (h : IsMultipleZero f α m) (hP : AnalyticAt ℝ P 0)
    (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2) :
    let C₁ := multipleTaylorRatio f α m 1
    let C₂ := multipleTaylorRatio f α m 2
    HasAsymptoticErrorConst (oddRealTwoPointStep m P f) α 4
      ((-2 * (m : ℝ) * C₁ * C₂ + C₁ ^ 3 * (9 + (m : ℝ) - iteratedDeriv 2 P 0)) /
        (2 * (m : ℝ) ^ 3)) := by
  obtain ⟨hF_an, hF_pow, hstep_eq⟩ := oddRealSchroederBranch_props hm h P
  rw [hstep_eq]
  exact h.hasAsymptoticErrorConst_schroederTwoPointBranchStep hF_an
    (Eventually.of_forall hF_pow) hP hP₀ hP₁

/-- For odd multiplicity `m`, under `P 0 = 1` and `deriv P 0 = 2`, `oddRealTwoPointStep m P f`
achieves local convergence order at least `4` on the full two-sided real neighborhood `𝓝 α`. -/
theorem IsMultipleZero.hasConvergenceOrderAt_oddRealTwoPointStep {P f : ℝ → ℝ} {α : ℝ} {m : ℕ}
    (hm : Odd m) (h : IsMultipleZero f α m) (hP : AnalyticAt ℝ P 0)
    (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2) :
    HasConvergenceOrderAt (oddRealTwoPointStep m P f) α 4 :=
  (h.hasAsymptoticErrorConst_oddRealTwoPointStep hm hP hP₀ hP₁).hasConvergenceOrderAt

/-- Local two-sided real interval invariance and fourth-order convergence of
`oddRealTwoPointStep m P f` iterates around an odd-multiplicity real zero `α`. -/
theorem IsMultipleZero.exists_ball_iterate_tendsto_oddRealTwoPointStep {P f : ℝ → ℝ} {α : ℝ}
    {m : ℕ} (hm : Odd m) (h : IsMultipleZero f α m) (hP : AnalyticAt ℝ P 0)
    (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀, ‖x₀ - α‖ < δ →
      (∀ k, ‖(oddRealTwoPointStep m P f)^[k] x₀ - α‖ < δ) ∧
      (∀ k, ‖(oddRealTwoPointStep m P f)^[k + 1] x₀ - α‖ ≤
        C * ‖(oddRealTwoPointStep m P f)^[k] x₀ - α‖ ^ 4) ∧
      Filter.Tendsto (fun k ↦ (oddRealTwoPointStep m P f)^[k] x₀) Filter.atTop (𝓝 α) :=
  (h.hasConvergenceOrderAt_oddRealTwoPointStep hm hP hP₀ hP₁).exists_ball_iterate_tendsto
    (by decide)

end OddRealTwoPoint

/-! ### 6. Concrete Rational Weight Benchmark: King's One-Parameter Family -/

section KingFamily

/-- King's one-parameter rational two-point weight `p_β(u) = (1 + β u) / (1 + (β - 2) u)`,
recovering Ostrowski's fourth-order method at `β = 0`. -/
noncomputable def kingWeight {𝕜 : Type*} [Field 𝕜] (β u : 𝕜) : 𝕜 :=
  (1 + β * u) / (1 + (β - 2) * u)

/-- Unfolding equation for `kingWeight`. -/
theorem kingWeight_def {𝕜 : Type*} [Field 𝕜] (β u : 𝕜) :
    kingWeight β u = (1 + β * u) / (1 + (β - 2) * u) := by rfl

@[simp, grind =]
theorem kingWeight_zero {𝕜 : Type*} [Field 𝕜] (β : 𝕜) : kingWeight β 0 = 1 := by
  simp [kingWeight_def]

/-- King's rational weight `kingWeight β` gives fourth-order convergence of
`twoPointWeightStep (kingWeight β) f` at any simple analytic zero `α` with exact error constant
`(1 + 2 * β) * d₁ ^ 3 - d₁ * d₂`. -/
theorem IsSimpleZero.hasAsymptoticErrorConst_king {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] (β : 𝕜) {f : 𝕜 → 𝕜} {α : 𝕜} (h : IsSimpleZero f α) :
    HasAsymptoticErrorConst (twoPointWeightStep (kingWeight β) f) α 4
      ((1 + 2 * β) * simpleTaylorRatio f α 1 ^ 3 -
        simpleTaylorRatio f α 1 * simpleTaylorRatio f α 2) := by
  have hp_an : AnalyticAt 𝕜 (kingWeight β) 0 :=
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (by simp)
  have hlin : ∀ c : 𝕜, HasJetAt (fun u : 𝕜 ↦ 1 + c * u) 0 2
      (Polynomial.C 1 + Polynomial.monomial 1 c + Polynomial.monomial 2 0) := fun c ↦
    HasJetAt.congr (Eventually.of_forall fun _ ↦ by simp)
      (HasJetAt.poly (Polynomial.C 1 + Polynomial.monomial 1 c + Polynomial.monomial 2 0) 0 2)
  have hdiv : HasJetAt (kingWeight β) 0 2
      (Polynomial.C 1 + Polynomial.monomial 1 (β - (β - 2)) +
        Polynomial.monomial 2 (0 - β * (β - 2) + (β - 2) ^ 2 - 0)) :=
    hasJetAt_div_two_zero (hlin β) (hlin (β - 2))
  obtain ⟨hp₁, hp₂⟩ := derivs_of_hasJetAt_two_zero hp_an hdiv
  have hp₁' : deriv (kingWeight β) 0 = 2 := by linear_combination hp₁
  have hconst := h.hasAsymptoticErrorConst_twoPointWeightStep hp_an (kingWeight_zero β) hp₁'
  rw [hp₂] at hconst
  convert hconst using 1; ring

end KingFamily

end PaperLib.NumericalAnalysis
