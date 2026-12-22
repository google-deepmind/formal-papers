module

public import PaperLib.Probability.RandomMatrixUniversality.AiryAsymptotics
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Shifted-Contour Integral and Uniform Soft-Edge Bounds for Hermite Functions

This module establishes the shifted-contour integral representations and uniform exponential
right-tail bounds at the soft edge for `Polynomial.hermite`, `TauCeti.hermiteFunction`, and
`deriv (TauCeti.hermiteFunction n)`.

## Main declarations

* `ProbabilityTheory.hermiteEdgePt`, `ProbabilityTheory.hermiteEdgeScale`: soft-edge coordinates
  `x_N(ξ) = √(2N) + ξ / (√2 N^(1/6))` and Jacobian `(√2 N^(1/6))⁻¹`.
* `ProbabilityTheory.hermiteContourIntegrand`,
  `ProbabilityTheory.integral_hermiteContourIntegrand_indep_sigma`,
  `ProbabilityTheory.aeval_hermite_mul_exp_eq_integral`,
  `ProbabilityTheory.hermiteFunction_eq_contourIntegral`,
  `ProbabilityTheory.deriv_hermiteFunction_eq_contourIntegral`: contour integral representations.
* `ProbabilityTheory.norm_sub_I_mul_pow_mul_exp_le`,
  `ProbabilityTheory.abs_hermiteFunction_edge_le`,
  `ProbabilityTheory.abs_hermiteFunction_pred_edge_le`,
  `ProbabilityTheory.abs_hermiteFunction_sub_one_edge_le`,
  `ProbabilityTheory.abs_deriv_hermiteFunction_edge_le`,
  `ProbabilityTheory.abs_deriv_hermiteFunction_pred_edge_le`: uniform exponential right-tail bounds.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Polynomial Real Set Topology

namespace ProbabilityTheory

/-! ### Soft-edge scaling coordinates -/

/-- Soft-edge scaling coordinate `x_N(ξ) = √(2N) + ξ / (√2 · N^(1/6))`. -/
def hermiteEdgePt (N : ℕ) (ξ : ℝ) : ℝ :=
  Real.sqrt (2 * (N : ℝ)) + ξ / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))

/-- Definitional expansion of `ProbabilityTheory.hermiteEdgePt`. -/
theorem hermiteEdgePt_def (N : ℕ) (ξ : ℝ) :
    hermiteEdgePt N ξ =
      Real.sqrt (2 * (N : ℝ)) + ξ / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) := (rfl)

/-- Soft-edge Jacobian `dx / dξ = (√2 · N^(1/6))⁻¹`. -/
def hermiteEdgeScale (N : ℕ) : ℝ :=
  (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹

/-- Definitional expansion of `ProbabilityTheory.hermiteEdgeScale`. -/
theorem hermiteEdgeScale_def (N : ℕ) :
    hermiteEdgeScale N = (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ := (rfl)

@[simp]
theorem hermiteEdgePt_zero_arg (N : ℕ) :
    hermiteEdgePt N 0 = Real.sqrt (2 * (N : ℝ)) := by
  simp [hermiteEdgePt_def]

@[simp]
theorem hermiteEdgeScale_zero : hermiteEdgeScale 0 = 0 := by
  simp [hermiteEdgeScale_def]

/-- Positivity of `hermiteEdgeScale N` for `N ≥ 1`. -/
theorem hermiteEdgeScale_pos {N : ℕ} (hN : 1 ≤ N) : 0 < hermiteEdgeScale N := by
  rw [hermiteEdgeScale_def]
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  positivity

/-- Additive translation law `hermiteEdgePt N (ξ + w) = hermiteEdgePt N ξ + scale * w`. -/
theorem hermiteEdgePt_add (N : ℕ) (ξ w : ℝ) :
    hermiteEdgePt N (ξ + w) = hermiteEdgePt N ξ + hermiteEdgeScale N * w := by
  rw [hermiteEdgePt_def, hermiteEdgePt_def, hermiteEdgeScale_def]; ring

/-- Difference formula `hermiteEdgePt N ξ - hermiteEdgePt N η = scale * (ξ - η)`. -/
theorem hermiteEdgePt_sub (N : ℕ) (ξ η : ℝ) :
    hermiteEdgePt N ξ - hermiteEdgePt N η = hermiteEdgeScale N * (ξ - η) := by
  rw [hermiteEdgePt_def, hermiteEdgePt_def, hermiteEdgeScale_def]; ring

/-- Rewriting `hermiteEdgePt n s` as `(2√n + s n^(-1/6)) / √2` for `n ≥ 1`. -/
theorem hermiteEdgePt_eq_div_sqrt_two {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    hermiteEdgePt n s = (2 * Real.sqrt (n : ℝ) + s * (n : ℝ) ^ (-(1 / 6 : ℝ))) / Real.sqrt 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [hermiteEdgePt_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hn0.le]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.rpow_pos_of_pos hn0 _).ne']
  rw [hs2]; ring

/-- Shifting the index of `hermiteEdgePt (n + 1) s` to `hermiteEdgePt n s'` for `n ≥ 1`. -/
theorem hermiteEdgePt_succ_eq {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    hermiteEdgePt (n + 1) s = hermiteEdgePt n
      (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
          (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) - Real.sqrt (2 * (n : ℝ))) +
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) * s) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hermiteEdgePt_def, hermiteEdgePt_def, Real.div_rpow hn0.le hn1.le]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.rpow_pos_of_pos hn0 _).ne',
    (Real.rpow_pos_of_pos hn1 _).ne']
  ring

/-! ### Elementary Gaussian-polynomial integrability and analytic helpers -/

private lemma pow_add_le_two_pow_edge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (by positivity) hm k
    _ = 2 ^ k * (max a b) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (a ^ k + b ^ k) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg ha k]
        · rw [max_eq_left h]; linarith [pow_nonneg hb k]

private lemma integrable_abs_pow_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-a * t ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq ha (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine h.norm.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_natCast, abs_pow]

private lemma integral_abs_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, |t| * Real.exp (-a * t ^ 2) = a⁻¹ := by
  have hint : Integrable (fun t : ℝ ↦ |t| * Real.exp (-a * t ^ 2)) := by
    simpa [pow_one] using integrable_abs_pow_mul_exp_neg_mul_sq ha 1
  have h_even : ∫ t : ℝ, |t| * Real.exp (-a * t ^ 2) =
      2 * ∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t ^ 2) := by
    have hsplit : ∫ t : ℝ, |t| * Real.exp (-a * t ^ 2) =
        (∫ t in Iic (0 : ℝ), |t| * Real.exp (-a * t ^ 2)) +
          ∫ t in Ioi (0 : ℝ), |t| * Real.exp (-a * t ^ 2) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
        hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hneg : ∫ t in Iic (0 : ℝ), |t| * Real.exp (-a * t ^ 2) =
        ∫ t in Ioi (0 : ℝ), |t| * Real.exp (-a * t ^ 2) := by
      have h1 := integral_comp_neg_Ioi (c := (0 : ℝ))
        (f := fun t : ℝ ↦ |t| * Real.exp (-a * t ^ 2))
      rw [neg_zero] at h1
      rw [← h1]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
    rw [hsplit, hneg, ← two_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [abs_of_pos ht]
  have hhalf : ∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t ^ 2) = (2 * a)⁻¹ := by
    have hd : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ ↦ -(2 * a)⁻¹ * Real.exp (-a * u ^ 2))
          (t * Real.exp (-a * t ^ 2)) t := fun t _ ↦ by
      have h1 := (((hasDerivAt_pow 2 t).const_mul (-a)).exp).const_mul (-(2 * a)⁻¹)
      exact h1.congr_deriv (by field_simp [ha.ne']; ring)
    have htend : Tendsto (fun u : ℝ ↦ -(2 * a)⁻¹ * Real.exp (-a * u ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ Real.exp (-a * u ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
      simpa using h0.const_mul (-(2 * a)⁻¹)
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd
      (integrable_mul_exp_neg_mul_sq ha).integrableOn htend
  rw [h_even, hhalf]; field_simp [ha.ne']

private lemma log_one_add_sub_add_sq_le {r : ℝ} (hr : 0 ≤ r) :
    Real.log (1 + r) - r + r ^ 2 / 2 ≤ r ^ 3 / 3 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 3 / 3 - x ^ 2 / 2 + x - Real.log (1 + x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (x ^ 3 / (1 + x)) x := fun x hx ↦ by
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
      ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x :=
      ((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_add 1)).congr_deriv (mul_one _)
    refine (((h1.sub h2).add (hasDerivAt_id x)).sub h3).congr_deriv ?_
    field_simp [hx1]; ring
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv x (interior_subset hx)).deriv]
        have hx0 : 0 ≤ x := mem_Ici.mp (interior_subset hx)
        positivity)
  have hg0 : g 0 ≤ g r := hmono (mem_Ici.mpr le_rfl) hr hr
  have hv0 : g 0 = 0 := by simp [g]
  rw [hv0] at hg0; dsimp only [g] at hg0; linarith

/-! ### Shifted-contour integral representation of Hermite polynomials and functions -/

/-- Shifted-contour Hermite integrand
`(σ - I * t) ^ n * exp (-(t + σ * I) ^ 2 / 2 + I * u * (t + σ * I))`. -/
def hermiteContourIntegrand (n : ℕ) (σ u t : ℝ) : ℂ :=
  ((σ : ℂ) - Complex.I * (t : ℂ)) ^ n *
    Complex.exp (-(((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2) +
      Complex.I * (u : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I))

/-- Definitional expansion of `ProbabilityTheory.hermiteContourIntegrand`. -/
theorem hermiteContourIntegrand_def (n : ℕ) (σ u t : ℝ) :
    hermiteContourIntegrand n σ u t =
      ((σ : ℂ) - Complex.I * (t : ℂ)) ^ n *
        Complex.exp (-(((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2) +
          Complex.I * (u : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) := (rfl)

private lemma hermitePhase_re (σ u t : ℝ) :
    (-(((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2) +
      Complex.I * (u : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)).re =
      -(t ^ 2 / 2) + σ ^ 2 / 2 - u * σ := by
  have h1 : -(((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2) +
      Complex.I * (u : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I) =
      ((-(t ^ 2 / 2) + σ ^ 2 / 2 - u * σ : ℝ) : ℂ) +
        (((u - σ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

/-- Exact modulus of `hermiteContourIntegrand n σ u t`. -/
@[simp]
theorem norm_hermiteContourIntegrand (n : ℕ) (σ u t : ℝ) :
    ‖hermiteContourIntegrand n σ u t‖ =
      ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ n * Real.exp (-(t ^ 2 / 2) + σ ^ 2 / 2 - u * σ) := by
  rw [hermiteContourIntegrand_def, norm_mul, norm_pow, Complex.norm_exp, hermitePhase_re]

private lemma norm_sub_I_mul_le (σ t : ℝ) :
    ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ≤ |σ| + |t| := by
  calc ‖(σ : ℂ) - Complex.I * (t : ℂ)‖
      ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_sub_le _ _
    _ = |σ| + |t| := by simp [Complex.norm_real]

private lemma continuous_hermiteContourIntegrand_t (n : ℕ) (σ u : ℝ) :
    Continuous (hermiteContourIntegrand n σ u) := by
  rw [funext (hermiteContourIntegrand_def n σ u)]; fun_prop

private lemma integrable_hermiteContourIntegrand (n : ℕ) (σ u : ℝ) :
    Integrable (hermiteContourIntegrand n σ u) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hdom : Integrable (fun t : ℝ ↦
      Real.exp (σ ^ 2 / 2 - u * σ) *
        (2 ^ n * (|σ| ^ n + |t| ^ n) * Real.exp (-(1 / 2) * t ^ 2))) :=
    ((((integrable_exp_neg_mul_sq hhalf).const_mul (|σ| ^ n)).add
      (integrable_abs_pow_mul_exp_neg_mul_sq hhalf n)).const_mul (2 ^ n)).const_mul
        (Real.exp (σ ^ 2 / 2 - u * σ)) |>.congr (Eventually.of_forall fun t ↦ by
          simp only [Pi.add_apply]; ring)
  refine hdom.mono' (continuous_hermiteContourIntegrand_t n σ u).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_hermiteContourIntegrand]
  have hp : ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ n ≤ 2 ^ n * (|σ| ^ n + |t| ^ n) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_I_mul_le σ t) n).trans
      (pow_add_le_two_pow_edge (abs_nonneg σ) (abs_nonneg t) n)
  have he : Real.exp (-(t ^ 2 / 2) + σ ^ 2 / 2 - u * σ) =
      Real.exp (σ ^ 2 / 2 - u * σ) * Real.exp (-(1 / 2) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  calc ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ n *
        (Real.exp (σ ^ 2 / 2 - u * σ) * Real.exp (-(1 / 2) * t ^ 2))
      ≤ 2 ^ n * (|σ| ^ n + |t| ^ n) *
          (Real.exp (σ ^ 2 / 2 - u * σ) * Real.exp (-(1 / 2) * t ^ 2)) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    _ = Real.exp (σ ^ 2 / 2 - u * σ) *
          (2 ^ n * (|σ| ^ n + |t| ^ n) * Real.exp (-(1 / 2) * t ^ 2)) := by ring

private lemma hasDerivAt_hermiteContour_u (n : ℕ) (σ u t : ℝ) :
    HasDerivAt (fun v : ℝ ↦ hermiteContourIntegrand n σ v t)
      (-hermiteContourIntegrand (n + 1) σ u t) u := by
  rw [funext fun v ↦ hermiteContourIntegrand_def n σ v t, hermiteContourIntegrand_def]
  have h1 : HasDerivAt (fun v : ℝ ↦ -(((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2) +
      Complex.I * (v : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I))
      (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I)) u := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I).mul_const
      ((t : ℂ) + (σ : ℂ) * Complex.I)).const_add (-(((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2))
  refine ((h1.cexp).const_mul (((σ : ℂ) - Complex.I * (t : ℂ)) ^ n)).congr_deriv ?_
  have hsign : Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) =
      -((σ : ℂ) - Complex.I * (t : ℂ)) := by
    ring_nf; simp [Complex.I_sq]; ring
  rw [hsign, pow_succ]; ring

private lemma hasDerivAt_integral_hermiteContour_u (n : ℕ) (σ u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ ∫ t : ℝ, hermiteContourIntegrand n σ v t)
      (-(∫ t : ℝ, hermiteContourIntegrand (n + 1) σ u t)) u := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  let bound : ℝ → ℝ := fun t ↦
    Real.exp (σ ^ 2 / 2 + (|u| + 1) * |σ|) *
      (2 ^ (n + 1) * (|σ| ^ (n + 1) + |t| ^ (n + 1)) * Real.exp (-(1 / 2) * t ^ 2))
  have hbound_int : Integrable bound :=
    ((((integrable_exp_neg_mul_sq hhalf).const_mul (|σ| ^ (n + 1))).add
      (integrable_abs_pow_mul_exp_neg_mul_sq hhalf (n + 1))).const_mul (2 ^ (n + 1))).const_mul
        (Real.exp (σ ^ 2 / 2 + (|u| + 1) * |σ|)) |>.congr (Eventually.of_forall fun t ↦ by
          simp only [bound, Pi.add_apply]; ring)
  have hF' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun v t ↦ hermiteContourIntegrand n σ v t)
    (F' := fun v t ↦ -hermiteContourIntegrand (n + 1) σ v t)
    (Metric.ball_mem_nhds u zero_lt_one)
    (Eventually.of_forall fun v ↦
      (continuous_hermiteContourIntegrand_t n σ v).aestronglyMeasurable)
    (integrable_hermiteContourIntegrand n σ u)
    ((continuous_hermiteContourIntegrand_t (n + 1) σ u).neg.aestronglyMeasurable)
    (Eventually.of_forall fun t v hv ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hv
      have hv_abs : |v| ≤ |u| + 1 := by
        calc |v| = |(v - u) + u| := by ring_nf
          _ ≤ |v - u| + |u| := abs_add_le _ _
          _ ≤ 1 + |u| := by linarith
          _ = |u| + 1 := by ring
      rw [norm_neg, norm_hermiteContourIntegrand]
      have hp : ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ (n + 1) ≤
          2 ^ (n + 1) * (|σ| ^ (n + 1) + |t| ^ (n + 1)) :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_I_mul_le σ t) (n + 1)).trans
          (pow_add_le_two_pow_edge (abs_nonneg σ) (abs_nonneg t) (n + 1))
      have he : Real.exp (-(t ^ 2 / 2) + σ ^ 2 / 2 - v * σ) ≤
          Real.exp (σ ^ 2 / 2 + (|u| + 1) * |σ|) * Real.exp (-(1 / 2) * t ^ 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hvs : -v * σ ≤ (|u| + 1) * |σ| :=
          (le_abs_self _).trans (by rw [abs_mul, abs_neg]; gcongr)
        linarith
      calc ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ (n + 1) *
            Real.exp (-(t ^ 2 / 2) + σ ^ 2 / 2 - v * σ)
          ≤ 2 ^ (n + 1) * (|σ| ^ (n + 1) + |t| ^ (n + 1)) *
              (Real.exp (σ ^ 2 / 2 + (|u| + 1) * |σ|) * Real.exp (-(1 / 2) * t ^ 2)) :=
            mul_le_mul hp he (Real.exp_pos _).le (by positivity)
        _ = bound t := by dsimp [bound]; ring)
    hbound_int
    (Eventually.of_forall fun t v _ ↦ hasDerivAt_hermiteContour_u n σ v t)).2
  simpa [integral_neg] using hF'

private def hermiteContourDerivT (n : ℕ) (σ u t : ℝ) : ℂ :=
  ((n : ℂ) * (-Complex.I) * ((σ : ℂ) - Complex.I * (t : ℂ)) ^ (n - 1) +
    ((σ : ℂ) - Complex.I * (t : ℂ)) ^ n *
      (-((t : ℂ) + (σ : ℂ) * Complex.I) + Complex.I * (u : ℂ))) *
    Complex.exp (-(((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2) +
      Complex.I * (u : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I))

private lemma hasDerivAt_hermiteContour_t (n : ℕ) (σ u t : ℝ) :
    HasDerivAt (hermiteContourIntegrand n σ u) (hermiteContourDerivT n σ u t) t := by
  rw [funext (hermiteContourIntegrand_def n σ u)]
  unfold hermiteContourDerivT
  have hlin : HasDerivAt (fun s : ℝ ↦ (σ : ℂ) - Complex.I * (s : ℂ)) (-Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).const_sub (σ : ℂ)
  have hpow := hlin.pow n
  have hz : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (σ : ℂ) * Complex.I) 1 t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((σ : ℂ) * Complex.I)
  have hq : HasDerivAt (fun s : ℝ ↦ -(((s : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2))
      (-((t : ℂ) + (σ : ℂ) * Complex.I)) t :=
    (((hz.pow 2).div_const 2).neg).congr_deriv (by ring)
  have hl : HasDerivAt (fun s : ℝ ↦ Complex.I * (u : ℂ) * ((s : ℂ) + (σ : ℂ) * Complex.I))
      (Complex.I * (u : ℂ)) t := by
    simpa using hz.const_mul (Complex.I * (u : ℂ))
  have hexp := (hq.add hl).cexp
  exact (hpow.mul hexp).congr_deriv (by dsimp only [Pi.add_apply, Pi.pow_apply]; ring)

private lemma hasDerivAt_hermiteContour_sigma (n : ℕ) (σ u t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ hermiteContourIntegrand n s u t)
      (Complex.I * hermiteContourDerivT n σ u t) σ := by
  rw [funext fun s ↦ hermiteContourIntegrand_def n s u t]
  unfold hermiteContourDerivT
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - Complex.I * (t : ℂ)) 1 σ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := σ)).sub_const (Complex.I * (t : ℂ))
  have hpow := hlin.pow n
  have hz : HasDerivAt (fun s : ℝ ↦ (t : ℂ) + (s : ℂ) * Complex.I) Complex.I σ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := σ)).mul_const Complex.I).const_add (t : ℂ)
  have hq : HasDerivAt (fun s : ℝ ↦ -(((t : ℂ) + (s : ℂ) * Complex.I) ^ 2 / 2))
      (-(((t : ℂ) + (σ : ℂ) * Complex.I) * Complex.I)) σ :=
    (((hz.pow 2).div_const 2).neg).congr_deriv (by ring)
  have hl : HasDerivAt (fun s : ℝ ↦ Complex.I * (u : ℂ) * ((t : ℂ) + (s : ℂ) * Complex.I))
      (Complex.I * (u : ℂ) * Complex.I) σ := hz.const_mul (Complex.I * (u : ℂ))
  have hexp := (hq.add hl).cexp
  refine (hpow.mul hexp).congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.pow_apply]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma norm_hermiteContourDerivT_le (n : ℕ) (σ u t : ℝ) :
    ‖hermiteContourDerivT n σ u t‖ ≤
      ((n : ℝ) * (|σ| + |t|) ^ (n - 1) + (|σ| + |t|) ^ n * (|t| + |σ| + |u|)) *
        Real.exp (σ ^ 2 / 2 - u * σ) * Real.exp (-(1 / 2) * t ^ 2) := by
  unfold hermiteContourDerivT
  rw [norm_mul, Complex.norm_exp, hermitePhase_re]
  have hexp : Real.exp (-(t ^ 2 / 2) + σ ^ 2 / 2 - u * σ) =
      Real.exp (σ ^ 2 / 2 - u * σ) * Real.exp (-(1 / 2) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    (by positivity)
  have htri := norm_add_le
    ((n : ℂ) * (-Complex.I) * ((σ : ℂ) - Complex.I * (t : ℂ)) ^ (n - 1))
    (((σ : ℂ) - Complex.I * (t : ℂ)) ^ n *
      (-((t : ℂ) + (σ : ℂ) * Complex.I) + Complex.I * (u : ℂ)))
  refine htri.trans (add_le_add ?_ ?_)
  · simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_neg, Complex.norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_I_mul_le σ t) (n - 1)) (Nat.cast_nonneg n)
  · rw [norm_mul, norm_pow]
    have h2 : ‖-((t : ℂ) + (σ : ℂ) * Complex.I) + Complex.I * (u : ℂ)‖ ≤ |t| + |σ| + |u| := by
      have hts : ‖(t : ℂ) + (σ : ℂ) * Complex.I‖ ≤ |t| + |σ| :=
        (norm_add_le (t : ℂ) ((σ : ℂ) * Complex.I)).trans_eq (by simp [Complex.norm_real])
      calc ‖-((t : ℂ) + (σ : ℂ) * Complex.I) + Complex.I * (u : ℂ)‖
          ≤ ‖-((t : ℂ) + (σ : ℂ) * Complex.I)‖ + ‖Complex.I * (u : ℂ)‖ := norm_add_le _ _
        _ = ‖(t : ℂ) + (σ : ℂ) * Complex.I‖ + |u| := by
            rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |t| + |σ| + |u| := by linarith
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_I_mul_le σ t) n) h2
      (norm_nonneg _) (by positivity)

private lemma integrable_poly_bound (n : ℕ) (M u : ℝ) (hM : 0 ≤ M) :
    Integrable (fun t : ℝ ↦
      ((n : ℝ) * (M + |t|) ^ (n - 1) + (M + |t|) ^ n * (|t| + M + |u|)) *
        Real.exp (M ^ 2 / 2 + |u| * M) * Real.exp (-(1 / 2) * t ^ 2)) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hpow : ∀ k : ℕ, Integrable (fun t : ℝ ↦ (M + |t|) ^ k * Real.exp (-(1 / 2) * t ^ 2)) :=
    fun k ↦
      ((((integrable_exp_neg_mul_sq hhalf).const_mul (M ^ k)).add
        (integrable_abs_pow_mul_exp_neg_mul_sq hhalf k)).const_mul (2 ^ k)).mono'
        (by fun_prop) (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          have hp := pow_add_le_two_pow_edge hM (abs_nonneg t) k
          simp only [Pi.add_apply]
          calc (M + |t|) ^ k * Real.exp (-(1 / 2) * t ^ 2)
              ≤ 2 ^ k * (M ^ k + |t| ^ k) * Real.exp (-(1 / 2) * t ^ 2) :=
                mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
            _ = 2 ^ k * (M ^ k * Real.exp (-(1 / 2) * t ^ 2) +
                  |t| ^ k * Real.exp (-(1 / 2) * t ^ 2)) := by ring)
  exact (((hpow (n - 1)).const_mul (n : ℝ)).add
    ((hpow (n + 1)).add ((hpow n).const_mul |u|))).const_mul (Real.exp (M ^ 2 / 2 + |u| * M))
    |>.congr (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply, pow_succ]; ring)

/-- **Horizontal contour shift invariance** for `hermiteContourIntegrand`: the integral over `ℝ`
is independent of the contour height `σ : ℝ`. -/
theorem integral_hermiteContourIntegrand_indep_sigma (n : ℕ) (σ₁ σ₂ u : ℝ) :
    ∫ t : ℝ, hermiteContourIntegrand n σ₁ u t = ∫ t : ℝ, hermiteContourIntegrand n σ₂ u t := by
  have hderiv : ∀ σ : ℝ, HasDerivAt (fun s : ℝ ↦ ∫ t : ℝ, hermiteContourIntegrand n s u t) 0 σ := by
    intro σ
    let M : ℝ := |σ| + 1
    let bound : ℝ → ℝ := fun t ↦
      ((n : ℝ) * (M + |t|) ^ (n - 1) + (M + |t|) ^ n * (|t| + M + |u|)) *
        Real.exp (M ^ 2 / 2 + |u| * M) * Real.exp (-(1 / 2) * t ^ 2)
    have hF' := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s t ↦ hermiteContourIntegrand n s u t)
      (F' := fun s t ↦ Complex.I * hermiteContourDerivT n s u t)
      (Metric.ball_mem_nhds σ zero_lt_one)
      (Eventually.of_forall fun s ↦
        (continuous_hermiteContourIntegrand_t n s u).aestronglyMeasurable)
      (integrable_hermiteContourIntegrand n σ u)
      ((by unfold hermiteContourDerivT; fun_prop :
        Continuous (fun t ↦ Complex.I * hermiteContourDerivT n σ u t)).aestronglyMeasurable)
      (Eventually.of_forall fun t s hs ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have hs_abs : |s| ≤ M := by
          calc |s| = |(s - σ) + σ| := by ring_nf
            _ ≤ |s - σ| + |σ| := abs_add_le _ _
            _ ≤ 1 + |σ| := by linarith
            _ = M := by dsimp [M]; ring
        rw [norm_mul, Complex.norm_I, one_mul]
        refine (norm_hermiteContourDerivT_le n s u t).trans ?_
        have hsq : s ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
        have hus : -u * s ≤ |u| * M :=
          (le_abs_self _).trans (by rw [abs_mul, abs_neg]; gcongr)
        gcongr; linarith)
      (integrable_poly_bound n M u (by positivity))
      (Eventually.of_forall fun t s _ ↦ hasDerivAt_hermiteContour_sigma n s u t)
    have hderivT_int : Integrable (hermiteContourDerivT n σ u) :=
      (integrable_poly_bound n |σ| u (abs_nonneg σ)).mono'
        (by unfold hermiteContourDerivT; fun_prop)
        (Eventually.of_forall fun t ↦ (norm_hermiteContourDerivT_le n σ u t).trans (by
          have hus : -u * σ ≤ |u| * |σ| :=
            (le_abs_self _).trans (by rw [abs_mul, abs_neg])
          gcongr; rw [sq_abs]; linarith))
    have hzero : ∫ t : ℝ, Complex.I * hermiteContourDerivT n σ u t = 0 := by
      rw [integral_const_mul,
        integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_hermiteContour_t n σ u)
          hderivT_int (integrable_hermiteContourIntegrand n σ u), mul_zero]
    rw [hzero] at hF'
    exact hF'.2
  exact is_const_of_deriv_eq_zero (fun σ ↦ (hderiv σ).differentiableAt)
    (fun σ ↦ (hderiv σ).deriv) σ₁ σ₂

private lemma aeval_hermite_mul_exp_eq_integral_complex (n : ℕ) (u : ℝ) :
    ((aeval u (Polynomial.hermite n) * Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, hermiteContourIntegrand n 0 u t := by
  induction n generalizing u with
  | zero =>
    simp only [Polynomial.hermite_zero, map_one, one_mul]
    have hfun : (fun t : ℝ ↦ hermiteContourIntegrand 0 0 u t) =
        fun t : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) *
          Complex.exp (-((1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := funext fun t ↦ by
      rw [hermiteContourIntegrand_def, pow_zero, one_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hfun, fourierIntegral_gaussian (b := ((1 / 2 : ℝ) : ℂ)) (by norm_num)]
    have hpi : ((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      rw [show (Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by
          push_cast; field_simp,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    have hexp : Complex.exp (-((u : ℂ) ^ 2) / (4 * ((1 / 2 : ℝ) : ℂ))) =
        ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hsqrt : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hpi, hexp, inv_mul_cancel_left₀ hsqrt]
  | succ n ih =>
    have hfun_eq : (fun v : ℝ ↦ ((aeval v (Polynomial.hermite n) *
        Real.exp (-(v ^ 2 / 2)) : ℝ) : ℂ)) =
        fun v : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, hermiteContourIntegrand n 0 v t := funext ih
    have hlhs : HasDerivAt (fun v : ℝ ↦ ((aeval v (Polynomial.hermite n) *
        Real.exp (-(v ^ 2 / 2)) : ℝ) : ℂ))
        (((-(aeval u (Polynomial.hermite (n + 1)) * Real.exp (-(u ^ 2 / 2))) : ℝ) : ℂ)) u := by
      have hp := Polynomial.hasDerivAt_aeval (Polynomial.hermite n) u
      have he : HasDerivAt (fun v : ℝ ↦ Real.exp (-(v ^ 2 / 2)))
          (-u * Real.exp (-(u ^ 2 / 2))) u := by
        have hsq : HasDerivAt (fun v : ℝ ↦ -(v ^ 2 / 2)) (-u) u :=
          (((hasDerivAt_pow 2 u).div_const 2).neg).congr_deriv (by ring)
        simpa [mul_comm] using hsq.exp
      exact ((hp.mul he).congr_deriv (by
        rw [Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X]; ring)).ofReal_comp
    have hrhs := (hasDerivAt_integral_hermiteContour_u n 0 u).const_mul
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹
    rw [hfun_eq] at hlhs
    have heq := hlhs.unique hrhs
    rw [Complex.ofReal_neg] at heq
    linear_combination -heq

/-- **Fourier / contour integral representation of probabilists' Hermite polynomials**:
`H_n(u) exp(-u^2/2) = (2π)^(-1/2) Re ∫ (-i y)^n exp(-y^2/2 + i u y) dy`. -/
theorem aeval_hermite_mul_exp_eq_integral (n : ℕ) (u : ℝ) :
    aeval u (Polynomial.hermite n) * Real.exp (-(u ^ 2 / 2)) =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
        (∫ y : ℝ, ((-Complex.I * (y : ℂ)) ^ n) *
          Complex.exp (-((y : ℂ) ^ 2 / 2) + Complex.I * (u : ℂ) * (y : ℂ))).re := by
  have hc := congrArg Complex.re (aeval_hermite_mul_exp_eq_integral_complex n u)
  rw [Complex.ofReal_re, show ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at hc
  have hcoef : (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
  rw [hc, hcoef]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  rw [hermiteContourIntegrand_def]
  simp only [Complex.ofReal_zero, zero_sub, zero_mul, add_zero, neg_mul]

/-- **Shifted-contour integral representation of `TauCeti.hermiteFunction`** at height `σ`. -/
theorem hermiteFunction_eq_contourIntegral (n : ℕ) (σ x : ℝ) :
    TauCeti.hermiteFunction n x =
      Real.exp (x ^ 2 / 2) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
        (∫ t : ℝ, hermiteContourIntegrand n σ (x * Real.sqrt 2) t).re := by
  have hc := aeval_hermite_mul_exp_eq_integral_complex n (x * Real.sqrt 2)
  rw [integral_hermiteContourIntegrand_indep_sigma n 0 σ (x * Real.sqrt 2)] at hc
  have hre := congrArg Complex.re hc
  rw [Complex.ofReal_re, show ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at hre
  have hexp_u : -((x * Real.sqrt 2) ^ 2 / 2) = -(x ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hexp_u] at hre
  have hsplit : Real.exp (-(x ^ 2 / 2)) = Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [TauCeti.hermiteFunction_def, hsplit]
  calc aeval (x * Real.sqrt 2) (Polynomial.hermite n) *
        (Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2))) /
        Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)
      = Real.exp (x ^ 2 / 2) / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) *
          (aeval (x * Real.sqrt 2) (Polynomial.hermite n) * Real.exp (-(x ^ 2))) := by ring
    _ = Real.exp (x ^ 2 / 2) / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) *
          ((Real.sqrt (2 * Real.pi))⁻¹ *
            (∫ t : ℝ, hermiteContourIntegrand n σ (x * Real.sqrt 2) t).re) := by rw [hre]
    _ = _ := by ring

private lemma deriv_hermiteContour_comb (n : ℕ) (σ x t : ℝ) :
    (x : ℂ) * hermiteContourIntegrand n σ (x * Real.sqrt 2) t -
      (Real.sqrt 2 : ℂ) * hermiteContourIntegrand (n + 1) σ (x * Real.sqrt 2) t =
    ((x : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) *
      hermiteContourIntegrand n σ (x * Real.sqrt 2) t := by
  rw [hermiteContourIntegrand_def, hermiteContourIntegrand_def, pow_succ]
  have hcoeff : -((Real.sqrt 2 : ℂ) * ((σ : ℂ) - Complex.I * (t : ℂ))) =
      Complex.I * (Real.sqrt 2 : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I) := by
    ring_nf; simp [Complex.I_sq]
  set E := ((σ : ℂ) - Complex.I * (t : ℂ)) ^ n *
    Complex.exp (-(((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2) +
      Complex.I * ((x * Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I))
  calc (x : ℂ) * E - (Real.sqrt 2 : ℂ) *
        (((σ : ℂ) - Complex.I * (t : ℂ)) ^ n * ((σ : ℂ) - Complex.I * (t : ℂ)) *
          Complex.exp (-(((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2) +
            Complex.I * ((x * Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)))
      = ((x : ℂ) + -((Real.sqrt 2 : ℂ) * ((σ : ℂ) - Complex.I * (t : ℂ)))) * E := by
        dsimp only [E]; ring
    _ = ((x : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) * E := by
        rw [hcoeff]

/-- **Shifted-contour integral representation of `deriv (TauCeti.hermiteFunction n)`** at height
`σ`. -/
theorem deriv_hermiteFunction_eq_contourIntegral (n : ℕ) (σ x : ℝ) :
    deriv (TauCeti.hermiteFunction n) x =
      Real.exp (x ^ 2 / 2) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
        (∫ t : ℝ, ((x : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) *
          hermiteContourIntegrand n σ (x * Real.sqrt 2) t).re := by
  have hmul := TauCeti.mul_sub_deriv_hermiteFunction n x
  have hd : deriv (TauCeti.hermiteFunction n) x =
      x * TauCeti.hermiteFunction n x -
        Real.sqrt (2 * ((n : ℝ) + 1)) * TauCeti.hermiteFunction (n + 1) x := by linarith
  have hfac : Real.sqrt (2 * ((n : ℝ) + 1)) /
      Real.sqrt (((n + 1).factorial : ℝ) * Real.sqrt Real.pi) =
      Real.sqrt 2 / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
    have hfn : (((n + 1).factorial : ℝ) * Real.sqrt Real.pi) =
        ((n : ℝ) + 1) * ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfn, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne']
  rw [hd, hermiteFunction_eq_contourIntegral n σ x, hermiteFunction_eq_contourIntegral (n + 1) σ x]
  have h1 : Real.sqrt (2 * ((n : ℝ) + 1)) * (Real.exp (x ^ 2 / 2) /
      (Real.sqrt (2 * Real.pi) * Real.sqrt (((n + 1).factorial : ℝ) * Real.sqrt Real.pi))) =
      Real.sqrt 2 * (Real.exp (x ^ 2 / 2) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))) := by
    have hdiv : Real.sqrt (2 * ((n : ℝ) + 1)) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt (((n + 1).factorial : ℝ) * Real.sqrt Real.pi)) =
        Real.sqrt 2 /
          (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) := by
      rw [div_mul_eq_div_div, div_mul_eq_div_div, div_right_comm _ (Real.sqrt (2 * Real.pi)),
        div_right_comm _ (Real.sqrt (2 * Real.pi)), hfac]
    calc Real.sqrt (2 * ((n : ℝ) + 1)) * (Real.exp (x ^ 2 / 2) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt (((n + 1).factorial : ℝ) * Real.sqrt Real.pi)))
        = Real.exp (x ^ 2 / 2) * (Real.sqrt (2 * ((n : ℝ) + 1)) /
            (Real.sqrt (2 * Real.pi) *
              Real.sqrt (((n + 1).factorial : ℝ) * Real.sqrt Real.pi))) := by ring
      _ = Real.exp (x ^ 2 / 2) * (Real.sqrt 2 /
            (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))) := by
          rw [hdiv]
      _ = _ := by ring
  have hcomb :
      x * (Real.exp (x ^ 2 / 2) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
          (∫ t : ℝ, hermiteContourIntegrand n σ (x * Real.sqrt 2) t).re) -
        Real.sqrt (2 * ((n : ℝ) + 1)) * (Real.exp (x ^ 2 / 2) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt (((n + 1).factorial : ℝ) * Real.sqrt Real.pi)) *
          (∫ t : ℝ, hermiteContourIntegrand (n + 1) σ (x * Real.sqrt 2) t).re) =
      Real.exp (x ^ 2 / 2) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
        (x * (∫ t : ℝ, hermiteContourIntegrand n σ (x * Real.sqrt 2) t).re -
          Real.sqrt 2 * (∫ t : ℝ, hermiteContourIntegrand (n + 1) σ (x * Real.sqrt 2) t).re) := by
    linear_combination -(∫ t : ℝ, hermiteContourIntegrand (n + 1) σ (x * Real.sqrt 2) t).re * h1
  rw [hcomb]
  congr 1
  have hint1 := (integrable_hermiteContourIntegrand n σ (x * Real.sqrt 2)).const_mul (x : ℂ)
  have hint2 := (integrable_hermiteContourIntegrand (n + 1) σ (x * Real.sqrt 2)).const_mul
    (Real.sqrt 2 : ℂ)
  have hsub_int : (x : ℂ) * (∫ t : ℝ, hermiteContourIntegrand n σ (x * Real.sqrt 2) t) -
      (Real.sqrt 2 : ℂ) * (∫ t : ℝ, hermiteContourIntegrand (n + 1) σ (x * Real.sqrt 2) t) =
      ∫ t : ℝ, ((x : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) *
        hermiteContourIntegrand n σ (x * Real.sqrt 2) t := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ deriv_hermiteContour_comb n σ x t)
  simpa only [Complex.sub_re, Complex.re_ofReal_mul] using congrArg Complex.re hsub_int

/-! ### Global modulus bound and uniform exponential right-tail bounds -/

/-- Elementary saddle-point modulus bound: for `σ > 0` and any `t : ℝ`,
`‖σ - I * t‖ ^ n * exp (-t^2 / 2) ≤ σ ^ n * exp (-((σ^2 - n) / (2 * σ^2)) * t^2)`. -/
theorem norm_sub_I_mul_pow_mul_exp_le {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ n * Real.exp (-(t ^ 2 / 2)) ≤
      σ ^ n * Real.exp (-((σ ^ 2 - (n : ℝ)) / (2 * σ ^ 2)) * t ^ 2) := by
  have hnorm_sq : ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
  have hnorm : ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ = Real.sqrt (σ ^ 2 + t ^ 2) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have h2 : σ ^ 2 + t ^ 2 ≤ σ ^ 2 * Real.exp (t ^ 2 / σ ^ 2) := by
    have heq : σ ^ 2 + t ^ 2 = σ ^ 2 * (1 + t ^ 2 / σ ^ 2) := by field_simp [hσ.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (t ^ 2 / σ ^ 2)]) (sq_nonneg σ)
  have hsqrt : Real.sqrt (σ ^ 2 + t ^ 2) ≤ σ * Real.exp (t ^ 2 / (2 * σ ^ 2)) := by
    calc Real.sqrt (σ ^ 2 + t ^ 2)
        ≤ Real.sqrt (σ ^ 2 * Real.exp (t ^ 2 / σ ^ 2)) := Real.sqrt_le_sqrt h2
      _ = σ * Real.exp (t ^ 2 / (2 * σ ^ 2)) := by
          rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le, Real.sqrt_eq_rpow, ← Real.exp_mul]
          congr 2; ring
  have hpow : ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ n ≤
      σ ^ n * Real.exp ((n : ℝ) * (t ^ 2 / (2 * σ ^ 2))) := by
    rw [hnorm]
    calc Real.sqrt (σ ^ 2 + t ^ 2) ^ n
        ≤ (σ * Real.exp (t ^ 2 / (2 * σ ^ 2))) ^ n :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt n
      _ = σ ^ n * Real.exp ((n : ℝ) * (t ^ 2 / (2 * σ ^ 2))) := by
          rw [mul_pow, ← Real.exp_natCast_mul]
  calc ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ n * Real.exp (-(t ^ 2 / 2))
      ≤ σ ^ n * Real.exp ((n : ℝ) * (t ^ 2 / (2 * σ ^ 2))) * Real.exp (-(t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = σ ^ n * Real.exp (-((σ ^ 2 - (n : ℝ)) / (2 * σ ^ 2)) * t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [hσ.ne']; ring

private lemma stirling_hermite_denom_ge {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi * (n : ℝ) ^ ((1 : ℝ) / 4) *
        ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2) ≤
      Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : Real.sqrt (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
      Real.sqrt Real.pi) ≤ Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Stirling.le_factorial_stirling n)
      (Real.sqrt_nonneg _))
  refine le_trans ?_ h1
  apply le_of_eq
  have he : ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2) =
      Real.sqrt (((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have h2n : Real.sqrt (Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.sqrt Real.pi) =
      (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hsq : Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.sqrt Real.pi =
        Real.sqrt (2 * (n : ℝ)) * Real.pi := by
      rw [show 2 * Real.pi * (n : ℝ) = (2 * (n : ℝ)) * Real.pi by ring,
        Real.sqrt_mul (by positivity), mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hsq, Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hn0.le]
    norm_num; ring
  have hprod : Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
      Real.sqrt Real.pi =
      (Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.sqrt Real.pi) * ((n : ℝ) / Real.exp 1) ^ n := by
    ring
  rw [hprod, Real.sqrt_mul (by positivity), h2n, ← he]

private lemma saddle_phase_identity {n : ℕ} (hn : 1 ≤ n) (δ τ : ℝ) (hτ : 0 < τ) :
    let m := Real.sqrt (n : ℝ)
    let u := 2 * m + δ
    let σ := m + τ
    let r := τ / m
    Real.exp (u ^ 2 / 4 + σ ^ 2 / 2 - u * σ) * σ ^ n =
      ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2) *
        Real.exp ((n : ℝ) * (Real.log (1 + r) - r + r ^ 2 / 2) - δ * τ + δ ^ 2 / 4) := by
  intro m u σ r
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : 0 < m := Real.sqrt_pos.mpr hn0
  have hm2 : m ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
  have hr0 : 0 < r := div_pos hτ hm0
  have hσ_eq : σ = m * (1 + r) := by dsimp only [σ, r]; field_simp [hm0.ne']
  have hσn : σ ^ n = (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * Real.log (1 + r)) := by
    rw [hσ_eq, mul_pow,
      show m = (n : ℝ) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _, ← Real.rpow_natCast,
      ← Real.rpow_mul hn0.le, show (1 : ℝ) / 2 * (n : ℝ) = (n : ℝ) / 2 by ring,
      Real.exp_natCast_mul, Real.exp_log (by linarith)]
  have hbase : ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2) =
      (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-((n : ℝ) / 2)) := by
    rw [Real.div_rpow hn0.le (Real.exp_pos 1).le, div_eq_mul_inv, ← Real.exp_mul, one_mul,
      ← Real.exp_neg]
  rw [hσn, hbase, mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  have hτ_eq : τ = m * r := by dsimp only [r]; field_simp [hm0.ne']
  have halg : u ^ 2 / 4 + σ ^ 2 / 2 - u * σ =
      -(n : ℝ) / 2 + (n : ℝ) * (-r + r ^ 2 / 2) - δ * τ + δ ^ 2 / 4 := by
    dsimp only [u, σ]; rw [hτ_eq]
    linear_combination (-(1 / 2) - r + r ^ 2 / 2) * hm2
  linarith

private lemma saddle_gauss_ratio_le {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    (Real.sqrt (n : ℝ) + τ) / Real.sqrt ((Real.sqrt (n : ℝ) + τ) ^ 2 - (n : ℝ)) ≤
      Real.sqrt (1 + Real.sqrt (n : ℝ) / τ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hdiff : (Real.sqrt (n : ℝ) + τ) ^ 2 - (n : ℝ) = 2 * Real.sqrt (n : ℝ) * τ + τ ^ 2 := by
    nlinarith [Real.sq_sqrt hn0.le]
  have hdiff_pos : 0 < (Real.sqrt (n : ℝ) + τ) ^ 2 - (n : ℝ) := by rw [hdiff]; positivity
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hdiff_pos), ← Real.sqrt_mul (by positivity),
    Real.le_sqrt (by positivity) (by positivity), hdiff]
  have hmul : (1 + Real.sqrt (n : ℝ) / τ) * (2 * Real.sqrt (n : ℝ) * τ + τ ^ 2) =
      (Real.sqrt (n : ℝ) + τ) ^ 2 + Real.sqrt (n : ℝ) ^ 2 + Real.sqrt (n : ℝ) * τ := by
    field_simp [hτ.ne']; ring
  rw [hmul]; nlinarith [sq_nonneg (Real.sqrt (n : ℝ)), mul_pos hm0 hτ]

private lemma hermiteContour_weighted_bound {n : ℕ} (hn : 1 ≤ n) (δ τ : ℝ) (hτ : 0 < τ)
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    {w : ℝ → ℂ} (hw_int : Integrable (fun t ↦ w t * hermiteContourIntegrand n (Real.sqrt n + τ)
      (2 * Real.sqrt n + δ) t))
    (hw_le : ∀ t : ℝ, ‖w t‖ ≤ c₀ + c₁ * |t|) :
    let m := Real.sqrt (n : ℝ)
    let r := τ / m
    Real.exp ((2 * m + δ) ^ 2 / 4) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
        |(∫ t : ℝ, w t * hermiteContourIntegrand n (m + τ) (2 * m + δ) t).re| ≤
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi * (n : ℝ) ^ (-(1 / 4 : ℝ)) *
        (c₀ * Real.sqrt (1 + m / τ) + c₁ * (1 + m / τ)) *
        Real.exp ((n : ℝ) * (Real.log (1 + r) - r + r ^ 2 / 2) - δ * τ + δ ^ 2 / 4) := by
  intro m r
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : 0 < m := Real.sqrt_pos.mpr hn0
  set u := 2 * m + δ
  set σ := m + τ
  have hσ_pos : 0 < σ := by positivity
  have hdiff : σ ^ 2 - (n : ℝ) = 2 * m * τ + τ ^ 2 := by
    dsimp only [σ, m]; nlinarith [Real.sq_sqrt hn0.le]
  have hdiff_pos : 0 < σ ^ 2 - (n : ℝ) := by rw [hdiff]; positivity
  set a := (σ ^ 2 - (n : ℝ)) / (2 * σ ^ 2)
  have ha_pos : 0 < a := by positivity
  have hint_t1 : Integrable (fun t : ℝ ↦ |t| * Real.exp (-a * t ^ 2)) := by
    simpa [pow_one] using integrable_abs_pow_mul_exp_neg_mul_sq ha_pos 1
  have hint_rhs : Integrable (fun t : ℝ ↦
      (Real.exp (σ ^ 2 / 2 - u * σ) * σ ^ n) *
        (c₀ * Real.exp (-a * t ^ 2) + c₁ * (|t| * Real.exp (-a * t ^ 2)))) :=
    (((integrable_exp_neg_mul_sq ha_pos).const_mul c₀).add (hint_t1.const_mul c₁)).const_mul _
  have hre_le : |(∫ t : ℝ, w t * hermiteContourIntegrand n σ u t).re| ≤
      (Real.exp (σ ^ 2 / 2 - u * σ) * σ ^ n) *
        (c₀ * Real.sqrt (Real.pi / a) + c₁ * a⁻¹) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hmono := integral_mono hw_int.norm hint_rhs fun t ↦ by
      rw [norm_mul, norm_hermiteContourIntegrand]
      have he : Real.exp (-(t ^ 2 / 2) + σ ^ 2 / 2 - u * σ) =
          Real.exp (σ ^ 2 / 2 - u * σ) * Real.exp (-(t ^ 2 / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hstep := norm_sub_I_mul_pow_mul_exp_le (n := n) hσ_pos t
      have h2 : ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ n * Real.exp (-(t ^ 2 / 2) + σ ^ 2 / 2 - u * σ) ≤
          Real.exp (σ ^ 2 / 2 - u * σ) * σ ^ n * Real.exp (-a * t ^ 2) := by
        rw [he]
        calc ‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ n *
              (Real.exp (σ ^ 2 / 2 - u * σ) * Real.exp (-(t ^ 2 / 2)))
            = Real.exp (σ ^ 2 / 2 - u * σ) *
                (‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ n * Real.exp (-(t ^ 2 / 2))) := by ring
          _ ≤ Real.exp (σ ^ 2 / 2 - u * σ) * (σ ^ n * Real.exp (-a * t ^ 2)) :=
              mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
          _ = _ := by ring
      calc ‖w t‖ * (‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ n *
              Real.exp (-(t ^ 2 / 2) + σ ^ 2 / 2 - u * σ))
          ≤ (c₀ + c₁ * |t|) * (Real.exp (σ ^ 2 / 2 - u * σ) * σ ^ n * Real.exp (-a * t ^ 2)) :=
            mul_le_mul (hw_le t) h2 (by positivity) (by positivity)
        _ = (Real.exp (σ ^ 2 / 2 - u * σ) * σ ^ n) *
              (c₀ * Real.exp (-a * t ^ 2) + c₁ * (|t| * Real.exp (-a * t ^ 2))) := by ring
    refine hmono.trans_eq ?_
    rw [integral_const_mul, integral_add ((integrable_exp_neg_mul_sq ha_pos).const_mul c₀)
      (hint_t1.const_mul c₁), integral_const_mul, integral_const_mul, integral_gaussian,
      integral_abs_mul_exp_neg_mul_sq ha_pos]
  have hgauss : Real.sqrt (Real.pi / a) / Real.sqrt (2 * Real.pi) =
      σ / Real.sqrt (σ ^ 2 - (n : ℝ)) := by
    have hpa : Real.pi / a = 2 * Real.pi * (σ ^ 2 / (σ ^ 2 - (n : ℝ))) := by
      dsimp only [a]; field_simp [hdiff_pos.ne', hσ_pos.ne']
    rw [hpa, Real.sqrt_mul (by positivity),
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ_pos.le]
  have hratio := saddle_gauss_ratio_le hn hτ
  have ha_inv_le : a⁻¹ / Real.sqrt (2 * Real.pi) ≤ 1 + m / τ := by
    have ha_eq : a⁻¹ = 2 * (σ / Real.sqrt (σ ^ 2 - (n : ℝ))) ^ 2 := by
      dsimp only [a]; rw [div_pow, Real.sq_sqrt hdiff_pos.le]
      field_simp [hdiff_pos.ne', hσ_pos.ne']
    have hsq_le : (σ / Real.sqrt (σ ^ 2 - (n : ℝ))) ^ 2 ≤ 1 + m / τ := by
      have := pow_le_pow_left₀ (by positivity) hratio 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h2pi : 2 / Real.sqrt (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity)),
        Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_three]
    calc a⁻¹ / Real.sqrt (2 * Real.pi)
        = (2 / Real.sqrt (2 * Real.pi)) * (σ / Real.sqrt (σ ^ 2 - (n : ℝ))) ^ 2 := by
          rw [ha_eq]; ring
      _ ≤ 1 * (1 + m / τ) := mul_le_mul h2pi hsq_le (by positivity) zero_le_one
      _ = 1 + m / τ := one_mul _
  have hsum_le : (c₀ * Real.sqrt (Real.pi / a) + c₁ * a⁻¹) / Real.sqrt (2 * Real.pi) ≤
      c₀ * Real.sqrt (1 + m / τ) + c₁ * (1 + m / τ) := by
    rw [add_div, mul_div_assoc, mul_div_assoc, hgauss]
    exact add_le_add (mul_le_mul_of_nonneg_left hratio hc₀)
      (mul_le_mul_of_nonneg_left ha_inv_le hc₁)
  have hdenom := stirling_hermite_denom_ge hn
  have hphase := saddle_phase_identity hn δ τ hτ
  calc Real.exp (u ^ 2 / 4) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
        |(∫ t : ℝ, w t * hermiteContourIntegrand n σ u t).re|
      ≤ Real.exp (u ^ 2 / 4) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
          ((Real.exp (σ ^ 2 / 2 - u * σ) * σ ^ n) *
            (c₀ * Real.sqrt (Real.pi / a) + c₁ * a⁻¹)) := by gcongr
    _ = (Real.exp (u ^ 2 / 4 + σ ^ 2 / 2 - u * σ) * σ ^ n /
          Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
          ((c₀ * Real.sqrt (Real.pi / a) + c₁ * a⁻¹) / Real.sqrt (2 * Real.pi)) := by
        rw [show Real.exp (u ^ 2 / 4 + σ ^ 2 / 2 - u * σ) =
          Real.exp (u ^ 2 / 4) * Real.exp (σ ^ 2 / 2 - u * σ) by rw [← Real.exp_add]; congr 1; ring]
        ring
    _ = (((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2) *
          Real.exp ((n : ℝ) * (Real.log (1 + r) - r + r ^ 2 / 2) - δ * τ + δ ^ 2 / 4) /
          Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
          ((c₀ * Real.sqrt (Real.pi / a) + c₁ * a⁻¹) / Real.sqrt (2 * Real.pi)) := by rw [hphase]
    _ ≤ (((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2) *
          Real.exp ((n : ℝ) * (Real.log (1 + r) - r + r ^ 2 / 2) - δ * τ + δ ^ 2 / 4) /
          ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt Real.pi * (n : ℝ) ^ ((1 : ℝ) / 4) *
            ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2))) *
          (c₀ * Real.sqrt (1 + m / τ) + c₁ * (1 + m / τ)) := by gcongr
    _ = (2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi * (n : ℝ) ^ (-(1 / 4 : ℝ)) *
          (c₀ * Real.sqrt (1 + m / τ) + c₁ * (1 + m / τ)) *
          Real.exp ((n : ℝ) * (Real.log (1 + r) - r + r ^ 2 / 2) - δ * τ + δ ^ 2 / 4) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hn0.le]
        have hne_base : ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
        field_simp [hne_base, (Real.sqrt_pos.mpr Real.pi_pos).ne',
          (Real.rpow_pos_of_pos two_pos _).ne', (Real.rpow_pos_of_pos hn0 _).ne']

private lemma sqrt_one_add_ratio_le {n : ℕ} (hn : 1 ≤ n) {τ : ℝ}
    (hτ : (3 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ τ) :
    (n : ℝ) ^ (-(1 / 6 : ℝ)) * Real.sqrt (1 + Real.sqrt (n : ℝ) / τ) ≤ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have h1 : Real.sqrt (n : ℝ) / τ ≤ (4 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [div_le_iff₀ hτ0]
    have hmul : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_add hn0, Real.sqrt_eq_rpow]; congr 1; norm_num
    calc Real.sqrt (n : ℝ) = (4 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) *
          ((3 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6)) := by rw [← hmul]; ring
      _ ≤ (4 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) * τ := by gcongr
  have h2 : 1 + Real.sqrt (n : ℝ) / τ ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    linarith [Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have h3 : Real.sqrt (1 + Real.sqrt (n : ℝ) / τ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    calc Real.sqrt (1 + Real.sqrt (n : ℝ) / τ)
        ≤ Real.sqrt (4 * (n : ℝ) ^ ((1 : ℝ) / 3)) := Real.sqrt_le_sqrt h2
      _ = 2 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
          congr 2; norm_num
  calc (n : ℝ) ^ (-(1 / 6 : ℝ)) * Real.sqrt (1 + Real.sqrt (n : ℝ) / τ)
      ≤ (n : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * (n : ℝ) ^ ((1 : ℝ) / 6)) := by gcongr
    _ = 2 := by rw [mul_left_comm, ← Real.rpow_add hn0]; norm_num

private abbrev SaddleBoundProp (s₀ : ℝ) (n : ℕ) (s τ : ℝ) : Prop :=
  (3 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ τ ∧
    (n : ℝ) * (Real.log (1 + τ / Real.sqrt (n : ℝ)) - τ / Real.sqrt (n : ℝ) +
        (τ / Real.sqrt (n : ℝ)) ^ 2 / 2) -
      (s * (n : ℝ) ^ (-(1 / 6 : ℝ))) * τ + (s * (n : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2 / 4 ≤
    32 / 3 + s₀ ^ 2 / 4 - s ∧
    (n : ℝ) ^ (-(1 / 3 : ℝ)) * (|s * (n : ℝ) ^ (-(1 / 6 : ℝ))| + τ) *
      Real.sqrt (1 + Real.sqrt (n : ℝ) / τ) ≤ 4 * (1 + |s₀| + max s 0)

private lemma saddle_exp_nonpos {s₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s₀ ≤ s) (hs0 : s ≤ 0) :
    SaddleBoundProp s₀ n s ((n : ℝ) ^ ((1 : ℝ) / 6)) := by
  set τ := (n : ℝ) ^ ((1 : ℝ) / 6)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hm0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hτ_pos : 0 < τ := by positivity
  have hτ_ge1 : 1 ≤ τ := Real.one_le_rpow hn1 (by norm_num)
  have hτ_cube : τ ^ 3 = Real.sqrt (n : ℝ) := by
    dsimp only [τ]; rw [← Real.rpow_mul_natCast hn0.le, Real.sqrt_eq_rpow]; congr 1; norm_num
  have hpp : τ * (n : ℝ) ^ (-(1 / 6 : ℝ)) = 1 := by
    dsimp only [τ]; rw [← Real.rpow_add hn0]; norm_num
  have hnm1 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hn0.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1 (by norm_num))
  refine ⟨by linarith, ?_, ?_⟩
  · have hnr3 : (n : ℝ) * ((τ / Real.sqrt (n : ℝ)) ^ 3 / 3) = 1 / 3 := by
      rw [div_pow, hτ_cube, show Real.sqrt (n : ℝ) ^ 3 = Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)
        by ring, Real.sq_sqrt hn0.le]
      field_simp [hm0.ne', hn0.ne']
    have h1 : (n : ℝ) * (Real.log (1 + τ / Real.sqrt (n : ℝ)) - τ / Real.sqrt (n : ℝ) +
        (τ / Real.sqrt (n : ℝ)) ^ 2 / 2) ≤ 1 / 3 :=
      (mul_le_mul_of_nonneg_left (log_one_add_sub_add_sq_le (by positivity)) hn0.le).trans_eq hnr3
    have hδp6 : (s * (n : ℝ) ^ (-(1 / 6 : ℝ))) * τ = s := by
      rw [mul_assoc, mul_comm _ τ, hpp, mul_one]
    have hδ2 : (s * (n : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2 ≤ s₀ ^ 2 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn0.le,
        show -(1 / 6 : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 3 : ℝ) by norm_num]
      have : s ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ s ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hnm1 (sq_nonneg s)
      nlinarith
    rw [hδp6]; linarith
  · have hrat := sqrt_one_add_ratio_le hn (τ := τ) (by linarith)
    have hδ_abs : |s * (n : ℝ) ^ (-(1 / 6 : ℝ))| ≤ |s₀| * τ := by
      have habs : |s| ≤ |s₀| := by
        rw [abs_of_nonpos hs0, abs_of_nonpos (hs.trans hs0)]; linarith
      have hn16 : (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ τ := by
        have : (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg hn0.le]; exact inv_le_one_of_one_le₀ hτ_ge1
        linarith
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ (-(1 / 6 : ℝ)))]
      exact mul_le_mul habs hn16 (by positivity) (abs_nonneg s₀)
    have hsq16 : (n : ℝ) ^ (-(1 / 6 : ℝ)) * (n : ℝ) ^ (-(1 / 6 : ℝ)) =
        (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [← Real.rpow_add hn0]; congr 1; norm_num
    have hsum : (|s * (n : ℝ) ^ (-(1 / 6 : ℝ))| + τ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ |s₀| + 1 := by
      calc (|s * (n : ℝ) ^ (-(1 / 6 : ℝ))| + τ) * (n : ℝ) ^ (-(1 / 6 : ℝ))
          ≤ (|s₀| * τ + τ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by gcongr
        _ = (|s₀| + 1) * (τ * (n : ℝ) ^ (-(1 / 6 : ℝ))) := by ring
        _ = |s₀| + 1 := by rw [hpp, mul_one]
    have hfac : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (|s * (n : ℝ) ^ (-(1 / 6 : ℝ))| + τ) *
        Real.sqrt (1 + Real.sqrt (n : ℝ) / τ) =
        ((|s * (n : ℝ) ^ (-(1 / 6 : ℝ))| + τ) * (n : ℝ) ^ (-(1 / 6 : ℝ))) *
          ((n : ℝ) ^ (-(1 / 6 : ℝ)) * Real.sqrt (1 + Real.sqrt (n : ℝ) / τ)) := by
      rw [← hsq16]; ring
    rw [hfac]
    calc ((|s * (n : ℝ) ^ (-(1 / 6 : ℝ))| + τ) * (n : ℝ) ^ (-(1 / 6 : ℝ))) *
          ((n : ℝ) ^ (-(1 / 6 : ℝ)) * Real.sqrt (1 + Real.sqrt (n : ℝ) / τ))
        ≤ (|s₀| + 1) * 2 := mul_le_mul hsum hrat (by positivity) (by positivity)
      _ ≤ 4 * (1 + |s₀| + max s 0) := by linarith [abs_nonneg s₀, le_max_right s 0]

private lemma saddle_exp_mid {s₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 < s)
    (hδ_small : s * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (3 / 2 : ℝ) * Real.sqrt (n : ℝ)) :
    SaddleBoundProp s₀ n s (s * (n : ℝ) ^ (-(1 / 6 : ℝ)) / 2 + (n : ℝ) ^ ((1 : ℝ) / 6)) := by
  set τ := s * (n : ℝ) ^ (-(1 / 6 : ℝ)) / 2 + (n : ℝ) ^ ((1 : ℝ) / 6)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  set m := Real.sqrt (n : ℝ)
  set p6 := (n : ℝ) ^ ((1 : ℝ) / 6)
  set δ := s * (n : ℝ) ^ (-(1 / 6 : ℝ))
  have hm0 : 0 < m := Real.sqrt_pos.mpr hn0
  have hp6 : 0 < p6 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hτ_ge : (3 / 4 : ℝ) * p6 ≤ τ := by dsimp only [τ]; linarith
  have hpp : p6 * (n : ℝ) ^ (-(1 / 6 : ℝ)) = 1 := by
    dsimp only [p6]; rw [← Real.rpow_add hn0]; norm_num
  have hδp6 : δ * p6 = s := by
    dsimp only [δ, p6]; rw [mul_assoc, ← Real.rpow_add hn0]; norm_num
  have hp6_cube : p6 ^ 3 = m := by
    dsimp only [p6, m]; rw [← Real.rpow_mul_natCast hn0.le, Real.sqrt_eq_rpow]; congr 1; norm_num
  have hsq16 : (n : ℝ) ^ (-(1 / 6 : ℝ)) * (n : ℝ) ^ (-(1 / 6 : ℝ)) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hn0]; congr 1; norm_num
  have hnm1 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hn0.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1 (by norm_num))
  refine ⟨hτ_ge, ?_, ?_⟩
  · have hcube_ineq : (δ / 2 + p6) ^ 3 ≤ 4 * ((δ / 2) ^ 3 + p6 ^ 3) := by
      nlinarith [sq_nonneg (δ / 2 - p6), hδ_pos, hp6]
    have hnr3 : (n : ℝ) * ((τ / m) ^ 3 / 3) ≤ δ ^ 3 / (6 * m) + 4 / 3 := by
      dsimp only [τ]
      rw [div_pow, show m ^ 3 = m ^ 2 * m by ring, Real.sq_sqrt hn0.le]
      have h1 : (n : ℝ) * ((δ / 2 + p6) ^ 3 / ((n : ℝ) * m) / 3) =
          (δ / 2 + p6) ^ 3 / (3 * m) := by field_simp [hn0.ne', hm0.ne']
      rw [h1]
      calc (δ / 2 + p6) ^ 3 / (3 * m) ≤ 4 * ((δ / 2) ^ 3 + p6 ^ 3) / (3 * m) := by gcongr
        _ = δ ^ 3 / (6 * m) + 4 / 3 := by rw [hp6_cube]; field_simp [hm0.ne']; ring
    have hδ3 : δ ^ 3 / (6 * m) ≤ δ ^ 2 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg δ]
    have h1 : (n : ℝ) * (Real.log (1 + τ / m) - τ / m + (τ / m) ^ 2 / 2) ≤ δ ^ 2 / 4 + 4 / 3 :=
      ((mul_le_mul_of_nonneg_left (log_one_add_sub_add_sq_le (by positivity)) hn0.le).trans
        hnr3).trans (by linarith)
    have hlin : -δ * τ + δ ^ 2 / 4 = -(δ ^ 2 / 4) - s := by dsimp only [τ]; linarith [hδp6]
    nlinarith [sq_nonneg s₀]
  · have hrat := sqrt_one_add_ratio_le hn hτ_ge
    have hfac : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (|δ| + τ) * Real.sqrt (1 + m / τ) =
        ((|δ| + τ) * (n : ℝ) ^ (-(1 / 6 : ℝ))) *
          ((n : ℝ) ^ (-(1 / 6 : ℝ)) * Real.sqrt (1 + m / τ)) := by rw [← hsq16]; ring
    rw [hfac, abs_of_pos hδ_pos]
    have hδn : δ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ s := by
      dsimp only [δ]; rw [mul_assoc, hsq16]; exact mul_le_of_le_one_right hs0.le hnm1
    have hsum : (δ + τ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 2 * s + 1 := by
      dsimp only [τ]
      have : (δ + (δ / 2 + p6)) * (n : ℝ) ^ (-(1 / 6 : ℝ)) =
          (3 / 2 : ℝ) * (δ * (n : ℝ) ^ (-(1 / 6 : ℝ))) + p6 * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by ring
      rw [this, hpp]; linarith
    calc ((δ + τ) * (n : ℝ) ^ (-(1 / 6 : ℝ))) *
          ((n : ℝ) ^ (-(1 / 6 : ℝ)) * Real.sqrt (1 + m / τ))
        ≤ (2 * s + 1) * 2 := mul_le_mul hsum hrat (by positivity) (by positivity)
      _ ≤ 4 * (1 + |s₀| + max s 0) := by rw [max_eq_left hs0.le]; linarith [abs_nonneg s₀]

private lemma saddle_exp_large {s₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 < s)
    (hδ_big : (3 / 2 : ℝ) * Real.sqrt (n : ℝ) < s * (n : ℝ) ^ (-(1 / 6 : ℝ))) :
    SaddleBoundProp s₀ n s (s * (n : ℝ) ^ (-(1 / 6 : ℝ)) / 2) := by
  set τ := s * (n : ℝ) ^ (-(1 / 6 : ℝ)) / 2
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  set m := Real.sqrt (n : ℝ)
  set p6 := (n : ℝ) ^ ((1 : ℝ) / 6)
  set δ := s * (n : ℝ) ^ (-(1 / 6 : ℝ))
  have hm0 : 0 < m := Real.sqrt_pos.mpr hn0
  have hp6 : 0 < p6 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hp6_le_m : p6 ≤ m := by
    dsimp only [p6, m]; rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hτ_ge : (3 / 4 : ℝ) * p6 ≤ τ := by dsimp only [τ]; linarith
  have hδp6 : δ * p6 = s := by
    dsimp only [δ, p6]; rw [mul_assoc, ← Real.rpow_add hn0]; norm_num
  refine ⟨hτ_ge, ?_, ?_⟩
  · have hlog : Real.log (1 + τ / m) ≤ τ / m := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + τ / m by positivity)]
    have hnr2 : (n : ℝ) * ((τ / m) ^ 2 / 2) = δ ^ 2 / 8 := by
      dsimp only [τ]; rw [div_pow, Real.sq_sqrt hn0.le]; field_simp [hn0.ne']; ring
    have hE1 : (n : ℝ) * (Real.log (1 + τ / m) - τ / m + (τ / m) ^ 2 / 2) - δ * τ + δ ^ 2 / 4 ≤
        -(δ ^ 2 / 8) := by
      have hlog0 : (n : ℝ) * (Real.log (1 + τ / m) - τ / m + (τ / m) ^ 2 / 2) ≤
          (n : ℝ) * ((τ / m) ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hn0.le
      dsimp only [τ]; linarith
    have hE2 : -(δ ^ 2 / 8) ≤ 32 / 3 - s := by
      by_cases hn_big : (16 / 3 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3)
      · have hmp6 : (n : ℝ) ^ ((1 : ℝ) / 3) * p6 = m := by
          dsimp only [p6, m]; rw [← Real.rpow_add hn0, Real.sqrt_eq_rpow]; congr 1; norm_num
        have h1 : s ≤ δ ^ 2 / 8 := by
          calc s = δ * p6 := hδp6.symm
            _ ≤ (3 / 16 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) * (δ * p6) :=
                le_mul_of_one_le_left (mul_pos hδ_pos hp6).le (by linarith)
            _ = (3 / 16 : ℝ) * m * δ := by rw [← hmp6]; ring
            _ ≤ (1 / 8 : ℝ) * δ * δ := by nlinarith
            _ = δ ^ 2 / 8 := by ring
        linarith
      · push Not at hn_big
        have hp62 : p6 ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 3) := by
          dsimp only [p6]; rw [← Real.rpow_mul_natCast hn0.le]; congr 1; norm_num
        have hsq_id : (δ - 4 * p6) ^ 2 = δ ^ 2 - 8 * (δ * p6) + 16 * p6 ^ 2 := by ring
        have hsq : -(δ ^ 2 / 8) + s ≤ 2 * p6 ^ 2 := by
          rw [← hδp6]; linarith [sq_nonneg (δ - 4 * p6), hsq_id]
        linarith [hp62]
    nlinarith [sq_nonneg s₀]
  · have hrat2 : Real.sqrt (1 + m / τ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have hdiv : m / τ ≤ 4 / 3 := by
        rw [div_le_iff₀ hτ_pos]
        have hτ_eq : τ = δ / 2 := rfl
        linarith
      linarith
    have hδ_le : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (|δ| + τ) ≤ 2 * s := by
      rw [abs_of_pos hδ_pos]; dsimp only [τ, δ]
      have hn12 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hn0.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1 (by norm_num))
      have hpow : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 6 : ℝ)) =
          (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hn0]; congr 1; norm_num
      calc (n : ℝ) ^ (-(1 / 3 : ℝ)) *
            (s * (n : ℝ) ^ (-(1 / 6 : ℝ)) + s * (n : ℝ) ^ (-(1 / 6 : ℝ)) / 2)
          = (3 / 2 : ℝ) * s * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 6 : ℝ))) := by ring
        _ = (3 / 2 : ℝ) * s * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hpow]
        _ ≤ (3 / 2 : ℝ) * s * 1 := by gcongr
        _ ≤ 2 * s := by linarith
    calc (n : ℝ) ^ (-(1 / 3 : ℝ)) * (|δ| + τ) * Real.sqrt (1 + m / τ)
        ≤ (2 * s) * 2 := mul_le_mul hδ_le hrat2 (Real.sqrt_nonneg _) (by positivity)
      _ ≤ 4 * (1 + |s₀| + max s 0) := by rw [max_eq_left hs0.le]; linarith [abs_nonneg s₀]

private lemma saddle_exponent_le (s₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s₀ ≤ s) :
    ∃ τ : ℝ, SaddleBoundProp s₀ n s τ := by
  by_cases hs0 : s ≤ 0
  · exact ⟨_, saddle_exp_nonpos hn hs hs0⟩
  · push Not at hs0
    by_cases hδ : s * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (3 / 2 : ℝ) * Real.sqrt (n : ℝ)
    · exact ⟨_, saddle_exp_mid hn hs0 hδ⟩
    · push Not at hδ
      exact ⟨_, saddle_exp_large hn hs0 hδ⟩

/-- **Uniform exponential right-tail bound for `TauCeti.hermiteFunction` at the soft edge**:
for every `s₀ : ℝ`, there exists `C > 0` such that for all `n ≥ 1` and all `s ≥ s₀`,
`|n^(1/12) * ψ_n(hermiteEdgePt n s)| ≤ C * exp (-s)`. -/
theorem abs_hermiteFunction_edge_le (s₀ : ℝ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, s₀ ≤ s →
      |(n : ℝ) ^ ((1 : ℝ) / 12) * TauCeti.hermiteFunction n (hermiteEdgePt n s)| ≤
        C * Real.exp (-s) := by
  refine ⟨2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi) *
      Real.exp (32 / 3 + s₀ ^ 2 / 4), by positivity, fun n hn s hs ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨τ, hτ_ge, hE, _⟩ := saddle_exponent_le s₀ hn hs
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge
  set δ := s * (n : ℝ) ^ (-(1 / 6 : ℝ))
  set u := 2 * Real.sqrt (n : ℝ) + δ
  set x := u / Real.sqrt 2
  have hux : x * Real.sqrt 2 = u := div_mul_cancel₀ u (Real.sqrt_pos.mpr two_pos).ne'
  have hx2 : x ^ 2 / 2 = u ^ 2 / 4 := by
    dsimp only [x]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hermiteEdgePt_eq_div_sqrt_two hn s, hermiteFunction_eq_contourIntegral n (Real.sqrt n + τ) x,
    hux, hx2, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 12)),
    abs_of_pos (by positivity : (0 : ℝ) < Real.exp (u ^ 2 / 4) /
      (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)))]
  have hwb := hermiteContour_weighted_bound hn δ τ hτ0 zero_le_one le_rfl (w := fun _ ↦ 1)
    (by simpa using integrable_hermiteContourIntegrand n (Real.sqrt n + τ) u)
    (fun t ↦ by simp)
  simp only [one_mul, zero_mul, add_zero] at hwb
  have hrat := sqrt_one_add_ratio_le hn hτ_ge
  have hnpow : (n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_add hn0]; congr 1; norm_num
  calc (n : ℝ) ^ ((1 : ℝ) / 12) * (Real.exp (u ^ 2 / 4) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
        |(∫ t : ℝ, hermiteContourIntegrand n (Real.sqrt n + τ) u t).re|)
      ≤ (n : ℝ) ^ ((1 : ℝ) / 12) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi *
          (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (1 + Real.sqrt n / τ) *
          Real.exp ((n : ℝ) * (Real.log (1 + τ / Real.sqrt n) - τ / Real.sqrt n +
            (τ / Real.sqrt n) ^ 2 / 2) - δ * τ + δ ^ 2 / 4)) := by gcongr
    _ = (2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi *
          ((n : ℝ) ^ (-(1 / 6 : ℝ)) * Real.sqrt (1 + Real.sqrt n / τ)) *
          Real.exp ((n : ℝ) * (Real.log (1 + τ / Real.sqrt n) - τ / Real.sqrt n +
            (τ / Real.sqrt n) ^ 2 / 2) - δ * τ + δ ^ 2 / 4) := by rw [← hnpow]; ring
    _ ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi * 2 *
          Real.exp (32 / 3 + s₀ ^ 2 / 4 - s) := by gcongr
    _ = 2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi) * Real.exp (32 / 3 + s₀ ^ 2 / 4) *
          Real.exp (-s) := by
        rw [show 32 / 3 + s₀ ^ 2 / 4 - s = (32 / 3 + s₀ ^ 2 / 4) + (-s) by ring, Real.exp_add]
        ring

private lemma edge_pt_pred_shift_bounds {s₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s₀ ≤ s) :
    let s' := Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
        (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) - Real.sqrt (2 * (n : ℝ))) +
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) * s
    min s₀ 0 ≤ s' ∧ Real.exp (-s') ≤ Real.exp (|s₀| / 2) * Real.exp (-(1 / 2) * s) := by
  intro s'
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_pos : 0 ≤ Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
      (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) - Real.sqrt (2 * (n : ℝ))) :=
    mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt (by push_cast; linarith)))
  have hratio_le1 : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hn1).mpr (by push_cast; linarith)) (by norm_num)
  have hratio_ge : (1 / 2 : ℝ) ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) := by
    have hhalf : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ two_pos hn1]
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      push_cast; linarith
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow (by norm_num) hhalf (by norm_num)
  constructor
  · by_cases hs0 : 0 ≤ s
    · have : 0 ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) * s := by positivity
      dsimp only [s']; linarith [min_le_right s₀ 0]
    · push Not at hs0
      have : s ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) * s := by nlinarith
      dsimp only [s']; linarith [min_le_left s₀ 0]
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    by_cases hs0 : 0 ≤ s
    · have : (1 / 2 : ℝ) * s ≤ s' := by dsimp only [s']; nlinarith
      linarith [abs_nonneg s₀]
    · push Not at hs0
      have : s ≤ s' := by dsimp only [s']; nlinarith
      linarith [neg_le_abs s₀]

/-- **Uniform exponential right-tail bound for `ψ_n` at `hermiteEdgePt (n + 1) s`**:
for every `s₀ : ℝ`, there exists `C > 0` such that for all `n : ℕ` and all `s ≥ s₀`,
`|((n + 1) : ℝ)^(1/12) * ψ_n(hermiteEdgePt (n + 1) s)| ≤ C * exp (-(1/2) * s)`. -/
theorem abs_hermiteFunction_pred_edge_le (s₀ : ℝ) :
    ∃ C > 0, ∀ n : ℕ, ∀ s : ℝ, s₀ ≤ s →
      |((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) * TauCeti.hermiteFunction n (hermiteEdgePt (n + 1) s)| ≤
        C * Real.exp (-(1 / 2) * s) := by
  obtain ⟨C₁, hC₁, hbound⟩ := abs_hermiteFunction_edge_le (min s₀ 0)
  let C₀ : ℝ := max (2 * C₁ * Real.exp (|s₀| / 2))
    (Real.exp (|s₀| / 2) / Real.sqrt (Real.sqrt Real.pi))
  refine ⟨C₀, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n s hs ↦ ?_⟩
  rcases n with _ | k
  · simp only [zero_add, Nat.cast_one, Real.one_rpow, one_mul, TauCeti.hermiteFunction_zero,
      hermiteEdgePt_def, mul_one]
    have hx : (Real.sqrt 2 + s / Real.sqrt 2) ^ 2 / 2 = 1 + s + s ^ 2 / 4 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']; nlinarith [hs2]
    rw [abs_of_pos (by positivity :
        0 < Real.exp (-((Real.sqrt 2 + s / Real.sqrt 2) ^ 2 / 2)) /
          Real.sqrt (Real.sqrt Real.pi)), hx]
    have hexp : Real.exp (-(1 + s + s ^ 2 / 4)) ≤
        Real.exp (|s₀| / 2) * Real.exp (-(1 / 2) * s) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg s, neg_le_abs s₀]
    calc Real.exp (-(1 + s + s ^ 2 / 4)) / Real.sqrt (Real.sqrt Real.pi)
        ≤ Real.exp (|s₀| / 2) * Real.exp (-(1 / 2) * s) / Real.sqrt (Real.sqrt Real.pi) := by
          gcongr
      _ = (Real.exp (|s₀| / 2) / Real.sqrt (Real.sqrt Real.pi)) * Real.exp (-(1 / 2) * s) := by ring
      _ ≤ C₀ * Real.exp (-(1 / 2) * s) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · set m := k + 1
    have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    set s' := Real.sqrt 2 * (m : ℝ) ^ ((1 : ℝ) / 6) *
        (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) - Real.sqrt (2 * (m : ℝ))) +
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) * s
    rw [hermiteEdgePt_succ_eq hm s]
    obtain ⟨hs'_lo, hs'_exp⟩ := edge_pt_pred_shift_bounds hm hs
    have hmain := hbound m hm s' hs'_lo
    have hpow_ratio : ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 12) := by
      have hle : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
        push_cast; linarith
      calc ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12)
          ≤ (2 * (m : ℝ)) ^ ((1 : ℝ) / 12) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 12) :=
            Real.mul_rpow (by norm_num) hm0.le
        _ ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 12) := by
            gcongr
            calc (2 : ℝ) ^ ((1 : ℝ) / 12) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12))]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / 12))] at hmain
    have hstep : (m : ℝ) ^ ((1 : ℝ) / 12) * |TauCeti.hermiteFunction m (hermiteEdgePt m s')| ≤
        C₁ * (Real.exp (|s₀| / 2) * Real.exp (-(1 / 2) * s)) :=
      hmain.trans (mul_le_mul_of_nonneg_left hs'_exp hC₁.le)
    calc ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) * |TauCeti.hermiteFunction m (hermiteEdgePt m s')|
        ≤ (2 * (m : ℝ) ^ ((1 : ℝ) / 12)) * |TauCeti.hermiteFunction m (hermiteEdgePt m s')| :=
          mul_le_mul_of_nonneg_right hpow_ratio (abs_nonneg _)
      _ = 2 * ((m : ℝ) ^ ((1 : ℝ) / 12) * |TauCeti.hermiteFunction m (hermiteEdgePt m s')|) := by
          ring
      _ ≤ 2 * (C₁ * (Real.exp (|s₀| / 2) * Real.exp (-(1 / 2) * s))) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = (2 * C₁ * Real.exp (|s₀| / 2)) * Real.exp (-(1 / 2) * s) := by ring
      _ ≤ C₀ * Real.exp (-(1 / 2) * s) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- **Uniform exponential right-tail bound for `ψ (n - 1)` at `hermiteEdgePt n s`** for `n ≥ 1`. -/
theorem abs_hermiteFunction_sub_one_edge_le (s₀ : ℝ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, s₀ ≤ s →
      |(n : ℝ) ^ ((1 : ℝ) / 12) * TauCeti.hermiteFunction (n - 1) (hermiteEdgePt n s)| ≤
        C * Real.exp (-(1 / 2) * s) := by
  obtain ⟨C, hC, h⟩ := abs_hermiteFunction_pred_edge_le s₀
  refine ⟨C, hC, fun n hn s hs ↦ ?_⟩
  rcases n with _ | k
  · omega
  · simpa only [Nat.add_sub_cancel] using h k s hs

/-- **Uniform exponential right-tail bound for `deriv (TauCeti.hermiteFunction n)` at the soft
edge**: for every `s₀ : ℝ`, there exists `C > 0` such that for all `n ≥ 1` and all `s ≥ s₀`,
`|n^(-1/12) * ψ_n'(hermiteEdgePt n s)| ≤ C * exp (-(1/2) * s)`. -/
theorem abs_deriv_hermiteFunction_edge_le (s₀ : ℝ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, s₀ ≤ s →
      |(n : ℝ) ^ (-(1 : ℝ) / 12) * deriv (TauCeti.hermiteFunction n) (hermiteEdgePt n s)| ≤
        C * Real.exp (-(1 / 2) * s) := by
  refine ⟨Real.sqrt 2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi) *
      (4 * (4 + |s₀|) * Real.exp (|s₀| / 2)) * Real.exp (32 / 3 + s₀ ^ 2 / 4),
      by positivity, fun n hn s hs ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨τ, hτ_ge, hE, hlin⟩ := saddle_exponent_le s₀ hn hs
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge
  set m := Real.sqrt (n : ℝ)
  set δ := s * (n : ℝ) ^ (-(1 / 6 : ℝ))
  set u := 2 * m + δ
  set x := u / Real.sqrt 2
  set σ := m + τ
  have hux : x * Real.sqrt 2 = u := div_mul_cancel₀ u (Real.sqrt_pos.mpr two_pos).ne'
  have hx2 : x ^ 2 / 2 = u ^ 2 / 4 := by
    dsimp only [x]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hw_le : ∀ t : ℝ,
      ‖(x : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)‖ ≤
        Real.sqrt 2 * (|δ| + τ) + Real.sqrt 2 * |t| := fun t ↦ by
    have hx_eq : x - Real.sqrt 2 * σ = δ / Real.sqrt 2 - Real.sqrt 2 * τ := by
      dsimp only [x, u, σ]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']; rw [hs2]; ring
    have hrew : (x : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I) =
        ((δ / Real.sqrt 2 - Real.sqrt 2 * τ : ℝ) : ℂ) +
          ((Real.sqrt 2 * t : ℝ) : ℂ) * Complex.I := by
      rw [← hx_eq]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hrew]
    have htri := norm_add_le ((δ / Real.sqrt 2 - Real.sqrt 2 * τ : ℝ) : ℂ)
      (((Real.sqrt 2 * t : ℝ) : ℂ) * Complex.I)
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs] at htri
    have h1 : |δ / Real.sqrt 2| ≤ Real.sqrt 2 * |δ| := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr two_pos), div_le_iff₀ (Real.sqrt_pos.mpr two_pos)]
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), abs_nonneg δ]
    have h2 : |δ / Real.sqrt 2 - Real.sqrt 2 * τ| ≤ Real.sqrt 2 * |δ| + Real.sqrt 2 * τ :=
      (abs_sub _ _).trans (by
        rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr two_pos), abs_of_pos hτ0]; linarith)
    have h3 : |Real.sqrt 2 * t| = Real.sqrt 2 * |t| := by
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr two_pos)]
    linarith
  have hw_int : Integrable (fun t : ℝ ↦
      ((x : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) *
        hermiteContourIntegrand n σ u t) := by
    have h1 := (integrable_hermiteContourIntegrand n σ u).const_mul (x : ℂ)
    have h2 := (integrable_hermiteContourIntegrand (n + 1) σ u).const_mul (Real.sqrt 2 : ℂ)
    exact (h1.sub h2).congr (Eventually.of_forall fun t ↦ by
      simpa only [Pi.sub_apply, hux] using deriv_hermiteContour_comb n σ x t)
  have hwb := hermiteContour_weighted_bound hn δ τ hτ0
    (by positivity : 0 ≤ Real.sqrt 2 * (|δ| + τ)) (by positivity : 0 ≤ Real.sqrt 2)
    hw_int hw_le
  have hrat := sqrt_one_add_ratio_le hn hτ_ge
  have hrat_sq : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (1 + m / τ) ≤ 4 := by
    have hsq := pow_le_pow_left₀ (by positivity) hrat 2
    rw [mul_pow, ← Real.rpow_mul_natCast hn0.le,
      show -(1 / 6 : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 3 : ℝ) by norm_num,
      Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hpoly_exp : (4 * (1 + |s₀| + max s 0) + 4) * Real.exp (-s) ≤
      (4 * (4 + |s₀|) * Real.exp (|s₀| / 2)) * Real.exp (-(1 / 2) * s) := by
    have hsplit : Real.exp (-s) = Real.exp (-(1 / 2) * s) * Real.exp (-(1 / 2) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : (2 + |s₀| + max s 0) * Real.exp (-(1 / 2) * s) ≤
        (4 + |s₀|) * Real.exp (|s₀| / 2) := by
      by_cases hs0 : 0 ≤ s
      · rw [max_eq_left hs0]
        have he1 : Real.exp (-(1 / 2) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hse : s * Real.exp (-(1 / 2) * s) ≤ 2 := by
          rw [show -(1 / 2) * s = -((1 / 2) * s) by ring, Real.exp_neg,
            mul_inv_le_iff₀ (Real.exp_pos _)]
          linarith [Real.add_one_le_exp ((1 / 2) * s)]
        have he2 : (1 : ℝ) ≤ Real.exp (|s₀| / 2) := Real.one_le_exp (by positivity)
        have h2s : (2 + |s₀|) * Real.exp (-(1 / 2) * s) ≤ 2 + |s₀| :=
          mul_le_of_le_one_right (by positivity) he1
        nlinarith [abs_nonneg s₀]
      · push Not at hs0
        rw [max_eq_right hs0.le, add_zero]
        have he : Real.exp (-(1 / 2) * s) ≤ Real.exp (|s₀| / 2) :=
          Real.exp_le_exp.mpr (by linarith [neg_le_abs s₀])
        exact mul_le_mul (by linarith) he (Real.exp_pos _).le (by positivity)
    linarith
  have hnpow : (n : ℝ) ^ (-(1 : ℝ) / 12) * (n : ℝ) ^ (-(1 / 4 : ℝ)) =
      (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hn0]; congr 1; norm_num
  rw [hermiteEdgePt_eq_div_sqrt_two hn s, deriv_hermiteFunction_eq_contourIntegral n σ x,
    hux, hx2, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ (-(1 : ℝ) / 12)),
    abs_of_pos (by positivity : (0 : ℝ) < Real.exp (u ^ 2 / 4) /
      (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)))]
  calc (n : ℝ) ^ (-(1 : ℝ) / 12) * (Real.exp (u ^ 2 / 4) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
        |(∫ t : ℝ, ((x : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) *
          hermiteContourIntegrand n σ u t).re|)
      ≤ (n : ℝ) ^ (-(1 : ℝ) / 12) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi *
          (n : ℝ) ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt 2 * (|δ| + τ) * Real.sqrt (1 + m / τ) + Real.sqrt 2 * (1 + m / τ)) *
          Real.exp ((n : ℝ) * (Real.log (1 + τ / m) - τ / m + (τ / m) ^ 2 / 2) -
            δ * τ + δ ^ 2 / 4)) := by gcongr
    _ = Real.sqrt 2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi) *
          (((n : ℝ) ^ (-(1 / 3 : ℝ)) * (|δ| + τ) * Real.sqrt (1 + m / τ) +
            (n : ℝ) ^ (-(1 / 3 : ℝ)) * (1 + m / τ)) *
          Real.exp ((n : ℝ) * (Real.log (1 + τ / m) - τ / m + (τ / m) ^ 2 / 2) -
            δ * τ + δ ^ 2 / 4)) := by rw [← hnpow]; ring
    _ ≤ Real.sqrt 2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi) *
          ((4 * (1 + |s₀| + max s 0) + 4) * Real.exp (32 / 3 + s₀ ^ 2 / 4 - s)) := by gcongr
    _ = Real.sqrt 2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi) *
          Real.exp (32 / 3 + s₀ ^ 2 / 4) *
          ((4 * (1 + |s₀| + max s 0) + 4) * Real.exp (-s)) := by
        rw [show 32 / 3 + s₀ ^ 2 / 4 - s = (32 / 3 + s₀ ^ 2 / 4) + (-s) by ring, Real.exp_add]
        ring
    _ ≤ Real.sqrt 2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) / Real.sqrt Real.pi) *
          Real.exp (32 / 3 + s₀ ^ 2 / 4) *
          ((4 * (4 + |s₀|) * Real.exp (|s₀| / 2)) * Real.exp (-(1 / 2) * s)) := by gcongr
    _ = _ := by ring

/-- **Uniform exponential right-tail bound for `deriv (ψ n)` at `hermiteEdgePt (n + 1) s`**
for `n ≥ 1`. -/
theorem abs_deriv_hermiteFunction_pred_edge_le (s₀ : ℝ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, s₀ ≤ s →
      |((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 12) *
          deriv (TauCeti.hermiteFunction n) (hermiteEdgePt (n + 1) s)| ≤
        C * Real.exp (-(1 / 4) * s) := by
  obtain ⟨C₁, hC₁, hbound⟩ := abs_deriv_hermiteFunction_edge_le (min s₀ 0)
  refine ⟨C₁ * Real.exp (|s₀| / 4), by positivity, fun n hn s hs ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set s' := Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
      (Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) - Real.sqrt (2 * (n : ℝ))) +
      ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) * s
  rw [hermiteEdgePt_succ_eq hn s]
  obtain ⟨hs'_lo, hs'_exp⟩ := edge_pt_pred_shift_bounds hn hs
  have hmain := hbound n hn s' hs'_lo
  have hpow : ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 12) ≤ (n : ℝ) ^ (-(1 : ℝ) / 12) := by
    rw [neg_div, Real.rpow_neg hn1.le, Real.rpow_neg hn0.le]
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow hn0.le (by push_cast; linarith) (by norm_num))
  have hexp_half : Real.exp (-(1 / 2) * s') ≤ Real.exp (|s₀| / 4) * Real.exp (-(1 / 4) * s) := by
    have hs'_exp' : Real.exp (-s') ≤ Real.exp (|s₀| / 2) * Real.exp (-(1 / 2) * s) := hs'_exp
    have hsq := Real.sqrt_le_sqrt hs'_exp'
    rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half, ← Real.exp_half, ← Real.exp_half] at hsq
    simpa only [show (-s') / 2 = -(1 / 2) * s' by ring,
      show |s₀| / 2 / 2 = |s₀| / 4 by ring,
      show -(1 / 2) * s / 2 = -(1 / 4) * s by ring] using hsq
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 12))]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ (-(1 : ℝ) / 12))] at hmain
  calc ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 12) *
        |deriv (TauCeti.hermiteFunction n) (hermiteEdgePt n s')|
      ≤ (n : ℝ) ^ (-(1 : ℝ) / 12) *
          |deriv (TauCeti.hermiteFunction n) (hermiteEdgePt n s')| :=
        mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    _ ≤ C₁ * Real.exp (-(1 / 2) * s') := hmain
    _ ≤ C₁ * (Real.exp (|s₀| / 4) * Real.exp (-(1 / 4) * s)) := by gcongr
    _ = C₁ * Real.exp (|s₀| / 4) * Real.exp (-(1 / 4) * s) := by ring

end ProbabilityTheory
