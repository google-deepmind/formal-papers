module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Higher-Order Gagliardo--Nirenberg Admissibility, Explicit Gradient Bounds, and Sharpness

This module develops the foundational infrastructure, unconditionally proved endpoint inequalities,
homogeneous dilation laws, and oscillation-concentration sharpness counterexamples for higher-order
whole-space Gagliardo--Nirenberg interpolation inequalities on finite-dimensional real inner product
spaces `E` equipped with canonical Lebesgue volume `volume`:

1. **Admissible exponent tuples (`MeasureTheory.IsGagliardoNirenbergAdmissible`)**: encodes the
   classical Gagliardo--Nirenberg admissibility conditions for `(j, k, d, θ, p, q, r)` (`0 < d`,
   `1 ≤ j < k`, `j / k ≤ θ ≤ 1`, `1 ≤ q`, `1 < p`, `1 ≤ r`, exact scaling balance
   `(p⁻¹).toReal = j / d + θ * ((r⁻¹).toReal - k / d) + (1 - θ) * (q⁻¹).toReal`, and exclusion of
   the critical Sobolev integrability locus `(r⁻¹).toReal ≠ (i + 1) / d` for `i < k - j`), with
   verification of the `(j, k, p, q, r, θ) = (1, 2, ∞, 2, ∞, (d + 2) / (d + 4))` and
   Kolmogorov--Landau `(p, q, r, θ) = (∞, ∞, ∞, j / k)` regimes as well as critical-dimension
   non-admissibility at `r = d`.
2. **Explicit `(L^∞, L^2, L^∞)` gradient--Hessian interpolation inequality**: defines the explicit
   dimensional constant `MeasureTheory.gnInfGradConst E` and proves under standard Lean axioms
   both the pointwise gradient bound `MeasureTheory.norm_gradient_le_gnInfGradConst_mul` and the
   uniform `L^∞` first-derivative bound
   `MeasureTheory.eLpNorm_fderiv_top_le_iteratedFDeriv_two_mul_eLpNorm_two` via shifted-ball
   directional integration and translation invariance of Lebesgue measure.
3. **Homogeneous dilation scaling and oscillation counterexamples**: proves the exact scaling law
   `MeasureTheory.eLpNorm_iteratedFDeriv_smul` for `x ↦ u (c • x)` (`0 < c`) and constructs smooth
   compactly supported oscillatory counterexamples
   `MeasureTheory.exists_gagliardoNirenberg_oscillation_counterexample` on `ℝ` (`d = 1`) refuting
   any uniform bound `‖u'‖_{L^∞} ≤ C ‖u''‖_{L^∞}^θ ‖u‖_{L^2}^{1 - θ}` whenever `θ < 3 / 5` (and on
   fixed compact support whenever `0 ≤ θ < 1 / 2`).

## Main declarations

* `MeasureTheory.IsGagliardoNirenbergAdmissible`,
  `MeasureTheory.isGagliardoNirenbergAdmissible_def`,
  `MeasureTheory.isGagliardoNirenbergAdmissible_iff`,
  `MeasureTheory.isGagliardoNirenbergAdmissible_grad_inf_l2_hess_inf`,
  `MeasureTheory.isGagliardoNirenbergAdmissible_kolmogorov_top`,
  `MeasureTheory.not_isGagliardoNirenbergAdmissible_of_r_eq_dim`,
  `MeasureTheory.not_isGagliardoNirenbergAdmissible_critical_dim`.
* `MeasureTheory.gnInfGradConst`, `MeasureTheory.gnInfGradConst_def`,
  `MeasureTheory.coe_gnInfGradConst`, `MeasureTheory.gnInfGradConst_pos`,
  `MeasureTheory.norm_gradient_le_gnInfGradConst_mul`,
  `MeasureTheory.eLpNorm_fderiv_top_le_iteratedFDeriv_two_mul_eLpNorm_two`.
* `MeasureTheory.eLpNorm_iteratedFDeriv_smul`,
  `MeasureTheory.gagliardoNirenberg_scaling_exponent_eq`,
  `MeasureTheory.exists_gagliardoNirenberg_oscillation_counterexample`,
  `MeasureTheory.exists_gagliardoNirenberg_fixedSupport_oscillation_counterexample`.

## References

* Pablo López-Rivera, *A uniform rate of convergence for the entropic potentials in the
  quadratic Euclidean setting*, arXiv:2502.00084 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Admissible higher-order Gagliardo--Nirenberg exponent tuples -/

section Admissible

/-- Classical whole-space higher-order Gagliardo--Nirenberg admissibility predicate for derivative
orders `1 ≤ j < k`, ambient dimension `0 < d`, interpolation weight `θ ∈ [j / k, 1]`, and Lebesgue
exponents `p ∈ (1, ∞]`, `q ∈ [1, ∞]`, `r ∈ [1, ∞]` satisfying the homogeneous scaling balance
`(p⁻¹).toReal = j / d + θ * ((r⁻¹).toReal - k / d) + (1 - θ) * (q⁻¹).toReal` and avoiding the
critical Sobolev integrability locus `(r⁻¹).toReal = (i + 1) / d` (`0 ≤ i < k - j`). -/
@[expose] def IsGagliardoNirenbergAdmissible (j k d : ℕ) (θ : ℝ) (p q r : ℝ≥0∞) : Prop :=
  0 < d ∧ 1 ≤ j ∧ j < k ∧ (j : ℝ) / k ≤ θ ∧ θ ≤ 1 ∧ 1 ≤ q ∧ 1 < p ∧ 1 ≤ r ∧
    ((p⁻¹).toReal =
      (j : ℝ) / d + θ * ((r⁻¹).toReal - (k : ℝ) / d) + (1 - θ) * (q⁻¹).toReal) ∧
    (∀ i : ℕ, i < k - j → (r⁻¹).toReal ≠ (i + 1 : ℝ) / d)

/-- Definitional equality for `MeasureTheory.IsGagliardoNirenbergAdmissible`. -/
theorem isGagliardoNirenbergAdmissible_def (j k d : ℕ) (θ : ℝ) (p q r : ℝ≥0∞) :
    IsGagliardoNirenbergAdmissible j k d θ p q r =
      (0 < d ∧ 1 ≤ j ∧ j < k ∧ (j : ℝ) / k ≤ θ ∧ θ ≤ 1 ∧ 1 ≤ q ∧ 1 < p ∧ 1 ≤ r ∧
        ((p⁻¹).toReal =
          (j : ℝ) / d + θ * ((r⁻¹).toReal - (k : ℝ) / d) + (1 - θ) * (q⁻¹).toReal) ∧
        (∀ i : ℕ, i < k - j → (r⁻¹).toReal ≠ (i + 1 : ℝ) / d)) := rfl

/-- Unfolding characterization of `MeasureTheory.IsGagliardoNirenbergAdmissible`. -/
theorem isGagliardoNirenbergAdmissible_iff {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞} :
    IsGagliardoNirenbergAdmissible j k d θ p q r ↔
      0 < d ∧ 1 ≤ j ∧ j < k ∧ (j : ℝ) / k ≤ θ ∧ θ ≤ 1 ∧ 1 ≤ q ∧ 1 < p ∧ 1 ≤ r ∧
        ((p⁻¹).toReal =
          (j : ℝ) / d + θ * ((r⁻¹).toReal - (k : ℝ) / d) + (1 - θ) * (q⁻¹).toReal) ∧
        (∀ i : ℕ, i < k - j → (r⁻¹).toReal ≠ (i + 1 : ℝ) / d) := Iff.rfl

/-- An admissible Gagliardo--Nirenberg tuple has positive ambient dimension `0 < d`. -/
theorem IsGagliardoNirenbergAdmissible.dim_pos {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) : 0 < d := h.1

/-- An admissible Gagliardo--Nirenberg tuple has intermediate derivative order `1 ≤ j`. -/
theorem IsGagliardoNirenbergAdmissible.one_le_j {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) : 1 ≤ j := h.2.1

/-- An admissible Gagliardo--Nirenberg tuple satisfies `j < k`. -/
theorem IsGagliardoNirenbergAdmissible.lt_order {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) : j < k := h.2.2.1

/-- An admissible Gagliardo--Nirenberg tuple has top derivative order `2 ≤ k`. -/
theorem IsGagliardoNirenbergAdmissible.two_le_k {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) : 2 ≤ k :=
  h.one_le_j.trans_lt h.lt_order

/-- An admissible Gagliardo--Nirenberg tuple satisfies `(j : ℝ) / k ≤ θ`. -/
theorem IsGagliardoNirenbergAdmissible.div_le_theta {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) : (j : ℝ) / k ≤ θ := h.2.2.2.1

/-- An admissible Gagliardo--Nirenberg tuple has strictly positive weight `0 < θ`. -/
theorem IsGagliardoNirenbergAdmissible.theta_pos {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) : 0 < θ :=
  (div_pos (Nat.cast_pos.mpr (zero_lt_one.trans_le h.one_le_j))
    (Nat.cast_pos.mpr (zero_lt_two.trans_le h.two_le_k))).trans_le h.div_le_theta

/-- An admissible Gagliardo--Nirenberg tuple satisfies `θ ≤ 1`. -/
theorem IsGagliardoNirenbergAdmissible.theta_le_one {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) : θ ≤ 1 := h.2.2.2.2.1

/-- An admissible Gagliardo--Nirenberg tuple satisfies `0 ≤ 1 - θ`. -/
theorem IsGagliardoNirenbergAdmissible.sub_theta_nonneg {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) : 0 ≤ 1 - θ :=
  sub_nonneg.mpr h.theta_le_one

/-- An admissible Gagliardo--Nirenberg tuple satisfies `1 ≤ q`. -/
theorem IsGagliardoNirenbergAdmissible.one_le_q {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) : 1 ≤ q := h.2.2.2.2.2.1

/-- An admissible Gagliardo--Nirenberg tuple satisfies `1 < p`. -/
theorem IsGagliardoNirenbergAdmissible.one_lt_p {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) : 1 < p := h.2.2.2.2.2.2.1

/-- An admissible Gagliardo--Nirenberg tuple satisfies `1 ≤ r`. -/
theorem IsGagliardoNirenbergAdmissible.one_le_r {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) : 1 ≤ r := h.2.2.2.2.2.2.2.1

/-- Scaling balance identity of an admissible Gagliardo--Nirenberg tuple. -/
theorem IsGagliardoNirenbergAdmissible.inv_p_toReal_eq {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) :
    (p⁻¹).toReal =
      (j : ℝ) / d + θ * ((r⁻¹).toReal - (k : ℝ) / d) + (1 - θ) * (q⁻¹).toReal :=
  h.2.2.2.2.2.2.2.2.1

/-- Non-criticality of `r` in an admissible Gagliardo--Nirenberg tuple. -/
theorem IsGagliardoNirenbergAdmissible.inv_r_toReal_ne {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (h : IsGagliardoNirenbergAdmissible j k d θ p q r) {i : ℕ} (hi : i < k - j) :
    (r⁻¹).toReal ≠ (i + 1 : ℝ) / d :=
  h.2.2.2.2.2.2.2.2.2 i hi

@[simp]
theorem not_isGagliardoNirenbergAdmissible_zero_dim (j k : ℕ) (θ : ℝ) (p q r : ℝ≥0∞) :
    ¬ IsGagliardoNirenbergAdmissible j k 0 θ p q r :=
  fun h ↦ Nat.lt_irrefl 0 h.dim_pos

@[simp]
theorem not_isGagliardoNirenbergAdmissible_zero_left (k d : ℕ) (θ : ℝ) (p q r : ℝ≥0∞) :
    ¬ IsGagliardoNirenbergAdmissible 0 k d θ p q r :=
  fun h ↦ Nat.not_succ_le_zero 0 h.one_le_j

@[simp]
theorem not_isGagliardoNirenbergAdmissible_self (j d : ℕ) (θ : ℝ) (p q r : ℝ≥0∞) :
    ¬ IsGagliardoNirenbergAdmissible j j d θ p q r :=
  fun h ↦ Nat.lt_irrefl j h.lt_order

/-- For every positive dimension `0 < d`, the `(L^∞, L^2, L^∞)` gradient--Hessian tuple
`(j, k, p, q, r) = (1, 2, ⊤, 2, ⊤)` with interpolation weight `θ = (d + 2) / (d + 4)` satisfies
`IsGagliardoNirenbergAdmissible`. -/
theorem isGagliardoNirenbergAdmissible_grad_inf_l2_hess_inf {d : ℕ} (hd : 0 < d) :
    IsGagliardoNirenbergAdmissible 1 2 d (((d : ℝ) + 2) / ((d : ℝ) + 4)) ⊤ 2 ⊤ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd4_pos : (0 : ℝ) < (d : ℝ) + 4 := by positivity
  refine ⟨hd, le_rfl, one_lt_two, ?_, ?_, one_le_two, ENNReal.one_lt_top, le_top, ?_, fun i _ ↦ ?_⟩
  · rw [Nat.cast_one, Nat.cast_ofNat, div_le_div_iff₀ two_pos hd4_pos]; linarith
  · rw [div_le_one hd4_pos]; linarith
  · have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = (1 : ℝ) / 2 := by rw [ENNReal.toReal_inv]; norm_num
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, Nat.cast_one, Nat.cast_ofNat, zero_sub, h2inv]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hd4_ne : (d : ℝ) + 4 ≠ 0 := hd4_pos.ne'
    field_simp; ring
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero]
    exact (div_pos (by positivity) hd_pos).ne

/-- For every positive dimension `0 < d` and derivative orders `1 ≤ j < k`, the uniform
Kolmogorov--Landau endpoint `(p, q, r, θ) = (⊤, ⊤, ⊤, j / k)` satisfies
`IsGagliardoNirenbergAdmissible`. -/
theorem isGagliardoNirenbergAdmissible_kolmogorov_top {j k d : ℕ} (hd : 0 < d)
    (hj : 1 ≤ j) (hjk : j < k) :
    IsGagliardoNirenbergAdmissible j k d ((j : ℝ) / k) ⊤ ⊤ ⊤ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (zero_lt_one.trans (hj.trans_lt hjk))
  refine ⟨hd, hj, hjk, le_rfl, (div_le_one hk_pos).mpr (Nat.cast_le.mpr hjk.le),
    le_top, ENNReal.one_lt_top, le_top, ?_, fun i _ ↦ ?_⟩
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_sub, mul_zero, add_zero]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp; ring
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero]
    exact (div_pos (by positivity) hd_pos).ne

/-- In every dimension `d : ℕ`, the critical Sobolev exponent `r = d` is excluded from
`IsGagliardoNirenbergAdmissible 1 2 d θ p q d` for all `θ`, `p`, and `q`. -/
theorem not_isGagliardoNirenbergAdmissible_of_r_eq_dim (d : ℕ) (θ : ℝ) (p q : ℝ≥0∞) :
    ¬ IsGagliardoNirenbergAdmissible 1 2 d θ p q (d : ℝ≥0∞) := by
  intro h
  have hd : 0 < d := h.dim_pos
  have hne := h.inv_r_toReal_ne (i := 0) (by omega)
  apply hne
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_zero, zero_add, one_div]

/-- Critical-dimension non-admissibility: `r = d` with `j = 1, k = 2, θ = 1, p = 2, q = 2` is
excluded from `IsGagliardoNirenbergAdmissible`. -/
theorem not_isGagliardoNirenbergAdmissible_critical_dim (d : ℕ) :
    ¬ IsGagliardoNirenbergAdmissible 1 2 d 1 2 2 (d : ℝ≥0∞) :=
  not_isGagliardoNirenbergAdmissible_of_r_eq_dim d 1 2 2

end Admissible

/-! ### 2. Explicit constant and unconditional proof of the `(L^∞, L^2, L^∞)` gradient bound -/

section ExplicitGradientBound

/-- Explicit dimensional constant
`((256 * 4 ^ d / vol(B(0, 1))) ^ (1 / (d + 4))).toNNReal` (`d = Module.finrank ℝ E`) governing the
whole-space gradient interpolation inequality
`‖∇ u x₀‖ ≤ gnInfGradConst E * ‖D² u‖_{L^∞} ^ ((d + 2) / (d + 4)) * ‖u‖_{L^2} ^ (2 / (d + 4))`. -/
def gnInfGradConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ≥0 :=
  ((256 * (4 : ℝ) ^ Module.finrank ℝ E / (volume (Metric.ball (0 : E) 1)).toReal) ^
    ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4))).toNNReal

/-- Definitional equality for `MeasureTheory.gnInfGradConst`. -/
theorem gnInfGradConst_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    gnInfGradConst E =
      ((256 * (4 : ℝ) ^ Module.finrank ℝ E / (volume (Metric.ball (0 : E) 1)).toReal) ^
        ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4))).toNNReal := by rfl

private lemma volume_unitBall_toReal_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < (volume (Metric.ball (0 : E) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
    measure_ball_lt_top.ne

/-- Real coercion of `MeasureTheory.gnInfGradConst`. -/
theorem coe_gnInfGradConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (gnInfGradConst E : ℝ) =
      (256 * (4 : ℝ) ^ Module.finrank ℝ E / (volume (Metric.ball (0 : E) 1)).toReal) ^
        ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4)) := by
  have hvol : 0 < (volume (Metric.ball (0 : E) 1)).toReal := volume_unitBall_toReal_pos E
  rw [gnInfGradConst_def, Real.coe_toNNReal _ (by positivity)]

/-- The explicit gradient interpolation constant `gnInfGradConst E` is strictly positive in every
finite dimension. -/
theorem gnInfGradConst_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < gnInfGradConst E := by
  rw [← NNReal.coe_pos, coe_gnInfGradConst]
  have hvol : 0 < (volume (Metric.ball (0 : E) 1)).toReal := volume_unitBall_toReal_pos E
  exact Real.rpow_pos_of_pos (by positivity) _

@[simp]
theorem gnInfGradConst_ne_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    gnInfGradConst E ≠ 0 :=
  (gnInfGradConst_pos E).ne'

private lemma norm_le_toReal_eLpNorm_top_of_continuous {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} [Measure.IsOpenPosMeasure μ] {f : X → Y}
    (hf_cont : Continuous f) (hf_mem : MemLp f ⊤ μ) (x : X) :
    ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  set M := (eLpNorm f ⊤ μ).toReal
  by_contra! hgt
  let U : Set X := {w : X | M < ‖f w‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const hf_cont.norm
  have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨x, hgt⟩
  have hae : ∀ᵐ w : X ∂μ, ‖f w‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with w hw
    rw [← eLpNorm_exponent_top hf_mem.aestronglyMeasurable] at hw
    have hle := ENNReal.toReal_mono hf_mem.eLpNorm_ne_top hw
    rwa [toReal_eNorm] at hle
  exact hU_pos.ne' (measure_mono_null (fun w (hw : M < ‖f w‖) ↦ not_le.mpr hw) hae)

private lemma norm_gradient_eq_norm_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E → ℝ) (x : E) :
    ‖∇ u x‖ = ‖fderiv ℝ u x‖ := by
  rw [← toDual_gradient (𝕜 := ℝ), LinearIsometryEquiv.norm_map]

private lemma norm_gradient_sub_eq_norm_fderiv_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E → ℝ) (x y : E) :
    ‖∇ u x - ∇ u y‖ = ‖fderiv ℝ u x - fderiv ℝ u y‖ := by
  rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E) (∇ u x - ∇ u y), map_sub,
    toDual_gradient, toDual_gradient]

section PointwiseHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma norm_gradient_sub_le_hess_top {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hD2 : MemLp (iteratedFDeriv ℝ 2 u) ⊤ volume) (w x₀ : E) :
    ‖∇ u w - ∇ u x₀‖ ≤ (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal * ‖w - x₀‖ := by
  rw [norm_gradient_sub_eq_norm_fderiv_sub]
  have hdf : Differentiable ℝ (fderiv ℝ u) := by
    have hcd1 : ContDiff ℝ 1 (fderiv ℝ u) :=
      hu.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
    exact hcd1.differentiable one_ne_zero
  have hbound : ∀ z ∈ (Set.univ : Set E),
      ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal := by
    intro z _
    have hnorm : ‖fderiv ℝ (fderiv ℝ u) z‖ = ‖iteratedFDeriv ℝ 2 u z‖ := by
      rw [← norm_iteratedFDeriv_one (fderiv ℝ u), norm_iteratedFDeriv_fderiv]
    rw [hnorm]
    exact norm_le_toReal_eLpNorm_top_of_continuous (hu.continuous_iteratedFDeriv le_rfl) hD2 z
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdf z) hbound (mem_univ x₀)
    (mem_univ w)

private lemma integral_sq_eq_eLpNorm_two_sq {u : E → ℝ} (hu2 : MemLp u 2 volume) :
    ∫ y : E, u y ^ 2 = (eLpNorm u 2 volume).toReal ^ 2 := by
  have h1 : (fun y : E ↦ u y ^ 2) = fun y ↦ ‖u y‖ ^ (2 : ℝ) := by
    ext y; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [h1, toReal_eLpNorm]
  have h2 := lpNorm_nnreal_eq_integral_norm_rpow (p := (2 : ℝ≥0)) two_ne_zero
    hu2.aestronglyMeasurable
  have hnn : 0 ≤ ∫ y : E, ‖u y‖ ^ (2 : ℝ) := integral_nonneg fun _ ↦ by positivity
  have hrpow := Real.rpow_inv_rpow hnn (two_ne_zero : ((2 : ℝ≥0) : ℝ) ≠ 0)
  simpa using ((congrArg (fun t : ℝ ↦ t ^ (2 : ℝ)) h2).trans hrpow).symm

private lemma ball_vol_mul_sq_le_four_mul_eLpNorm_two_sq {u : E → ℝ} (hu2 : MemLp u 2 volume)
    (x₀ h : E) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hsub : ∀ y ∈ Metric.ball x₀ r, δ ≤ u (y + h) - u y) :
    r ^ Module.finrank ℝ E * (volume (Metric.ball (0 : E) 1)).toReal * δ ^ 2 ≤
      4 * (eLpNorm u 2 volume).toReal ^ 2 := by
  have hint_u : Integrable (fun y : E ↦ u y ^ 2) volume := hu2.integrable_sq
  have hint_uh : Integrable (fun y : E ↦ u (y + h) ^ 2) volume := hint_u.comp_add_right h
  have hpt : ∀ y ∈ Metric.ball x₀ r, δ ^ 2 / 2 ≤ u (y + h) ^ 2 + u y ^ 2 := by
    intro y hy
    have hd : δ ≤ u (y + h) - u y := hsub y hy
    have hsq : δ ^ 2 ≤ (u (y + h) - u y) ^ 2 := sq_le_sq' (by linarith) hd
    nlinarith [sq_nonneg (u (y + h) + u y)]
  have hmeas_lt : volume (Metric.ball x₀ r) < ⊤ := measure_ball_lt_top
  have hset_le : ∫ _y in Metric.ball x₀ r, (δ ^ 2 / 2) ≤
      ∫ y in Metric.ball x₀ r, (u (y + h) ^ 2 + u y ^ 2) :=
    setIntegral_mono_on (integrableOn_const hmeas_lt.ne) (hint_uh.add hint_u).integrableOn
      Metric.isOpen_ball.measurableSet hpt
  have hset_const : ∫ _y in Metric.ball x₀ r, (δ ^ 2 / 2) =
      r ^ Module.finrank ℝ E * (volume (Metric.ball (0 : E) 1)).toReal * (δ ^ 2 / 2) := by
    rw [setIntegral_const, Measure.real, Measure.addHaar_ball_of_pos volume x₀ hr,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hset_upper : ∫ y in Metric.ball x₀ r, (u (y + h) ^ 2 + u y ^ 2) ≤
      2 * (eLpNorm u 2 volume).toReal ^ 2 := by
    calc ∫ y in Metric.ball x₀ r, (u (y + h) ^ 2 + u y ^ 2)
        ≤ ∫ y : E, (u (y + h) ^ 2 + u y ^ 2) :=
          setIntegral_le_integral (hint_uh.add hint_u) (Eventually.of_forall fun _ ↦ by positivity)
      _ = (∫ y : E, u (y + h) ^ 2) + ∫ y : E, u y ^ 2 := integral_add hint_uh hint_u
      _ = 2 * ∫ y : E, u y ^ 2 := by
          rw [integral_add_right_eq_self (fun y : E ↦ u y ^ 2) h, two_mul]
      _ = 2 * (eLpNorm u 2 volume).toReal ^ 2 := by rw [integral_sq_eq_eLpNorm_two_sq hu2]
  linarith

end PointwiseHelpers

/-- **Pointwise `(L^∞, L^2, L^∞)` Gradient--Hessian Gagliardo--Nirenberg Inequality**:
for every `u : E → ℝ` of class `C²` with `u ∈ L²(volume)` and `D² u ∈ L^∞(volume)`, and every
point `x₀ : E`,
`‖∇ u x₀‖ ≤ gnInfGradConst E * ‖D² u‖_{L^∞} ^ ((d + 2) / (d + 4)) * ‖u‖_{L^2} ^ (2 / (d + 4))`
where `d = Module.finrank ℝ E`. -/
theorem norm_gradient_le_gnInfGradConst_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hu2 : MemLp u 2 volume)
    (hD2 : MemLp (iteratedFDeriv ℝ 2 u) ⊤ volume) (x₀ : E) :
    ‖∇ u x₀‖ ≤
      (gnInfGradConst E : ℝ) *
        (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ^
          (((Module.finrank ℝ E : ℝ) + 2) / ((Module.finrank ℝ E : ℝ) + 4)) *
        (eLpNorm u 2 volume).toReal ^
          ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4)) := by
  set g₀ : E := ∇ u x₀
  by_cases hg₀ : g₀ = 0
  · rw [hg₀, norm_zero]
    positivity
  have hg_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀
  set d : ℕ := Module.finrank ℝ E
  set M : ℝ := (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal
  set L : ℝ := (eLpNorm u 2 volume).toReal
  set V : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
  have hV_pos : 0 < V := volume_unitBall_toReal_pos E
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  let e : E := ‖g₀‖⁻¹ • g₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hg_pos.ne']
  have hge_inner : ⟪g₀, e⟫_ℝ = ‖g₀‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hg_pos.ne', one_mul]
  have hdu : Differentiable ℝ u :=
    hu.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hcont_grad : Continuous (∇ u) := by
    have hcont_f : Continuous (fderiv ℝ u) :=
      hu.continuous_fderiv (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    have heq : ∇ u = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ u := by
      ext z; simp [gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hcont_f
  rcases hM_nonneg.eq_or_lt with hM0 | hM_pos
  · -- Affine obstruction: if `M = 0`, then `∇ u = g₀` everywhere, contradicting `u ∈ L²(volume)`.
    exfalso
    have hgrad_const : ∀ z : E, ∇ u z = g₀ := by
      intro z
      have hle : ‖∇ u z - g₀‖ ≤ M * ‖z - x₀‖ := norm_gradient_sub_le_hess_top hu hD2 z x₀
      rw [← hM0, zero_mul] at hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    let t : ℝ := (2 * L / Real.sqrt V + 1) / ‖g₀‖
    have ht_pos : 0 < t := div_pos (by positivity) hg_pos
    have hsub_t : ∀ y ∈ Metric.ball (0 : E) 1, t * ‖g₀‖ ≤ u (y + t • e) - u y := by
      intro y _
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun s : ℝ ↦ u (y + s • e)) ‖g₀‖ s := by
        intro s _
        have h1 : HasDerivAt (fun s : ℝ ↦ y + s • e) e s := by
          simpa using ((hasDerivAt_id s).smul_const e).const_add y
        have h2 := (hdu (y + s • e)).hasFDerivAt.comp_hasDerivAt s h1
        rw [← inner_gradient_left, hgrad_const, hge_inner] at h2
        exact h2
      have hint : IntervalIntegrable (fun _ : ℝ ↦ ‖g₀‖) volume 0 t := intervalIntegrable_const
      have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, zero_smul,
        add_zero] at hftc
      exact hftc.ge
    have hineq := ball_vol_mul_sq_le_four_mul_eLpNorm_two_sq hu2 (0 : E) (t • e) zero_lt_one
      (mul_nonneg ht_pos.le hg_pos.le) hsub_t
    rw [one_pow, one_mul] at hineq
    have ht_mul : t * ‖g₀‖ = 2 * L / Real.sqrt V + 1 := div_mul_cancel₀ _ hg_pos.ne'
    rw [ht_mul] at hineq
    have hsqrt : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV_pos.le
    have hgt : 4 * L ^ 2 < V * (2 * L / Real.sqrt V + 1) ^ 2 := by
      have hdiv_nn : 0 ≤ 2 * L / Real.sqrt V := by positivity
      have h2 : (2 * L / Real.sqrt V) ^ 2 < (2 * L / Real.sqrt V + 1) ^ 2 :=
        sq_lt_sq' (by linarith) (lt_add_one _)
      have h3 : V * (2 * L / Real.sqrt V) ^ 2 = 4 * L ^ 2 := by
        rw [div_pow, hsqrt]; field_simp [hV_pos.ne']; ring
      nlinarith
    linarith
  · -- Quantitative shifted-ball FTC estimate when `0 < M`.
    let r : ℝ := ‖g₀‖ / (4 * M)
    have hr_pos : 0 < r := div_pos hg_pos (mul_pos (by norm_num) hM_pos)
    let δ : ℝ := ‖g₀‖ ^ 2 / (8 * M)
    have hδ_nonneg : 0 ≤ δ := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hM_pos.le)
    have hsub : ∀ y ∈ Metric.ball x₀ r, δ ≤ u (y + (2 * r) • e) - u y := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      let φ : ℝ → ℝ := fun s ↦ u (y + s • e)
      let φ' : ℝ → ℝ := fun s ↦ ⟪∇ u (y + s • e), e⟫_ℝ
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (2 * r), HasDerivAt φ (φ' s) s := by
        intro s _
        have h1 : HasDerivAt (fun s : ℝ ↦ y + s • e) e s := by
          simpa using ((hasDerivAt_id s).smul_const e).const_add y
        have h2 := (hdu (y + s • e)).hasFDerivAt.comp_hasDerivAt s h1
        rw [← inner_gradient_left] at h2
        exact h2
      have hcont_φ' : Continuous φ' :=
        (hcont_grad.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
          continuous_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_φ'.intervalIntegrable 0 (2 * r))
      have hlower_pt : ∀ s ∈ Set.Icc (0 : ℝ) (2 * r), (1 / 4 : ℝ) * ‖g₀‖ ≤ φ' s := by
        intro s hs
        have hdist : ‖(y + s • e) - x₀‖ ≤ 3 * r := by
          calc ‖(y + s • e) - x₀‖ = ‖(y - x₀) + s • e‖ := by abel_nf
            _ ≤ ‖y - x₀‖ + ‖s • e‖ := norm_add_le _ _
            _ = ‖y - x₀‖ + |s| * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ r + (2 * r) * 1 := by
                rw [he_norm, abs_of_nonneg hs.1]
                linarith [hy.le, hs.2]
            _ = 3 * r := by ring
        have hgrad_diff : ‖g₀ - ∇ u (y + s • e)‖ ≤ (3 / 4 : ℝ) * ‖g₀‖ := by
          rw [norm_sub_rev]
          calc ‖∇ u (y + s • e) - g₀‖
              ≤ M * ‖(y + s • e) - x₀‖ := norm_gradient_sub_le_hess_top hu hD2 _ _
            _ ≤ M * (3 * r) := mul_le_mul_of_nonneg_left hdist hM_pos.le
            _ = (3 / 4 : ℝ) * ‖g₀‖ := by dsimp [r]; field_simp [hM_pos.ne']
        have hcs : ⟪g₀ - ∇ u (y + s • e), e⟫_ℝ ≤ (3 / 4 : ℝ) * ‖g₀‖ := by
          calc ⟪g₀ - ∇ u (y + s • e), e⟫_ℝ
              ≤ ‖g₀ - ∇ u (y + s • e)‖ * ‖e‖ := real_inner_le_norm _ _
            _ = ‖g₀ - ∇ u (y + s • e)‖ := by rw [he_norm, mul_one]
            _ ≤ (3 / 4 : ℝ) * ‖g₀‖ := hgrad_diff
        have hsplit : φ' s = ⟪g₀, e⟫_ℝ - ⟪g₀ - ∇ u (y + s • e), e⟫_ℝ := by
          dsimp [φ']; rw [inner_sub_left, sub_sub_cancel]
        linarith [hge_inner]
      have hint_mono := intervalIntegral.integral_mono_on (a := 0) (b := 2 * r)
        (mul_nonneg zero_le_two hr_pos.le) (intervalIntegrable_const (μ := volume))
        (hcont_φ'.intervalIntegrable 0 (2 * r)) hlower_pt
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_mono
      have hφ0 : φ 0 = u y := by simp [φ]
      have hδ_eq : 2 * r * (1 / 4 * ‖g₀‖) = δ := by dsimp [r, δ]; field_simp [hM_pos.ne']; ring
      linarith [hftc, hφ0, hδ_eq]
    have hineq : r ^ d * V * δ ^ 2 ≤ 4 * L ^ 2 :=
      ball_vol_mul_sq_le_four_mul_eLpNorm_two_sq hu2 x₀ ((2 * r) • e) hr_pos hδ_nonneg hsub
    have hpow_le : ‖g₀‖ ^ (d + 4) ≤ (256 * (4 : ℝ) ^ d / V) * M ^ (d + 2) * L ^ 2 := by
      have hlhs_eq : r ^ d * V * δ ^ 2 =
          V * ‖g₀‖ ^ (d + 4) / (64 * (4 : ℝ) ^ d * M ^ (d + 2)) := by
        dsimp [r, δ]
        rw [div_pow, div_pow, mul_pow]
        have hM_ne : M ≠ 0 := hM_pos.ne'
        field_simp
        ring
      rw [hlhs_eq] at hineq
      have hden_pos : 0 < 64 * (4 : ℝ) ^ d * M ^ (d + 2) := by positivity
      rw [div_le_iff₀ hden_pos] at hineq
      have hrhs_eq : (256 * (4 : ℝ) ^ d / V) * M ^ (d + 2) * L ^ 2 =
          (4 * L ^ 2 * (64 * (4 : ℝ) ^ d * M ^ (d + 2))) / V := by
        field_simp [hV_pos.ne']; ring
      rw [hrhs_eq]
      exact (le_div_iff₀' hV_pos).mpr hineq
    have hexp_pos : 0 < (1 : ℝ) / ((d : ℝ) + 4) := by positivity
    have hrpow := Real.rpow_le_rpow (by positivity) hpow_le hexp_pos.le
    have hlhs_rpow : (‖g₀‖ ^ (d + 4)) ^ ((1 : ℝ) / ((d : ℝ) + 4)) = ‖g₀‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le]
      push_cast
      rw [mul_one_div_cancel (by positivity), Real.rpow_one]
    have hrhs_rpow :
        ((256 * (4 : ℝ) ^ d / V) * M ^ (d + 2) * L ^ 2) ^ ((1 : ℝ) / ((d : ℝ) + 4)) =
          (gnInfGradConst E : ℝ) * M ^ (((d : ℝ) + 2) / ((d : ℝ) + 4)) *
            L ^ ((2 : ℝ) / ((d : ℝ) + 4)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), coe_gnInfGradConst]
      congr 1
      · congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
        push_cast; ring_nf
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hL_nonneg]
        push_cast; ring_nf
    rwa [hlhs_rpow, hrhs_rpow] at hrpow

/-- **Uniform `(L^∞, L^2, L^∞)` First-Derivative Gagliardo--Nirenberg Inequality**:
for every `u : E → ℝ` of class `C²` with `u ∈ L²(volume)` and `D² u ∈ L^∞(volume)`,
`eLpNorm (iteratedFDeriv ℝ 1 u) ⊤ volume ≤ gnInfGradConst E * ‖D² u‖_{L^∞}^θ * ‖u‖_{L^2}^{1 - θ}`
with `θ = (d + 2) / (d + 4)` and `d = Module.finrank ℝ E`. -/
theorem eLpNorm_fderiv_top_le_iteratedFDeriv_two_mul_eLpNorm_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hu2 : MemLp u 2 volume)
    (hD2 : MemLp (iteratedFDeriv ℝ 2 u) ⊤ volume) :
    eLpNorm (iteratedFDeriv ℝ 1 u) ⊤ volume ≤
      (gnInfGradConst E : ℝ≥0∞) *
        (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume) ^
          (((Module.finrank ℝ E : ℝ) + 2) / ((Module.finrank ℝ E : ℝ) + 4)) *
        (eLpNorm u 2 volume) ^
          ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4)) := by
  set θ : ℝ := ((Module.finrank ℝ E : ℝ) + 2) / ((Module.finrank ℝ E : ℝ) + 4)
  set θ' : ℝ := (2 : ℝ) / ((Module.finrank ℝ E : ℝ) + 4)
  set B : ℝ := (gnInfGradConst E : ℝ) *
    (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ^ θ *
    (eLpNorm u 2 volume).toReal ^ θ'
  have hmeas1 : AEStronglyMeasurable (iteratedFDeriv ℝ 1 u) volume :=
    (hu.continuous_iteratedFDeriv (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).aestronglyMeasurable
  have hle_B : eLpNorm (iteratedFDeriv ℝ 1 u) ⊤ volume ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top hmeas1]
    refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x₀ ↦ ?_)
    rw [norm_iteratedFDeriv_one, ← norm_gradient_eq_norm_fderiv]
    exact norm_gradient_le_gnInfGradConst_mul hu hu2 hD2 x₀
  have hB_eq : ENNReal.ofReal B =
      (gnInfGradConst E : ℝ≥0∞) * (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume) ^ θ *
        (eLpNorm u 2 volume) ^ θ' := by
    dsimp [B]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hD2.eLpNorm_ne_top, ENNReal.ofReal_toReal hu2.eLpNorm_ne_top]
  exact hle_B.trans_eq hB_eq

/-- Every `u ∈ C²(E) ∩ L²(volume)` with `D² u ∈ L^∞(volume)` has
`iteratedFDeriv ℝ 1 u ∈ L^∞(volume)`. -/
theorem memLp_iteratedFDeriv_one_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hu2 : MemLp u 2 volume)
    (hD2 : MemLp (iteratedFDeriv ℝ 2 u) ⊤ volume) :
    MemLp (iteratedFDeriv ℝ 1 u) ⊤ volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero]
  refine (eLpNorm_fderiv_top_le_iteratedFDeriv_two_mul_eLpNorm_two hu hu2 hD2).trans_lt ?_
  have h1 : (gnInfGradConst E : ℝ≥0∞) *
      (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume) ^
        (((Module.finrank ℝ E : ℝ) + 2) / ((Module.finrank ℝ E : ℝ) + 4)) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hD2.eLpNorm_ne_top)
  exact ENNReal.mul_lt_top h1
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hu2.eLpNorm_ne_top)

end ExplicitGradientBound

/-! ### 3. Dilation scaling laws and oscillation-concentration counterexamples -/

section ScalingAndSharpness

private theorem eLpNorm_comp_smul
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    {p : ℝ≥0∞} {c : ℝ} (hc : 0 < c) (f : E → F) :
    eLpNorm (fun x : E ↦ f (c • x)) p volume =
      (ENNReal.ofReal c) ^ (-(Module.finrank ℝ E : ℝ) * (p⁻¹).toReal) *
        eLpNorm f p volume := by
  let Φ : E ≃ₜ E := Homeomorph.smul (Units.mk0 c hc.ne')
  have hmeas : MeasurableEmbedding (fun x : E ↦ c • x) := Φ.measurableEmbedding
  rw [show (fun x : E ↦ f (c • x)) = f ∘ (fun x : E ↦ c • x) from rfl,
    ← hmeas.eLpNorm_map_measure, Measure.map_addHaar_smul volume hc.ne']
  have hk_pos : 0 < |(c ^ Module.finrank ℝ E)⁻¹| := by positivity
  have hk_ne : ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hk_pos).ne'
  rw [eLpNorm_smul_measure_of_ne_zero hk_ne, one_div, smul_eq_mul]
  congr 1
  rw [abs_inv, abs_of_nonneg (pow_nonneg hc.le _), ENNReal.ofReal_inv_of_pos (pow_pos hc _),
    ENNReal.ofReal_pow hc.le, ← ENNReal.rpow_natCast,
    ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_mul, mul_neg, neg_mul]

/-- Homogeneous dilation scaling law for iterated Fréchet derivatives: for `0 < c` and `u ∈ C^j(E)`,
`‖D^j (x ↦ u (c • x))‖_{L^p} = c ^ (j - d / p) * ‖D^j u‖_{L^p}`. -/
theorem eLpNorm_iteratedFDeriv_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {j : ℕ} {p : ℝ≥0∞} {c : ℝ} (hc : 0 < c) {u : E → ℝ} (hu : ContDiff ℝ j u) :
    eLpNorm (iteratedFDeriv ℝ j (fun x : E ↦ u (c • x))) p volume =
      (ENNReal.ofReal c) ^ ((j : ℝ) - (Module.finrank ℝ E : ℝ) * (p⁻¹).toReal) *
        eLpNorm (iteratedFDeriv ℝ j u) p volume := by
  rw [iteratedFDeriv_comp_const_smul c hu]
  change eLpNorm (c ^ j • fun x : E ↦ iteratedFDeriv ℝ j u (c • x)) p volume = _
  rw [eLpNorm_const_smul, eLpNorm_comp_smul hc, ← mul_assoc]
  congr 1
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnorm : ‖c ^ j‖ₑ = (ENNReal.ofReal c) ^ (j : ℝ) := by
    rw [Real.eNorm_eq_ofReal (pow_nonneg hc.le j), ENNReal.ofReal_pow hc.le,
      ENNReal.rpow_natCast]
  rw [hnorm, ← ENNReal.rpow_add _ _ hc0 hctop]
  congr 1
  ring

/-- Equivalent dilation-exponent form of the Gagliardo--Nirenberg scaling balance. -/
theorem gagliardoNirenberg_scaling_exponent_eq
    {j k d : ℕ} {θ : ℝ} {p q r : ℝ≥0∞}
    (hadm : IsGagliardoNirenbergAdmissible j k d θ p q r) :
    (j : ℝ) - (d : ℝ) * (p⁻¹).toReal =
      θ * ((k : ℝ) - (d : ℝ) * (r⁻¹).toReal) +
        (1 - θ) * (-(d : ℝ) * (q⁻¹).toReal) := by
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hadm.dim_pos).ne'
  rw [hadm.inv_p_toReal_eq]
  field_simp
  ring

private lemma norm_iteratedFDeriv_sin_le_one (j : ℕ) (z : ℝ) :
    ‖iteratedFDeriv ℝ j Real.sin z‖ ≤ 1 := by
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using Real.abs_iteratedDeriv_sin_le_one j z

private lemma norm_fderiv_sin_zero : ‖fderiv ℝ Real.sin (0 : ℝ)‖ = 1 := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one,
    Real.deriv_sin, Real.cos_zero, Real.norm_eq_abs, abs_one]

private lemma exists_base_bump_sin_witness :
    ∃ χ : ContDiffBump (0 : ℝ),
      let f : ℝ → ℝ := fun y ↦ χ y * Real.sin y
      ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      1 ≤ (eLpNorm (iteratedFDeriv ℝ 1 f) ⊤ volume).toReal ∧
      0 < (eLpNorm (iteratedFDeriv ℝ 2 f) ⊤ volume).toReal ∧
      0 < (eLpNorm f 2 volume).toReal := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨χ, ?_⟩
  intro f
  have hχ_cd : ContDiff ℝ 2 (χ : ℝ → ℝ) := χ.contDiff
  have hf_cd : ContDiff ℝ 2 f := hχ_cd.mul (Real.contDiff_sin.of_le le_top)
  have hf_cs : HasCompactSupport f := χ.hasCompactSupport.mul_right
  have hf_eq_sin : f =ᶠ[𝓝 (0 : ℝ)] Real.sin := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with y hy
    change χ y * Real.sin y = Real.sin y
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  have h1_le_2 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hf1_mem : MemLp (iteratedFDeriv ℝ 1 f) ⊤ volume :=
    (hf_cd.continuous_iteratedFDeriv h1_le_2).memLp_of_hasCompactSupport
      (hf_cs.iteratedFDeriv 1)
  have hf2_mem : MemLp (iteratedFDeriv ℝ 2 f) ⊤ volume :=
    (hf_cd.continuous_iteratedFDeriv le_rfl).memLp_of_hasCompactSupport (hf_cs.iteratedFDeriv 2)
  have hf_mem2 : MemLp f 2 volume := hf_cd.continuous.memLp_of_hasCompactSupport hf_cs
  have h0_norm : ‖iteratedFDeriv ℝ 1 f 0‖ = 1 := by
    rw [norm_iteratedFDeriv_one, hf_eq_sin.fderiv.eq_of_nhds, norm_fderiv_sin_zero]
  have hf1_ge_one : 1 ≤ (eLpNorm (iteratedFDeriv ℝ 1 f) ⊤ volume).toReal := by
    rw [← h0_norm]
    exact norm_le_toReal_eLpNorm_top_of_continuous
      (hf_cd.continuous_iteratedFDeriv (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hf1_mem 0
  have hf_l2_pos : 0 < (eLpNorm f 2 volume).toReal := by
    refine ENNReal.toReal_pos ?_ hf_mem2.eLpNorm_ne_top
    intro h0
    have hae0 : f =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp h0
    let V : Set ℝ := {y : ℝ | f y ≠ 0}
    have hV_open : IsOpen V := hf_cd.continuous.isOpen_preimage {0}ᶜ isOpen_compl_singleton
    have hhalf_mem : (1 / 2 : ℝ) ∈ V := by
      change χ (1 / 2) * Real.sin (1 / 2) ≠ 0
      have hcb : (1 / 2 : ℝ) ∈ Metric.closedBall (0 : ℝ) χ.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        change |(1 / 2 : ℝ)| ≤ 1; norm_num
      rw [χ.one_of_mem_closedBall hcb, one_mul]
      exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])).ne'
    exact (hV_open.measure_pos volume ⟨1 / 2, hhalf_mem⟩).ne'
      (measure_mono_null (fun y (hy : f y ≠ 0) ↦ hy) hae0)
  have hf2_pos : 0 < (eLpNorm (iteratedFDeriv ℝ 2 f) ⊤ volume).toReal := by
    rcases ENNReal.toReal_nonneg.eq_or_lt with h0 | hpos
    · exfalso
      have h0_grad : ‖∇ f (0 : ℝ)‖ = 1 := by
        rw [norm_gradient_eq_norm_fderiv, ← norm_iteratedFDeriv_one, h0_norm]
      have hgn := norm_gradient_le_gnInfGradConst_mul hf_cd hf_mem2 hf2_mem 0
      rw [h0_grad, ← h0, Real.zero_rpow (by positivity)] at hgn
      linarith
    · exact hpos
  exact ⟨hf_cd, hf_cs, hf1_ge_one, hf2_pos, hf_l2_pos⟩

/-- **Oscillation--Concentration Sharpness Counterexample (`d = 1`, `θ < 3 / 5`)**:
on `ℝ`, using rescaled smooth bump-sine profiles `x ↦ χ (n * x) * Real.sin (n * x)` constructed from
`ContDiffBump` and `Real.sin`, no constant `C : ℝ` can satisfy the inequality
`‖D u‖_{L^∞(ℝ)} ≤ C * ‖D² u‖_{L^∞(ℝ)} ^ θ * ‖u‖_{L^2(ℝ)} ^ (1 - θ)` uniformly over smooth compactly
supported functions `u : ℝ → ℝ` whenever `θ < 3 / 5`. -/
theorem exists_gagliardoNirenberg_oscillation_counterexample
    {θ : ℝ} (hθ : θ < 3 / 5) (C : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
      MemLp u 2 volume ∧ MemLp (iteratedFDeriv ℝ 2 u) ⊤ volume ∧
      C * (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ^ θ *
          (eLpNorm u 2 volume).toReal ^ (1 - θ) <
        (eLpNorm (iteratedFDeriv ℝ 1 u) ⊤ volume).toReal := by
  obtain ⟨χ, hf_cd, hf_cs, hf1_ge, hf2_pos, hf0_pos⟩ := exists_base_bump_sin_witness
  set f : ℝ → ℝ := fun y ↦ χ y * Real.sin y
  set M₁ : ℝ := (eLpNorm (iteratedFDeriv ℝ 1 f) ⊤ volume).toReal
  set M₂ : ℝ := (eLpNorm (iteratedFDeriv ℝ 2 f) ⊤ volume).toReal
  set M₀ : ℝ := (eLpNorm f 2 volume).toReal
  set K : ℝ := M₂ ^ θ * M₀ ^ (1 - θ)
  have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos hf2_pos θ)
    (Real.rpow_pos_of_pos hf0_pos (1 - θ))
  set α : ℝ := (3 - 5 * θ) / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα_pos).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N, hN⟩ := (hlim.eventually_gt_atTop (max C 0 * K)).exists
  let n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  let u : ℝ → ℝ := fun x ↦ χ ((n : ℝ) * x) * Real.sin ((n : ℝ) * x)
  have hu_eq : u = fun x : ℝ ↦ f ((n : ℝ) • x) := rfl
  have hlin_cd : ContDiff ℝ 2 (fun x : ℝ ↦ (n : ℝ) • x) := contDiff_id.const_smul (n : ℝ)
  have hu_cd : ContDiff ℝ 2 u := by rw [hu_eq]; exact hf_cd.comp hlin_cd
  have hu_cs : HasCompactSupport u := by
    rw [hu_eq]
    exact hf_cs.comp_homeomorph (Homeomorph.smul (Units.mk0 (n : ℝ) hn_pos.ne'))
  have hu_mem2 : MemLp u 2 volume := hu_cd.continuous.memLp_of_hasCompactSupport hu_cs
  have hu_memD2 : MemLp (iteratedFDeriv ℝ 2 u) ⊤ volume :=
    (hu_cd.continuous_iteratedFDeriv le_rfl).memLp_of_hasCompactSupport (hu_cs.iteratedFDeriv 2)
  have hd1 : (eLpNorm (iteratedFDeriv ℝ 1 u) ⊤ volume).toReal = (n : ℝ) * M₁ := by
    rw [hu_eq, eLpNorm_iteratedFDeriv_smul hn_pos (hf_cd.of_le (by norm_num))]
    simp only [Module.finrank_self, Nat.cast_one, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero,
      sub_zero, ENNReal.rpow_one]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hn_pos.le]
  have hd2 : (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal = (n : ℝ) ^ (2 : ℝ) * M₂ := by
    rw [hu_eq, eLpNorm_iteratedFDeriv_smul hn_pos hf_cd]
    simp only [Module.finrank_self, Nat.cast_ofNat, Nat.cast_one, ENNReal.inv_top,
      ENNReal.toReal_zero, mul_zero, sub_zero]
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hn_pos.le]
  have hd0 : (eLpNorm u 2 volume).toReal = (n : ℝ) ^ (-(1 / 2 : ℝ)) * M₀ := by
    rw [hu_eq, eLpNorm_comp_smul hn_pos f]
    have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = (1 : ℝ) / 2 := by rw [ENNReal.toReal_inv]; norm_num
    simp only [Module.finrank_self, Nat.cast_one, neg_one_mul, h2inv]
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hn_pos.le]
  refine ⟨u, hu_cd, hu_cs, hu_mem2, hu_memD2, ?_⟩
  rw [hd1, hd2, hd0]
  have hrhs_ge : (n : ℝ) ≤ (n : ℝ) * M₁ := le_mul_of_one_le_right hn_pos.le hf1_ge
  have hlhs_eq :
      C * ((n : ℝ) ^ (2 : ℝ) * M₂) ^ θ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * M₀) ^ (1 - θ) =
        C * K * (n : ℝ) ^ ((5 * θ - 1) / 2) := by
    rw [Real.mul_rpow (by positivity) hf2_pos.le, Real.mul_rpow (by positivity) hf0_pos.le,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le]
    have hmul : (n : ℝ) ^ ((2 : ℝ) * θ) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - θ)) =
        (n : ℝ) ^ ((5 * θ - 1) / 2) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    calc C * ((n : ℝ) ^ ((2 : ℝ) * θ) * M₂ ^ θ) *
            ((n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - θ)) * M₀ ^ (1 - θ))
        = C * (M₂ ^ θ * M₀ ^ (1 - θ)) *
            ((n : ℝ) ^ ((2 : ℝ) * θ) * (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - θ))) := by ring
      _ = C * K * (n : ℝ) ^ ((5 * θ - 1) / 2) := by rw [hmul]
  rw [hlhs_eq]
  have hn_cast : ((N : ℝ) + 1) = (n : ℝ) := by dsimp [n]; push_cast; ring
  rw [hn_cast] at hN
  have hlt_n : C * K * (n : ℝ) ^ ((5 * θ - 1) / 2) < (n : ℝ) := by
    have hpos_pow : 0 < (n : ℝ) ^ ((5 * θ - 1) / 2) := Real.rpow_pos_of_pos hn_pos _
    have hle_max : C * K ≤ max C 0 * K :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hK_pos.le
    calc C * K * (n : ℝ) ^ ((5 * θ - 1) / 2)
        ≤ max C 0 * K * (n : ℝ) ^ ((5 * θ - 1) / 2) :=
          mul_le_mul_of_nonneg_right hle_max hpos_pow.le
      _ < (n : ℝ) ^ α * (n : ℝ) ^ ((5 * θ - 1) / 2) :=
          mul_lt_mul_of_pos_right hN hpos_pow
      _ = (n : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; dsimp [α]; ring
      _ = (n : ℝ) := Real.rpow_one _
  exact hlt_n.trans_le hrhs_ge

/-- **Fixed-Support Pure-Oscillation Counterexample (`d = 1`, `0 ≤ θ < 1 / 2`)**:
even among smooth functions `u : ℝ → ℝ` supported inside the fixed compact interval `[-2, 2]`,
unscaled oscillatory test functions `x ↦ χ x * Real.sin (n * x)` violate any uniform inequality
`‖D u‖_{L^∞(ℝ)} ≤ C * ‖D² u‖_{L^∞(ℝ)} ^ θ * ‖u‖_{L^2(ℝ)} ^ (1 - θ)` whenever `0 ≤ θ < 1 / 2`
(demonstrating necessity of the lower order-ratio threshold `j / k ≤ θ`). -/
theorem exists_gagliardoNirenberg_fixedSupport_oscillation_counterexample
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (C : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ tsupport u ⊆ Metric.closedBall (0 : ℝ) 2 ∧
      C * (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ^ θ *
          (eLpNorm u 2 volume).toReal ^ (1 - θ) <
        (eLpNorm (iteratedFDeriv ℝ 1 u) ⊤ volume).toReal := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hχ_cd : ContDiff ℝ 2 (χ : ℝ → ℝ) := χ.contDiff
  have hχ_cs : HasCompactSupport (χ : ℝ → ℝ) := χ.hasCompactSupport
  set A₀ : ℝ := (eLpNorm (χ : ℝ → ℝ) 2 volume).toReal
  set B₀ : ℝ := (eLpNorm (iteratedFDeriv ℝ 0 (χ : ℝ → ℝ)) ⊤ volume).toReal
  set B₁ : ℝ := (eLpNorm (iteratedFDeriv ℝ 1 (χ : ℝ → ℝ)) ⊤ volume).toReal
  set B₂ : ℝ := (eLpNorm (iteratedFDeriv ℝ 2 (χ : ℝ → ℝ)) ⊤ volume).toReal
  set M_tot : ℝ := B₀ + 2 * B₁ + B₂ + 1
  have hM_pos : 0 < M_tot := by
    have h0 : 0 ≤ B₀ := ENNReal.toReal_nonneg
    have h1 : 0 ≤ B₁ := ENNReal.toReal_nonneg
    have h2 : 0 ≤ B₂ := ENNReal.toReal_nonneg
    dsimp [M_tot]; linarith
  set K : ℝ := M_tot ^ θ * (A₀ + 1) ^ (1 - θ)
  have hK_pos : 0 < K := by have : 0 ≤ A₀ := ENNReal.toReal_nonneg; dsimp [K]; positivity
  set α : ℝ := 1 - 2 * θ
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα_pos).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N, hN⟩ := (hlim.eventually_gt_atTop (max C 0 * K)).exists
  let n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos N
  let g : ℝ → ℝ := fun x ↦ Real.sin ((n : ℝ) • x)
  have hg_cd : ContDiff ℝ 2 g :=
    (Real.contDiff_sin.of_le le_top).comp (contDiff_id.const_smul (n : ℝ))
  let u : ℝ → ℝ := fun x ↦ χ x * Real.sin ((n : ℝ) * x)
  have hu_eq : u = fun x ↦ χ x • g x := rfl
  have hu_cd : ContDiff ℝ 2 u := by rw [hu_eq]; exact hχ_cd.smul hg_cd
  have hu_supp : tsupport u ⊆ Metric.closedBall (0 : ℝ) 2 :=
    (tsupport_mul_subset_left (f := (χ : ℝ → ℝ))
      (g := fun x ↦ Real.sin ((n : ℝ) * x))).trans χ.tsupport_eq.subset
  have hu_cs : HasCompactSupport u := hχ_cs.mul_right
  have hu1_ge : (n : ℝ) ≤ (eLpNorm (iteratedFDeriv ℝ 1 u) ⊤ volume).toReal := by
    have h1_le_2 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
    have hu1_mem : MemLp (iteratedFDeriv ℝ 1 u) ⊤ volume :=
      (hu_cd.continuous_iteratedFDeriv h1_le_2).memLp_of_hasCompactSupport (hu_cs.iteratedFDeriv 1)
    have hev : u =ᶠ[𝓝 (0 : ℝ)] g := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with y hy
      change χ y * Real.sin ((n : ℝ) * y) = Real.sin ((n : ℝ) • y)
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul, smul_eq_mul]
    have h0_norm : ‖iteratedFDeriv ℝ 1 u 0‖ = n := by
      rw [norm_iteratedFDeriv_one, hev.fderiv.eq_of_nhds, ← norm_iteratedFDeriv_one,
        iteratedFDeriv_comp_const_smul (n : ℝ) (Real.contDiff_sin.of_le le_top)]
      simp only [pow_one, smul_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn_pos.le,
        norm_iteratedFDeriv_one, norm_fderiv_sin_zero, mul_one]
    rw [← h0_norm]
    exact norm_le_toReal_eLpNorm_top_of_continuous
      (hu_cd.continuous_iteratedFDeriv h1_le_2) hu1_mem 0
  have hu0_le : (eLpNorm u 2 volume).toReal ≤ A₀ + 1 := by
    have hχ_mem2 : MemLp (χ : ℝ → ℝ) 2 volume := hχ_cd.continuous.memLp_of_hasCompactSupport hχ_cs
    have hle_enn : eLpNorm u 2 volume ≤ eLpNorm (χ : ℝ → ℝ) 2 volume := by
      refine eLpNorm_mono_ae hu_cd.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      change ‖χ x * Real.sin ((n : ℝ) * x)‖ ≤ ‖χ x‖
      rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
    linarith [ENNReal.toReal_mono hχ_mem2.eLpNorm_ne_top hle_enn]
  have hu2_le : (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ≤ M_tot * (n : ℝ) ^ 2 := by
    have hχi : ∀ i : ℕ, (i : WithTop ℕ∞) ≤ 2 → ∀ x : ℝ,
        ‖iteratedFDeriv ℝ i (χ : ℝ → ℝ) x‖ ≤
          (eLpNorm (iteratedFDeriv ℝ i (χ : ℝ → ℝ)) ⊤ volume).toReal :=
      fun i hi x ↦ norm_le_toReal_eLpNorm_top_of_continuous (hχ_cd.continuous_iteratedFDeriv hi)
        ((hχ_cd.continuous_iteratedFDeriv hi).memLp_of_hasCompactSupport
          (hχ_cs.iteratedFDeriv i)) x
    have hgi : ∀ j ≤ 2, ∀ x : ℝ, ‖iteratedFDeriv ℝ j g x‖ ≤ (n : ℝ) ^ 2 := by
      intro j hj x
      rw [iteratedFDeriv_comp_const_smul (n : ℝ) (Real.contDiff_sin.of_le le_top), norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn_pos.le j)]
      calc (n : ℝ) ^ j * ‖iteratedFDeriv ℝ j Real.sin ((n : ℝ) • x)‖
          ≤ (n : ℝ) ^ j * 1 := mul_le_mul_of_nonneg_left
            (norm_iteratedFDeriv_sin_le_one j _) (pow_nonneg hn_pos.le j)
        _ = (n : ℝ) ^ j := mul_one _
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_right₀ hn_ge_one hj
    have hpt_u2 : ∀ x : ℝ, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_tot * (n : ℝ) ^ 2 := by
      intro x
      have hleib := norm_iteratedFDeriv_smul_le hχ_cd hg_cd x (n := 2) le_rfl
      rw [← hu_eq] at hleib
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
        Nat.cast_ofNat, one_mul, Nat.sub_zero] at hleib
      have h0 := mul_le_mul (hχi 0 (by norm_num) x) (hgi 2 le_rfl x) (norm_nonneg _)
        ENNReal.toReal_nonneg
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hχi 1 (by norm_num) x) zero_le_two)
        (hgi 1 (by omega) x) (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul (hχi 2 le_rfl x) (hgi 0 (by omega) x) (norm_nonneg _)
        ENNReal.toReal_nonneg
      have htot : (B₀ + 2 * B₁ + B₂) * (n : ℝ) ^ 2 ≤ M_tot * (n : ℝ) ^ 2 := by
        dsimp [M_tot]; nlinarith [sq_nonneg (n : ℝ)]
      linarith
    have hmeas2 : AEStronglyMeasurable (iteratedFDeriv ℝ 2 u) volume :=
      (hu_cd.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
    have hel : eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume ≤
        ENNReal.ofReal (M_tot * (n : ℝ) ^ 2) := by
      rw [eLpNorm_exponent_top hmeas2]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hpt_u2)
    have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hel
    rwa [ENNReal.toReal_ofReal (by positivity)] at hfin
  refine ⟨u, hu_cd, hu_supp, ?_⟩
  have hr1 : (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ^ θ ≤ (M_tot * (n : ℝ) ^ 2) ^ θ :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hu2_le hθ0
  have hr2 : (eLpNorm u 2 volume).toReal ^ (1 - θ) ≤ (A₀ + 1) ^ (1 - θ) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hu0_le (by linarith)
  have hprod : (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ^ θ *
      (eLpNorm u 2 volume).toReal ^ (1 - θ) ≤ K * (n : ℝ) ^ (2 * θ) := by
    calc _ ≤ (M_tot * (n : ℝ) ^ 2) ^ θ * (A₀ + 1) ^ (1 - θ) :=
          mul_le_mul hr1 hr2 (by positivity) (by positivity)
      _ = M_tot ^ θ * ((n : ℝ) ^ 2) ^ θ * (A₀ + 1) ^ (1 - θ) := by
          rw [Real.mul_rpow hM_pos.le (sq_nonneg _)]
      _ = K * (n : ℝ) ^ (2 * θ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]
          dsimp [K]; ring
  have hn_cast : ((N : ℝ) + 1) = (n : ℝ) := by dsimp [n]; push_cast; ring
  rw [hn_cast] at hN
  have hlhs_lt : C * (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ^ θ *
      (eLpNorm u 2 volume).toReal ^ (1 - θ) < (n : ℝ) := by
    have hpos_pow : 0 < (n : ℝ) ^ (2 * θ) := Real.rpow_pos_of_pos hn_pos _
    calc C * (eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ^ θ *
            (eLpNorm u 2 volume).toReal ^ (1 - θ)
        ≤ max C 0 * ((eLpNorm (iteratedFDeriv ℝ 2 u) ⊤ volume).toReal ^ θ *
            (eLpNorm u 2 volume).toReal ^ (1 - θ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
      _ ≤ max C 0 * (K * (n : ℝ) ^ (2 * θ)) :=
          mul_le_mul_of_nonneg_left hprod (le_max_right C 0)
      _ = max C 0 * K * (n : ℝ) ^ (2 * θ) := by ring
      _ < (n : ℝ) ^ α * (n : ℝ) ^ (2 * θ) := mul_lt_mul_of_pos_right hN hpos_pow
      _ = (n : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; dsimp [α]; ring
      _ = (n : ℝ) := Real.rpow_one _
  exact hlhs_lt.trans_le hu1_ge

end ScalingAndSharpness

end MeasureTheory
