module

public import PaperLib.Probability.Diffusion.MalaDiscrepancy
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Kernel.Invariance

import PaperLib.Probability.Diffusion.GaussianMollification
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Stationarity of Overdamped and Preconditioned Langevin Diffusions for Gibbs Measures

This module develops Boltzmann--Gibbs probability measures on $\mathbb{R}^d$ for smooth
strongly convex potentials, stationarity of the unit-time overdamped Langevin transition kernel
and its positive-definite linear preconditionings via Gaussian mollification, and a zero-volatility
non-invariance witness under standard Lean axioms.

## References

* Austin Brown, Jeffrey S. Rosenthal, *Weak convergence of adaptive Markov chain Monte Carlo*,
  arXiv:2406.00820 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology InnerProductSpace RealInnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

private abbrev ESp (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma continuous_of_hasGradientAt {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) : Continuous U :=
  continuous_iff_continuousAt.mpr fun x ↦ (hgrad x).continuousAt

private lemma norm_lipschitz_le {d : ℕ} {g : ESp d → ESp d} {K : ℝ≥0} (hg : LipschitzWith K g)
    (x : ESp d) : ‖g x‖ ≤ ‖g 0‖ + (K : ℝ) * ‖x‖ := by
  have := norm_add_le (g 0) (g x - g 0); rw [add_sub_cancel] at this
  linarith [show ‖g x - g 0‖ ≤ (K : ℝ) * ‖x‖ by simpa [dist_eq_norm] using hg.dist_le_mul x 0]

private lemma norm_lip_sq_le {d : ℕ} {g : ESp d → ESp d} {K : ℝ≥0} (hg : LipschitzWith K g)
    (x : ESp d) : ‖g x‖ ^ 2 ≤ 2 * ‖g 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * ‖x‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_lipschitz_le hg x) 2
  nlinarith [sq_nonneg (‖g 0‖ - (K : ℝ) * ‖x‖)]

private lemma norm_add_sq_le_gs {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma integrable_of_abs_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ}
    (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ) (hb : ∀ x, |f x| ≤ g x) : Integrable f μ
    := hg.mono' hf (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hb x))

private lemma integrable_of_nonneg_lintegral {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] {μ : Measure E} {f : E → ℝ} (hc : Continuous f) (hnn : ∀ x, 0 ≤ f x) (hlt : (∫⁻
    x, ENNReal.ofReal (f x) ∂μ) < ⊤) : Integrable f μ := ⟨hc.aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr (by simpa [Real.eNorm_eq_ofReal (hnn _)] using hlt)⟩

private lemma poly_cube_dom {r : ℝ} (hr : 0 ≤ r) :
    r ≤ 1 + r ^ 3 ∧ r ^ 2 ≤ 1 + r ^ 3 ∧ (1 + r) ^ 3 ≤ 4 * (1 + r ^ 3) := by
  have := mul_nonneg (sq_nonneg (r - 1)) (by linarith : 0 ≤ r + 1)
  exact ⟨by nlinarith [sq_nonneg r], by nlinarith, by nlinarith [sq_nonneg r]⟩

/-! ### 1. Boltzmann--Gibbs density, partition function, and arbitrary-order moments -/

section GibbsMeasure

/-- Unnormalized Boltzmann--Gibbs weight $\exp(-U(x)) \in [0, \infty]$ on $\mathbb{R}^d$. -/
@[expose] noncomputable def gibbsBoltzmannWeight {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-U x))

/-- Definitional expansion of `ProbabilityTheory.gibbsBoltzmannWeight`. -/
lemma gibbsBoltzmannWeight_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsBoltzmannWeight U = fun x ↦ ENNReal.ofReal (Real.exp (-U x)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gibbsBoltzmannWeight`. -/
@[simp, grind =] lemma gibbsBoltzmannWeight_apply {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (x :
    EuclideanSpace ℝ (Fin d)) : gibbsBoltzmannWeight U x = ENNReal.ofReal (Real.exp (-U x)) := rfl

/-- Borel measurability of `ProbabilityTheory.gibbsBoltzmannWeight U` for measurable $U$. -/
lemma measurable_gibbsBoltzmannWeight {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : Measurable U) : Measurable (gibbsBoltzmannWeight U) := by
  rw [gibbsBoltzmannWeight_def]; fun_prop

/-- Boltzmann--Gibbs partition function $Z_U = \int_{\mathbb{R}^d} e^{-U(x)}\,\mathrm{d}x$. -/
@[expose] noncomputable def gibbsPartitionFunction {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ≥0∞ := ∫⁻ x, gibbsBoltzmannWeight U x ∂volume

/-- Definitional expansion of `ProbabilityTheory.gibbsPartitionFunction`. -/
lemma gibbsPartitionFunction_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsPartitionFunction U = ∫⁻ x, gibbsBoltzmannWeight U x ∂volume := rfl

/-- Normalized Boltzmann--Gibbs measure $\pi_U = Z_U^{-1} e^{-U(x)}\,\mathrm{d}x$. -/
@[expose] noncomputable def gibbsMeasure {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (gibbsPartitionFunction U)⁻¹ • volume.withDensity (gibbsBoltzmannWeight U)

/-- Definitional expansion of `ProbabilityTheory.gibbsMeasure`. -/
lemma gibbsMeasure_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsMeasure U = (gibbsPartitionFunction U)⁻¹ • volume.withDensity (gibbsBoltzmannWeight U) :=
      rfl

/-- Strict positivity $0 < Z_U$ of the Gibbs partition function for differentiable $U$. -/
theorem gibbsPartitionFunction_pos {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) : 0 < gibbsPartitionFunction U := by
  rw [gibbsPartitionFunction_def, lintegral_pos_iff_support (measurable_gibbsBoltzmannWeight
    (continuous_of_hasGradientAt hgrad).measurable),
      show Function.support (gibbsBoltzmannWeight U) =
      Set.univ from by ext x; simp [Real.exp_pos]]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

private lemma quadratic_lower_bound_of_strongConvex {d : ℕ} {U : ESp d → ℝ}
    {gradU : ESp d → ESp d} {α : ℝ} (hα : 0 < α)
    (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U y) (y : ESp d) :
    (U 0 - ‖gradU 0‖ ^ 2 / α) + (α / 4) * ‖y‖ ^ 2 ≤ U y := by
  have h0 := hconv 0 y; rw [sub_zero] at h0
  have hcs := real_inner_le_norm (-gradU 0) y; rw [inner_neg_left, norm_neg] at hcs
  have hid : (α / 4) * ‖y‖ ^ 2 - ‖gradU 0‖ * ‖y‖ + ‖gradU 0‖ ^ 2 / α =
      ((α / 2) * ‖y‖ - ‖gradU 0‖) ^ 2 / α := by field_simp [hα.ne']; ring
  linarith [show 0 ≤ ((α / 2) * ‖y‖ - ‖gradU 0‖) ^ 2 / α by positivity]

private lemma lintegral_exp_neg_mul_norm_sq_lt_top (d : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ y : ESp d, ENNReal.ofReal (Real.exp (-a * ‖y‖ ^ 2)) ∂volume) < ⊤ := by
  let h := 1 / (4 * a); let C := (4 * Real.pi * h) ^ ((d : ℝ) / 2)
  have h1 : (∫⁻ y, ENNReal.ofReal (ulaDensity d 0 h 0 y) ∂volume) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ,
      ← eulerMaruyamaUlaKernel_eq_withDensity (gradU :=
        0) measurable_const (by positivity) 0, measure_univ]
  have hC (y : ESp d) : Real.exp (-a * ‖y‖ ^ 2) = C * ulaDensity d 0 h 0 y := by
    rw [ulaDensity_def]; dsimp [C]; rw [smul_zero, sub_zero, add_zero, show -‖y‖ ^ 2 / (4 * h) =
      -a * ‖y‖ ^ 2 by dsimp [h]; field_simp, ← mul_assoc, ← Real.rpow_add (by positivity),
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  simp_rw [hC, ENNReal.ofReal_mul (by dsimp [C]; positivity : 0 ≤ C),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one, ENNReal.ofReal_lt_top]

private lemma integrable_exp_neg_mul_norm_sq (d : ℕ) {a : ℝ} (ha : 0 < a) : Integrable (fun y :
    ESp d ↦ Real.exp (-a * ‖y‖ ^ 2)) volume := integrable_of_nonneg_lintegral (by fun_prop) (fun _
    ↦ Real.exp_nonneg _) (lintegral_exp_neg_mul_norm_sq_lt_top d ha)

private lemma norm_pow_mul_exp_neg_le {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (p : ℕ) :
    r ^ p * Real.exp (-(2 * a) * r ^ 2) ≤
      (1 + ((p + 1 : ℕ) / a) ^ (p + 1)) * Real.exp (-a * r ^ 2) := by
  let u := (a / ((p + 1 : ℕ) : ℝ)) * r ^ 2
  have hu : u ^ (p + 1) ≤ Real.exp (a * r ^ 2) :=
    ((pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u]) _).trans_eq
      (exp_natCast_mul _ u).symm).trans_eq
      (by congr 1; dsimp [u]; field_simp [Nat.cast_add_one_ne_zero p])
  have hrp : r ^ p ≤ 1 + (r ^ 2) ^ (p + 1) := by
    rcases le_total r 1 with h1 | h1
    · linarith [pow_le_one₀ hr h1 (n := p), pow_nonneg (sq_nonneg r) (p + 1)]
    · rw [← pow_mul]; exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ h1 (by omega))
  have hr2 : (r ^ 2) ^ (p + 1) ≤ (((p + 1 : ℕ) : ℝ) / a) ^ (p + 1) * Real.exp (a * r ^ 2) :=
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq'
      (by rw [← mul_pow]; congr 1; dsimp [u]; field_simp [ha.ne', Nat.cast_add_one_ne_zero p])
  have h1e := Real.one_le_exp (by positivity : 0 ≤ a * r ^ 2)
  exact (mul_le_mul_of_nonneg_right (by nlinarith : r ^ p ≤ (1 + ((p + 1 : ℕ) / a) ^ (p + 1)) *
    Real.exp (a * r ^ 2)) (Real.exp_nonneg _)).trans_eq
    (by rw [mul_assoc, ← Real.exp_add, show a * r ^ 2 + -(2 * a) * r ^ 2 = -a * r ^ 2 by ring])

private lemma lintegral_boltzmann_mul_pow_lt_top {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d}
    {α : ℝ} (hα : 0 < α) (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U y)
    (p : ℕ) : (∫⁻ y, gibbsBoltzmannWeight U y * ENNReal.ofReal (‖y‖ ^ p) ∂volume) < ⊤ := by
  let c₀ := U 0 - ‖gradU 0‖ ^ 2 / α
  let C_p := Real.exp (-c₀) * (1 + ((p + 1 : ℕ) / (α / 8)) ^ (p + 1))
  refine (lintegral_mono (g := fun y : ESp d ↦ ENNReal.ofReal C_p * ENNReal.ofReal (Real.exp
      (-(α / 8) * ‖y‖ ^ 2))) fun y ↦ ?_).trans_lt ((lintegral_const_mul' (ENNReal.ofReal C_p) _
    ENNReal.ofReal_ne_top).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_exp_neg_mul_norm_sq_lt_top d (by positivity : 0 < α / 8))))
  dsimp only; rw [gibbsBoltzmannWeight_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (by dsimp [C_p]; positivity)]
  have hexp : Real.exp (-U y) ≤ Real.exp (-c₀) * Real.exp (-(2 * (α / 8)) * ‖y‖ ^ 2) :=
    (Real.exp_le_exp.mpr
      (by linarith [quadratic_lower_bound_of_strongConvex hα hconv y])).trans_eq
      (Real.exp_add _ _)
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hexp (pow_nonneg (norm_nonneg y)
    p)).trans ((le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (norm_pow_mul_exp_neg_le
    (norm_nonneg y) (by positivity : 0 < α / 8) p) (Real.exp_nonneg (-c₀))).trans_eq
    (by dsimp [C_p]; ring))))

/-- Finiteness $Z_U < \infty$ of the Gibbs partition function for $\alpha$-strongly convex $U$. -/
theorem gibbsPartitionFunction_ne_top {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α : ℝ} (hα : 0 < α)
    (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U y) :
    gibbsPartitionFunction U ≠ ⊤ := by
  simpa [gibbsPartitionFunction_def] using (lintegral_boltzmann_mul_pow_lt_top hα hconv 0).ne

/-- `ProbabilityTheory.gibbsMeasure U` is a Borel probability measure for strongly convex $U$. -/
theorem isProbabilityMeasure_gibbsMeasure_of_strongConvex {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α : ℝ}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hα : 0 < α)
    (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U y) :
    IsProbabilityMeasure (gibbsMeasure U) := ⟨by
  rw [gibbsMeasure_def, smul_apply, withDensity_apply _ .univ, Measure.restrict_univ, smul_eq_mul,
    ← gibbsPartitionFunction_def]
  exact ENNReal.inv_mul_cancel (gibbsPartitionFunction_pos hgrad).ne'
    (gibbsPartitionFunction_ne_top hα hconv)⟩

/-- Finite moments $\int \|x\|^p\,\mathrm{d}\pi_U(x) < \infty$ ($p \in \mathbb{N}$) for
`ProbabilityTheory.gibbsMeasure U`. -/
theorem lintegral_norm_pow_gibbsMeasure_lt_top {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α : ℝ}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hα : 0 < α)
    (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U y) (p : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂gibbsMeasure U) < ⊤ := by
  rw [gibbsMeasure_def, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gibbsBoltzmannWeight (continuous_of_hasGradientAt hgrad).measurable) (by fun_prop)]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (gibbsPartitionFunction_pos hgrad))
    (lintegral_boltzmann_mul_pow_lt_top hα hconv p)

/-- Finite second moment $\int \|x\|^2\,\mathrm{d}\pi_U(x) < \infty$ for `gibbsMeasure U`. -/
theorem lintegral_norm_sq_gibbsMeasure_lt_top {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {gradU :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α : ℝ} (hgrad : ∀ x, HasGradientAt U
    (gradU x) x) (hα : 0 < α) (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U
    y) : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂gibbsMeasure U) < ⊤ :=
    lintegral_norm_pow_gibbsMeasure_lt_top hgrad hα hconv 2

/-- Integrability of $x \mapsto \|x\|^p$ under `gibbsMeasure U` ($p \in \mathbb{N}$). -/
theorem integrable_norm_pow_gibbsMeasure_of_strongConvex {d : ℕ} {U : EuclideanSpace ℝ (Fin d) →
    ℝ} {gradU :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α : ℝ} (hgrad : ∀ x, HasGradientAt U
    (gradU x) x) (hα : 0 < α) (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U
    y) (p : ℕ) : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) (gibbsMeasure U) :=
    integrable_of_nonneg_lintegral (by fun_prop) (fun x ↦ pow_nonneg (norm_nonneg x) p)
    (lintegral_norm_pow_gibbsMeasure_lt_top hgrad hα hconv p)

/-- Square-integrability of $x \mapsto \|x\|^2$ under `ProbabilityTheory.gibbsMeasure U`. -/
theorem integrable_norm_sq_gibbsMeasure {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {gradU :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α : ℝ} (hgrad : ∀ x, HasGradientAt U
    (gradU x) x) (hα : 0 < α) (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U
    y) : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (gibbsMeasure U) :=
    integrable_norm_pow_gibbsMeasure_of_strongConvex hgrad hα hconv 2

/-- Square-integrability `MemLp id 2 (gibbsMeasure U)` for strongly convex differentiable $U$. -/
theorem memLp_id_gibbsMeasure {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {gradU : EuclideanSpace ℝ
    (Fin d) → EuclideanSpace ℝ (Fin d)} {α : ℝ} (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hα : 0
    < α) (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U y) : MemLp id 2
    (gibbsMeasure U) := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    (integrable_norm_sq_gibbsMeasure hgrad hα hconv)

end GibbsMeasure

/-! ### 2. Stationarity of overdamped Langevin diffusions for Gibbs measures -/

section GibbsStationarity

private lemma potential_taylor_sub_le {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d} {K : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU) (x v : ESp d) :
    |U (x + v) - U x - ⟪gradU x, v⟫_ℝ| ≤ ((K : ℝ) / 2) * ‖v‖ ^ 2 := by
  let g (t : ℝ) : ℝ := ⟪gradU (x + t • v), v⟫_ℝ
  have hgc : Continuous g := (hlip.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hd t : HasDerivAt (fun s ↦ U (x + s • v)) (g t) t := ((hgrad (x + t • v)).hasFDerivAt
    |>.comp_hasDerivAt t (((hasDerivAt_id t).smul_const v).const_add x)).congr_deriv (by simp [g])
  rw [show U (x + v) - U x - ⟪gradU x, v⟫_ℝ = ∫ s in (0 : ℝ)..1, (g s - ⟪gradU x, v⟫_ℝ) by
    rw [intervalIntegral.integral_sub (hgc.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hgc.intervalIntegrable 0 1)]; simp]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one ((hgc.sub continuous_const).abs
      |>.intervalIntegrable 0 1) ((by fun_prop : Continuous fun s : ℝ ↦ s * ((K : ℝ) *
        ‖v‖ ^ 2)).intervalIntegrable 0 1) fun s hs ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_mul_const, integral_id]; norm_num; ring))
  have hdl : ‖gradU (x + s • v) - gradU x‖ ≤ (K : ℝ) * (s * ‖v‖) := by
    simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg hs.1] using hlip.dist_le_mul (x + s • v) x
  dsimp [g]; rw [← inner_sub_left]; exact ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hdl (norm_nonneg v))).trans_eq (by ring)

private lemma abs_potential_sub_le {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d} {K : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU) (x z : ESp d) :
    |U (x - z) - U x| ≤ ‖gradU x‖ * ‖z‖ + ((K : ℝ) / 2) * ‖z‖ ^ 2 := by
  have ht := potential_taylor_sub_le hgrad hlip x (-z)
  rw [← sub_eq_add_neg, inner_neg_right, sub_neg_eq_add, norm_neg] at ht
  have h2 := abs_add_le (U (x - z) - U x + ⟪gradU x, z⟫_ℝ) (-⟪gradU x, z⟫_ℝ)
  rw [add_neg_cancel_right, abs_neg] at h2
  linarith [abs_real_inner_le_norm (gradU x) z, abs_le.mp ht]

private lemma integrable_of_abs_le_one {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Integrable f μ := integrable_of_abs_le (integrable_const 1) hf.aestronglyMeasurable hb

private lemma abs_integral_le_one_of_abs_le_one {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ| ≤ 1 := abs_integral_le_integral_abs.trans
  ((integral_mono (integrable_of_abs_le_one μ hf hb).abs (integrable_const 1) hb).trans_eq
    (by simp [probReal_univ]))

private lemma integrable_integral_kernel_of_abs_le_one {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ] {f : E → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : Integrable (fun x ↦ ∫ y, f y ∂κ x) μ :=
  integrable_of_abs_le (integrable_const 1)
    hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable
    fun x ↦ abs_integral_le_one_of_abs_le_one (κ x) hf hb

private lemma abs_one_sub_malaAccept_le {d : ℕ} (U : ESp d → ℝ) (gradU : ESp d → ESp d)
    (h : ℝ) (x y : ESp d) : |1 - malaAccept U gradU h x y| ≤ 1 := by
  have hp := malaAccept_pos U gradU h x y
  rw [abs_of_nonneg (sub_nonneg.mpr hp.2)]; linarith [hp.1]

private lemma measurable_malaAccept_pair {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d}
    (hU : Measurable U) (hg : Measurable gradU) (h : ℝ) :
    Measurable (Function.uncurry (malaAccept U gradU h)) := by
  simp only [malaAccept_def, malaLogRatio_def]
  exact measurable_const.min (((hU.comp measurable_fst).sub (hU.comp measurable_snd)).add
    (((((measurable_snd.sub measurable_fst).add ((hg.comp measurable_fst).const_smul
      h)).norm.pow_const 2).sub (((measurable_fst.sub measurable_snd).add ((hg.comp
      measurable_snd).const_smul h)).norm.pow_const 2)).div_const (4 * h))).exp

private lemma measurable_one_sub_malaAccept {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d}
    (hU : Measurable U) (hg : Measurable gradU) (h : ℝ) (x : ESp d) :
    Measurable fun y ↦ 1 - malaAccept U gradU h x y := (measurable_const (a := (1 : ℝ))).sub
  ((measurable_malaAccept_pair hU hg h).comp (measurable_const.prodMk measurable_id))

private lemma eq_measure_of_tendsto_unif_bound {d : ℕ} {μs : ℕ → Measure (ESp d)} [∀ n,
    IsProbabilityMeasure (μs n)] {μ₁ μ₂ : Measure (ESp d)} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {E₁ E₂ : ℕ → ℝ} (hE₁ : Tendsto E₁ atTop (𝓝 0)) (hE₂ : Tendsto E₂
    atTop (𝓝 0)) (h₁ : ∀ n (f : ESp d → ℝ), LipschitzWith 1 f → (∀ x, |f x| ≤ 1) → |∫ x, f x ∂μs n
    - ∫ x, f x ∂μ₁| ≤ E₁ n) (h₂ : ∀ n (f : ESp d → ℝ), LipschitzWith 1 f → (∀ x, |f x| ≤ 1) →
      |∫ x, f x ∂μs n - ∫ x, f x ∂μ₂| ≤ E₂ n) : μ₁ = μ₂ := by
  let pm (ν : Measure (ESp d)) [IsProbabilityMeasure ν] : ProbabilityMeasure (ESp d) := ⟨ν, ‹_›⟩
  have ht {μ : Measure (ESp d)} [IsProbabilityMeasure μ] {E : ℕ → ℝ} (hE : Tendsto E atTop (𝓝 0))
      (hbd : ∀ n (f : ESp d → ℝ), LipschitzWith 1 f → (∀ x, |f x| ≤ 1) →
        |∫ x, f x ∂μs n - ∫ x, f x ∂μ| ≤ E n) : Tendsto (fun n ↦ pm (μs n)) atTop (𝓝 (pm μ)) :=
    (TauCeti.tendsto_probabilityMeasure_iff_iSup_abs_integral_sub_integral_boundedLipschitz
      (R := 1) zero_lt_one).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hE) (fun _ ↦ bot_le) fun n ↦ iSup_le fun f ↦
        iSup_le fun hfl ↦ iSup_le fun hfb ↦ ENNReal.ofReal_le_ofReal
          (hbd n f hfl fun x ↦ (Real.norm_eq_abs _).symm.trans_le (hfb x)))
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (ht hE₁ h₁) (ht hE₂ h₂))

private lemma continuous_exp_neg_of_hasGradientAt {d : ℕ} {V : ESp d → ℝ} {gV : ESp d → ESp d}
    (hv : ∀ x, HasGradientAt V (gV x) x) : Continuous (fun x ↦ Real.exp (-V x)) :=
  Real.continuous_exp.comp (continuous_of_hasGradientAt hv).neg

private lemma integrable_exp_neg_potential {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d} {α : ℝ}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hα : 0 < α) (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫
    + (α / 2) * ‖y - x‖ ^ 2 ≤ U y) : Integrable (fun x ↦ Real.exp (-U x)) volume :=
    integrable_of_nonneg_lintegral (continuous_exp_neg_of_hasGradientAt hgrad) (fun _ ↦
    Real.exp_nonneg _) (by simpa [← gibbsBoltzmannWeight_apply, ← gibbsPartitionFunction_def] using
      (gibbsPartitionFunction_ne_top hα hconv).lt_top)

private lemma integrable_exp_neg_mul {d : ℕ} {V : ESp d → ℝ} {gV : ESp d → ESp d} {α : ℝ}
    (hgv : ∀ x, HasGradientAt V (gV x) x) (hα : 0 < α) (hcv : ∀ x y, V x + ⟪gV x, y - x⟫ +
      (α / 2) * ‖y - x‖ ^ 2 ≤ V y) {g : ESp d → ℝ} (hgm : Measurable g) (hgb : ∀ x, |g x| ≤ 1) :
    Integrable (fun y ↦ Real.exp (-V y) * g y) volume :=
  integrable_of_abs_le (integrable_exp_neg_potential hgv hα hcv)
    ((continuous_exp_neg_of_hasGradientAt hgv).measurable.mul hgm).aestronglyMeasurable fun y ↦ by
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]; exact mul_le_of_le_one_right (by positivity)
      (hgb y)

private lemma toReal_gibbsPartitionFunction_pos {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d} {α
    : ℝ} (hg : ∀ x, HasGradientAt U (gradU x) x) (hα : 0 < α) (hc : ∀ x y, U x + ⟪gradU x, y - x⟫
    + (α / 2) * ‖y - x‖ ^ 2 ≤ U y) : 0 < (gibbsPartitionFunction U).toReal := ENNReal.toReal_pos
    (gibbsPartitionFunction_pos hg).ne' (gibbsPartitionFunction_ne_top hα hc)

private lemma integral_exp_neg_potential_eq {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d}
    {α : ℝ} (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hα : 0 < α)
    (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U y) :
    (∫ x, Real.exp (-U x) ∂volume) = (gibbsPartitionFunction U).toReal := by
  rw [gibbsPartitionFunction_def, gibbsBoltzmannWeight_def, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_potential hgrad hα hconv) (Eventually.of_forall fun _ ↦
      Real.exp_nonneg _), ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _)]

private lemma integral_gibbsMeasure_eq {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) (f : ESp d → ℝ) : (∫ x, f x ∂gibbsMeasure U) =
      (gibbsPartitionFunction U).toReal⁻¹ * ∫ x, Real.exp (-U x) * f x ∂volume := by
  rw [gibbsMeasure_def, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul (measurable_gibbsBoltzmannWeight
      (continuous_of_hasGradientAt hgrad).measurable) (Eventually.of_forall fun _ ↦ by
      simp [gibbsBoltzmannWeight_apply]) f]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp [gibbsBoltzmannWeight_apply, Real.exp_nonneg])

private lemma integrable_malaLogRatio_ulaNoise {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d}
    {K : ℝ≥0} (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU)
    {h : ℝ} (hh : 0 < h) (x : ESp d) : Integrable (fun z ↦ |malaLogRatio U gradU h x
      (ulaStep gradU h x z)|) (ulaGaussianNoise d h) := by
  have hUc := continuous_of_hasGradientAt hgrad; have hgc := hlip.continuous
  let A := h * ‖gradU x‖; let c₁ := ‖gradU x‖ + (K : ℝ) / 2; let c₂ := 2 * (1 + h * (K : ℝ)) ^ 2
  let D := 2 * (c₁ + c₂ / (4 * h)) + 1 / (4 * h)
  let C := ‖gradU x‖ + (c₁ + c₂ / (4 * h)) * (2 * A ^ 2) + 2 * A ^ 2 / (4 * h)
  refine integrable_of_abs_le ((integrable_const C).add ((ulaGaussianNoise_moments (d := d)
    hh.le).2.1.const_mul D)) (show Continuous fun z ↦ |malaLogRatio U gradU h x
      (ulaStep gradU h x z)| by simp only [malaLogRatio_def, ulaStep_def]; fun_prop
    ).aestronglyMeasurable fun z ↦ ?_
  let Δ := z - h • gradU x
  have hΔ2 : ‖Δ‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * A ^ 2 := by
    simpa [Δ, A, sub_eq_add_neg, norm_neg, norm_smul, Real.norm_of_nonneg hh.le] using
      norm_add_sq_le_gs z (-(h • gradU x))
  have hU : |U x - U (x + Δ)| ≤ ‖gradU x‖ + c₁ * ‖Δ‖ ^ 2 := by
    have ht := abs_potential_sub_le hgrad hlip x (-Δ)
    rw [sub_neg_eq_add, abs_sub_comm, norm_neg] at ht
    dsimp [c₁]; nlinarith [sq_nonneg (‖Δ‖ - 1), norm_nonneg (gradU x)]
  have hrev : ‖x - (x + Δ) + h • gradU (x + Δ)‖ ^ 2 ≤ c₂ * ‖Δ‖ ^ 2 + 2 * A ^ 2 := by
    rw [show x - (x + Δ) + h • gradU (x + Δ) = (-Δ + h • (gradU (x + Δ) - gradU x)) +
      h • gradU x by rw [smul_sub]; abel]
    have hdl : ‖gradU (x + Δ) - gradU x‖ ≤ (K : ℝ) * ‖Δ‖ := by
      simpa [dist_eq_norm, add_sub_cancel_left] using hlip.dist_le_mul (x + Δ) x
    have h2 : ‖-Δ + h • (gradU (x + Δ) - gradU x)‖ ≤ (1 + h * (K : ℝ)) * ‖Δ‖ :=
      (norm_add_le _ _).trans (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hh.le]; nlinarith)
    dsimp [c₂]; nlinarith [norm_add_sq_le_gs (-Δ + h • (gradU (x + Δ) - gradU x)) (h • gradU x),
      (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (mul_pow _ ‖Δ‖ 2),
      show ‖h • gradU x‖ ^ 2 = A ^ 2 by rw [norm_smul, Real.norm_of_nonneg hh.le]]
  rw [abs_abs, show ulaStep gradU h x z = x + Δ by rw [ulaStep_def]; dsimp [Δ]; abel,
    malaLogRatio_def]; dsimp only; rw [show x + Δ - x + h • gradU x = z by dsimp [Δ]; abel]
  have hs : |‖z‖ ^ 2 - ‖x - (x + Δ) + h • gradU (x + Δ)‖ ^ 2| ≤
      ‖z‖ ^ 2 + (c₂ * ‖Δ‖ ^ 2 + 2 * A ^ 2) := (abs_sub _ _).trans (by
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]; linarith)
  have hdiv := div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 4 * h)
  have hm := mul_le_mul_of_nonneg_left hΔ2 (by dsimp [c₁, c₂]; positivity : 0 ≤ c₁ + c₂ / (4 * h))
  refine (abs_add_le _ _).trans ?_; rw [abs_div, abs_of_pos (by positivity : 0 < 4 * h)]
  dsimp [Pi.add_apply, C, D]; linarith [show (‖z‖ ^ 2 + (c₂ * ‖Δ‖ ^ 2 + 2 * A ^ 2)) / (4 * h) =
    (c₂ / (4 * h)) * ‖Δ‖ ^ 2 + (1 / (4 * h)) * ‖z‖ ^ 2 + 2 * A ^ 2 / (4 * h) by ring]

private lemma ula_one_step_gibbs_discrepancy {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d}
    {K : ℝ≥0} {α : ℝ} (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU)
    (hα : 0 < α) (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U y)
    {h : ℝ} (hh : 0 < h) {g : ESp d → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ 1) :
    |∫ x, (∫ y, g y ∂eulerMaruyamaUlaKernel gradU h x) ∂gibbsMeasure U - ∫ x, g x ∂gibbsMeasure U| ≤
      2 * ∫ x, (∫ y, (1 -
        malaAccept U gradU h x y) ∂eulerMaruyamaUlaKernel gradU h x) ∂gibbsMeasure U := by
  have hUc := continuous_of_hasGradientAt hgrad; have hgm := hlip.continuous.measurable
  let Z := (gibbsPartitionFunction U).toReal
  have hZ := toReal_gibbsPartitionFunction_pos hgrad hα hconv
  let μ2 : Measure (ESp d × ESp d) := volume.prod volume
  let q x y := Real.exp (-U x) * ulaDensity d gradU h x y
  have hq_nn x y : 0 ≤ q x y := mul_nonneg (Real.exp_nonneg _) (ulaDensity_nonneg gradU hh.le x y)
  have hq_c : Continuous (Function.uncurry q) := by
    have := hlip.continuous; simp only [q, ulaDensity_def]; fun_prop
  have hq_int : Integrable (Function.uncurry q) μ2 := integrable_of_nonneg_lintegral hq_c
    (fun p ↦ hq_nn p.1 p.2) <| by
      have hl : (∫⁻ p, ENNReal.ofReal (Function.uncurry q p) ∂μ2) = gibbsPartitionFunction U := by
        rw [lintegral_prod _ (by fun_prop)]; refine lintegral_congr fun x ↦ ?_
        have h1 : (∫⁻ y, ENNReal.ofReal (ulaDensity d gradU h x y) ∂volume) = 1 := by
          rw [← setLIntegral_univ, ← withDensity_apply _ .univ,
            ← eulerMaruyamaUlaKernel_eq_withDensity hgm hh x, measure_univ]
        simp_rw [Function.uncurry, q, ENNReal.ofReal_mul (Real.exp_nonneg _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one, ← gibbsBoltzmannWeight_apply]
      exact hl ▸ (gibbsPartitionFunction_ne_top hα hconv).lt_top
  have hdom {k : ESp d × ESp d → ℝ} (hkm : Measurable k) (hkb : ∀ p, |k p| ≤ 1) :
      Integrable (fun p ↦ q p.1 p.2 * k p) μ2 := integrable_of_abs_le hq_int
    (hq_c.measurable.mul hkm).aestronglyMeasurable fun p ↦ by
      rw [abs_mul, abs_of_nonneg (hq_nn p.1 p.2)]
      exact mul_le_of_le_one_right (hq_nn _ _) (hkb p)
  have hm_acc := measurable_malaAccept_pair hUc.measurable hgm h
  let acc (p : ESp d × ESp d) := malaAccept U gradU h p.1 p.2
  have hR_int := hdom ((measurable_const (a := (1 : ℝ))).sub hm_acc) fun p ↦
    abs_one_sub_malaAccept_le U gradU h p.1 p.2
  have hpair {φ : ESp d × ESp d → ℝ} (hmφ : Measurable φ) (hbφ : ∀ p, |φ p| ≤ 1) :
      Integrable (fun p ↦ q p.1 p.2 * φ p) μ2 ∧ |∫ p, q p.1 p.2 * φ p ∂μ2 -
        ∫ p, q p.1 p.2 * (acc p * φ p) ∂μ2| ≤ ∫ p, q p.1 p.2 * (1 - acc p) ∂μ2 := by
    have hi1 := hdom hmφ hbφ
    have hi2 := hdom (k := fun p ↦ acc p * φ p) (hm_acc.mul hmφ) fun p ↦ by
      have hp := malaAccept_pos U gradU h p.1 p.2; rw [abs_mul, abs_of_nonneg hp.1.le]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans (hbφ p)
    refine ⟨hi1, ?_⟩; rw [← integral_sub hi1 hi2]
    refine abs_integral_le_integral_abs.trans (integral_mono (hi1.sub hi2).abs hR_int fun p ↦ ?_)
    have hnn := mul_nonneg (hq_nn p.1 p.2) (sub_nonneg.mpr (malaAccept_pos U gradU h p.1 p.2).2)
    rw [show q p.1 p.2 * φ p - q p.1 p.2 * (acc p * φ p) = q p.1 p.2 * (1 - acc p) * φ p by ring,
      abs_mul, abs_of_nonneg hnn]; exact mul_le_of_le_one_right hnn (hbφ p)
  obtain ⟨hI₁, hsub1⟩ := hpair (φ := fun p ↦ g p.2) (hg_meas.comp measurable_snd)
    fun p ↦ hg_bdd p.2
  obtain ⟨hI₂, hsub2⟩ := hpair (φ := fun p ↦ g p.1) (hg_meas.comp measurable_fst)
    fun p ↦ hg_bdd p.1
  have hsymm : (∫ p, q p.1 p.2 * (acc p * g p.2) ∂μ2) = ∫ p, q p.1 p.2 * (acc p * g p.1) ∂μ2 :=
    (integral_prod_swap _).symm.trans (integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp [q, acc]; rw [← mul_assoc, mala_detailed_balance U gradU hh p.2 p.1, mul_assoc]))
  have hker (φ : ESp d → ESp d → ℝ) (hi : Integrable (fun p ↦ q p.1 p.2 * φ p.1 p.2) μ2) :
      (∫ x, (∫ y, φ x y ∂eulerMaruyamaUlaKernel gradU h x) ∂gibbsMeasure U) = Z⁻¹ * ∫ p, q p.1 p.2 *
        φ p.1 p.2 ∂μ2 := by
    rw [integral_prod _ hi, integral_gibbsMeasure_eq hgrad]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp_rw [q, mul_assoc, integral_const_mul,
        integral_eulerMaruyamaUlaKernel_eq_integral_ulaDensity hgm hh x])
  rw [hker (fun _ y ↦ g y) hI₁, show ∫ x, g x ∂gibbsMeasure U = Z⁻¹ * ∫ p, q p.1 p.2 * g p.1 ∂μ2
    from (integral_congr_ae (Eventually.of_forall fun x ↦ by simp [integral_const, probReal_univ])
      ).symm.trans (hker (fun x _ ↦ g x) hI₂), ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hZ),
    hker (fun x y ↦ 1 - malaAccept U gradU h x y) hR_int]
  rw [← hsymm, abs_sub_comm] at hsub2
  exact (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (add_le_add hsub1 hsub2))
    (inv_nonneg.mpr hZ.le)).trans_eq (by ring)

private lemma integrable_emState_sq {d N : ℕ} {gradU : ESp d → ESp d} {K : ℝ≥0} (hlip :
    LipschitzWith K gradU) (x₀ : ESp d) (k : ℕ) : Measurable (fun w ↦ emState N gradU x₀ w k) ∧
      Integrable (fun w ↦ ‖emState N gradU x₀ w k‖ ^ 2) (euclideanWienerMeasure d) := by
  let h : ℝ := 1 / (N : ℝ); let W₀ t w := euclideanWienerPath d w t - euclideanWienerPath d w 0
  induction k with
  | zero => exact ⟨measurable_const, by simp [emState_zero]⟩
  | succ k ih =>
    let dW w := euclideanWienerPath d w (emGridTime N (k + 1)) -
      euclideanWienerPath d w (emGridTime N k)
    have hm_inc : Measurable dW := (measurable_euclideanWienerPath d _).sub
      (measurable_euclideanWienerPath d _)
    have hm_succ : Measurable (fun w ↦ emState N gradU x₀ w (k + 1)) := by
      simp_rw [emState_succ, ulaStep_def]
      exact (ih.1.sub ((hlip.continuous.measurable.comp ih.1).const_smul h)).add
        (hm_inc.const_smul (Real.sqrt 2))
    have h_inc_sq : Integrable (fun w ↦ ‖Real.sqrt 2 • dW w‖ ^ 2) (euclideanWienerMeasure d) :=
      integrable_of_abs_le (((integrable_norm_sq_euclideanWienerPath_sub_zero d
        (emGridTime N (k + 1))).const_mul 4).add ((integrable_norm_sq_euclideanWienerPath_sub_zero
        d (emGridTime N k)).const_mul 4)) ((hm_inc.const_smul (Real.sqrt 2)).norm.pow_const
        2).aestronglyMeasurable fun w ↦ by
        rw [abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          mul_pow, Real.sq_sqrt zero_le_two]
        have hsq := norm_add_sq_le_gs (W₀ (emGridTime N (k + 1)) w) (-(W₀ (emGridTime N k) w))
        rw [← sub_eq_add_neg, norm_neg, show W₀ (emGridTime N (k + 1)) w - W₀ (emGridTime N k) w =
          dW w by dsimp [W₀, dW]; abel] at hsq
        dsimp only [Pi.add_apply]; linarith
    refine ⟨hm_succ, integrable_of_abs_le ((ih.2.const_mul (4 + 8 * h ^ 2 * (K : ℝ) ^ 2)).add
      ((integrable_const (8 * h ^ 2 * ‖gradU 0‖ ^ 2)).add (h_inc_sq.const_mul 2)))
      (hm_succ.norm.pow_const 2).aestronglyMeasurable fun w ↦ ?_⟩
    rw [abs_of_nonneg (sq_nonneg _), emState_succ, ulaStep_def]
    have h2 := norm_add_sq_le_gs (emState N gradU x₀ w k) (-(h • gradU (emState N gradU x₀ w k)))
    rw [← sub_eq_add_neg, norm_neg, norm_smul, Real.norm_of_nonneg (by dsimp [h]; positivity),
      mul_pow] at h2
    dsimp only [Pi.add_apply]; nlinarith [norm_add_sq_le_gs (emState N gradU x₀ w k -
      h • gradU (emState N gradU x₀ w k)) (Real.sqrt 2 • dW w),
      norm_lip_sq_le hlip (emState N gradU x₀ w k), sq_nonneg h]

private lemma measurable_odStep {d : ℕ} {b : ESp d → ESp d} {K : ℝ≥0} (hb : LipschitzWith K b)
    (σ : ℝ) (x : ESp d) : Measurable (overdampedLangevinStep b σ x) :=
  (measurable_overdampedLangevinStep hb σ).comp (measurable_const.prodMk measurable_id)

private lemma integrable_overdampedStep_sq {d : ℕ} {b : ESp d → ESp d} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) (x₀ : ESp d) :
    Integrable (fun w ↦ ‖overdampedLangevinStep b σ x₀ w‖ ^ 2) (euclideanWienerMeasure d) := by
  let K' : ℝ := 4 * (K : ℝ) ^ 2; let c₀ := 4 * ‖x₀‖ ^ 2 + 4 * ‖b 0‖ ^ 2
  let W w (t : unitInterval) := euclideanWienerPath d w t - euclideanWienerPath d w 0
  let W2 w (r : ℝ) := ‖W w (clampUnitInterval r)‖ ^ 2
  have hcW : Continuous (Function.uncurry W2) := by dsimp [W2, W]; fun_prop
  have hW_int : Integrable (fun w ↦ ∫ r in (0 : ℝ)..1, W2 w r) (euclideanWienerMeasure d) := by
    simpa [intervalIntegral.integral_of_le zero_le_one] using (integrable_of_nonneg_lintegral
      (μ := (euclideanWienerMeasure d).prod (volume.restrict (Ioc (0 : ℝ) 1))) hcW
      (fun _ ↦ sq_nonneg _) <| by
        rw [lintegral_prod_symm _ hcW.measurable.ennreal_ofReal.aemeasurable]
        refine (lintegral_mono (g := fun _ : ℝ ↦ ENNReal.ofReal d) fun r ↦ ?_).trans_lt (by simp)
        dsimp only [Function.uncurry, W2]
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_euclideanWienerPath_sub_zero
          d _) (Eventually.of_forall fun _ ↦ sq_nonneg _),
          integral_norm_sq_euclideanWienerPath_sub_zero]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Nat.cast_nonneg d)
          (unitInterval.le_one _))).integral_prod_left
  refine integrable_of_abs_le ((integrable_const (c₀ * (1 + K' * Real.exp K'))).add
    (((integrable_norm_sq_euclideanWienerPath_sub_zero d 1).const_mul (4 * σ ^ 2)).add
      (hW_int.const_mul (4 * σ ^ 2 * (K' * Real.exp K'))))) ((measurable_odStep hb σ x₀).norm
      |>.pow_const 2).aestronglyMeasurable fun w ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _), overdampedLangevinStep_apply]
  let X := overdampedLangevinPath b σ x₀ w; let g s := b (X (clampUnitInterval s))
  let u (r : ℝ) := ‖X (clampUnitInterval r)‖ ^ 2
  have hu_cont : Continuous u := by dsimp [u]; fun_prop
  have hu_le r (hr : r ∈ Icc (0 : ℝ) 1) :
      u r ≤ c₀ + 4 * σ ^ 2 * W2 w r + K' * ∫ s in (0 : ℝ)..r, u s := by
    let tr : unitInterval := ⟨r, hr⟩
    have htr : clampUnitInterval r = tr := Subtype.ext (coe_clampUnitInterval_of_mem hr)
    have hbX : Continuous g := hb.continuous.comp (X.continuous.comp continuous_clampUnitInterval)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := volume.restrict
      (Ioc 0 r)) (memLp_const (1 : ℝ)) ((memLp_two_iff_integrable_sq
      hbX.norm.aestronglyMeasurable).mpr ((hbX.norm.pow 2).integrableOn_Ioc))
    simp only [one_mul, one_pow, ← intervalIntegral.integral_of_le hr.1,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hcs
    have hmono : (∫ s in (0 : ℝ)..r, ‖g s‖ ^ 2) ≤ 2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 *
        ∫ s in (0 : ℝ)..r, u s := by
      refine (intervalIntegral.integral_mono_on hr.1 ((hbX.norm.pow 2).intervalIntegrable 0 r)
        ((by fun_prop : Continuous fun s ↦ 2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * u s
          ).intervalIntegrable 0 r) fun s _ ↦ norm_lip_sq_le hb _).trans ?_
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hu_cont.const_mul _).intervalIntegrable 0 r), intervalIntegral.integral_const,
        smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
      nlinarith [hr.2, sq_nonneg ‖b 0‖]
    have hint_b2 : ‖∫ s in (0 : ℝ)..r, g s‖ ^ 2 ≤ 2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 *
        ∫ s in (0 : ℝ)..r, u s := ((pow_le_pow_left₀ (norm_nonneg _)
      (intervalIntegral.norm_integral_le_integral_norm hr.1) 2).trans hcs).trans
      ((mul_le_of_le_one_left (intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ sq_nonneg _)
        hr.2).trans hmono)
    have hsol_eq : X tr = (x₀ + σ • W w tr) + ∫ s in (0 : ℝ)..r, g s := by
      rw [(solvesOverdampedLangevin_overdampedLangevinPath hb σ x₀ w).eq_at tr]
      dsimp [W, g]; abel
    have hsq2 := norm_add_sq_le_gs x₀ (σ • W w tr)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq2
    rw [show u r = ‖X tr‖ ^ 2 by simp [u, htr], hsol_eq, show W2 w r = ‖W w tr‖ ^ 2 by
      dsimp [W2]; rw [htr]]
    dsimp [K', c₀] at *; linarith [norm_add_sq_le_gs (x₀ + σ • W w tr) (∫ s in (0 : ℝ)..r, g s)]
  let I r := ∫ s in (0 : ℝ)..r, u s; let F r := Real.exp (-K' * r) * I r
  have hF' r : HasDerivAt F (Real.exp (-K' * r) * (u r - K' * I r)) r :=
    (((hasDerivAt_id r).const_mul (-K')).exp.mul
      (hu_cont.integral_hasStrictDerivAt 0 r).hasDerivAt).congr_deriv (by dsimp [I]; ring)
  have hFc : Continuous (fun r ↦ Real.exp (-K' * r) * (u r - K' * I r)) := by fun_prop
  have hmono : Real.exp (-K') * I 1 ≤ c₀ + 4 * σ ^ 2 * ∫ s in (0 : ℝ)..1, W2 w s := by
    rw [show Real.exp (-K') * I 1 = F 1 - F 0 by simp [F, I],
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hF' r)
        (hFc.intervalIntegrable 0 1)]
    refine (intervalIntegral.integral_mono_on zero_le_one (hFc.intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun r ↦ c₀ + 4 * σ ^ 2 * W2 w r).intervalIntegrable 0 1)
      fun s hs ↦ (mul_le_mul_of_nonneg_left (by linarith [hu_le s hs]) (Real.exp_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by dsimp [K']; positivity)) hs.1)) (by dsimp [c₀, W2]; positivity)
          ).trans_eq (one_mul _))).trans_eq ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const ((by dsimp [W2, W]; fun_prop :
      Continuous fun s ↦ 4 * σ ^ 2 * W2 w s).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]; simp
  have hI1 : I 1 ≤ Real.exp K' * (c₀ + 4 * σ ^ 2 * ∫ s in (0 : ℝ)..1, W2 w s) :=
    (inv_mul_le_iff₀ (Real.exp_pos K')).mp (by rw [← Real.exp_neg]; exact hmono)
  have hu1 := hu_le 1 ⟨zero_le_one, le_rfl⟩; dsimp [u, W2] at hu1
  rw [show clampUnitInterval (1 : ℝ) = 1 from Subtype.ext (coe_clampUnitInterval_of_mem
    ⟨zero_le_one, le_rfl⟩)] at hu1
  dsimp only [Pi.add_apply]; dsimp [I, W2] at hI1
  nlinarith [show 0 ≤ K' by dsimp [K']; positivity]

private lemma abs_integral_map_sub_le_wiener {d : ℕ} {f : ESp d → ℝ}
    (hfl : LipschitzWith 1 f) (hfb : ∀ x, |f x| ≤ 1)
    {φ₁ φ₂ : (Fin d → C(unitInterval, ℝ)) → ESp d} (hm₁ : Measurable φ₁) (hm₂ : Measurable φ₂)
    {g : (Fin d → C(unitInterval, ℝ)) → ℝ} (hg : Integrable g (euclideanWienerMeasure d))
    (hbd : ∀ w, ‖φ₁ w - φ₂ w‖ ≤ g w) : |(∫ y, f y ∂(euclideanWienerMeasure d).map φ₁) -
      (∫ y, f y ∂(euclideanWienerMeasure d).map φ₂)| ≤ ∫ w, g w ∂euclideanWienerMeasure d := by
  have hf {φ} (hm : Measurable φ) : Integrable (fun w ↦ f (φ w)) (euclideanWienerMeasure d) :=
    integrable_of_abs_le_one _ (hfl.continuous.measurable.comp hm) fun w ↦ hfb (φ w)
  rw [integral_map hm₁.aemeasurable hfl.continuous.aestronglyMeasurable, integral_map
    hm₂.aemeasurable hfl.continuous.aestronglyMeasurable, ← integral_sub (hf hm₁) (hf hm₂)]
  exact abs_integral_le_integral_abs.trans (integral_mono ((hf hm₁).sub (hf hm₂)).abs hg
    fun w ↦ by
      have h1 := hfl.dist_le_mul (φ₁ w) (φ₂ w)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h1; exact h1.trans (hbd w))

private lemma ula_c2_one_step_pt_le {d : ℕ} {U : ESp d → ℝ} {gradU : ESp d → ESp d} {K : ℝ≥0}
    {M₃ : ℝ} (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU)
    (hM₃ : 0 ≤ M₃) (hC2 : ∀ x Δ : ESp d, ∃ g' g'' : ℝ → ℝ, Continuous g'' ∧
      (∀ s, HasDerivAt (fun t ↦ ⟪gradU (x + t • Δ), Δ⟫_ℝ) (g' s) s) ∧
      (∀ s, HasDerivAt g' (g'' s) s) ∧ ∀ s ∈ Icc (0 : ℝ) 1, |g'' s| ≤ M₃ * ‖Δ‖ ^ 3) :
    ∃ C_bd : ℝ, 0 ≤ C_bd ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ x, (∫ y, (1 - malaAccept U gradU h x y)
      ∂eulerMaruyamaUlaKernel gradU h x) ≤ C_bd * (1 + ‖x‖ ^ 3) * (h * Real.sqrt h) := by
  let g2 := 2 * ‖gradU 0‖ ^ 2 + 2 * (K : ℝ) ^ 2; let g3 := 4 * ‖gradU 0‖ ^ 3 + 4 * (K : ℝ) ^ 3
  let C_bd := (M₃ / 3) * (g3 + Real.sqrt (24 * (d : ℝ) ^ 3)) + (K : ℝ) * g2 + (K : ℝ) *
    Real.sqrt (2 * (d : ℝ)) / 2 * (‖gradU 0‖ + (K : ℝ)) + (K : ℝ) ^ 2 / 2 * (g2 + 2 * (d : ℝ))
  refine ⟨C_bd, by dsimp [C_bd, g2, g3]; positivity, fun {h} hh_pos hh_le x ↦ ?_⟩
  set P := 1 + ‖x‖ ^ 3; set H := h * Real.sqrt h; have hH_nn : 0 ≤ H := by positivity
  have hh_sq : h ≤ Real.sqrt h := by
    nlinarith [Real.sqrt_nonneg h, Real.sqrt_le_one.mpr hh_le, Real.mul_self_sqrt hh_pos.le]
  have h2_le : h ^ 2 ≤ H := by rw [sq]; exact mul_le_mul_of_nonneg_left hh_sq hh_pos.le
  have h3_le : h ^ 3 ≤ H := by nlinarith [mul_le_mul hh_le h2_le (by positivity) zero_le_one]
  have hsq3 : Real.sqrt (24 * (d : ℝ) ^ 3 * h ^ 3) = Real.sqrt (24 * (d : ℝ) ^ 3) * H := by
    rw [show 24 * (d : ℝ) ^ 3 * h ^ 3 = (24 * (d : ℝ) ^ 3) * (h ^ 2 * h) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh_pos.le]
  have hm_acc := measurable_one_sub_malaAccept (continuous_of_hasGradientAt hgrad).measurable
    hlip.continuous.measurable h x
  rw [integral_eulerMaruyamaUlaKernel hlip.continuous.measurable h x hm_acc.aestronglyMeasurable]
  have hmono_z := integral_mono (integrable_of_abs_le_one _ (hm_acc.comp (show Continuous
    (ulaStep gradU h x) by simp only [ulaStep_def]; fun_prop).measurable) fun z ↦
    abs_one_sub_malaAccept_le U gradU h x (ulaStep gradU h x z))
    (integrable_malaLogRatio_ulaNoise hgrad hlip hh_pos x) fun z ↦ by
      dsimp only [Function.comp_def]; rw [malaAccept_def]; dsimp only
      rcases le_total 0 (malaLogRatio U gradU h x (ulaStep gradU h x z)) with hr | hr
      · rw [min_eq_left (Real.one_le_exp hr), sub_self]; exact abs_nonneg _
      · rw [min_eq_right (Real.exp_le_one_iff.mpr hr), abs_of_nonpos hr]
        linarith [Real.add_one_le_exp (malaLogRatio U gradU h x (ulaStep gradU h x z))]
  have h0x : (1 : ℝ) ≤ P := by dsimp [P]; linarith [pow_nonneg (norm_nonneg x) 3]
  have hgn := norm_lipschitz_le hlip x; have hc := poly_cube_dom (norm_nonneg x)
  have hg1 : ‖gradU x‖ ≤ (‖gradU 0‖ + (K : ℝ)) * P := by
    nlinarith [norm_nonneg (gradU 0), K.coe_nonneg]
  have hg2 : ‖gradU x‖ ^ 2 ≤ g2 * P := by
    dsimp [g2]; nlinarith [norm_lip_sq_le hlip x, sq_nonneg ‖gradU 0‖, sq_nonneg (K : ℝ)]
  have hg3 : ‖gradU x‖ ^ 3 ≤ g3 * P := by
    have := pow_le_pow_left₀ (norm_nonneg _) hgn 3
    nlinarith [mul_nonneg (sq_nonneg (‖gradU 0‖ - (K : ℝ) * ‖x‖))
      (add_nonneg (norm_nonneg (gradU 0)) (mul_nonneg K.coe_nonneg (norm_nonneg x))),
      pow_nonneg (norm_nonneg (gradU 0)) 3, pow_nonneg K.coe_nonneg 3]
  have hm {a b c : ℝ} (hb : 0 ≤ b) (h1 : a ≤ H) (h2 : b ≤ c * P) : a * b ≤ c * P * H :=
    (mul_le_mul h1 h2 hb (by positivity)).trans_eq (by ring)
  have ht1 : (M₃ / 3) * (h ^ 3 * ‖gradU x‖ ^ 3 + Real.sqrt (24 * (d : ℝ) ^ 3 * h ^ 3)) ≤
      (M₃ / 3 * (g3 + Real.sqrt (24 * (d : ℝ) ^ 3))) * P * H := by
    rw [hsq3]; refine (mul_le_mul_of_nonneg_left (add_le_add (hm (by positivity) h3_le hg3)
      ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hH_nn h0x) (Real.sqrt_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm)) (by positivity : 0 ≤ M₃ / 3)).trans_eq (by ring)
  have ht2 : (K : ℝ) * h ^ 2 * ‖gradU x‖ ^ 2 ≤ ((K : ℝ) * g2) * P * H := by
    nlinarith [mul_le_mul h2_le hg2 (by positivity) hH_nn, K.coe_nonneg]
  have ht3 : (K : ℝ) * h * ‖gradU x‖ * Real.sqrt (2 * (d : ℝ) * h) / 2 ≤
      ((K : ℝ) * Real.sqrt (2 * (d : ℝ)) / 2 * (‖gradU 0‖ + (K : ℝ))) * P * H := by
    rw [Real.sqrt_mul (by positivity) h]; nlinarith [mul_le_mul_of_nonneg_left hg1
      (by positivity : 0 ≤ (K : ℝ) * Real.sqrt (2 * d) / 2 * H)]
  have ht4 : (K : ℝ) ^ 2 * h * (h ^ 2 * ‖gradU x‖ ^ 2 + 2 * (d : ℝ) * h) / 2 ≤
      ((K : ℝ) ^ 2 / 2 * (g2 + 2 * (d : ℝ))) * P * H := by
    nlinarith [mul_le_mul_of_nonneg_left (hm (sq_nonneg _) h3_le hg2) (by positivity :
      0 ≤ (K : ℝ) ^ 2 / 2), mul_le_mul_of_nonneg_left (mul_le_mul h2_le h0x zero_le_one hH_nn)
      (by positivity : 0 ≤ (K : ℝ) ^ 2 * d)]
  exact hmono_z.trans ((malaLogRatio_integral_le hgrad hlip hM₃ hC2 hh_pos x).trans
    ((add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by dsimp [C_bd]; ring)))

private lemma em_sde_one_pt_bound {d : ℕ} {gradU : ESp d → ESp d} {K : ℝ≥0}
    (hlip : LipschitzWith K gradU) : ∃ D₀ D₂ : ℝ, 0 ≤ D₀ ∧ 0 ≤ D₂ ∧ ∀ (N : ℕ) (f : ESp d → ℝ),
      LipschitzWith 1 f → (∀ x, |f x| ≤ 1) → ∀ x₀,
        |∫ y, f y ∂(eulerMaruyamaUlaKernel gradU (1 / ((N + 1 : ℕ) : ℝ)) ^ (N + 1)) x₀ -
          ∫ y, f y ∂overdampedLangevinKernel (-gradU) (Real.sqrt 2) x₀| ≤
          (1 + D₀ + D₂ * ‖x₀‖ ^ 2) * Real.sqrt (1 / ((N + 1 : ℕ) : ℝ)) := by
  let A_sde := Real.exp (3 * (K : ℝ) + (K : ℝ) ^ 2) * ((K : ℝ) * (1 + (K : ℝ)) ^ 2 + (K : ℝ) ^ 2)
  let M₀ := 1 + 6 * (K : ℝ) ^ 2 * Real.exp (6 * (K : ℝ) ^ 2)
  let D₀ := A_sde * (6 * M₀ * (6 * ‖gradU 0‖ ^ 2 + 6 * (d : ℝ)) * (K : ℝ) ^ 2 +
    6 * ‖gradU 0‖ ^ 2 + 6 * (d : ℝ)); let D₂ := A_sde * (6 * M₀ * 3 * (K : ℝ) ^ 2)
  refine ⟨D₀, D₂, by dsimp [D₀, M₀, A_sde]; positivity, by dsimp [D₂, M₀, A_sde]; positivity,
    fun N f hfl hfb x₀ ↦ ?_⟩
  let h : ℝ := 1 / ((N + 1 : ℕ) : ℝ); let μW := euclideanWienerMeasure d
  let X_em w := emState (N + 1) gradU x₀ w (N + 1)
  let X_sde w := overdampedLangevinStep (-gradU) (Real.sqrt 2) x₀ w
  have hem := integrable_emState_sq (N := N + 1) hlip x₀ (N + 1)
  have hm_sde := measurable_odStep hlip.neg (Real.sqrt 2) x₀
  have hdiff_mem : MemLp (fun w ↦ ‖X_em w - X_sde w‖) 2 μW := (memLp_two_iff_integrable_sq
    (hem.1.sub hm_sde).norm.aestronglyMeasurable).mpr (integrable_of_abs_le ((hem.2.const_mul
    2).add ((integrable_overdampedStep_sq hlip.neg (Real.sqrt 2) x₀).const_mul 2))
    ((hem.1.sub hm_sde).norm.pow_const 2).aestronglyMeasurable fun w ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply]; rw [abs_of_nonneg (sq_nonneg _)]
      simpa [X_em, X_sde, sub_eq_add_neg, norm_neg] using norm_add_sq_le_gs (X_em w) (-X_sde w))
  have hmap_bd : |∫ y, f y ∂(eulerMaruyamaUlaKernel gradU h ^ (N + 1)) x₀ -
      ∫ y, f y ∂overdampedLangevinKernel (-gradU) (Real.sqrt 2) x₀| ≤
      ∫ w, ‖X_em w - X_sde w‖ ∂μW := by
    rw [show h = 1 / ((N + 1 : ℕ) : ℝ) from rfl, ← map_emState_euclideanWienerMeasure
      (Nat.succ_pos N) hlip.continuous.measurable x₀ le_rfl, overdampedLangevinKernel_apply
      hlip.neg (Real.sqrt 2) x₀]
    exact abs_integral_map_sub_le_wiener hfl hfb hem.1 hm_sde (hdiff_mem.integrable one_le_two)
      fun _ ↦ le_rfl
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := μW) (memLp_const 1)
    hdiff_mem
  simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul] at hcs
  have hsq_le : (∫ w, ‖X_em w - X_sde w‖ ∂μW) ^ 2 ≤ (D₀ + D₂ * ‖x₀‖ ^ 2) * h := hcs.trans
    ((integral_norm_emState_sub_overdampedLangevinStep_sq_le (Nat.succ_pos N) hlip x₀).trans_eq
      (by dsimp [A_sde, M₀, D₀, D₂, h]; ring))
  have hb₀ : 0 ≤ D₀ + D₂ * ‖x₀‖ ^ 2 := by dsimp [D₀, D₂, M₀, A_sde]; positivity
  have hr1 : Real.sqrt (D₀ + D₂ * ‖x₀‖ ^ 2) ≤ 1 + (D₀ + D₂ * ‖x₀‖ ^ 2) := (Real.sqrt_le_sqrt
    (by nlinarith [sq_nonneg (D₀ + D₂ * ‖x₀‖ ^ 2)])).trans_eq (Real.sqrt_sq (by linarith))
  have hsqrt : (∫ w, ‖X_em w - X_sde w‖ ∂μW) ≤ Real.sqrt (D₀ + D₂ * ‖x₀‖ ^ 2) * Real.sqrt h := by
    rw [← Real.sqrt_mul hb₀, ← Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq_le
  rw [add_assoc]; exact hmap_bd.trans (hsqrt.trans (mul_le_mul_of_nonneg_right hr1 (by positivity)))

/-- Stationarity of the unit-time overdamped Langevin transition kernel for $\pi_U$ under the
additional $C^2$ directional-derivative hypothesis along line segments. -/
theorem invariant_overdampedLangevinKernel_gibbsMeasure_of_smooth_third {d : ℕ} {U :
    EuclideanSpace ℝ (Fin d) → ℝ} {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K
    : ℝ≥0} {α M₃ : ℝ} (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU)
    (hα : 0 < α) (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U y) (hM₃ : 0 ≤
    M₃) (hC2 : ∀ x Δ : EuclideanSpace ℝ (Fin d), ∃ g' g'' : ℝ → ℝ, Continuous g'' ∧ (∀ s,
    HasDerivAt (fun t ↦ ⟪gradU (x + t • Δ), Δ⟫_ℝ) (g' s) s) ∧ (∀ s, HasDerivAt g' (g'' s) s) ∧ ∀ s
    ∈ Icc (0 : ℝ) 1, |g'' s| ≤ M₃ * ‖Δ‖ ^ 3) :
    Kernel.Invariant (overdampedLangevinKernel (-gradU) (Real.sqrt 2)) (gibbsMeasure U) := by
  let instP := isProbabilityMeasure_gibbsMeasure_of_strongConvex hgrad hα hconv
  let κ := overdampedLangevinKernel (-gradU) (Real.sqrt 2); let muPi := gibbsMeasure U
  let h (N : ℕ) : ℝ := 1 / ((N + 1 : ℕ) : ℝ); let κ_ula N :=
    eulerMaruyamaUlaKernel gradU (h N) ^ (N + 1)
  have h_inv_sqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (h N)) atTop (𝓝 0) := by
    simpa [h, Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  rcases ula_c2_one_step_pt_le hgrad hlip hM₃ hC2 with ⟨C_bd, _, hpt_bd⟩
  have hB_ula := ((integrable_const (1 : ℝ)).add
    (integrable_norm_pow_gibbsMeasure_of_strongConvex hgrad hα hconv 3)).const_mul C_bd
  let C_ula := 2 * ∫ x, C_bd * (1 + ‖x‖ ^ 3) ∂muPi
  rcases em_sde_one_pt_bound hlip with ⟨D₀, D₂, -, -, hsde_bd⟩
  have hB_sde := (integrable_const (1 + D₀)).add
    ((integrable_norm_sq_gibbsMeasure hgrad hα hconv).const_mul D₂)
  let C_sde := ∫ x₀, (1 + D₀ + D₂ * ‖x₀‖ ^ 2) ∂muPi
  refine (eq_measure_of_tendsto_unif_bound (μs := fun N ↦ κ_ula N ∘ₘ muPi) (μ₁ := muPi)
    (μ₂ := κ ∘ₘ muPi) (by simpa using h_inv_sqrt.const_mul C_ula)
    (by simpa using h_inv_sqrt.const_mul C_sde) (fun N f hfl hfb ↦ ?_)
    (fun N f hfl hfb ↦ ?_)).symm
  · have hUc := continuous_of_hasGradientAt hgrad; have hgc := hlip.continuous
    rw [Measure.integral_bind (Kernel.aemeasurable _) (integrable_of_abs_le_one _
      hfl.continuous.measurable hfb)]
    have hm_acc x := measurable_one_sub_malaAccept hUc.measurable hgc.measurable (h N) x
    have hLHS : Integrable (fun x ↦ ∫ y, (1 - malaAccept U gradU (h N) x y)
        ∂eulerMaruyamaUlaKernel gradU (h N) x) muPi :=
          integrable_of_abs_le (integrable_const (1 : ℝ)) (by
      rw [show (fun x ↦ ∫ y, (1 -
        malaAccept U gradU (h N) x y) ∂eulerMaruyamaUlaKernel gradU (h N) x) =
          fun x ↦ ∫ z, (1 - malaAccept U gradU (h N) x (ulaStep gradU (h N) x z))
            ∂ulaGaussianNoise d (h N) from funext fun x ↦
          integral_eulerMaruyamaUlaKernel hgc.measurable (h N) x (hm_acc x).aestronglyMeasurable]
      exact ((show Continuous fun p : ESp d × ESp d ↦ 1 - malaAccept U gradU (h N) p.1
        (ulaStep gradU (h N) p.1 p.2) by
          simp only [malaAccept_def, malaLogRatio_def, ulaStep_def]; fun_prop
        ).stronglyMeasurable.integral_prod_right
        (ν := ulaGaussianNoise d (h N))).aestronglyMeasurable) fun x ↦
      abs_integral_le_one_of_abs_le_one _ (hm_acc x) (abs_one_sub_malaAccept_le U gradU (h N) x)
    have hstep g (hgm : Measurable g) (hgb : ∀ x, |g x| ≤
      1) : |∫ x, (∫ y, g y ∂eulerMaruyamaUlaKernel gradU
        (h N) x) ∂muPi - ∫ x, g x ∂muPi| ≤ C_ula * (h N * Real.sqrt (h N)) := by
      refine (ula_one_step_gibbs_discrepancy hgrad hlip hα hconv (by dsimp [h]; positivity) hgm
        hgb).trans ?_
      have := (integral_mono hLHS (hB_ula.mul_const (h N * Real.sqrt (h N))) fun x ↦ hpt_bd
        (by dsimp [h]; positivity) (by
          dsimp [h]; exact (div_le_one (by positivity)).mpr (by exact_mod_cast N.succ_pos))
        x).trans_eq (integral_mul_const _ _)
      dsimp only [Pi.add_apply] at this; dsimp [C_ula, muPi]; linarith
    exact (abs_integral_eulerMaruyamaUlaKernel_pow_sub_integral_le muPi hstep (N +
      1) hfl.continuous.measurable
      hfb).trans_eq (by dsimp [h]; rw [Nat.cast_add, Nat.cast_one]; field_simp)
  · have hg1 := integrable_integral_kernel_of_abs_le_one muPi (κ_ula N)
      hfl.continuous.measurable hfb
    have hg2 := integrable_integral_kernel_of_abs_le_one muPi κ hfl.continuous.measurable hfb
    rw [Measure.integral_bind (Kernel.aemeasurable _) (integrable_of_abs_le_one _
      hfl.continuous.measurable hfb), Measure.integral_bind (Kernel.aemeasurable _)
      (integrable_of_abs_le_one _ hfl.continuous.measurable hfb), ← integral_sub hg1 hg2]
    exact abs_integral_le_integral_abs.trans ((integral_mono (hg1.sub hg2).abs (hB_sde.mul_const
      (Real.sqrt (h N))) fun x₀ ↦ hsde_bd N f hfl hfb x₀).trans_eq (integral_mul_const _ _))

/-- Stationarity of the unit-time overdamped Langevin transition kernel for $\pi_U$ whenever
$\nabla U$ is globally $K$-Lipschitz and $U$ is $\alpha$-strongly convex ($\alpha > 0$). -/
theorem invariant_overdampedLangevinKernel_gibbsMeasure {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} {α : ℝ} (hgrad : ∀ x,
    HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU) (hα : 0 < α) (hconv : ∀ x y, U x +
    ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖ ^ 2 ≤ U y) :
    Kernel.Invariant (overdampedLangevinKernel (-gradU) (Real.sqrt 2)) (gibbsMeasure U) := by
  let ε (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1); have hε_pos m : 0 < ε m := by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let U_m m := gaussianMollifyPotential U (ε m); let g_m m := gaussianMollifyGrad gradU (ε m)
  let π_m m := gibbsMeasure (U_m m); let π₀ := gibbsMeasure U
  have hgrad_m m := hasGradientAt_gaussianMollifyPotential hgrad hlip (ε m)
  have hlip_m m := lipschitzWith_gaussianMollifyGrad hlip (ε m)
  have hconv_m m := strongConvex_gaussianMollifyPotential hgrad hlip hconv (ε m)
  let instP := isProbabilityMeasure_gibbsMeasure_of_strongConvex hgrad hα hconv
  let instPm m := isProbabilityMeasure_gibbsMeasure_of_strongConvex (hgrad_m m) hα (hconv_m m)
  have hinv_m m : (overdampedLangevinKernel (-g_m m) (Real.sqrt 2) ∘ₘ π_m m) = π_m m :=
    let ⟨M₃, hM₃, hC2⟩ := gaussianMollifyGrad_second_directional_deriv_bound hlip (hε_pos m)
    (invariant_overdampedLangevinKernel_gibbsMeasure_of_smooth_third
      (hgrad_m m) (hlip_m m) hα (hconv_m m) hM₃ hC2).def
  let A₀ := ‖gradU 0‖ * Real.sqrt d + (K : ℝ) / 2 * d; let B₀ := ‖gradU 0‖ + (K : ℝ) * Real.sqrt d
  let c_u := U 0 - A₀ - B₀ ^ 2 / α
  let bound (y : ESp d) := Real.exp (-c_u) * Real.exp (-(α / 4) * ‖y‖ ^ 2)
  have hbound_int := (integrable_exp_neg_mul_norm_sq d (by positivity : 0 < α / 4)).const_mul
    (Real.exp (-c_u))
  have hexp_le {V : ESp d → ℝ} {gV : ESp d → ESp d} (hcv : ∀ x y, V x + ⟪gV x, y - x⟫ +
      (α / 2) * ‖y - x‖ ^ 2 ≤ V y) (hV0 : U 0 - A₀ ≤ V 0) (hg0 : ‖gV 0‖ ≤ B₀) y :
      Real.exp (-V y) ≤ bound y := (Real.exp_le_exp.mpr (by
    dsimp [c_u]; linarith [quadratic_lower_bound_of_strongConvex hα hcv y,
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hg0 2) hα.le])).trans_eq
    (Real.exp_add _ _)
  have hexp_pt m y : Real.exp (-U_m m y) ≤ bound y := by
    have h1 : ε m ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h2 : ε m ^ 2 ≤ 1 := by nlinarith [hε_pos m]
    have h0 := (abs_le.mp (abs_gaussianMollifyPotential_sub_le hgrad hlip (hε_pos m).le 0)).1
    have ha := norm_add_le (gradU 0) (g_m m 0 - gradU 0); rw [add_sub_cancel] at ha
    have hg0 : ‖g_m m 0 - gradU 0‖ ≤ (K : ℝ) * Real.sqrt d * ε m :=
      norm_gaussianMollifyGrad_sub_le hlip (hε_pos m).le 0
    exact hexp_le (hconv_m m) (by
      dsimp only [A₀]; linarith [mul_le_of_le_one_right (by positivity :
        0 ≤ ‖gradU 0‖ * Real.sqrt d) h1, mul_le_of_le_one_right (by positivity :
        0 ≤ (K : ℝ) / 2 * (d : ℝ)) h2])
      (by dsimp only [B₀]; linarith [mul_le_of_le_one_right (by positivity :
        0 ≤ (K : ℝ) * Real.sqrt d) h1]) y
  have hexp_U_pt y : Real.exp (-U y) ≤ bound y :=
    have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
    hexp_le hconv (by linarith) (by dsimp only [B₀]; exact le_add_of_nonneg_right (by positivity)) y
  have hexp_lim y : Tendsto (fun m ↦ Real.exp (-U_m m y)) atTop (𝓝 (Real.exp (-U y))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun k ↦ (Real.norm_eq_abs _).trans_le
        (abs_gaussianMollifyPotential_sub_le hgrad hlip (hε_pos k).le y)) (by simpa using
        ((hε_lim.const_mul _).add ((hε_lim.pow 2).const_mul (((K : ℝ) / 2) * (d : ℝ))))))).neg
  let Z := (gibbsPartitionFunction U).toReal; let Z_m m := (gibbsPartitionFunction (U_m m)).toReal
  have hZ := toReal_gibbsPartitionFunction_pos hgrad hα hconv
  have hZ_m m := toReal_gibbsPartitionFunction_pos (hgrad_m m) hα (hconv_m m)
  have hZ_lim : Tendsto Z_m atTop (𝓝 Z) := by
    dsimp [Z]; rw [show Z_m = fun m ↦ ∫ y, Real.exp (-U_m m y) ∂volume from funext fun m ↦
      (integral_exp_neg_potential_eq (hgrad_m m) hα (hconv_m m)).symm,
      ← integral_exp_neg_potential_eq hgrad hα hconv]
    exact tendsto_integral_of_dominated_convergence bound (fun m ↦
      (continuous_exp_neg_of_hasGradientAt (hgrad_m m)).aestronglyMeasurable) hbound_int
      (fun m ↦ Eventually.of_forall fun y ↦ (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le
        (hexp_pt m y)) (Eventually.of_forall hexp_lim)
  have hL1_lim : Tendsto (fun m ↦ ∫ y, |Real.exp (-U_m m y) - Real.exp (-U y)| ∂volume) atTop
      (𝓝 0) := (show (0 : ℝ) = ∫ _ : ESp d, (0 : ℝ) ∂volume by simp) ▸
    tendsto_integral_of_dominated_convergence (fun y ↦ 2 * bound y) (fun m ↦
      ((continuous_exp_neg_of_hasGradientAt (hgrad_m m)).sub
        (continuous_exp_neg_of_hasGradientAt hgrad)).abs.aestronglyMeasurable)
      (hbound_int.const_mul 2) (fun m ↦ Eventually.of_forall fun y ↦ (Real.norm_of_nonneg
        (abs_nonneg _)).trans_le ((abs_sub _ _).trans (by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          linarith [hexp_pt m y, hexp_U_pt y]))) (Eventually.of_forall fun y ↦ by
        simpa using ((hexp_lim y).sub_const (Real.exp (-U y))).abs)
  let D m := Z⁻¹ * |Z - Z_m m| + Z⁻¹ * ∫ y, |Real.exp (-U_m m y) - Real.exp (-U y)| ∂volume
  have hD_lim : Tendsto D atTop (𝓝 0) := by simpa [D] using
    (((tendsto_const_nhds (x := Z)).sub hZ_lim).abs.const_mul Z⁻¹).add (hL1_lim.const_mul Z⁻¹)
  have hD_unif m (g : ESp d → ℝ) (hgm : Measurable g) (hgb : ∀ x, |g x| ≤ 1) :
      |∫ x, g x ∂π_m m - ∫ x, g x ∂π₀| ≤ D m := by
    have hi_bd := abs_integral_le_one_of_abs_le_one (π_m m) hgm hgb
    rw [integral_gibbsMeasure_eq (hgrad_m m)] at hi_bd ⊢; rw [integral_gibbsMeasure_eq hgrad]
    have hi_m := integrable_exp_neg_mul (hgrad_m m) hα (hconv_m m) hgm hgb
    have hi_0 := integrable_exp_neg_mul hgrad hα hconv hgm hgb
    rw [show (Z_m m)⁻¹ * (∫ y, Real.exp (-U_m m y) * g y ∂volume) - Z⁻¹ * (∫ y, Real.exp (-U y) *
        g y ∂volume) = Z⁻¹ * ((Z - Z_m m) * ((Z_m m)⁻¹ * ∫ y, Real.exp (-U_m m y) * g y ∂volume)
        + ∫ y, (Real.exp (-U_m m y) * g y - Real.exp (-U y) * g y) ∂volume) by
      rw [integral_sub hi_m hi_0]; dsimp only [Z, Z_m, U_m]
      field_simp [(hZ_m m).ne', hZ.ne']; ring,
      abs_mul, abs_of_pos (inv_pos.mpr hZ)]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) hi_bd)) (abs_integral_le_integral_abs.trans
      (integral_mono (hi_m.sub hi_0).abs ((integrable_exp_neg_potential (hgrad_m m) hα
        (hconv_m m)).sub (integrable_exp_neg_potential hgrad hα hconv)).abs fun y ↦ by
        dsimp only [Pi.sub_apply]; rw [← sub_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hgb y))))) (inv_nonneg.mpr hZ.le)).trans_eq
      (by dsimp only [D, Z, U_m]; simp only [Pi.sub_apply]; ring)
  let κ_0 := overdampedLangevinKernel (-gradU) (Real.sqrt 2)
  let κ_m m := overdampedLangevinKernel (-g_m m) (Real.sqrt 2)
  refine (eq_measure_of_tendsto_unif_bound (μs := π_m) (μ₁ := π₀) (μ₂ := κ_0 ∘ₘ π₀) hD_lim
    (by simpa using (((hε_lim.const_mul ((K : ℝ) * Real.sqrt d)).const_mul
      (Real.exp (K : ℝ))).add hD_lim))
    (fun m f hfl hfb ↦ hD_unif m f hfl.continuous.measurable hfb) (fun m f hfl hfb ↦ ?_)).symm
  let G x := ∫ y, f y ∂κ_0 x; let B_m := Real.exp (K : ℝ) * ((K : ℝ) * Real.sqrt d * ε m)
  have hm := hfl.continuous.measurable; have hGm : Measurable G :=
    hm.stronglyMeasurable.integral_kernel.measurable
  have hGb x : |G x| ≤ 1 := abs_integral_le_one_of_abs_le_one _ hm hfb
  have hGm_int := integrable_integral_kernel_of_abs_le_one (π_m m) (κ_m m) hm hfb
  rw [(congrArg (fun ν : Measure (ESp d) ↦ ∫ y, f y ∂ν) (hinv_m m).symm).trans
    (Measure.integral_bind (Kernel.aemeasurable _) (integrable_of_abs_le_one _ hm hfb)),
    show ∫ y, f y ∂(κ_0 ∘ₘ π₀) = ∫ x, G x ∂π₀ from
      Measure.integral_bind (Kernel.aemeasurable _) (integrable_of_abs_le_one _ hm hfb)]
  refine (abs_sub_le _ (∫ x, G x ∂π_m m) _).trans (add_le_add ?_ (hD_unif m G hGm hGb))
  rw [← integral_sub hGm_int (integrable_of_abs_le_one (π_m m) hGm hGb)]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hGm_int.sub
    (integrable_of_abs_le_one _ hGm hGb)).abs (integrable_const B_m) fun x ↦ by
    dsimp only [Pi.sub_apply, G, κ_0, κ_m]
    rw [overdampedLangevinKernel_apply (hlip_m m).neg _ x, overdampedLangevinKernel_apply
      hlip.neg _ x]
    exact (abs_integral_map_sub_le_wiener hfl hfb (measurable_odStep (hlip_m m).neg _ x)
      (measurable_odStep hlip.neg _ x) (integrable_const B_m) fun w ↦
      (norm_overdampedLangevinPath_drift_sub_le (hlip_m m).neg hlip.neg
        (C₀ := (K : ℝ) * Real.sqrt d * ε m) (C₁ := 0) le_rfl (fun z ↦ by
          rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev, zero_mul, add_zero]
          exact norm_gaussianMollifyGrad_sub_le hlip (hε_pos m).le z) (Real.sqrt 2) x w 1
        ).trans_eq (by simp [B_m])).trans_eq (by simp [probReal_univ])).trans_eq
    (by simp [B_m, probReal_univ]))

end GibbsStationarity

/-! ### 3. Preconditioned Langevin stationarity and zero-volatility counterexample -/

section Preconditioning

/-- Preconditioned Langevin drift $b_M(z) = -M \nabla U(M z)$ on $\mathbb{R}^d$. -/
@[expose] noncomputable def preconditionedLangevinDrift {d : ℕ} (gradU : EuclideanSpace ℝ (Fin d)
    → EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := -M.toEuclideanLin (gradU (M.toEuclideanLin z))

/-- Definitional expansion of `ProbabilityTheory.preconditionedLangevinDrift`. -/
lemma preconditionedLangevinDrift_def {d : ℕ} (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ
    (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) : preconditionedLangevinDrift gradU M = fun z ↦
    -M.toEuclideanLin (gradU (M.toEuclideanLin z)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.preconditionedLangevinDrift`. -/
@[simp, grind =] lemma preconditionedLangevinDrift_apply {d : ℕ} (gradU : EuclideanSpace ℝ (Fin d)
    → EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    preconditionedLangevinDrift gradU M z = -M.toEuclideanLin (gradU (M.toEuclideanLin z)) := rfl

private lemma measurable_matLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (M.toEuclideanLin : ESp d → ESp d) :=
  (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin).measurable

private noncomputable def posDefCLE {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) : ESp d
    ≃L[ℝ] ESp d := (LinearEquiv.ofLinearMap M.toEuclideanLin M⁻¹.toEuclideanLin
    (by change Matrix.toLpLin 2 2 M ∘ₗ Matrix.toLpLin 2 2 M⁻¹ = _
        rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit,
          Matrix.toLpLin_one])
    (by change Matrix.toLpLin 2 2 M⁻¹ ∘ₗ Matrix.toLpLin 2 2 M = _
        rw [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul M hM.det_pos.ne'.isUnit,
          Matrix.toLpLin_one])).toContinuousLinearEquiv

/-- Unit-time preconditioned overdamped Langevin transition kernel for a positive-definite
preconditioning matrix $M$, conjugated by $z \mapsto M z$ (defaulting to `Kernel.id`). -/
@[expose] noncomputable def preconditionedLangevinKernel {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if M.PosDef then ((overdampedLangevinKernel (preconditionedLangevinDrift gradU M)
    (Real.sqrt 2)).comap M⁻¹.toEuclideanLin (LinearMap.continuous_of_finiteDimensional
    M⁻¹.toEuclideanLin).measurable).map M.toEuclideanLin else Kernel.id

/-- Definitional expansion of `ProbabilityTheory.preconditionedLangevinKernel`. -/
lemma preconditionedLangevinKernel_def {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) :
    preconditionedLangevinKernel gradU M = by
      classical
      exact if M.PosDef then ((overdampedLangevinKernel (preconditionedLangevinDrift gradU M)
        (Real.sqrt 2)).comap M⁻¹.toEuclideanLin (LinearMap.continuous_of_finiteDimensional
        M⁻¹.toEuclideanLin).measurable).map M.toEuclideanLin else Kernel.id := rfl

/-- `ProbabilityTheory.preconditionedLangevinKernel gradU M` is unconditionally a Markov
kernel. -/
instance instIsMarkovKernelPreconditionedLangevinKernel {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) :
    IsMarkovKernel (preconditionedLangevinKernel gradU M) := by
  classical
  rw [preconditionedLangevinKernel_def]
  split <;> [exact Kernel.IsMarkovKernel.map _ (measurable_matLin M); infer_instance]

/-- Under `M.PosDef`, `ProbabilityTheory.preconditionedLangevinKernel gradU M x₀` is the
pushforward under `M.toEuclideanLin` of the preconditioned overdamped Langevin kernel at
`M⁻¹.toEuclideanLin x₀`. -/
theorem preconditionedLangevinKernel_apply {d : ℕ} (gradU : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (x₀ : EuclideanSpace
    ℝ (Fin d)) : preconditionedLangevinKernel gradU M x₀ = ((overdampedLangevinKernel
    (preconditionedLangevinDrift gradU M) (Real.sqrt 2))
        (M⁻¹.toEuclideanLin x₀)).map M.toEuclideanLin := by
  classical
  rw [preconditionedLangevinKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hM h,
    Kernel.map_apply _ (measurable_matLin M), Kernel.comap_apply]

/-- Pushforward of the pulled-back Gibbs measure $\pi_{U \circ M}$ under a positive-definite
linear transformation $M$ equals $\pi_U$. -/
theorem map_toEuclideanLin_gibbsMeasure_comp {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    (gibbsMeasure (fun z ↦ U (M.toEuclideanLin z))).map M.toEuclideanLin = gibbsMeasure U := by
  let L := posDefCLE hM; let V z := U (M.toEuclideanLin z)
  let r : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (L : ESp d →ₗ[ℝ] ESp d))⁻¹|
  have hr_pos : r ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero
    ((LinearMap.det_toLpLin 2 M : LinearMap.det (L : ESp d →ₗ[ℝ] ESp d) = M.det) ▸
      hM.det_pos.ne')))).ne'
  have hL_map : (volume.withDensity (gibbsBoltzmannWeight V)).map M.toEuclideanLin =
      r • volume.withDensity (gibbsBoltzmannWeight U) := by
    have ha := Measure.map_affine_withDensity (volume : Measure (ESp d)) L 0
      (gibbsBoltzmannWeight V)
    simp only [zero_add, sub_zero] at ha; exact ha.trans (by
      rw [show (fun y ↦ r * gibbsBoltzmannWeight V (L.symm y)) = r • gibbsBoltzmannWeight U from
        funext fun y ↦ by change r * gibbsBoltzmannWeight U (L (L.symm y)) = _; simp,
        withDensity_smul' r (gibbsBoltzmannWeight U) ENNReal.ofReal_ne_top])
  have hZ : gibbsPartitionFunction V = r * gibbsPartitionFunction U := by
    rw [gibbsPartitionFunction_def, ← setLIntegral_univ, ← withDensity_apply _ .univ,
      ← preimage_univ (f := M.toEuclideanLin), ← Measure.map_apply (measurable_matLin M) .univ,
      hL_map, smul_apply, smul_eq_mul, withDensity_apply _ .univ, Measure.restrict_univ]; rfl
  rw [gibbsMeasure_def, Measure.map_smul _ (measurable_matLin M).aemeasurable, show (fun z ↦
      U (M.toEuclideanLin z)) = V from rfl, hZ, hL_map, ENNReal.mul_inv (Or.inl hr_pos)
      (Or.inl ENNReal.ofReal_ne_top), smul_smul, mul_comm (r⁻¹ * _) r, ← mul_assoc,
    ENNReal.mul_inv_cancel hr_pos ENNReal.ofReal_ne_top, one_mul, gibbsMeasure_def]

/-- Stationarity of `ProbabilityTheory.preconditionedLangevinKernel gradU M` for
`ProbabilityTheory.gibbsMeasure U` whenever $M$ is positive definite, $\nabla U$ is globally
$K$-Lipschitz, and $U$ is $\alpha$-strongly convex ($\alpha > 0$). -/
theorem invariant_preconditionedLangevinKernel_gibbsMeasure {d : ℕ} {U : EuclideanSpace ℝ (Fin d)
    → ℝ} {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} {α : ℝ} {M :
    Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip :
    LipschitzWith K gradU) (hα : 0 < α) (hconv : ∀ x y, U x + ⟪gradU x, y - x⟫ + (α / 2) * ‖y - x‖
    ^ 2 ≤ U y) :
    Kernel.Invariant (preconditionedLangevinKernel gradU M) (gibbsMeasure U) := by
  let L := posDefCLE hM; let Lc : ESp d →L[ℝ] ESp d := L
  let V z := U (M.toEuclideanLin z); let gradV z := M.toEuclideanLin (gradU (M.toEuclideanLin z))
  have hadj : LinearMap.adjoint M.toEuclideanLin = M.toEuclideanLin :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M).symm.trans (by rw [hM.isHermitian.eq])
  have hgradV z : HasGradientAt V (gradV z) z := hasGradientAt_iff_hasFDerivAt.mpr
    (((hgrad (L z)).hasFDerivAt.comp z Lc.hasFDerivAt).congr_fderiv (by
      ext w; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
      have hr := LinearMap.adjoint_inner_right M.toEuclideanLin (gradU (M.toEuclideanLin z)) w
      rwa [hadj] at hr))
  let C := max 1 ‖(L.symm : ESp d →L[ℝ] ESp d)‖
  have hconvV x y : V x + ⟪gradV x, y - x⟫ + ((α / C ^ 2) / 2) * ‖y - x‖ ^ 2 ≤ V y := by
    have hnorm : ‖y - x‖ ≤ C * ‖L y - L x‖ := (show ‖y - x‖ = ‖L.symm (L y - L x)‖ by
      rw [← map_sub, L.symm_apply_apply]) ▸ ((L.symm : ESp d →L[ℝ] ESp d).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hmul : (α / C ^ 2) / 2 * ‖y - x‖ ^ 2 ≤ (α / 2) * ‖L y - L x‖ ^ 2 := by
      rw [show (α / C ^ 2) / 2 * ‖y - x‖ ^ 2 = (α / 2) * ‖y - x‖ ^ 2 / C ^ 2 by ring,
        div_le_iff₀ (by positivity : 0 < C ^ 2)]
      nlinarith [(pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (mul_pow C _ 2), hα.le]
    have hinn : ⟪gradV x, y - x⟫_ℝ = ⟪gradU (L x), L y - L x⟫_ℝ := by
      dsimp [gradV]; rw [← LinearMap.adjoint_inner_right M.toEuclideanLin, hadj, map_sub]; rfl
    change U (L x) + ⟪gradV x, y - x⟫_ℝ + ((α / C ^ 2) / 2) * ‖y - x‖ ^ 2 ≤ U (L y)
    linarith [hconv (L x) (L y)]
  have hinvV := (invariant_overdampedLangevinKernel_gibbsMeasure hgradV
    (Lc.lipschitzWith.comp (hlip.comp Lc.lipschitzWith)) (div_pos hα (sq_pos_of_pos
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)))) hconvV).def
  rw [show -gradV = preconditionedLangevinDrift gradU M by ext z i; rfl] at hinvV
  let κV := overdampedLangevinKernel (preconditionedLangevinDrift gradU M) (Real.sqrt 2)
  classical
  rw [Kernel.Invariant, preconditionedLangevinKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hM h,
    ← map_toEuclideanLin_gibbsMeasure_comp hM U, ← Measure.map_comp _ _ (measurable_matLin M),
    Measure.bind_map (measurable_matLin M).aemeasurable (Kernel.aemeasurable _), show
      (gibbsMeasure V).bind (fun z ↦ (κV.comap M⁻¹.toEuclideanLin (measurable_matLin M⁻¹))
        (M.toEuclideanLin z)) = gibbsMeasure V from (congrArg (Measure.bind (gibbsMeasure V))
      (funext fun z ↦ by rw [Kernel.comap_apply]; change κV (L.symm (L z)) = κV z; simp)).trans
      hinvV, map_toEuclideanLin_gibbsMeasure_comp hM U]

private lemma hasGradientAt_half_norm_sq {d : ℕ} (x : ESp d) : HasGradientAt (fun y : ESp d ↦ ‖y‖
    ^ 2 / 2) x x := hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_iff_isLittleO_nhds_zero.mpr
    (Asymptotics.isLittleO_iff.mpr fun c hc ↦ Metric.eventually_nhds_iff.mpr ⟨2 * c,
      by positivity, fun {v} hv ↦ by
        rw [dist_zero_right] at hv
        rw [show ‖x + v‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - (InnerProductSpace.toDual ℝ (ESp d)) x v =
          ‖v‖ ^ 2 / 2 by rw [InnerProductSpace.toDual_apply_apply, norm_add_sq_real]; ring,
          Real.norm_of_nonneg (by positivity), sq]; nlinarith [norm_nonneg v]⟩))

private lemma strongConvex_half_norm_sq {d : ℕ} (x y : ESp d) :
    ‖x‖ ^ 2 / 2 + ⟪x, y - x⟫_ℝ + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 ≤ ‖y‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]
  linarith

/-- Non-invariance counterexample at zero volatility ($\sigma = 0$): for $d = 1$ and the standard
Gaussian potential $U(x) = \|x\|^2 / 2$, the deterministic overdamped Langevin kernel
`overdampedLangevinKernel (-id) 0` is not invariant for `gibbsMeasure U`. -/
theorem not_invariant_overdampedLangevinKernel_zero_vol :
    let U : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    ¬ Kernel.Invariant (overdampedLangevinKernel (-id) 0) (gibbsMeasure U) := by
  intro U hinv; let κ := overdampedLangevinKernel (d := 1) (-id) 0
  let instProbU := isProbabilityMeasure_gibbsMeasure_of_strongConvex (d := 1)
    hasGradientAt_half_norm_sq zero_lt_one strongConvex_half_norm_sq
  have hstep (x₀ : ESp 1) : overdampedLangevinStep (-id) 0 x₀ 0 = Real.exp (-1) • x₀ := by
    let Y : C(unitInterval, ESp 1) := ⟨fun t ↦ Real.exp (-(t : ℝ)) • x₀, by fun_prop⟩
    rw [overdampedLangevinStep_apply, ← eq_overdampedLangevinPath_of_solvesOverdampedLangevin
      LipschitzWith.id.neg (X := Y) fun t ↦ by
        rw [intervalIntegral.integral_congr (g := fun s ↦ -(Real.exp (-s) • x₀)) fun s hs ↦ by
          rw [uIcc_of_le (unitInterval.nonneg t)] at hs
          simp [Y, coe_clampUnitInterval_of_mem ⟨hs.1, hs.2.trans (unitInterval.le_one t)⟩],
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (((hasDerivAt_id
            s).neg.exp).smul_const x₀).congr_deriv (by simp [neg_smul])) ((by fun_prop :
            Continuous fun s : ℝ ↦ -(Real.exp (-s) • x₀)).intervalIntegrable 0 t)]; simp [Y]]
    simp [Y]
  let S : Set (ESp 1) := {x | ‖x‖ ≤ 1}; let S_exp : Set (ESp 1) := {x | ‖x‖ ≤ Real.exp 1}
  have hS_m : MeasurableSet S := (isClosed_le continuous_norm continuous_const).measurableSet
  have hSe_m : MeasurableSet S_exp := (isClosed_le continuous_norm continuous_const).measurableSet
  have hbind_S : (gibbsMeasure U |>.bind κ) S = gibbsMeasure U S_exp := by
    rw [Measure.bind_apply hS_m (Kernel.aemeasurable _), show (fun x ↦ κ x S) = S_exp.indicator 1
      from funext fun x ↦ by
        rw [overdampedLangevinKernel_zero_vol LipschitzWith.id.neg x, hstep x,
          Measure.dirac_apply' _ hS_m]
        simp only [S, S_exp, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, norm_smul,
          Real.exp_neg 1, Real.norm_of_nonneg (inv_nonneg.mpr (Real.exp_pos 1).le),
          inv_mul_le_iff₀ (Real.exp_pos 1), mul_one], lintegral_indicator_one hSe_m]
  let A : Set (ESp 1) := {x | 1 < ‖x‖ ∧ ‖x‖ < Real.exp 1}
  have h1_lt_e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  let x_w : ESp 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 + Real.exp 1) / 2)
  have hsq : ‖x_w‖ ^ 2 = ((1 + Real.exp 1) / 2) ^ 2 := by
    simp [x_w, EuclideanSpace.norm_sq_eq, abs_of_nonneg (by positivity : 0 ≤ 1 + Real.exp 1)]
  have hA_pos : 0 < gibbsMeasure U A := by
    have hA_open : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    rw [gibbsMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hA_open.measurableSet]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (gibbsPartitionFunction_ne_top zero_lt_one
      strongConvex_half_norm_sq)) ?_
    rw [← pos_iff_ne_zero, lintegral_pos_iff_support (measurable_gibbsBoltzmannWeight
      (by fun_prop)), show Function.support (gibbsBoltzmannWeight U) = Set.univ from by
        ext x; simp [Real.exp_pos], Measure.restrict_apply_univ]
    exact hA_open.measure_pos volume ⟨x_w, by dsimp [A]; rw [show ‖x_w‖ = (1 + Real.exp 1) / 2 by
      nlinarith [norm_nonneg x_w, Real.exp_pos 1]]; exact ⟨by linarith, by linarith⟩⟩
  have hlt : gibbsMeasure U S < (κ ∘ₘ gibbsMeasure U) S := by
    rw [hbind_S, ← show gibbsMeasure U S + gibbsMeasure U (S_exp \ S) = gibbsMeasure U S_exp by
      rw [← measure_union disjoint_sdiff_self_right (hSe_m.diff hS_m), union_sdiff_cancel
        (show S ⊆ S_exp from fun _ (hx : ‖_‖ ≤ 1) ↦ hx.trans h1_lt_e.le)]]
    exact ENNReal.lt_add_right (measure_ne_top _ S) (ne_of_gt (lt_of_lt_of_le hA_pos
      (measure_mono fun x hx ↦ ⟨hx.2.le, not_le.mpr hx.1⟩)))
  exact hlt.ne (congrArg (fun ν : Measure (ESp 1) ↦ ν S) hinv.def.symm)

/-- Non-trivial intended-domain witness for Gibbs stationarity on `EuclideanSpace ℝ (Fin 1)` with
$U(x) = \|x\|^2 / 2$, exhibiting Markov invariance under both unit-time overdamped Langevin and
preconditioned Langevin dynamics ($M = 2 I_1$) alongside non-invariance at zero volatility. -/
theorem exists_nontrivial_gibbs_stationarity_witness :
    ∃ (U : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradU : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (M : Matrix (Fin 1) (Fin 1) ℝ),
      Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧ M.PosDef ∧
      (∀ x, HasGradientAt U (gradU x) x) ∧ LipschitzWith 1 gradU ∧
      (∀ x y, U x + ⟪gradU x, y - x⟫ + ((1 : ℝ) / 2) * ‖y - x‖ ^ 2 ≤ U y) ∧
      IsProbabilityMeasure (gibbsMeasure U) ∧
      Kernel.Invariant (overdampedLangevinKernel (-gradU) (Real.sqrt 2)) (gibbsMeasure U) ∧
      Kernel.Invariant (preconditionedLangevinKernel gradU M) (gibbsMeasure U) ∧
      ¬ Kernel.Invariant (overdampedLangevinKernel (-gradU) 0) (gibbsMeasure U) :=
  let hg := hasGradientAt_half_norm_sq; let hc := strongConvex_half_norm_sq
  ⟨fun x ↦ ‖x‖ ^ 2 / 2, id, (2 : ℝ) • 1, inferInstance, Matrix.PosDef.one.smul zero_lt_two,
    hg, LipschitzWith.id, hc, isProbabilityMeasure_gibbsMeasure_of_strongConvex hg zero_lt_one hc,
    invariant_overdampedLangevinKernel_gibbsMeasure hg LipschitzWith.id zero_lt_one hc,
    invariant_preconditionedLangevinKernel_gibbsMeasure (Matrix.PosDef.one.smul zero_lt_two)
      hg LipschitzWith.id zero_lt_one hc, not_invariant_overdampedLangevinKernel_zero_vol⟩

end Preconditioning

end ProbabilityTheory
