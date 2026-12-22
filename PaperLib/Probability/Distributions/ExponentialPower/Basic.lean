module

public import PaperLib.Probability.Distributions.Elliptical
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Density
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic

import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.PiLp
import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Multivariate Exponential Power Distributions

This module defines and develops the measure-theoretic theory of multivariate exponential power
(generalized Gaussian / Kotz-type) distributions on `EuclideanSpace ℝ ι` for a finite index type
`ι` (`d = Fintype.card ι`), following Gómez, Gómez-Villegas, and Marín (1998).

For location `μ : EuclideanSpace ℝ ι`, positive-definite scatter matrix `Sigma : Matrix ι ι ℝ`,
and shape parameter `q > 0`, the multivariate exponential power density with respect to Lebesgue
measure is
`expPowerNormConst d q * Sigma.det ^ (-1 / 2) * exp (-⟪x - μ, Sigma⁻¹ (x - μ)⟫ ^ (q / 2) / 2)`,
where
`expPowerNormConst d q = q * Γ(d / 2) / (2 * Γ(d / q)) * 2 ^ (-d / q) * π ^ (-d / 2)`.
Outside `0 < q ∧ Sigma.PosDef` (and in dimension `d = 0`), the density and measure vanish.

## Main declarations

* `ProbabilityTheory.expPowerNormConst`, `ProbabilityTheory.expPowerNormConst_def`,
  `ProbabilityTheory.expPowerNormConst_pos`, `ProbabilityTheory.expPowerNormConst_two`,
  `ProbabilityTheory.expPowerNormConst_one`: normalizing constant and special values at `q = 2`
  and `d = 1`.
* `ProbabilityTheory.expPowerPDFReal`, `ProbabilityTheory.expPowerPDF`,
  `ProbabilityTheory.expPowerMeasure`: real-valued density, `ℝ≥0∞`-valued density, and Lebesgue
  `withDensity` measure, with `expPowerPDFReal_def`, `expPowerPDF_def`, `expPowerMeasure_def`,
  positivity, nonnegativity, finiteness, and measurability APIs.
* `ProbabilityTheory.expPowerPDFReal_smul_one`, `ProbabilityTheory.expPowerPDFReal_zero_one`:
  isotropic and standard density formulas.
* `ProbabilityTheory.map_affine_expPowerMeasure_zero_one`,
  `ProbabilityTheory.map_smul_add_expPowerMeasure_zero_one`,
  `ProbabilityTheory.map_smul_add_isoExpPowerMeasure`: affine transport along `CFC.sqrt Sigma` and
  isotropic location-scale closure.
* `ProbabilityTheory.integrable_norm_rpow_expPowerMeasure_zero_one`,
  `ProbabilityTheory.integral_norm_rpow_expPowerMeasure_zero_one`: polar-coordinate radial moments
  `E ‖Z‖ ^ α = 2 ^ (α / q) * Γ((d + α) / q) / Γ(d / q)` for `-d < α`.
* `ProbabilityTheory.integral_expPowerPDFReal_zero_one`,
  `ProbabilityTheory.lintegral_expPowerPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_expPowerMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_expPowerMeasure_iff`,
  `ProbabilityTheory.hasPDF_expPowerMeasure`, `ProbabilityTheory.pdf_expPowerMeasure_eq`:
  total mass `1`, probability-measure characterization, and `HasPDF` / `pdf` bridges.
* `ProbabilityTheory.expPowerPDFReal_two`, `ProbabilityTheory.expPowerMeasure_two`,
  `ProbabilityTheory.expPowerMeasure_zero_one_two`: exact identification with
  `multivariateGaussian` and `stdGaussian` at `q = 2`.
* `ProbabilityTheory.map_apply_zero_expPowerMeasure_fin_one`: identification of the `Fin 1`
  isotropic exponential power law with `TauCeti.Probability.generalizedNormalMeasure`.
* `ProbabilityTheory.isSphericallySymmetric_expPowerMeasure_zero_smul`,
  `ProbabilityTheory.exists_isEllipticalWith_expPowerMeasure`,
  `ProbabilityTheory.isEllipticallySymmetric_expPowerMeasure`: spherical symmetry of centered
  isotropic laws and elliptical symmetry of general positive-definite exponential power laws.
* Concrete `Fin 2` examples and degenerate-parameter boundary examples.

## References

* Zeyuan Yu, Zhi Chang, Shiwei Lan, *Probabilistic Geodesic Flow Matching on Location-Scale
  Families*, arXiv:2609.34613 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real Set
open scoped ENNReal RealInnerProductSpace MatrixOrder

namespace ProbabilityTheory

/-! ### Normalizing Constant -/

section NormConst

/-- Normalizing constant `q * Γ(d / 2) / (2 * Γ(d / q)) * 2 ^ (-d / q) * π ^ (-d / 2)` for the
`d`-dimensional multivariate exponential power distribution with shape parameter `q`. -/
def expPowerNormConst (d : ℕ) (q : ℝ) : ℝ :=
  q * Real.Gamma ((d : ℝ) / 2) / (2 * Real.Gamma ((d : ℝ) / q)) *
    2 ^ (-(d : ℝ) / q) * Real.pi ^ (-(d : ℝ) / 2)

/-- Definitional expansion of `expPowerNormConst d q`. -/
theorem expPowerNormConst_def (d : ℕ) (q : ℝ) :
    expPowerNormConst d q =
      q * Real.Gamma ((d : ℝ) / 2) / (2 * Real.Gamma ((d : ℝ) / q)) *
        2 ^ (-(d : ℝ) / q) * Real.pi ^ (-(d : ℝ) / 2) :=
  rfl

/-- For positive dimension `d` and positive shape `q`, the normalizing constant is strictly
positive. -/
theorem expPowerNormConst_pos {d : ℕ} {q : ℝ} (hd : 0 < d) (hq : 0 < q) :
    0 < expPowerNormConst d q := by
  rw [expPowerNormConst]
  have hG1 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma ((d : ℝ) / q) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- For positive shape `q`, the normalizing constant is nonnegative in every dimension `d`. -/
theorem expPowerNormConst_nonneg (d : ℕ) {q : ℝ} (hq : 0 < q) :
    0 ≤ expPowerNormConst d q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [expPowerNormConst, Real.Gamma_zero]
  · exact (expPowerNormConst_pos hd hq).le

/-- At shape `q = 2` and positive dimension `d`, the normalizing constant reduces to the standard
multivariate Gaussian normalizing constant `(2 * π) ^ (-d / 2)`. -/
theorem expPowerNormConst_two {d : ℕ} (hd : 0 < d) :
    expPowerNormConst d 2 = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
  have hpos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hG : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [expPowerNormConst, Real.mul_rpow (by positivity) (by positivity)]
  field_simp

/-- In dimension `d = 1`, the normalizing constant simplifies to
`q / (2 ^ (1 + 1 / q) * Γ(1 / q))`. -/
theorem expPowerNormConst_one (q : ℝ) :
    expPowerNormConst 1 q = q / (2 ^ (1 + 1 / q) * Real.Gamma (1 / q)) := by
  rw [expPowerNormConst, Nat.cast_one, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have h2 : (2 : ℝ) ^ (-(1 : ℝ) / q) = (2 ^ (1 / q))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity)]
  have h2' : (2 : ℝ) ^ (1 + 1 / q) = 2 * 2 ^ (1 / q) := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
  have hpi : Real.pi ^ ((1 : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2) = 1 := by
    rw [neg_div, ← Real.rpow_add Real.pi_pos, add_neg_cancel, Real.rpow_zero]
  rw [h2, h2']
  calc
    q * Real.pi ^ ((1 : ℝ) / 2) / (2 * Real.Gamma (1 / q)) * (2 ^ (1 / q))⁻¹ *
        Real.pi ^ (-(1 : ℝ) / 2)
      = q / (2 * 2 ^ (1 / q) * Real.Gamma (1 / q)) *
          (Real.pi ^ ((1 : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2)) := by ring
    _ = q / (2 * 2 ^ (1 / q) * Real.Gamma (1 / q)) := by rw [hpi, mul_one]

end NormConst

/-! ### Density and Measure Definitions -/

section DensityAndMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-valued Lebesgue density of the multivariate exponential power distribution on
`EuclideanSpace ℝ ι` with location `μ`, scatter matrix `Sigma`, and shape `q`. It vanishes
unless `0 < q` and `Sigma.PosDef`. -/
def expPowerPDFReal (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  @ite ℝ (0 < q ∧ Sigma.PosDef) (Classical.propDecidable _)
    (expPowerNormConst (Fintype.card ι) q * Sigma.det ^ (-(1 : ℝ) / 2) *
      Real.exp (- (⟪x - μ, (Sigma⁻¹).toEuclideanLin (x - μ)⟫) ^ (q / 2) / 2))
    0

/-- `ℝ≥0∞`-valued Lebesgue density of the multivariate exponential power distribution. -/
def expPowerPDF (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (expPowerPDFReal μ Sigma q x)

/-- Multivariate exponential power measure on `EuclideanSpace ℝ ι` with location `μ`, scatter
matrix `Sigma`, and shape `q`. -/
def expPowerMeasure (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity (expPowerPDF μ Sigma q)

/-- Definitional expansion of `expPowerPDFReal`. -/
theorem expPowerPDFReal_def (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ ι) :
    expPowerPDFReal μ Sigma q x =
      @ite ℝ (0 < q ∧ Sigma.PosDef) (Classical.propDecidable _)
        (expPowerNormConst (Fintype.card ι) q * Sigma.det ^ (-(1 : ℝ) / 2) *
          Real.exp (- (⟪x - μ, (Sigma⁻¹).toEuclideanLin (x - μ)⟫) ^ (q / 2) / 2))
        0 :=
  rfl

/-- Definitional expansion of `expPowerPDF`. -/
theorem expPowerPDF_def (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ ι) :
    expPowerPDF μ Sigma q x = ENNReal.ofReal (expPowerPDFReal μ Sigma q x) :=
  rfl

/-- Definitional expansion of `expPowerMeasure`. -/
theorem expPowerMeasure_def (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ) :
    expPowerMeasure μ Sigma q = volume.withDensity (expPowerPDF μ Sigma q) :=
  rfl

/-- Unfolding `expPowerPDFReal` in the valid parameter regime `0 < q` and `Sigma.PosDef`. -/
@[simp]
theorem expPowerPDFReal_of_pos {q : ℝ} {Sigma : Matrix ι ι ℝ} (hq : 0 < q)
    (hS : Sigma.PosDef) (μ x : EuclideanSpace ℝ ι) :
    expPowerPDFReal μ Sigma q x =
      expPowerNormConst (Fintype.card ι) q * Sigma.det ^ (-(1 : ℝ) / 2) *
        Real.exp (- (⟪x - μ, (Sigma⁻¹).toEuclideanLin (x - μ)⟫) ^ (q / 2) / 2) := by
  classical
  rw [expPowerPDFReal, ite_eq_left ⟨hq, hS⟩]

/-- Outside `0 < q ∧ Sigma.PosDef`, `expPowerPDFReal` vanishes identically. -/
@[simp]
theorem expPowerPDFReal_of_not {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (h : ¬ (0 < q ∧ Sigma.PosDef)) (μ x : EuclideanSpace ℝ ι) :
    expPowerPDFReal μ Sigma q x = 0 := by
  classical
  rw [expPowerPDFReal, ite_eq_right h]

/-- Unfolding `expPowerPDF` in the valid parameter regime `0 < q` and `Sigma.PosDef`. -/
@[simp]
theorem expPowerPDF_of_pos {q : ℝ} {Sigma : Matrix ι ι ℝ} (hq : 0 < q)
    (hS : Sigma.PosDef) (μ x : EuclideanSpace ℝ ι) :
    expPowerPDF μ Sigma q x =
      ENNReal.ofReal (expPowerNormConst (Fintype.card ι) q * Sigma.det ^ (-(1 : ℝ) / 2) *
        Real.exp (- (⟪x - μ, (Sigma⁻¹).toEuclideanLin (x - μ)⟫) ^ (q / 2) / 2)) := by
  rw [expPowerPDF, expPowerPDFReal_of_pos hq hS]

/-- Outside `0 < q ∧ Sigma.PosDef`, `expPowerPDF` vanishes identically. -/
@[simp]
theorem expPowerPDF_of_not {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (h : ¬ (0 < q ∧ Sigma.PosDef)) (μ x : EuclideanSpace ℝ ι) :
    expPowerPDF μ Sigma q x = 0 := by
  rw [expPowerPDF, expPowerPDFReal_of_not h, ENNReal.ofReal_zero]

/-- Outside `0 < q ∧ Sigma.PosDef`, `expPowerMeasure` is the zero measure. -/
@[simp]
theorem expPowerMeasure_of_not {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (h : ¬ (0 < q ∧ Sigma.PosDef)) (μ : EuclideanSpace ℝ ι) :
    expPowerMeasure μ Sigma q = 0 := by
  have h0 : expPowerPDF μ Sigma q = 0 := funext (expPowerPDF_of_not h μ)
  rw [expPowerMeasure, h0, withDensity_zero]

/-- `expPowerPDFReal` is nonnegative for all parameters and points. -/
theorem expPowerPDFReal_nonneg (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ expPowerPDFReal μ Sigma q x := by
  by_cases h : 0 < q ∧ Sigma.PosDef
  · rw [expPowerPDFReal_of_pos h.1 h.2]
    have hc : 0 ≤ expPowerNormConst (Fintype.card ι) q :=
      expPowerNormConst_nonneg (Fintype.card ι) h.1
    have hdet : 0 < Sigma.det := h.2.det_pos
    positivity
  · rw [expPowerPDFReal_of_not h]

/-- In nonempty dimension, `expPowerPDFReal` is strictly positive everywhere when `0 < q` and
`Sigma.PosDef`. -/
theorem expPowerPDFReal_pos [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ} (hq : 0 < q)
    (hS : Sigma.PosDef) (μ x : EuclideanSpace ℝ ι) :
    0 < expPowerPDFReal μ Sigma q x := by
  rw [expPowerPDFReal_of_pos hq hS]
  have hc : 0 < expPowerNormConst (Fintype.card ι) q :=
    expPowerNormConst_pos Fintype.card_pos hq
  have hdet : 0 < Sigma.det := hS.det_pos
  positivity

/-- In nonempty dimension, `expPowerPDF` is strictly positive everywhere when `0 < q` and
`Sigma.PosDef`. -/
theorem expPowerPDF_pos [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ} (hq : 0 < q)
    (hS : Sigma.PosDef) (μ x : EuclideanSpace ℝ ι) :
    0 < expPowerPDF μ Sigma q x :=
  ENNReal.ofReal_pos.mpr (expPowerPDFReal_pos hq hS μ x)

/-- `expPowerPDF` never takes the value `⊤`. -/
@[simp]
theorem expPowerPDF_ne_top (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ ι) : expPowerPDF μ Sigma q x ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- `expPowerPDF` is strictly less than `⊤` everywhere. -/
theorem expPowerPDF_lt_top (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ ι) : expPowerPDF μ Sigma q x < ⊤ :=
  ENNReal.ofReal_lt_top

/-- Converting `expPowerPDF` via `ENNReal.toReal` recovers `expPowerPDFReal`. -/
@[simp]
theorem toReal_expPowerPDF (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ ι) :
    (expPowerPDF μ Sigma q x).toReal = expPowerPDFReal μ Sigma q x :=
  ENNReal.toReal_ofReal (expPowerPDFReal_nonneg μ Sigma q x)

/-- `expPowerPDFReal` is Borel measurable. -/
@[fun_prop]
theorem measurable_expPowerPDFReal (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ) :
    Measurable (expPowerPDFReal μ Sigma q) := by
  by_cases h : 0 < q ∧ Sigma.PosDef
  · have hfun : expPowerPDFReal μ Sigma q = fun x ↦
        expPowerNormConst (Fintype.card ι) q * Sigma.det ^ (-(1 : ℝ) / 2) *
          Real.exp (- (⟪x - μ, (Sigma⁻¹).toEuclideanLin (x - μ)⟫) ^ (q / 2) / 2) :=
      funext (expPowerPDFReal_of_pos h.1 h.2 μ)
    rw [hfun]
    fun_prop
  · have hfun : expPowerPDFReal μ Sigma q = fun _ ↦ (0 : ℝ) :=
      funext (expPowerPDFReal_of_not h μ)
    rw [hfun]
    exact measurable_const

/-- `expPowerPDF` is Borel measurable. -/
@[fun_prop]
theorem measurable_expPowerPDF (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ) :
    Measurable (expPowerPDF μ Sigma q) :=
  (measurable_expPowerPDFReal μ Sigma q).ennreal_ofReal

/-- `expPowerPDF` is almost-everywhere measurable with respect to any measure. -/
@[fun_prop]
theorem aemeasurable_expPowerPDF (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ)
    (ν : Measure (EuclideanSpace ℝ ι)) :
    AEMeasurable (expPowerPDF μ Sigma q) ν :=
  (measurable_expPowerPDF μ Sigma q).aemeasurable

/-- `expPowerMeasure` has no atoms for any parameter choice. -/
instance nullSingletonClass_expPowerMeasure (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (q : ℝ) : NullSingletonClass (expPowerMeasure μ Sigma q) where
  measure_singleton x := by
    rcases isEmpty_or_nonempty ι with hempty | hne
    · have h0 : expPowerPDF μ Sigma q = 0 := by
        funext y
        by_cases hqS : 0 < q ∧ Sigma.PosDef
        · simp [expPowerPDF_of_pos hqS.1 hqS.2, expPowerNormConst, Real.Gamma_zero]
        · exact expPowerPDF_of_not hqS μ y
      rw [expPowerMeasure_def, h0, withDensity_zero, FunLike.coe_zero, Pi.zero_apply]
    · obtain ⟨i₀⟩ := hne
      have : Nonempty ι := ⟨i₀⟩
      have : Nontrivial (EuclideanSpace ℝ ι) :=
        ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ by simpa using congrArg (fun v ↦ v i₀) h⟩⟩
      rw [expPowerMeasure_def, withDensity_apply _ (measurableSet_singleton x),
        Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]

/-- Isotropic simplification: for `0 < q` and `0 < σ`, the exponential power density with scatter
matrix `(σ ^ 2) • 1` simplifies to
`expPowerNormConst d q * σ ^ (-d) * exp (-(‖x - μ‖ / σ) ^ q / 2)`. -/
theorem expPowerPDFReal_smul_one {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (μ x : EuclideanSpace ℝ ι) :
    expPowerPDFReal μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q x =
      expPowerNormConst (Fintype.card ι) q * σ ^ (-(Fintype.card ι : ℝ)) *
        Real.exp (- (‖x - μ‖ / σ) ^ q / 2) := by
  have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  rw [expPowerPDFReal_of_pos hq hS]
  have hdet : (((σ ^ 2) • (1 : Matrix ι ι ℝ)).det) ^ (-(1 : ℝ) / 2) =
      σ ^ (-(Fintype.card ι : ℝ)) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, ← pow_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul hσ.le]
    congr 1
    push_cast
    ring
  have hinv : ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
        mul_inv_cancel₀ (sq_pos_of_pos hσ).ne', one_smul])
  have hlin : (((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹).toEuclideanLin (x - μ) =
      (σ ^ 2)⁻¹ • (x - μ) := by
    rw [hinv]
    ext i
    simp [Matrix.toEuclideanLin]
  have hquad : ⟪x - μ, (((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹).toEuclideanLin (x - μ)⟫ =
      (‖x - μ‖ / σ) ^ 2 := by
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hrpow : ((‖x - μ‖ / σ) ^ 2) ^ (q / 2) = (‖x - μ‖ / σ) ^ q := by
    rw [← Real.rpow_natCast (‖x - μ‖ / σ) 2, ← Real.rpow_mul (div_nonneg (norm_nonneg _) hσ.le),
      Nat.cast_ofNat, mul_div_cancel₀ q two_ne_zero]
  rw [hdet, hquad, hrpow]

/-- Standard isotropic simplification: for `0 < q`, the density at location `0` and scatter `1` is
`expPowerNormConst d q * exp (-‖x‖ ^ q / 2)`. -/
theorem expPowerPDFReal_zero_one {q : ℝ} (hq : 0 < q) (x : EuclideanSpace ℝ ι) :
    expPowerPDFReal 0 (1 : Matrix ι ι ℝ) q x =
      expPowerNormConst (Fintype.card ι) q * Real.exp (- ‖x‖ ^ q / 2) := by
  have h := expPowerPDFReal_smul_one hq one_pos (0 : EuclideanSpace ℝ ι) x
  simpa using h

end DensityAndMeasure

/-! ### Location–Scale and Elliptical Affine Transport -/

section AffineTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Elliptical affine transport**: pushing `expPowerMeasure 0 1 q` forward along
`z ↦ μ + CFC.sqrt Sigma z` yields `expPowerMeasure μ Sigma q` for any `q > 0` and positive-definite
`Sigma`. -/
theorem map_affine_expPowerMeasure_zero_one {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q).map
        (fun z ↦ μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sigma) z) =
      expPowerMeasure μ Sigma q := by
  have hR : (CFC.sqrt Sigma).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sigma)
  have hRR : CFC.sqrt Sigma * CFC.sqrt Sigma = Sigma :=
    CFC.sqrt_mul_sqrt_self Sigma hS.posSemidef.nonneg
  have hdetS : 0 < Sigma.det := hS.det_pos
  have hdetR : (CFC.sqrt Sigma).det = √Sigma.det := by simpa using hS.posSemidef.det_sqrt
  have hdetRpos : 0 < (CFC.sqrt Sigma).det := by rw [hdetR]; positivity
  have hRunit : (CFC.sqrt Sigma).det ≠ 0 := hdetRpos.ne'
  have hAfun :
      (fun z : EuclideanSpace ℝ ι ↦ μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sigma) z) =
        fun z ↦ μ + Matrix.toEuclideanCLE (CFC.sqrt Sigma) hRunit z :=
    funext fun z ↦ by rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLE_apply]
  have hconj : ((CFC.sqrt Sigma)⁻¹).conjTranspose * 1 * (CFC.sqrt Sigma)⁻¹ = Sigma⁻¹ := by
    rw [mul_one, hR.isHermitian.inv.eq, ← Matrix.mul_inv_rev, hRR]
  have hnorm : ∀ z : EuclideanSpace ℝ ι,
      ‖((CFC.sqrt Sigma)⁻¹).toEuclideanLin z‖ ^ 2 = ⟪z, (Sigma⁻¹).toEuclideanLin z⟫ := fun z ↦ by
    rw [← real_inner_self_eq_norm_sq, ← hconj,
      ← Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt Sigma)⁻¹ 1 z]
    simp
  have hrpow : Sigma.det ^ (-(1 : ℝ) / 2) = (√Sigma.det)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdetS.le]
    congr 1
    ring
  rw [expPowerMeasure_def, expPowerMeasure_def, hAfun, Measure.map_affine_withDensity,
    Matrix.det_toEuclideanCLE]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [expPowerPDF_def, expPowerPDF_def, Matrix.toEuclideanCLE_symm_apply,
    expPowerPDFReal_zero_one hq, expPowerPDFReal_of_pos hq hS,
    ← ENNReal.ofReal_mul (by positivity)]
  have hqpow : ‖((CFC.sqrt Sigma)⁻¹).toEuclideanLin (y - μ)‖ ^ q =
      (⟪y - μ, (Sigma⁻¹).toEuclideanLin (y - μ)⟫) ^ (q / 2) := by
    rw [← hnorm (y - μ), ← Real.rpow_natCast ‖_‖ 2, ← Real.rpow_mul (norm_nonneg _),
      Nat.cast_ofNat, mul_div_cancel₀ q two_ne_zero]
  rw [abs_inv, hqpow, abs_of_pos hdetRpos, hdetR, hrpow]
  congr 1
  ring

/-- **Isotropic location–scale closure**: for `q > 0`, `σ > 0`, and `c > 0`, pushing
`expPowerMeasure μ ((σ ^ 2) • 1) q` forward along `x ↦ m + c • x` yields
`expPowerMeasure (m + c • μ) (((c * σ) ^ 2) • 1) q`. -/
theorem map_smul_add_isoExpPowerMeasure {q σ c : ℝ} (hq : 0 < q) (hσ : 0 < σ) (hc : 0 < c)
    (μ m : EuclideanSpace ℝ ι) :
    (expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q).map (fun x ↦ m + c • x) =
      expPowerMeasure (m + c • μ) (((c * σ) ^ 2) • (1 : Matrix ι ι ℝ)) q := by
  let A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun x ↦ c • x
      invFun := fun x ↦ c⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul₀ hc.ne' x
      right_inv := fun x ↦ smul_inv_smul₀ hc.ne' x
      map_add' := fun x y ↦ smul_add c x y
      map_smul' := fun a x ↦ smul_comm c a x }
  have hdet : LinearMap.det (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      c ^ Fintype.card ι := by
    have hlin : (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = c • LinearMap.id :=
      LinearMap.ext fun _ ↦ rfl
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace]
  have hAfun : (fun x : EuclideanSpace ℝ ι ↦ m + c • x) = fun x ↦ m + A x := rfl
  rw [expPowerMeasure_def, expPowerMeasure_def, hAfun, Measure.map_affine_withDensity]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [expPowerPDF_def, expPowerPDF_def, expPowerPDFReal_smul_one hq hσ,
    expPowerPDFReal_smul_one hq (mul_pos hc hσ), ← ENNReal.ofReal_mul (by positivity)]
  have hdet_inv : |(A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).det|⁻¹ =
      c ^ (-(Fintype.card ι : ℝ)) := by
    rw [hdet, abs_of_pos (pow_pos hc _), ← Real.rpow_natCast, ← Real.rpow_neg hc.le]
  have hsub : A.symm (y - m) - μ = c⁻¹ • (y - (m + c • μ)) := by
    change c⁻¹ • (y - m) - μ = c⁻¹ • (y - (m + c • μ))
    rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hc.ne']
    abel
  have hnorm_div : ‖A.symm (y - m) - μ‖ / σ = ‖y - (m + c • μ)‖ / (c * σ) := by
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    field_simp
  have hpow_mul : c ^ (-(Fintype.card ι : ℝ)) * σ ^ (-(Fintype.card ι : ℝ)) =
      (c * σ) ^ (-(Fintype.card ι : ℝ)) := by
    rw [← Real.mul_rpow hc.le hσ.le]
  rw [abs_inv, hdet_inv, hnorm_div]
  congr 1
  calc
    c ^ (-(Fintype.card ι : ℝ)) * (expPowerNormConst (Fintype.card ι) q *
        σ ^ (-(Fintype.card ι : ℝ)) * Real.exp (- (‖y - (m + c • μ)‖ / (c * σ)) ^ q / 2))
      = expPowerNormConst (Fintype.card ι) q *
          (c ^ (-(Fintype.card ι : ℝ)) * σ ^ (-(Fintype.card ι : ℝ))) *
          Real.exp (- (‖y - (m + c • μ)‖ / (c * σ)) ^ q / 2) := by ring
    _ = expPowerNormConst (Fintype.card ι) q * (c * σ) ^ (-(Fintype.card ι : ℝ)) *
          Real.exp (- (‖y - (m + c • μ)‖ / (c * σ)) ^ q / 2) := by rw [hpow_mul]

/-- Pushing `expPowerMeasure 0 1 q` forward along `z ↦ μ + σ • z` (`q > 0`, `σ > 0`) gives
`expPowerMeasure μ ((σ ^ 2) • 1) q`. -/
theorem map_smul_add_expPowerMeasure_zero_one {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ ι) :
    (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q).map (fun z ↦ μ + σ • z) =
      expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q := by
  have h := map_smul_add_isoExpPowerMeasure hq one_pos hσ 0 μ
  simpa only [one_pow, one_smul, smul_zero, add_zero, mul_one] using h

end AffineTransport

/-! ### Polar Radial Moments, Normalization, and Density Bridges -/

section MomentsAndNormalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transfer of integrability against `expPowerMeasure` to Lebesgue integrability against
`expPowerPDFReal`. -/
theorem integrable_expPowerMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ) {g : EuclideanSpace ℝ ι → E} :
    Integrable g (expPowerMeasure μ Sigma q) ↔
      Integrable (fun x ↦ expPowerPDFReal μ Sigma q x • g x) := by
  have hpdf : expPowerPDF μ Sigma q = fun x ↦ ENNReal.ofReal (expPowerPDFReal μ Sigma q x) :=
    funext (expPowerPDF_def μ Sigma q)
  rw [expPowerMeasure_def, hpdf]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_expPowerPDFReal μ Sigma q).aemeasurable
    (ae_of_all _ (expPowerPDFReal_nonneg μ Sigma q))

/-- Transfer of Bochner integrals against `expPowerMeasure` to Lebesgue integrals weighted by
`expPowerPDFReal`. -/
theorem integral_expPowerMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ) (g : EuclideanSpace ℝ ι → E) :
    ∫ x, g x ∂(expPowerMeasure μ Sigma q) = ∫ x, expPowerPDFReal μ Sigma q x • g x := by
  have hpdf : expPowerPDF μ Sigma q = fun x ↦ ENNReal.ofReal (expPowerPDFReal μ Sigma q x) :=
    funext (expPowerPDF_def μ Sigma q)
  rw [expPowerMeasure_def, hpdf]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_expPowerPDFReal μ Sigma q).aemeasurable
    (ae_of_all _ (expPowerPDFReal_nonneg μ Sigma q)) g

private lemma integrableOn_rpow_mul_exp_neg_half_rpow {q s : ℝ} (hq : 0 < q) (hs : -1 < s) :
    IntegrableOn (fun r : ℝ ↦ r ^ s * Real.exp (-(1 / 2) * r ^ q)) (Ioi 0) := by
  have h0 : IntegrableOn (fun x : ℝ ↦ x ^ s * Real.exp (-x ^ q)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_rpow hs hq
  rw [← integrable_indicator_iff measurableSet_Ioi] at h0 ⊢
  let c : ℝ := (1 / 2 : ℝ) ^ (1 / q)
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have h1 := (integrable_comp_mul_left_iff _ hc.ne').mpr h0
  refine (h1.const_mul (c ^ s)⁻¹).congr (ae_of_all _ fun r ↦ ?_)
  dsimp only
  by_cases hr : 0 < r
  · have hcr : 0 < c * r := mul_pos hc hr
    have hcq : c ^ q = 1 / 2 := by
      dsimp [c]
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hq.ne', Real.rpow_one]
    rw [indicator_of_mem (mem_Ioi.mpr hcr), indicator_of_mem (mem_Ioi.mpr hr),
      Real.mul_rpow hc.le hr.le, Real.mul_rpow hc.le hr.le, hcq]
    have hcs : c ^ s ≠ 0 := (Real.rpow_pos_of_pos hc s).ne'
    field_simp
  · have hcr : ¬ (0 < c * r) := fun h ↦ hr (pos_of_mul_pos_right h hc.le)
    rw [indicator_of_notMem (mem_Ioi.not.mpr hcr), indicator_of_notMem (mem_Ioi.not.mpr hr),
      mul_zero]

private lemma norm_rpow_integrand_ray [Nonempty ι] {q α : ℝ} (hq : 0 < q)
    (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) {r : ℝ} (hr : 0 < r) :
    r ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1) *
        (expPowerPDFReal 0 (1 : Matrix ι ι ℝ) q (r • (u : EuclideanSpace ℝ ι)) *
          ‖r • (u : EuclideanSpace ℝ ι)‖ ^ α) =
      expPowerNormConst (Fintype.card ι) q *
        (r ^ ((Fintype.card ι : ℝ) + α - 1) * Real.exp (-(1 / 2) * r ^ q)) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hnorm : ‖r • (u : EuclideanSpace ℝ ι)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
  rw [expPowerPDFReal_zero_one hq, hnorm, finrank_euclideanSpace]
  have hrpow : (r : ℝ) ^ (Fintype.card ι - 1) * r ^ α =
      r ^ ((Fintype.card ι : ℝ) + α - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_sub hd, Nat.cast_one]
    congr 1
    ring
  calc
    r ^ (Fintype.card ι - 1) *
        (expPowerNormConst (Fintype.card ι) q * Real.exp (-r ^ q / 2) * r ^ α)
      = expPowerNormConst (Fintype.card ι) q *
          ((r ^ (Fintype.card ι - 1) * r ^ α) * Real.exp (-(1 / 2) * r ^ q)) := by ring_nf
    _ = expPowerNormConst (Fintype.card ι) q *
          (r ^ ((Fintype.card ι : ℝ) + α - 1) * Real.exp (-(1 / 2) * r ^ q)) := by rw [hrpow]

/-- **Integrability of radial moments** for the standard multivariate exponential power law
`expPowerMeasure 0 1 q`: `z ↦ ‖z‖ ^ α` is integrable whenever `-(Fintype.card ι : ℝ) < α`. -/
theorem integrable_norm_rpow_expPowerMeasure_zero_one [Nonempty ι] {q α : ℝ}
    (hq : 0 < q) (hα : -(Fintype.card ι : ℝ) < α) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ α)
      (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) := by
  rw [integrable_expPowerMeasure_iff]
  simp_rw [smul_eq_mul]
  let g : EuclideanSpace ℝ ι → ℝ := fun z ↦ expPowerPDFReal 0 (1 : Matrix ι ι ℝ) q z * ‖z‖ ^ α
  have hg_meas : Measurable g := by fun_prop
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦
    mul_nonneg (expPowerPDFReal_nonneg _ _ _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  have heq : (fun z ↦ (‖g z‖₊ : ℝ≥0∞)) = fun z ↦ ENNReal.ofReal (g z) := funext fun z ↦ by
    rw [Real.nnNorm_of_nonneg (hg_nn z), ENNReal.ofReal_eq_coe_nnreal (hg_nn z)]
  change ∫⁻ z, (‖g z‖₊ : ℝ≥0∞) ∂volume < ⊤
  rw [heq]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ by simpa using congrArg (fun v ↦ v i₀) h⟩⟩
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hg_meas.ennreal_ofReal]
  let h1d : ℝ → ℝ := fun r ↦ expPowerNormConst (Fintype.card ι) q *
    (r ^ ((Fintype.card ι : ℝ) + α - 1) * Real.exp (-(1 / 2) * r ^ q))
  have h1d_int : IntegrableOn h1d (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_half_rpow hq (by linarith)).const_mul _
  have h1d_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] h1d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hc := expPowerNormConst_nonneg (Fintype.card ι) hq
    have hrp := Real.rpow_nonneg (le_of_lt hr) ((Fintype.card ι : ℝ) + α - 1)
    positivity
  have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1)) *
          ENNReal.ofReal (g (r • (u : EuclideanSpace ℝ ι)))) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), h1d r) := fun u ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal h1d_int h1d_nn]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) _)]
    exact congrArg ENNReal.ofReal (norm_rpow_integrand_ray hq u hr)
  simp_rw [hinner, lintegral_const, TauCeti.toSphere_volume_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Polar radial moments** of the standard multivariate exponential power law: for `q > 0` and
`-d < α` (`d = Fintype.card ι`),
`∫ z, ‖z‖ ^ α ∂(expPowerMeasure 0 1 q) = 2 ^ (α / q) * Γ((d + α) / q) / Γ(d / q)`. -/
theorem integral_norm_rpow_expPowerMeasure_zero_one [Nonempty ι] {q α : ℝ}
    (hq : 0 < q) (hα : -(Fintype.card ι : ℝ) < α) :
    ∫ z : EuclideanSpace ℝ ι, ‖z‖ ^ α ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) =
      2 ^ (α / q) * Real.Gamma (((Fintype.card ι : ℝ) + α) / q) /
        Real.Gamma ((Fintype.card ι : ℝ) / q) := by
  have hint := integrable_norm_rpow_expPowerMeasure_zero_one hq hα
  rw [integrable_expPowerMeasure_iff] at hint
  rw [integral_expPowerMeasure_eq]
  simp_rw [smul_eq_mul] at hint ⊢
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ by simpa using congrArg (fun v ↦ v i₀) h⟩⟩
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint]
  have hray : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1) •
        (expPowerPDFReal 0 (1 : Matrix ι ι ℝ) q (r • (u : EuclideanSpace ℝ ι)) *
          ‖r • (u : EuclideanSpace ℝ ι)‖ ^ α)) =
      expPowerNormConst (Fintype.card ι) q *
        ((1 / 2 : ℝ) ^ (-((Fintype.card ι : ℝ) + α) / q) * (1 / q) *
          Real.Gamma (((Fintype.card ι : ℝ) + α) / q)) := fun u ↦ by
    have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1) •
        (expPowerPDFReal 0 (1 : Matrix ι ι ℝ) q (r • (u : EuclideanSpace ℝ ι)) *
          ‖r • (u : EuclideanSpace ℝ ι)‖ ^ α) =
        ∫ r in Ioi (0 : ℝ), expPowerNormConst (Fintype.card ι) q *
          (r ^ ((Fintype.card ι : ℝ) + α - 1) * Real.exp (-(1 / 2) * r ^ q)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [smul_eq_mul]
      exact norm_rpow_integrand_ray hq u hr
    rw [hcongr, integral_const_mul,
      integral_rpow_mul_exp_neg_mul_rpow hq (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]
    ring_nf
  simp_rw [hray, integral_const, smul_eq_mul, measureReal_def, TauCeti.toSphere_volume_apply_univ,
    finrank_euclideanSpace]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hG1 : Real.Gamma ((Fintype.card ι : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2pow : (1 / 2 : ℝ) ^ (-((Fintype.card ι : ℝ) + α) / q) *
      (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / q) = (2 : ℝ) ^ (α / q) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_add two_pos]
    congr 1
    ring
  have hpipow : Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
      Real.pi ^ (-(Fintype.card ι : ℝ) / 2) = 1 := by
    rw [neg_div, ← Real.rpow_add Real.pi_pos, add_neg_cancel, Real.rpow_zero]
  rw [expPowerNormConst]
  calc
    2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.Gamma ((Fintype.card ι : ℝ) / 2) *
        (q * Real.Gamma ((Fintype.card ι : ℝ) / 2) /
          (2 * Real.Gamma ((Fintype.card ι : ℝ) / q)) *
          2 ^ (-(Fintype.card ι : ℝ) / q) * Real.pi ^ (-(Fintype.card ι : ℝ) / 2) *
          ((1 / 2 : ℝ) ^ (-((Fintype.card ι : ℝ) + α) / q) * (1 / q) *
            Real.Gamma (((Fintype.card ι : ℝ) + α) / q)))
      = (q * (1 / q)) * (2 / 2) *
          (Real.Gamma ((Fintype.card ι : ℝ) / 2) / Real.Gamma ((Fintype.card ι : ℝ) / 2)) *
          (Real.pi ^ ((Fintype.card ι : ℝ) / 2) * Real.pi ^ (-(Fintype.card ι : ℝ) / 2)) *
          ((1 / 2 : ℝ) ^ (-((Fintype.card ι : ℝ) + α) / q) *
            2 ^ (-(Fintype.card ι : ℝ) / q)) *
          Real.Gamma (((Fintype.card ι : ℝ) + α) / q) /
          Real.Gamma ((Fintype.card ι : ℝ) / q) := by ring
    _ = 1 * 1 * 1 * 1 * 2 ^ (α / q) * Real.Gamma (((Fintype.card ι : ℝ) + α) / q) /
          Real.Gamma ((Fintype.card ι : ℝ) / q) := by
        rw [mul_one_div_cancel hq.ne', div_self two_ne_zero, div_self hG1, hpipow, h2pow]
    _ = 2 ^ (α / q) * Real.Gamma (((Fintype.card ι : ℝ) + α) / q) /
          Real.Gamma ((Fintype.card ι : ℝ) / q) := by ring

/-- The standard multivariate exponential power density integrates to `1` over `EuclideanSpace ℝ ι`
when `[Nonempty ι]` and `0 < q`. -/
theorem integral_expPowerPDFReal_zero_one [Nonempty ι] {q : ℝ} (hq : 0 < q) :
    ∫ z : EuclideanSpace ℝ ι, expPowerPDFReal 0 (1 : Matrix ι ι ℝ) q z = 1 := by
  have hd : -(Fintype.card ι : ℝ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have h := integral_norm_rpow_expPowerMeasure_zero_one (ι := ι) hq hd
  rw [integral_expPowerMeasure_eq] at h
  simp only [Real.rpow_zero, smul_eq_mul, mul_one, zero_div, add_zero] at h
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hG : Real.Gamma ((Fintype.card ι : ℝ) / q) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [one_mul, div_self hG] at h
  exact h

/-- The `ℝ≥0∞`-valued density `expPowerPDF μ Sigma q` has total Lebesgue integral `1` when
`[Nonempty ι]`, `0 < q`, and `Sigma.PosDef`. -/
theorem lintegral_expPowerPDF_eq_one [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    ∫⁻ x : EuclideanSpace ℝ ι, expPowerPDF μ Sigma q x = 1 := by
  have h01 : ∫⁻ z : EuclideanSpace ℝ ι, expPowerPDF 0 (1 : Matrix ι ι ℝ) q z = 1 := by
    have hint : Integrable (expPowerPDFReal 0 (1 : Matrix ι ι ℝ) q) := by
      have hd : -(Fintype.card ι : ℝ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      have h := integrable_norm_rpow_expPowerMeasure_zero_one (ι := ι) hq (α := 0) hd
      rw [integrable_expPowerMeasure_iff] at h
      simpa using h
    simp_rw [expPowerPDF_def]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ (expPowerPDFReal_nonneg 0 (1 : Matrix ι ι ℝ) q)),
      integral_expPowerPDFReal_zero_one hq, ENNReal.ofReal_one]
  have hmap := congrArg (fun ν : Measure (EuclideanSpace ℝ ι) ↦ ν univ)
    (map_affine_expPowerMeasure_zero_one hq hS μ)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    expPowerMeasure_def, expPowerMeasure_def, withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h01] at hmap
  exact hmap.symm

/-- For `[Nonempty ι]`, `0 < q`, and `Sigma.PosDef`, `expPowerMeasure μ Sigma q` is a probability
measure. -/
theorem isProbabilityMeasure_expPowerMeasure [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (expPowerMeasure μ Sigma q) where
  measure_univ := by
    rw [expPowerMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_expPowerPDF_eq_one hq hS μ]

/-- `expPowerMeasure μ Sigma q` is a probability measure if and only if `Nonempty ι`, `0 < q`, and
`Sigma.PosDef`. -/
@[simp]
theorem isProbabilityMeasure_expPowerMeasure_iff (μ : EuclideanSpace ℝ ι)
    (Sigma : Matrix ι ι ℝ) (q : ℝ) :
    IsProbabilityMeasure (expPowerMeasure μ Sigma q) ↔ Nonempty ι ∧ 0 < q ∧ Sigma.PosDef := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hq, hS⟩ ↦ isProbabilityMeasure_expPowerMeasure hq hS μ⟩
  have hne : Nonempty ι := by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    have h0 : expPowerPDF μ Sigma q = 0 := by
      funext x
      by_cases hqS : 0 < q ∧ Sigma.PosDef
      · simp [expPowerPDF_of_pos hqS.1 hqS.2, expPowerNormConst, Real.Gamma_zero]
      · exact expPowerPDF_of_not hqS μ x
    have hm0 : expPowerMeasure μ Sigma q = 0 := by
      rw [expPowerMeasure_def, h0, withDensity_zero]
    rw [hm0] at h
    exact not_isProbabilityMeasure_zero h
  refine ⟨hne, ?_⟩
  by_contra hqS
  rw [expPowerMeasure_of_not hqS] at h
  exact not_isProbabilityMeasure_zero h

/-- `expPowerMeasure μ Sigma q` is a finite measure for every choice of parameters. -/
instance isFiniteMeasure_expPowerMeasure (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ)
    (q : ℝ) : IsFiniteMeasure (expPowerMeasure μ Sigma q) := by
  by_cases h : Nonempty ι ∧ 0 < q ∧ Sigma.PosDef
  · have : Nonempty ι := h.1
    have := isProbabilityMeasure_expPowerMeasure h.2.1 h.2.2 μ
    infer_instance
  · have hm0 : expPowerMeasure μ Sigma q = 0 := by
      by_cases hqS : 0 < q ∧ Sigma.PosDef
      · have hempty : IsEmpty ι := not_nonempty_iff.mp fun hne ↦ h ⟨hne, hqS⟩
        have h0 : expPowerPDF μ Sigma q = 0 := by
          funext x
          simp [expPowerPDF_of_pos hqS.1 hqS.2, expPowerNormConst, Real.Gamma_zero]
        rw [expPowerMeasure_def, h0, withDensity_zero]
      · exact expPowerMeasure_of_not hqS μ
    rw [hm0]
    infer_instance

/-- The real-valued density `expPowerPDFReal μ Sigma q` is Lebesgue integrable for all
parameters. -/
theorem integrable_expPowerPDFReal (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ) :
    Integrable (expPowerPDFReal μ Sigma q) := by
  have h1 : Integrable (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)) (expPowerMeasure μ Sigma q) :=
    integrable_const 1
  rw [integrable_expPowerMeasure_iff] at h1
  simpa using h1

/-- The real-valued density `expPowerPDFReal μ Sigma q` integrates to `1` when `[Nonempty ι]`,
`0 < q`, and `Sigma.PosDef`. -/
theorem integral_expPowerPDFReal [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι, expPowerPDFReal μ Sigma q x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (expPowerPDFReal_nonneg μ Sigma q))
    (measurable_expPowerPDFReal μ Sigma q).aestronglyMeasurable]
  simp_rw [← expPowerPDF_def]
  rw [lintegral_expPowerPDF_eq_one hq hS μ, ENNReal.toReal_one]

/-- A random vector with law `expPowerMeasure μ Sigma q` admits a Lebesgue density (`HasPDF`). -/
theorem hasPDF_expPowerMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {Sigma : Matrix ι ι ℝ} {q : ℝ}
    (hX : HasLaw X (expPowerMeasure μ Sigma q) P) : HasPDF X P := by
  rw [expPowerMeasure_def] at hX
  exact hX.hasPDF (aemeasurable_expPowerPDF μ Sigma q volume)

/-- The Lebesgue density of a random vector with law `expPowerMeasure μ Sigma q` agrees almost
everywhere with `expPowerPDF μ Sigma q`. -/
theorem pdf_expPowerMeasure_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {Sigma : Matrix ι ι ℝ} {q : ℝ}
    (hX : HasLaw X (expPowerMeasure μ Sigma q) P) :
    pdf X P =ᵐ[volume] expPowerPDF μ Sigma q := by
  rw [expPowerMeasure_def] at hX
  exact hX.pdf_eq (aemeasurable_expPowerPDF μ Sigma q volume)

/-- The Radon–Nikodym derivative of `expPowerMeasure μ Sigma q` with respect to Lebesgue measure
is `expPowerPDF μ Sigma q`. -/
theorem rnDeriv_expPowerMeasure (μ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (q : ℝ) :
    (expPowerMeasure μ Sigma q).rnDeriv volume =ᵐ[volume] expPowerPDF μ Sigma q := by
  rw [expPowerMeasure_def]
  exact Measure.rnDeriv_withDensity _ (measurable_expPowerPDF μ Sigma q)

end MomentsAndNormalization

/-! ### Special Cases and Elliptical Symmetry Bridges -/

section SpecialCases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At shape `q = 2`, in nonempty dimension with positive-definite `Sigma`, `expPowerPDFReal`
agrees with `TauCeti.Probability.multivariateGaussianPDFReal`. -/
theorem expPowerPDFReal_two [Nonempty ι] {Sigma : Matrix ι ι ℝ} (hS : Sigma.PosDef)
    (μ x : EuclideanSpace ℝ ι) :
    expPowerPDFReal μ Sigma 2 x =
      TauCeti.Probability.multivariateGaussianPDFReal μ Sigma x := by
  rw [expPowerPDFReal_of_pos two_pos hS, expPowerNormConst_two Fintype.card_pos,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  have h22 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h22, Real.rpow_one]

/-- At shape `q = 2`, in nonempty dimension with positive-definite `Sigma`, `expPowerMeasure`
coincides with `multivariateGaussian`. -/
theorem expPowerMeasure_two [Nonempty ι] {Sigma : Matrix ι ι ℝ} (hS : Sigma.PosDef)
    (μ : EuclideanSpace ℝ ι) :
    expPowerMeasure μ Sigma 2 = multivariateGaussian μ Sigma := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ, expPowerMeasure_def]
  congr 1
  funext x
  rw [expPowerPDF_def, TauCeti.Probability.multivariateGaussianPDF_def,
    expPowerPDFReal_two hS μ x]

/-- At location `0`, scatter `1`, and shape `q = 2` (in nonempty dimension), `expPowerMeasure`
coincides with `stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem expPowerMeasure_zero_one_two [Nonempty ι] :
    expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) 2 =
      stdGaussian (EuclideanSpace ℝ ι) := by
  rw [expPowerMeasure_two Matrix.PosDef.one 0, multivariateGaussian_zero_one]

/-- **One-dimensional generalized normal bridge**: on `EuclideanSpace ℝ (Fin 1)`, pushing
`expPowerMeasure μ ((σ ^ 2) • 1) q` (`σ > 0`, `q > 0`) forward to its unique coordinate yields
`TauCeti.Probability.generalizedNormalMeasure (μ 0) (2 ^ (1 / q) * σ) q`. -/
theorem map_apply_zero_expPowerMeasure_fin_one {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin 1)) :
    (expPowerMeasure μ ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q).map (fun x ↦ x 0) =
      TauCeti.Probability.generalizedNormalMeasure (μ 0) (2 ^ (1 / q) * σ) q := by
  let φ : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t ↦ EuclideanSpace.single 0 t
      invFun := fun x ↦ x 0
      left_inv := fun t ↦ by simp
      right_inv := fun x ↦ by ext i; fin_cases i; simp
      map_add' := fun s t ↦ by ext i; fin_cases i; simp
      map_smul' := fun a t ↦ by ext i; fin_cases i; simp
      norm_map' := fun t ↦ by simp [PiLp.norm_single] }
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 1))).map
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = volume :=
    φ.symm.measurePreserving.map_eq
  have hcoe : (φ.symm.toHomeomorph.toMeasurableEquiv : EuclideanSpace ℝ (Fin 1) → ℝ) =
      fun x ↦ x 0 := rfl
  have hcoe_symm : ∀ t : ℝ, φ.symm.toHomeomorph.toMeasurableEquiv.symm t =
      EuclideanSpace.single (0 : Fin 1) t := fun _ ↦ rfl
  have hmap : (expPowerMeasure μ ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q).map
        (fun x ↦ x 0) =
      volume.withDensity (fun t : ℝ ↦
        expPowerPDF μ ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q
          (EuclideanSpace.single 0 t)) := by
    rw [expPowerMeasure_def, ← hcoe, MeasurableEquiv.map_withDensity, hcoe, hvol]
    simp_rw [hcoe_symm]
  rw [hmap, TauCeti.Probability.generalizedNormalMeasure_eq_withDensity]
  congr 1
  funext t
  have hs_pos : 0 < 2 ^ (1 / q) * σ := mul_pos (Real.rpow_pos_of_pos two_pos _) hσ
  rw [expPowerPDF_def, TauCeti.Probability.generalizedNormalPDF_eq_ofReal,
    expPowerPDFReal_smul_one hq hσ, Fintype.card_fin, Nat.cast_one, expPowerNormConst_one,
    TauCeti.Probability.generalizedNormalPDFReal_of_pos hs_pos hq]
  have hnorm : ‖EuclideanSpace.single (0 : Fin 1) t - μ‖ = |t - μ 0| := by
    have hsub : EuclideanSpace.single (0 : Fin 1) t - μ =
        EuclideanSpace.single (0 : Fin 1) (t - μ 0) := by
      ext i
      fin_cases i
      simp
    rw [hsub, PiLp.norm_single, Real.norm_eq_abs]
  have hconst : q / (2 ^ (1 + 1 / q) * Real.Gamma (1 / q)) * σ ^ (-(1 : ℝ)) =
      q / (2 * (2 ^ (1 / q) * σ) * Real.Gamma q⁻¹) := by
    rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_neg_one, one_div]
    ring
  have hexp : - (|t - μ 0| / σ) ^ q / 2 = - |(t - μ 0) / (2 ^ (1 / q) * σ)| ^ q := by
    have h2 : (2 : ℝ) = (2 ^ (1 / q)) ^ q := by
      rw [← Real.rpow_mul two_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one]
    rw [abs_div, abs_of_pos hs_pos, Real.div_rpow (abs_nonneg _) hs_pos.le,
      Real.div_rpow (abs_nonneg _) hσ.le, Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hσ.le]
    nth_rw 1 [h2]
    ring
  rw [hnorm, hconst, hexp]

/-- Every centered isotropic exponential power measure `expPowerMeasure 0 ((σ ^ 2) • 1) q` is
spherically symmetric (`IsSphericallySymmetric`). -/
theorem isSphericallySymmetric_expPowerMeasure_zero_smul (σ q : ℝ) :
    IsSphericallySymmetric (expPowerMeasure (0 : EuclideanSpace ℝ ι)
      ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) := by
  rw [isSphericallySymmetric_iff]
  intro U
  rcases isEmpty_or_nonempty ι with hempty | hne
  · have h0 : expPowerPDF (0 : EuclideanSpace ℝ ι) ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q = 0 := by
      funext x
      by_cases hqS : 0 < q ∧ ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef
      · simp [expPowerPDF_of_pos hqS.1 hqS.2, expPowerNormConst, Real.Gamma_zero]
      · exact expPowerPDF_of_not hqS 0 x
    have hm0 : expPowerMeasure (0 : EuclideanSpace ℝ ι) ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q = 0 := by
      rw [expPowerMeasure_def, h0, withDensity_zero]
    rw [hm0, Measure.map_zero]
  · obtain ⟨i₀⟩ := hne
    by_cases h : 0 < q ∧ σ ≠ 0
    · rcases h with ⟨hq, hσ⟩
      have habs : 0 < |σ| := abs_pos.mpr hσ
      have hsq : |σ| ^ 2 = σ ^ 2 := sq_abs σ
      rw [← hsq, expPowerMeasure_def]
      have hvol : (volume : Measure (EuclideanSpace ℝ ι)).map U = volume :=
        U.measurePreserving.map_eq
      have htrans := U.toHomeomorph.toMeasurableEquiv.map_withDensity
        (volume : Measure (EuclideanSpace ℝ ι))
        (expPowerPDF 0 ((|σ| ^ 2) • (1 : Matrix ι ι ℝ)) q)
      have hsymm : ∀ x : EuclideanSpace ℝ ι,
          U.toHomeomorph.toMeasurableEquiv.symm x = U.symm x := fun _ ↦ rfl
      simp only [LinearIsometryEquiv.coe_toHomeomorph, Homeomorph.toMeasurableEquiv_coe,
        hvol, hsymm] at htrans
      rw [htrans]
      congr 1
      funext x
      rw [expPowerPDF_def, expPowerPDF_def, expPowerPDFReal_smul_one hq habs,
        expPowerPDFReal_smul_one hq habs]
      simp only [sub_zero, LinearIsometryEquiv.norm_map]
    · have hnot : ¬ (0 < q ∧ ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef) := by
        rintro ⟨hq, hS⟩
        apply h ⟨hq, ?_⟩
        rintro rfl
        rw [zero_pow two_ne_zero, zero_smul] at hS
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2
          (x := Pi.single i₀ (1 : ℝ)) (by simp)
        simp at hpos
      rw [expPowerMeasure_of_not hnot, Measure.map_zero]

/-- For `0 < q` and `Sigma.PosDef`, `expPowerMeasure μ Sigma q` admits an explicit elliptical
representation `IsEllipticalWith μ (CFC.sqrt Sigma) (expPowerMeasure 0 1 q)`. -/
theorem exists_isEllipticalWith_expPowerMeasure {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    ∃ P : Matrix ι ι ℝ, P * Pᵀ = Sigma ∧
      IsEllipticalWith μ P (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q)
        (expPowerMeasure μ Sigma q) := by
  refine ⟨CFC.sqrt Sigma, ?_, ?_, ?_⟩
  · have hsymm : (CFC.sqrt Sigma)ᵀ = CFC.sqrt Sigma := by
      have hH : (CFC.sqrt Sigma).IsHermitian := (CFC.sqrt_nonneg Sigma).isSelfAdjoint
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
    rw [hsymm]
    exact CFC.sqrt_mul_sqrt_self Sigma hS.posSemidef.nonneg
  · simpa using isSphericallySymmetric_expPowerMeasure_zero_smul (ι := ι) 1 q
  · rw [← map_affine_expPowerMeasure_zero_one hq hS μ]
    congr 1
    funext z
    rw [ellipticalTransform_apply, add_comm]
    rfl

/-- For `[Nonempty ι]`, `0 < q`, and `Sigma.PosDef`, `expPowerMeasure μ Sigma q` is elliptically
symmetric (`IsEllipticallySymmetric`). -/
theorem isEllipticallySymmetric_expPowerMeasure [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    IsEllipticallySymmetric (expPowerMeasure μ Sigma q) := by
  obtain ⟨P, _, hEll⟩ := exists_isEllipticalWith_expPowerMeasure hq hS μ
  exact ⟨μ, P, expPowerMeasure 0 (1 : Matrix ι ι ℝ) q,
    isProbabilityMeasure_expPowerMeasure hq Matrix.PosDef.one 0, hEll⟩

end SpecialCases

/-! ### Concrete `Fin 2` Examples -/

section Witnesses

/-- Positive non-Gaussian example: on `EuclideanSpace ℝ (Fin 2)`, the shifted non-isotropic
exponential power distribution with shape `q = 3` and scatter `diag(4, 1)` is an elliptically
symmetric probability measure. -/
theorem expPowerMeasure_fin_two_witness :
    IsProbabilityMeasure
        (expPowerMeasure (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (Matrix.diagonal ![4, 1]) 3) ∧
      IsEllipticallySymmetric
        (expPowerMeasure (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (Matrix.diagonal ![4, 1]) 3) := by
  have hS : (Matrix.diagonal ![(4 : ℝ), 1]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  exact ⟨isProbabilityMeasure_expPowerMeasure (by norm_num) hS _,
    isEllipticallySymmetric_expPowerMeasure (by norm_num) hS _⟩

/-- Degenerate shape boundary example: at nonpositive shape `q = 0`, `expPowerMeasure` on
`EuclideanSpace ℝ (Fin 2)` vanishes and is not a probability measure. -/
theorem not_isProbabilityMeasure_expPowerMeasure_zero_shape_fin_two :
    ¬ IsProbabilityMeasure
      (expPowerMeasure (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) := by
  rw [isProbabilityMeasure_expPowerMeasure_iff]
  norm_num

/-- Degenerate scatter boundary example: at zero scatter `0`, `expPowerMeasure` on
`EuclideanSpace ℝ (Fin 2)` vanishes and is not a probability measure. -/
theorem not_isProbabilityMeasure_expPowerMeasure_zero_scale_fin_two :
    ¬ IsProbabilityMeasure
      (expPowerMeasure (0 : EuclideanSpace ℝ (Fin 2)) (0 : Matrix (Fin 2) (Fin 2) ℝ) 2) := by
  rw [isProbabilityMeasure_expPowerMeasure_iff]
  rintro ⟨_, _, hS⟩
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2
    (x := Pi.single (0 : Fin 2) (1 : ℝ)) (by simp)
  simp at hpos

end Witnesses

end ProbabilityTheory
