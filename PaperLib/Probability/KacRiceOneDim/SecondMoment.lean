module

public import PaperLib.Probability.KacRiceOneDim.FirstMoment
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# One-Dimensional Kac–Rice 2-Jet Density and Separated Second Moment

Reusable foundations under standard Lean axioms for the canonical one-dimensional second-moment
Kac–Rice jet density `kacRiceDensity2` and the separated-interval product zero-count Kac–Rice
theorem for centered `C²` Gaussian processes:
1. **2-jet covariance and second-moment Kac–Rice density**: `2 × 2` blocks `kacCovBlock11`,
   `kacCovBlock12`, `kacCovBlock22`, the `4 × 4` block 2-jet covariance matrix `kacCovQuad`, its
   Schur complement `kacSchurCov`, and the canonical second-moment Kac–Rice density
   `kacRiceDensity2`, together with `det_kacCovQuad_eq`, `kacSchurCov_posDef`,
   `kacRiceDensity2_nonneg`, and the 4D Gaussian density identity
   `kacRiceDensity2_eq_integral_multivariateGaussianPDFReal`.
2. **Kernel continuity, measurability, and separated-interval second moment**: off-diagonal
   continuity `continuousOn_offDiag_kacRiceDensity2`, box measurability
   `aestronglyMeasurable_kacRiceDensity2_Icc`, and exact `ℝ≥0∞` product zero-count expectation on
   disjoint subintervals `[a₁, b₁]` and `[a₂, b₂]` (`lintegral_ncard_zeroSet_mul_Icc_disjoint_eq`)
   via 4D finite-difference Gaussian densities and dominated kernel continuity.

## Main declarations

- `ProbabilityTheory`: `kacCovBlock11`, `kacCovBlock12`, `kacCovBlock22`, `kacCovQuad`,
  `kacSchurCov`, `det_kacCovQuad_eq`, `kacSchurCov_posDef`, `kacRiceDensity2`,
  `kacRiceDensity2_eq_integral_multivariateGaussianPDFReal`, `continuousOn_kacCovQuad`,
  `continuousOn_offDiag_kacRiceDensity2`, `aestronglyMeasurable_kacRiceDensity2_Icc`,
  `lintegral_ncard_zeroSet_mul_Icc_disjoint_eq`

## References

* Louis Gass, *Variance of the number of zeros of dependent Gaussian trigonometric polynomials*,
  arXiv:2103.08002 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Elementwise

namespace ProbabilityTheory

/-! ### 2-Jet Covariance Matrices and Second-Moment Kac–Rice Density -/

/-- Value-value `2 × 2` covariance block `!![r s s, r s t; r t s, r t t]` of `(Y s, Y t)`. -/
def kacCovBlock11 (r : ℝ → ℝ → ℝ) (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r s s, r s t; r t s, r t t]

/-- Defining equation for `kacCovBlock11`. -/
theorem kacCovBlock11_def (r : ℝ → ℝ → ℝ) (s t : ℝ) :
    kacCovBlock11 r s t = !![r s s, r s t; r t s, r t t] := rfl

/-- Value-derivative `2 × 2` cross-covariance block `!![r01 s s, r01 s t; r01 t s, r01 t t]`
between `(Y s, Y t)` and `(Y' s, Y' t)`. -/
def kacCovBlock12 (r : ℝ → ℝ → ℝ) (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r01 r s s, r01 r s t; r01 r t s, r01 r t t]

/-- Defining equation for `kacCovBlock12`. -/
theorem kacCovBlock12_def (r : ℝ → ℝ → ℝ) (s t : ℝ) :
    kacCovBlock12 r s t = !![r01 r s s, r01 r s t; r01 r t s, r01 r t t] := rfl

/-- Derivative-derivative `2 × 2` covariance block `!![r11 s s, r11 s t; r11 t s, r11 t t]` of
`(Y' s, Y' t)`. -/
def kacCovBlock22 (r : ℝ → ℝ → ℝ) (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r11 r s s, r11 r s t; r11 r t s, r11 r t t]

/-- Defining equation for `kacCovBlock22`. -/
theorem kacCovBlock22_def (r : ℝ → ℝ → ℝ) (s t : ℝ) :
    kacCovBlock22 r s t = !![r11 r s s, r11 r s t; r11 r t s, r11 r t t] := rfl

/-- The `4 × 4` block 2-jet covariance matrix of `(Y s, Y t, Y' s, Y' t)` indexed by
`Fin 2 ⊕ Fin 2`. -/
def kacCovQuad (r : ℝ → ℝ → ℝ) (s t : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (kacCovBlock11 r s t) (kacCovBlock12 r s t)
    (kacCovBlock12 r s t)ᵀ (kacCovBlock22 r s t)

/-- Defining equation for `kacCovQuad`. -/
theorem kacCovQuad_def (r : ℝ → ℝ → ℝ) (s t : ℝ) :
    kacCovQuad r s t = Matrix.fromBlocks (kacCovBlock11 r s t) (kacCovBlock12 r s t)
      (kacCovBlock12 r s t)ᵀ (kacCovBlock22 r s t) := rfl

/-- Conditional `2 × 2` covariance matrix (Schur complement) of `(Y' s, Y' t)` given
`Y s = Y t = 0`. -/
def kacSchurCov (r : ℝ → ℝ → ℝ) (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  kacCovBlock22 r s t - (kacCovBlock12 r s t)ᵀ * (kacCovBlock11 r s t)⁻¹ * kacCovBlock12 r s t

/-- Defining equation for `kacSchurCov`. -/
theorem kacSchurCov_def (r : ℝ → ℝ → ℝ) (s t : ℝ) :
    kacSchurCov r s t =
      kacCovBlock22 r s t -
        (kacCovBlock12 r s t)ᵀ * (kacCovBlock11 r s t)⁻¹ * kacCovBlock12 r s t := rfl

/-- Block determinant factorization of `kacCovQuad` when `kacCovBlock11 r s t` is invertible. -/
theorem det_kacCovQuad_eq {r : ℝ → ℝ → ℝ} {s t : ℝ} (h11 : IsUnit (kacCovBlock11 r s t).det) :
    (kacCovQuad r s t).det = (kacCovBlock11 r s t).det * (kacSchurCov r s t).det := by
  have : Invertible (kacCovBlock11 r s t) := Matrix.invertibleOfIsUnitDet _ h11
  simpa [kacCovQuad_def, kacSchurCov_def, Matrix.invOf_eq_nonsing_inv] using
    Matrix.det_fromBlocks₁₁ (kacCovBlock11 r s t) (kacCovBlock12 r s t)
      (kacCovBlock12 r s t)ᵀ (kacCovBlock22 r s t)

/-- Positive definiteness of `kacCovQuad r s t` implies positive definiteness of both the
value-value block `kacCovBlock11 r s t` and the Schur complement `kacSchurCov r s t`. -/
theorem kacSchurCov_posDef {r : ℝ → ℝ → ℝ} {s t : ℝ} (hpos : (kacCovQuad r s t).PosDef) :
    (kacCovBlock11 r s t).PosDef ∧ (kacSchurCov r s t).PosDef := by
  have h11 : (kacCovBlock11 r s t).PosDef := by
    rw [show kacCovBlock11 r s t = (kacCovQuad r s t).submatrix Sum.inl Sum.inl by
      ext i j; simp [kacCovQuad_def]]
    exact hpos.submatrix Sum.inl_injective
  refine ⟨h11, ?_⟩
  have hdet11 : IsUnit (kacCovBlock11 r s t).det := isUnit_iff_ne_zero.2 h11.det_pos.ne'
  have : Invertible (kacCovBlock11 r s t) := Matrix.invertibleOfIsUnitDet _ hdet11
  have : Invertible (Matrix.fromBlocks (kacCovBlock11 r s t) (kacCovBlock12 r s t)
      (kacCovBlock12 r s t)ᵀ (kacCovBlock22 r s t)) :=
    Matrix.invertibleOfIsUnitDet _ (by
      simpa [kacCovQuad_def] using isUnit_iff_ne_zero.2 hpos.det_pos.ne')
  have : Invertible (kacCovBlock22 r s t -
      (kacCovBlock12 r s t)ᵀ * ⅟(kacCovBlock11 r s t) * kacCovBlock12 r s t) :=
    Matrix.invertibleOfFromBlocks₁₁Invertible _ _ _ _
  have hsub : ((kacCovQuad r s t)⁻¹.submatrix Sum.inr Sum.inr).PosDef :=
    hpos.inv.submatrix Sum.inr_injective
  have hblock : (kacCovQuad r s t)⁻¹.submatrix Sum.inr Sum.inr = (kacSchurCov r s t)⁻¹ := by
    rw [kacCovQuad_def, ← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
    ext i j; simp [kacSchurCov_def, Matrix.invOf_eq_nonsing_inv]
  rw [hblock] at hsub
  simpa using hsub.inv

/-- Canonical 1D second-moment Kac–Rice density `ρ₂(s, t)`: vanishes on the diagonal `s = t`, and
off the diagonal equals `((2π)² √(det (kacCovQuad r s t)))⁻¹` times the bivariate integral
`∫ y : ℝ², |y₀| |y₁| exp(-1/2 ⟪y, (kacSchurCov r s t)⁻¹ y⟫)`. -/
def kacRiceDensity2 (r : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  if s = t then 0
  else
    ((2 * Real.pi) ^ 2 * √((kacCovQuad r s t).det))⁻¹ *
      ∫ y : EuclideanSpace ℝ (Fin 2),
        |y 0| * |y 1| * Real.exp (-(1 / 2 : ℝ) * ⟪y, (kacSchurCov r s t)⁻¹.toEuclideanLin y⟫)

/-- Defining equation for `kacRiceDensity2`. -/
theorem kacRiceDensity2_def (r : ℝ → ℝ → ℝ) (s t : ℝ) :
    kacRiceDensity2 r s t =
      if s = t then 0
      else
        ((2 * Real.pi) ^ 2 * √((kacCovQuad r s t).det))⁻¹ *
          ∫ y : EuclideanSpace ℝ (Fin 2),
            |y 0| * |y 1| *
              Real.exp (-(1 / 2 : ℝ) * ⟪y, (kacSchurCov r s t)⁻¹.toEuclideanLin y⟫) := rfl

/-- On the diagonal `s = t`, `kacRiceDensity2 r s s = 0`. -/
@[simp, grind =]
theorem kacRiceDensity2_diag (r : ℝ → ℝ → ℝ) (s : ℝ) : kacRiceDensity2 r s s = 0 := by
  simp [kacRiceDensity2_def]

/-- `kacRiceDensity2 r s t` is nonnegative for every `r` and all `s, t : ℝ`. -/
theorem kacRiceDensity2_nonneg (r : ℝ → ℝ → ℝ) (s t : ℝ) : 0 ≤ kacRiceDensity2 r s t := by
  rw [kacRiceDensity2_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.2 (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
      (integral_nonneg fun _ ↦ by positivity)

/-- Connection between `kacRiceDensity2` and the 4D centered Gaussian density
`TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad r s t)` at `(0, 0, y₀, y₁)`:
for `s ≠ t` and `(kacCovQuad r s t).PosDef`, the `(inr, inr)` block of `(kacCovQuad r s t)⁻¹` is
`(kacSchurCov r s t)⁻¹`, yielding exact equality of the Gaussian integrals. -/
theorem kacRiceDensity2_eq_integral_multivariateGaussianPDFReal {r : ℝ → ℝ → ℝ} {s t : ℝ}
    (hst : s ≠ t) (hpos : (kacCovQuad r s t).PosDef) :
    kacRiceDensity2 r s t =
      ∫ y : EuclideanSpace ℝ (Fin 2),
        |y 0| * |y 1| *
          TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad r s t)
            (WithLp.toLp 2 (Sum.elim 0 y)) := by
  obtain ⟨h11, _⟩ := kacSchurCov_posDef hpos
  have : Invertible (kacCovBlock11 r s t) :=
    Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 h11.det_pos.ne')
  have : Invertible (Matrix.fromBlocks (kacCovBlock11 r s t) (kacCovBlock12 r s t)
      (kacCovBlock12 r s t)ᵀ (kacCovBlock22 r s t)) :=
    Matrix.invertibleOfIsUnitDet _ (by
      simpa [kacCovQuad_def] using isUnit_iff_ne_zero.2 hpos.det_pos.ne')
  have : Invertible (kacCovBlock22 r s t -
      (kacCovBlock12 r s t)ᵀ * ⅟(kacCovBlock11 r s t) * kacCovBlock12 r s t) :=
    Matrix.invertibleOfFromBlocks₁₁Invertible _ _ _ _
  have hblock : (kacCovQuad r s t)⁻¹.submatrix Sum.inr Sum.inr = (kacSchurCov r s t)⁻¹ := by
    rw [kacCovQuad_def, ← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
    ext i j; simp [kacSchurCov_def, Matrix.invOf_eq_nonsing_inv]
  have hquad : ∀ y : EuclideanSpace ℝ (Fin 2),
      ⟪WithLp.toLp 2 (Sum.elim (0 : Fin 2 → ℝ) y),
        (kacCovQuad r s t)⁻¹.toEuclideanLin (WithLp.toLp 2 (Sum.elim 0 y))⟫ =
        ⟪y, (kacSchurCov r s t)⁻¹.toEuclideanLin y⟫ := fun y ↦ by
    rw [← hblock]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hc : (2 * Real.pi) ^ (-(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / 2) *
      (kacCovQuad r s t).det ^ (-(1 : ℝ) / 2) =
      ((2 * Real.pi) ^ 2 * √((kacCovQuad r s t).det))⁻¹ := by
    have hcard : -(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / 2 = -((2 : ℕ) : ℝ) := by norm_num
    rw [hcard, Real.rpow_neg (by positivity), Real.rpow_natCast,
      show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hpos.det_pos.le,
      ← Real.sqrt_eq_rpow, mul_inv]
  rw [kacRiceDensity2_def, ite_eq_right_iff.2 fun h ↦ absurd h hst, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [sub_zero, hc, hquad y]
  rw [show -⟪y, (kacSchurCov r s t)⁻¹.toEuclideanLin y⟫ / 2 =
      -(1 / 2 : ℝ) * ⟪y, (kacSchurCov r s t)⁻¹.toEuclideanLin y⟫ by ring]
  ring

/-- Joint continuity of `(s, t) ↦ kacCovQuad r s t` on `U ×ˢ U` for a symmetric `C²` covariance
kernel `r`. -/
theorem continuousOn_kacCovQuad {U : Set ℝ} (hU : IsOpen U) {r : ℝ → ℝ → ℝ}
    (hr_symm : ∀ s t, r s t = r t s) (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ kacCovQuad r p.1 p.2) (U ×ˢ U) := by
  obtain ⟨_, _, _, _, hcr, _, hcr01, hcr11⟩ :=
    hasDerivAt_and_continuousOn_r10_r01_r11 hU hr_symm hcov_reg
  have h11 : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.1)) (U ×ˢ U) (U ×ˢ U) := fun p hp ↦ ⟨hp.1, hp.1⟩
  have h12 : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2)) (U ×ˢ U) (U ×ˢ U) := fun _ hp ↦ hp
  have h21 : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1)) (U ×ˢ U) (U ×ˢ U) := fun p hp ↦ ⟨hp.2, hp.1⟩
  have h22 : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.2)) (U ×ˢ U) (U ×ˢ U) := fun p hp ↦ ⟨hp.2, hp.2⟩
  have c11 : Continuous fun p : ℝ × ℝ ↦ (p.1, p.1) := continuous_fst.prodMk continuous_fst
  have c12 : Continuous fun p : ℝ × ℝ ↦ (p.1, p.2) := continuous_id
  have c21 : Continuous fun p : ℝ × ℝ ↦ (p.2, p.1) := continuous_snd.prodMk continuous_fst
  have c22 : Continuous fun p : ℝ × ℝ ↦ (p.2, p.2) := continuous_snd.prodMk continuous_snd
  refine continuousOn_pi.2 fun α ↦ continuousOn_pi.2 fun β ↦ ?_
  rcases α with i | i <;> rcases β with j | j
  · match i, j with
    | 0, 0 => exact hcr.comp c11.continuousOn h11
    | 0, 1 => exact hcr.comp c12.continuousOn h12
    | 1, 0 => exact hcr.comp c21.continuousOn h21
    | 1, 1 => exact hcr.comp c22.continuousOn h22
  · match i, j with
    | 0, 0 => exact hcr01.comp c11.continuousOn h11
    | 0, 1 => exact hcr01.comp c12.continuousOn h12
    | 1, 0 => exact hcr01.comp c21.continuousOn h21
    | 1, 1 => exact hcr01.comp c22.continuousOn h22
  · match i, j with
    | 0, 0 => exact hcr01.comp c11.continuousOn h11
    | 0, 1 => exact hcr01.comp c21.continuousOn h21
    | 1, 0 => exact hcr01.comp c12.continuousOn h12
    | 1, 1 => exact hcr01.comp c22.continuousOn h22
  · match i, j with
    | 0, 0 => exact hcr11.comp c11.continuousOn h11
    | 0, 1 => exact hcr11.comp c12.continuousOn h12
    | 1, 0 => exact hcr11.comp c21.continuousOn h21
    | 1, 1 => exact hcr11.comp c22.continuousOn h22

/-! ### Dominated Continuity of the 4D Sign-Change Kernel -/

private def quadSignKernel (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (h₁ h₂ : ℝ) : ℝ :=
  ∫ d : EuclideanSpace ℝ (Fin 2),
    |d 0| * |d 1| *
      ∫ u in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        TauCeti.Probability.multivariateGaussianPDFReal 0 M
          (WithLp.toLp 2 (Sum.elim ![-h₁ * d 0 * u.1, -h₂ * d 1 * u.2] d))

private lemma quadSignKernel_zero_eq {r : ℝ → ℝ → ℝ} {s t : ℝ} (hst : s ≠ t)
    (hpos : (kacCovQuad r s t).PosDef) :
    quadSignKernel (kacCovQuad r s t) 0 0 = kacRiceDensity2 r s t := by
  rw [quadSignKernel, kacRiceDensity2_eq_integral_multivariateGaussianPDFReal hst hpos]
  refine integral_congr_ae (Eventually.of_forall fun d ↦ ?_)
  have hvec : ∀ u : ℝ × ℝ,
      WithLp.toLp 2 (Sum.elim ![-0 * d 0 * u.1, -0 * d 1 * u.2] d) =
        WithLp.toLp 2 (Sum.elim (0 : Fin 2 → ℝ) d) := fun _ ↦ by
    ext α; rcases α with i | j
    · fin_cases i <;> simp
    · simp
  simp_rw [hvec, setIntegral_const, Measure.real_def]
  have hvol : (volume (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)).toReal = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      mul_one, ENNReal.toReal_one]
  rw [hvol, one_smul]

private lemma integrable_multivariateGaussianPDFReal_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0 M) volume := by
  refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 M).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun x ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal 0 M x‖ₑ) =
      TauCeti.Probability.multivariateGaussianPDF 0 M := by
    ext x
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M x)]
  have hlt :
      (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 M)) Set.univ < ⊤ := by
    rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hM 0]
    exact measure_lt_top _ _
  rwa [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]

private lemma integrable_abs_mul_exp_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun d : EuclideanSpace ℝ (Fin 2) ↦ |d 0| * |d 1| * Real.exp (-a * ‖d‖ ^ 2))
      volume := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := a⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS_pos : S.PosDef := (Matrix.PosDef.one).smul (inv_pos.2 ha)
  have hpdf_int := integrable_multivariateGaussianPDFReal_zero hS_pos
  have hS_inv : S⁻¹ = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv (by simp [S, smul_smul, mul_inv_cancel₀ ha.ne'])
  have hexp_int : Integrable (fun d : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(a / 2) * ‖d‖ ^ 2))
      volume := by
    let c₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    have hc₀ : c₀ ≠ 0 := mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hS_pos.det_pos _).ne'
    refine (hpdf_int.const_mul c₀⁻¹).congr (Eventually.of_forall fun d ↦ ?_)
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
    rw [sub_zero, hS_inv]
    have hq : ⟪d, (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin d⟫ = a * ‖d‖ ^ 2 := by
      rw [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hq]; change c₀⁻¹ * (c₀ * Real.exp (-(a * ‖d‖ ^ 2) / 2)) = _
    rw [← mul_assoc, inv_mul_cancel₀ hc₀, one_mul,
      show -(a * ‖d‖ ^ 2) / 2 = -(a / 2) * ‖d‖ ^ 2 by ring]
  let K : ℝ := max 1 (2 / a)
  have h1d : ∀ u : ℝ, |u| ≤ K * Real.exp ((a / 2) * u ^ 2) := fun u ↦ by
    by_cases hu : |u| ≤ 1
    · calc |u| ≤ 1 := hu
        _ ≤ K := le_max_left _ _
        _ ≤ K * Real.exp ((a / 2) * u ^ 2) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    · have hu1 : 1 < |u| := lt_of_not_ge hu
      calc |u| ≤ |u| * |u| := le_mul_of_one_le_left (abs_nonneg u) hu1.le
        _ = (2 / a) * ((a / 2) * u ^ 2) := by rw [← sq, sq_abs]; field_simp [ha.ne']
        _ ≤ K * Real.exp ((a / 2) * u ^ 2) :=
          mul_le_mul (le_max_right _ _)
            ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
            (by positivity) (by positivity)
  have hmeas : AEStronglyMeasurable
      (fun d : EuclideanSpace ℝ (Fin 2) ↦ |d 0| * |d 1| * Real.exp (-a * ‖d‖ ^ 2)) volume := by
    have c0 : Continuous fun d : EuclideanSpace ℝ (Fin 2) ↦ d 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have c1 : Continuous fun d : EuclideanSpace ℝ (Fin 2) ↦ d 1 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hexp : Continuous fun d : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-a * ‖d‖ ^ 2) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
    exact ((c0.abs.mul c1.abs).mul hexp).aestronglyMeasurable
  refine (hexp_int.const_mul (K ^ 2)).mono' hmeas (Eventually.of_forall fun d ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hnorm_sq : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  calc |d 0| * |d 1| * Real.exp (-a * ‖d‖ ^ 2)
      ≤ (K * Real.exp ((a / 2) * d 0 ^ 2)) * (K * Real.exp ((a / 2) * d 1 ^ 2)) *
          Real.exp (-a * ‖d‖ ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (h1d (d 0)) (h1d (d 1)) (abs_nonneg _) (by positivity)) (by positivity)
    _ = K ^ 2 * (Real.exp ((a / 2) * d 0 ^ 2) * Real.exp ((a / 2) * d 1 ^ 2) *
          Real.exp (-a * ‖d‖ ^ 2)) := by ring
    _ = K ^ 2 * Real.exp (-(a / 2) * ‖d‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, hnorm_sq]; congr 2; ring

private lemma quadSignKernel_pdf_le
    {M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} (hd₀ : 0 < M₀.det)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hq_M₀ : ∀ w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2), c₀ * ‖w‖ ^ 2 ≤ ⟪w, M₀⁻¹.toEuclideanLin w⟫)
    (hd_lo : M₀.det / 2 < M.det)
    (hnorm_op : ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖ < c₀ / 2)
    (x : Fin 2 → ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 (Sum.elim x d)) ≤
      (2 * Real.pi) ^ (-(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / 2) *
        (M₀.det / 2) ^ (-(1 : ℝ) / 2) * Real.exp (-(c₀ / 4) * ‖d‖ ^ 2) := by
  let w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (Sum.elim x d)
  have hw_norm : ‖d‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdiff_le : |⟪w, (M⁻¹ - M₀⁻¹).toEuclideanLin w⟫| ≤ (c₀ / 2) * ‖w‖ ^ 2 := by
    calc |⟪w, (M⁻¹ - M₀⁻¹).toEuclideanLin w⟫|
        ≤ ‖w‖ * ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap w‖ := abs_real_inner_le_norm w _
      _ ≤ ‖w‖ * (‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg w)
      _ = ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖ * ‖w‖ ^ 2 := by ring
      _ ≤ (c₀ / 2) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm_op.le (sq_nonneg _)
  have hq_M : (c₀ / 2) * ‖d‖ ^ 2 ≤ ⟪w, M⁻¹.toEuclideanLin w⟫ := by
    have hsplit : ⟪w, M⁻¹.toEuclideanLin w⟫ =
        ⟪w, M₀⁻¹.toEuclideanLin w⟫ + ⟪w, (M⁻¹ - M₀⁻¹).toEuclideanLin w⟫ := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right]; ring
    linarith [hq_M₀ w, (abs_le.1 hdiff_le).1,
      mul_le_mul_of_nonneg_left hw_norm (half_pos hc₀_pos).le]
  have hdet_rpow : M.det ^ (-(1 : ℝ) / 2) ≤ (M₀.det / 2) ^ (-(1 : ℝ) / 2) := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by linarith),
      Real.rpow_neg (half_pos hd₀).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hd₀) _)
      (Real.rpow_le_rpow (half_pos hd₀).le hd_lo.le (by norm_num))
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only; rw [sub_zero]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hdet_rpow (by positivity))
    (Real.exp_le_exp.2 (by linarith)) (by positivity) (by positivity)

private lemma continuousAt_quadSignKernel
    {e₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ} (hpos : e₀.1.PosDef) :
    ContinuousAt (fun e : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ ↦
      quadSignKernel e.1 e.2.1 e.2.2) e₀ := by
  have : FirstCountableTopology (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
    inferInstanceAs (FirstCountableTopology ((Fin 2 ⊕ Fin 2) → (Fin 2 ⊕ Fin 2) → ℝ))
  let M₀ := e₀.1
  obtain ⟨c₀, _, hc₀_pos, _, hq_lo⟩ := TauCeti.exists_uniform_quadratic_bounds
    (fun _ : Unit ↦ M₀⁻¹) continuous_const (fun _ ↦ hpos.inv)
  have hquad_M₀ : ∀ w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2),
      c₀ * ‖w‖ ^ 2 ≤ ⟪w, M₀⁻¹.toEuclideanLin w⟫ := fun w ↦ by
    have h := (hq_lo () w).1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin, dotProduct_comm]
    rwa [Matrix.toQuadraticForm'_apply] at h
  have hcinv : ContinuousAt (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦ M⁻¹) M₀ :=
    continuousAt_matrix_inv M₀ (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hpos.det_pos.ne')
  let toCLM : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :=
    { toFun M := M.toEuclideanLin.toContinuousLinearMap
      map_add' A B := by ext x; simp [map_add]
      map_smul' c A := by ext x; simp [map_smul] }
  have hclin : ContinuousAt
      (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦
        (M⁻¹).toEuclideanLin.toContinuousLinearMap) M₀ :=
    toCLM.continuous_of_finiteDimensional.continuousAt.comp hcinv
  have hcdet : ContinuousAt
      (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦ M.det) M₀ :=
    continuous_id.matrix_det.continuousAt
  let C_det : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / 2) *
    (M₀.det / 2) ^ (-(1 : ℝ) / 2)
  have hev_M : ∀ᶠ M in 𝓝 M₀, M₀.det / 2 < M.det ∧
      ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖ < c₀ / 2 := by
    have h1 := hcdet.eventually (lt_mem_nhds (half_lt_self hpos.det_pos))
    have h2 : Tendsto (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦
        ‖(M⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖) (𝓝 M₀) (𝓝 0) := by
      have ht := (hclin.sub
        (continuousAt_const (y := (M₀⁻¹).toEuclideanLin.toContinuousLinearMap))).norm.tendsto
      dsimp only [Pi.sub_apply] at ht
      rw [sub_self, norm_zero] at ht
      exact ht.congr fun M ↦ by simp [map_sub]
    exact h1.and (h2.eventually (gt_mem_nhds (half_pos hc₀_pos)))
  have hev : ∀ᶠ e : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ in 𝓝 e₀,
      M₀.det / 2 < e.1.det ∧
        ‖(e.1⁻¹ - M₀⁻¹).toEuclideanLin.toContinuousLinearMap‖ < c₀ / 2 :=
    continuous_fst.continuousAt.eventually hev_M
  let J2 : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hJ2_vol : (volume J2).toReal = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      mul_one, ENNReal.toReal_one]
  let vecOf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ × ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun h₁ h₂ d u ↦ WithLp.toLp 2 (Sum.elim ![-h₁ * d 0 * u.1, -h₂ * d 1 * u.2] d)
  have hvec_cont : Continuous fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
      vecOf p.1.1 p.1.2 p.2.1 p.2.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
    rcases α with i | j
    · match i with
      | 0 => exact (((continuous_fst.comp continuous_fst).neg.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
            (continuous_fst.comp continuous_snd))).mul
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      | 1 => exact (((continuous_snd.comp continuous_fst).neg.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
            (continuous_fst.comp continuous_snd))).mul
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp
        (continuous_fst.comp continuous_snd)
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun d ↦ C_det * (|d 0| * |d 1| * Real.exp (-(c₀ / 4) * ‖d‖ ^ 2))
  refine MeasureTheory.continuousAt_of_dominated ?_ ?_
    ((integrable_abs_mul_exp_norm_sq (a := c₀ / 4) (by positivity)).const_mul C_det)
    (Eventually.of_forall fun d ↦ ?_)
  · refine Eventually.of_forall fun e ↦ ?_
    have hc0 : Continuous fun d : EuclideanSpace ℝ (Fin 2) ↦ |d 0| * |d 1| :=
      ((PiLp.continuous_apply 2 _ 0).abs).mul ((PiLp.continuous_apply 2 _ 1).abs)
    have hmeas_prod : StronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
          TauCeti.Probability.multivariateGaussianPDFReal 0 e.1 (vecOf e.2.1 e.2.2 p.1 p.2)) :=
      ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 e.1).comp
        (hvec_cont.comp (continuous_const.prodMk continuous_id)).measurable).stronglyMeasurable
    exact (hc0.stronglyMeasurable.mul hmeas_prod.integral_prod_right').aestronglyMeasurable
  · refine hev.mono fun e ⟨hd_lo, hnorm_op⟩ ↦ Eventually.of_forall fun d ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 e.1 _))]
    have hJ2_lt : volume J2 < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; simp
    have hle := norm_setIntegral_le_of_norm_le_const (C := C_det * Real.exp (-(c₀ / 4) * ‖d‖ ^ 2))
      hJ2_lt
      (f := fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 e.1 (vecOf e.2.1 e.2.2 d u))
      fun u _ ↦ by
        rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 e.1 _)]
        exact quadSignKernel_pdf_le hpos.det_pos hc₀_pos hquad_M₀ hd_lo hnorm_op _ d
    rw [Measure.real_def, hJ2_vol, mul_one] at hle
    have hinner := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hle)
    calc |d 0| * |d 1| * ∫ u in J2,
          TauCeti.Probability.multivariateGaussianPDFReal 0 e.1 (vecOf e.2.1 e.2.2 d u)
        ≤ |d 0| * |d 1| * (C_det * Real.exp (-(c₀ / 4) * ‖d‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = bound d := by dsimp [bound]; ring
  · refine continuousAt_const.mul ?_
    have hJ2_ne : volume J2 ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; simp
    refine MeasureTheory.continuousAt_of_dominated
      (Eventually.of_forall fun e ↦
        ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 e.1).comp
          (hvec_cont.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))).measurable).aestronglyMeasurable)
      (hev.mono fun e ⟨hd_lo, hnorm_op⟩ ↦ Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 e.1 _)]
        exact quadSignKernel_pdf_le hpos.det_pos hc₀_pos hquad_M₀ hd_lo hnorm_op _ d)
      (integrableOn_const hJ2_ne)
      (Eventually.of_forall fun u ↦ ?_)
    have hw_cont : ContinuousAt
        (fun e : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ ↦ vecOf e.2.1 e.2.2 d u) e₀ :=
      (hvec_cont.comp
        (continuous_snd.prodMk (continuous_const.prodMk continuous_const))).continuousAt
    have hclm_e : ContinuousAt
        (fun e : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ ↦
          e.1⁻¹.toEuclideanLin.toContinuousLinearMap) e₀ :=
      ContinuousAt.comp
        (g := fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦
          M⁻¹.toEuclideanLin.toContinuousLinearMap)
        (f := Prod.fst) hclin continuous_fst.continuousAt
    have happ : ContinuousAt
        (fun e : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ ↦
          e.1⁻¹.toEuclideanLin (vecOf e.2.1 e.2.2 d u)) e₀ :=
      hclm_e.clm_apply hw_cont
    have hq_cont : ContinuousAt
        (fun e : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ ↦
          ⟪vecOf e.2.1 e.2.2 d u, e.1⁻¹.toEuclideanLin (vecOf e.2.1 e.2.2 d u)⟫) e₀ :=
      hw_cont.inner happ
    have hdet_rpow_cont : ContinuousAt
        (fun e : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ ↦
          e.1.det ^ (-(1 : ℝ) / 2)) e₀ :=
      (ContinuousAt.comp (g := Matrix.det) (f := Prod.fst) hcdet
        continuous_fst.continuousAt).rpow_const (Or.inl hpos.det_pos.ne')
    have hpdf_eq : (fun e : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 e.1 (vecOf e.2.1 e.2.2 d u)) =
        fun e ↦ (2 * Real.pi) ^ (-(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / 2) *
          e.1.det ^ (-(1 : ℝ) / 2) *
          Real.exp
            (-⟪vecOf e.2.1 e.2.2 d u, e.1⁻¹.toEuclideanLin (vecOf e.2.1 e.2.2 d u)⟫ / 2) := by
      ext e; simp [TauCeti.Probability.multivariateGaussianPDFReal_def]
    rw [hpdf_eq]
    exact (continuousAt_const.mul hdet_rpow_cont).mul
      (Real.continuous_exp.continuousAt.comp (hq_cont.neg.div_const 2))

/-- Off-diagonal continuity of `(s, t) ↦ kacRiceDensity2 r s t` on
`(Set.Icc a b ×ˢ Set.Icc a b) \ {x | x.1 = x.2}` when `r` is symmetric `C²` on `U ×ˢ U`
(`U ⊇ [a, b]`) and `(kacCovQuad r s t).PosDef` for all `s ≠ t` in `[a, b]`. -/
theorem continuousOn_offDiag_kacRiceDensity2 {a b : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) {r : ℝ → ℝ → ℝ} (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    ContinuousOn (Function.uncurry (kacRiceDensity2 r))
      ((Set.Icc a b ×ˢ Set.Icc a b) \ {x | x.1 = x.2}) := by
  have hsub : (Set.Icc a b ×ˢ Set.Icc a b) \ {x | x.1 = x.2} ⊆ Set.Icc a b ×ˢ Set.Icc a b :=
    Set.sdiff_subset
  have hcQ := (continuousOn_kacCovQuad hU hr_symm hcov_reg).mono
    (hsub.trans (Set.prod_mono hab_U hab_U))
  let g₀ : ℝ × ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ :=
    fun y ↦ (kacCovQuad r y.1 y.2, 0, 0)
  have hg₀ : ContinuousOn g₀ ((Set.Icc a b ×ˢ Set.Icc a b) \ {x | x.1 = x.2}) :=
    hcQ.prodMk (continuousOn_const.prodMk continuousOn_const)
  refine ContinuousOn.congr (f := fun x : ℝ × ℝ ↦ quadSignKernel (g₀ x).1 (g₀ x).2.1 (g₀ x).2.2) ?_
    fun x ⟨hx_icc, hx_ne⟩ ↦
      (quadSignKernel_zero_eq hx_ne (hpos x.1 hx_icc.1 x.2 hx_icc.2 hx_ne)).symm
  intro x hx
  exact (continuousAt_quadSignKernel (e₀ := g₀ x)
    (hpos x.1 hx.1.1 x.2 hx.1.2 hx.2)).comp_continuousWithinAt (hg₀ x hx)

/-- `AEStronglyMeasurable` of `Function.uncurry (kacRiceDensity2 r)` on `[a, b] ×ˢ [a, b]` with
respect to Lebesgue measure. -/
theorem aestronglyMeasurable_kacRiceDensity2_Icc {a b : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hab_U : Set.Icc a b ⊆ U) {r : ℝ → ℝ → ℝ} (hr_symm : ∀ s t, r s t = r t s)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    AEStronglyMeasurable (Function.uncurry (kacRiceDensity2 r))
      (volume.restrict (Set.Icc a b ×ˢ Set.Icc a b)) := by
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
  let D : Set (ℝ × ℝ) := {x | x.1 = x.2}
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hD_meas : MeasurableSet D := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hcont := continuousOn_offDiag_kacRiceDensity2 hU hab_U hr_symm hcov_reg hpos
  have hmeas_off : AEStronglyMeasurable (Function.uncurry (kacRiceDensity2 r))
      (volume.restrict (K \ D)) := hcont.aestronglyMeasurable (hK_meas.diff hD_meas)
  have hD_zero : volume D = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hD_meas]
    simp_rw [show ∀ x : ℝ, Prod.mk x ⁻¹' D = {x} from fun x ↦ by ext y; simp [D, eq_comm],
      Real.volume_singleton, lintegral_zero]
  have hres_eq : volume.restrict (K \ D) = volume.restrict K :=
    Measure.restrict_congr_set
      (sdiff_ae_eq_self.2 (measure_mono_null Set.inter_subset_right hD_zero))
  rwa [hres_eq] at hmeas_off

/-! ### 4D Finite-Difference Sign-Change Identity and Step A (Separated Subintervals) -/

private lemma integral_signChange_1d {h : ℝ} (hh : 0 < h) (y : ℝ) (g : ℝ → ℝ) :
    (∫ x : ℝ, (if x * (x + h * y) < 0 then (1 : ℝ) else 0) * g x) =
      h * |y| * ∫ u in Set.Ioo (0 : ℝ) 1, g (-h * y * u) := by
  by_cases hy : y = 0
  · subst hy
    have h0 : ∀ x : ℝ, (if x * (x + h * 0) < 0 then (1 : ℝ) else 0) = 0 := fun x ↦
      ite_eq_right_iff.2 fun hlt ↦ absurd (by rwa [mul_zero, add_zero] at hlt)
        (not_lt.2 (mul_self_nonneg x))
    simp_rw [h0, zero_mul, integral_zero]; simp
  · let c : ℝ := -h * y
    have hc_ne : c ≠ 0 := mul_ne_zero (neg_ne_zero.2 hh.ne') hy
    have hc_abs : |c| = h * |y| := by
      rw [show c = -(h * y) by ring, abs_neg, abs_mul, abs_of_pos hh]
    let f : ℝ → ℝ := fun x ↦ (if x * (x + h * y) < 0 then (1 : ℝ) else 0) * g x
    have hcomp := Measure.integral_comp_inv_mul_left f c⁻¹
    rw [inv_inv, smul_eq_mul] at hcomp
    have hmul : (∫ x : ℝ, f x) = |c| * ∫ u : ℝ, f (c * u) := by
      rw [hcomp, ← mul_assoc, ← abs_mul, mul_inv_cancel₀ hc_ne, abs_one, one_mul]
    rw [hmul, hc_abs, ← integral_indicator measurableSet_Ioo]
    congr 1; apply integral_congr_ae; refine Eventually.of_forall fun u ↦ ?_
    have hiff : (c * u) * (c * u + h * y) < 0 ↔ u ∈ Set.Ioo (0 : ℝ) 1 := by
      have halg : (c * u) * (c * u + h * y) = c ^ 2 * (u * (u - 1)) := by dsimp [c]; ring
      have hsq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
      rw [halg, Set.mem_Ioo]
      constructor
      · intro hu
        have hu' : u * (u - 1) < 0 := by
          by_contra hge; exact not_le_of_gt hu (mul_nonneg hsq_pos.le (not_lt.1 hge))
        rcases mul_neg_iff.1 hu' with ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩
        · exact ⟨hu0, by linarith⟩
        · linarith
      · rintro ⟨hu0, hu1⟩
        exact mul_neg_of_pos_of_neg hsq_pos (mul_neg_of_pos_of_neg hu0 (by linarith))
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]; dsimp only [f, c]
      rw [ite_eq_left_iff.2 fun hn ↦ absurd (hiff.2 hu) hn, one_mul]
    · rw [Set.indicator_of_notMem hu]; dsimp only [f]
      rw [ite_eq_right_iff.2 fun hp ↦ absurd (hiff.1 hp) hu, zero_mul]

private def quadDiffVec {Ω : Type*} (Y : ℝ → Ω → ℝ) (s t h₁ h₂ : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  WithLp.toLp 2
    (Sum.elim ![Y s ω, Y t ω] ![h₁⁻¹ * (Y (s + h₁) ω - Y s ω), h₂⁻¹ * (Y (t + h₂) ω - Y t ω)])

private lemma hasGaussianLaw_and_mean_quadDiffVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} (hY : IsGaussianProcess Y P) (hmean : ∀ u, ∫ ω, Y u ω ∂P = 0)
    (s t h₁ h₂ : ℝ) :
    HasGaussianLaw (quadDiffVec Y s t h₁ h₂) P ∧
      (∀ α, ∫ ω, quadDiffVec Y s t h₁ h₂ ω α ∂P = 0) ∧
      ∫ ω, quadDiffVec Y s t h₁ h₂ ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let I4 : Finset ℝ := {s, t, s + h₁, t + h₂}
  let L4 : (I4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    { toFun f := WithLp.toLp 2 (Sum.elim
        ![f ⟨s, by simp [I4]⟩, f ⟨t, by simp [I4]⟩]
        ![h₁⁻¹ * (f ⟨s + h₁, by simp [I4]⟩ - f ⟨s, by simp [I4]⟩),
          h₂⁻¹ * (f ⟨t + h₂, by simp [I4]⟩ - f ⟨t, by simp [I4]⟩)])
      map_add' _ _ := by
        ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp [PiLp.add_apply] <;> ring
      map_smul' _ _ := by
        ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp [PiLp.smul_apply] <;> ring }
  have hcomp : quadDiffVec Y s t h₁ h₂ =
      L4.toContinuousLinearMap ∘ (fun ω ↦ I4.restrict (Y · ω)) := by
    ext ω (i | j) <;> [fin_cases i; fin_cases j] <;> simp [quadDiffVec, L4]
  have hgW : HasGaussianLaw (quadDiffVec Y s t h₁ h₂) P := by
    rw [hcomp]; exact (hY.hasGaussianLaw I4).map L4.toContinuousLinearMap
  have hm_coord : ∀ α, ∫ ω, quadDiffVec Y s t h₁ h₂ ω α ∂P = 0 := fun α ↦ by
    rcases α with i | j <;> [fin_cases i; fin_cases j]
    · exact hmean s
    · exact hmean t
    · change ∫ ω, h₁⁻¹ * (Y (s + h₁) ω - Y s ω) ∂P = 0
      rw [integral_const_mul, integral_sub (hY.hasGaussianLaw_eval _).integrable
        (hY.hasGaussianLaw_eval _).integrable, hmean, hmean, sub_self, mul_zero]
    · change ∫ ω, h₂⁻¹ * (Y (t + h₂) ω - Y t ω) ∂P = 0
      rw [integral_const_mul, integral_sub (hY.hasGaussianLaw_eval _).integrable
        (hY.hasGaussianLaw_eval _).integrable, hmean, hmean, sub_self, mul_zero]
  refine ⟨hgW, hm_coord, ?_⟩
  ext α
  have hproj := ContinuousLinearMap.integral_comp_comm
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] ℝ) hgW.integrable
  simp only [PiLp.zero_apply]
  exact hproj.symm.trans (hm_coord α)

private lemma measure_quad_signChange_eq_quadSignKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} (hY : IsGaussianProcess Y P)
    (hmean : ∀ u, ∫ ω, Y u ω ∂P = 0) {s t h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hM : (TauCeti.covMatrix (P.map (quadDiffVec Y s t h₁ h₂))).PosDef) :
    (h₁ * h₂)⁻¹ *
        (P {ω | Y s ω * Y (s + h₁) ω < 0 ∧ Y t ω * Y (t + h₂) ω < 0}).toReal =
      quadSignKernel (TauCeti.covMatrix (P.map (quadDiffVec Y s t h₁ h₂))) h₁ h₂ := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let W := quadDiffVec Y s t h₁ h₂
  let M := TauCeti.covMatrix (P.map W)
  obtain ⟨hW_gauss, _, hW_mean⟩ := hasGaussianLaw_and_mean_quadDiffVec hY hmean s t h₁ h₂
  have hlaw : P.map W = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 M) := by
    have hl := (hasLaw_multivariateGaussian_of_hasGaussianLaw hW_gauss).map_eq
    rwa [hW_mean, TauCeti.Probability.multivariateGaussian_eq_withDensity hM 0] at hl
  let A : Set (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :=
    {w | w (Sum.inl 0) * (w (Sum.inl 0) + h₁ * w (Sum.inr 0)) < 0 ∧
      w (Sum.inl 1) * (w (Sum.inl 1) + h₂ * w (Sum.inr 1)) < 0}
  have hA_meas : MeasurableSet A := by
    have c_inl0 : Continuous fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w (Sum.inl 0) :=
      PiLp.continuous_apply 2 _ (Sum.inl 0)
    have c_inl1 : Continuous fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w (Sum.inl 1) :=
      PiLp.continuous_apply 2 _ (Sum.inl 1)
    have c_inr0 : Continuous fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w (Sum.inr 0) :=
      PiLp.continuous_apply 2 _ (Sum.inr 0)
    have c_inr1 : Continuous fun w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ w (Sum.inr 1) :=
      PiLp.continuous_apply 2 _ (Sum.inr 1)
    exact (isOpen_lt (c_inl0.mul (c_inl0.add (continuous_const.mul c_inr0)))
      continuous_const).measurableSet.inter
      (isOpen_lt (c_inl1.mul (c_inl1.add (continuous_const.mul c_inr1)))
        continuous_const).measurableSet
  have hpre : W ⁻¹' A = {ω | Y s ω * Y (s + h₁) ω < 0 ∧ Y t ω * Y (t + h₂) ω < 0} := by
    ext ω; simp [W, quadDiffVec, A, mul_inv_cancel_left₀ hh₁.ne', mul_inv_cancel_left₀ hh₂.ne']
  have hprob_int : (P {ω | Y s ω * Y (s + h₁) ω < 0 ∧ Y t ω * Y (t + h₂) ω < 0}).toReal =
      ∫ w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2),
        A.indicator (TauCeti.Probability.multivariateGaussianPDFReal 0 M) w := by
    rw [← hpre, ← Measure.map_apply_of_aemeasurable hW_gauss.aemeasurable hA_meas, hlaw,
      withDensity_apply _ hA_meas, ← lintegral_indicator hA_meas]
    have hpdf_int := integrable_multivariateGaussianPDFReal_zero hM
    have heq : A.indicator (TauCeti.Probability.multivariateGaussianPDF 0 M) =
        fun w ↦ ENNReal.ofReal
          (A.indicator (TauCeti.Probability.multivariateGaussianPDFReal 0 M) w) := by
      ext w; by_cases hw : w ∈ A <;> simp [hw, TauCeti.Probability.multivariateGaussianPDF_def]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hpdf_int.indicator hA_meas)
      (Eventually.of_forall fun w ↦ Set.indicator_nonneg
        (fun _ _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M _) w),
      ENNReal.toReal_ofReal (integral_nonneg fun w ↦ Set.indicator_nonneg
        (fun _ _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M _) w)]
  rw [hprob_int]
  let e4 : (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    ((MeasurableEquiv.prodComm.trans
      (((MeasurableEquiv.finTwoArrow (α := ℝ)).symm).prodCongr
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm)).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 2 ⊕ Fin 2 → ℝ))
  have hmp4 : MeasurePreserving e4 volume volume := by
    have hm1 : MeasurePreserving (MeasurableEquiv.prodComm :
        EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ≃ᵐ
          (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    have hm2 : MeasurePreserving
        (((MeasurableEquiv.finTwoArrow (α := ℝ)).symm).prodCongr
          (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact ((volume_preserving_finTwoArrow ℝ).symm _).prod
        ((PiLp.volume_preserving_toLp (Fin 2)).symm _)
    exact ((hm1.trans hm2).trans
      ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm _)).trans
      (PiLp.volume_preserving_toLp (Fin 2 ⊕ Fin 2))
  have he4_apply : ∀ (d : EuclideanSpace ℝ (Fin 2)) (x₀ x₁ : ℝ),
      e4 (d, (x₀, x₁)) = WithLp.toLp 2 (Sum.elim ![x₀, x₁] d) := fun d x₀ x₁ ↦ by
    ext α; rcases α with i | j
    · fin_cases i <;> rfl
    · rfl
  rw [← hmp4.integral_comp']
  have hint_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
        A.indicator (TauCeti.Probability.multivariateGaussianPDFReal 0 M) (e4 p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hmp4.integrable_comp_of_integrable
      ((integrable_multivariateGaussianPDFReal_zero hM).indicator hA_meas)
  rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ), integral_prod _ hint_prod]
  let ind1 : ℝ → ℝ → ℝ → ℝ := fun h y x ↦ if x * (x + h * y) < 0 then 1 else 0
  have hslice : ∀ᵐ d : EuclideanSpace ℝ (Fin 2) ∂volume,
      (∫ x : ℝ × ℝ, A.indicator (TauCeti.Probability.multivariateGaussianPDFReal 0 M)
        (e4 (d, x))) =
        (h₁ * h₂) * (|d 0| * |d 1| * ∫ u in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          TauCeti.Probability.multivariateGaussianPDFReal 0 M
            (WithLp.toLp 2 (Sum.elim ![-h₁ * d 0 * u.1, -h₂ * d 1 * u.2] d))) := by
    refine hint_prod.prod_right_ae.mono fun d hint_d ↦ ?_
    let gd : ℝ × ℝ → ℝ := fun x ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 M (WithLp.toLp 2 (Sum.elim ![x.1, x.2] d))
    have hgd_cont : Continuous gd := by
      have hv : Continuous fun x : ℝ × ℝ ↦
          WithLp.toLp 2 (Sum.elim ![x.1, x.2] (d : Fin 2 → ℝ)) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
        rcases α with i | j
        · fin_cases i
          · exact continuous_fst
          · exact continuous_snd
        · exact continuous_const
      have hpdf_cont : Continuous (TauCeti.Probability.multivariateGaussianPDFReal 0 M) := by
        rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
        exact continuous_const.mul (Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).inner
            (M⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp
              (continuous_id.sub continuous_const))).neg.div_const 2))
      exact hpdf_cont.comp hv
    have hpt_ind : ∀ x : ℝ × ℝ,
        A.indicator (TauCeti.Probability.multivariateGaussianPDFReal 0 M) (e4 (d, x)) =
          ind1 h₁ (d 0) x.1 * (ind1 h₂ (d 1) x.2 * gd x) := fun ⟨x₀, x₁⟩ ↦ by
      rw [he4_apply]
      by_cases hx : WithLp.toLp 2 (Sum.elim ![x₀, x₁] d) ∈ A
      · have hx' : x₀ * (x₀ + h₁ * d 0) < 0 ∧ x₁ * (x₁ + h₂ * d 1) < 0 := hx
        rw [Set.indicator_of_mem hx]; dsimp only [ind1, gd]
        rw [ite_eq_left_iff.2 fun hn ↦ absurd hx'.1 hn,
          ite_eq_left_iff.2 fun hn ↦ absurd hx'.2 hn, one_mul, one_mul]
      · rw [Set.indicator_of_notMem hx]; dsimp only [ind1]
        by_cases hx1 : x₀ * (x₀ + h₁ * d 0) < 0
        · have hx2 : ¬(x₁ * (x₁ + h₂ * d 1) < 0) := fun h2 ↦ hx ⟨hx1, h2⟩
          rw [ite_eq_left_iff.2 fun hn ↦ absurd hx1 hn,
            ite_eq_right_iff.2 fun hp ↦ absurd hp hx2, zero_mul, mul_zero]
        · rw [ite_eq_right_iff.2 fun hp ↦ absurd hp hx1, zero_mul]
    have hint_d' : Integrable
        (fun x : ℝ × ℝ ↦ ind1 h₁ (d 0) x.1 * (ind1 h₂ (d 1) x.2 * gd x))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hint_d.congr (Eventually.of_forall hpt_ind)
    simp_rw [hpt_ind]
    have houter_fub : (∫ x : ℝ × ℝ, ind1 h₁ (d 0) x.1 * (ind1 h₂ (d 1) x.2 * gd x)) =
        ∫ x₀ : ℝ, ∫ x₁ : ℝ, ind1 h₁ (d 0) x₀ * (ind1 h₂ (d 1) x₁ * gd (x₀, x₁)) := by
      rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hint_d']
    rw [houter_fub]
    have hinner1 : ∀ x₀ : ℝ,
        (∫ x₁ : ℝ, ind1 h₁ (d 0) x₀ * (ind1 h₂ (d 1) x₁ * gd (x₀, x₁))) =
          ind1 h₁ (d 0) x₀ *
            (h₂ * |d 1| * ∫ u₂ in Set.Ioo (0 : ℝ) 1, gd (x₀, -h₂ * d 1 * u₂)) := fun x₀ ↦ by
      rw [integral_const_mul]; congr 1
      exact integral_signChange_1d hh₂ (d 1) (fun x₁ ↦ gd (x₀, x₁))
    simp_rw [hinner1]
    rw [integral_signChange_1d hh₁ (d 0)
      (fun x₀ ↦ h₂ * |d 1| * ∫ u₂ in Set.Ioo (0 : ℝ) 1, gd (x₀, -h₂ * d 1 * u₂)),
      integral_const_mul]
    have hc_box : Continuous fun u : ℝ × ℝ ↦ gd (-h₁ * d 0 * u.1, -h₂ * d 1 * u.2) :=
      hgd_cont.comp ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.mul continuous_snd))
    have hint_box : Integrable
        (fun u : ℝ × ℝ ↦ gd (-h₁ * d 0 * u.1, -h₂ * d 1 * u.2))
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      exact (hc_box.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hprod_J : (∫ u in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        gd (-h₁ * d 0 * u.1, -h₂ * d 1 * u.2)) =
        ∫ u₁ in Set.Ioo (0 : ℝ) 1, ∫ u₂ in Set.Ioo (0 : ℝ) 1,
          gd (-h₁ * d 0 * u₁, -h₂ * d 1 * u₂) := by
      rw [show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
        (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)) by
          rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_restrict],
        integral_prod _ hint_box]
    rw [← hprod_J]; dsimp only [gd]; ring
  rw [integral_congr_ae hslice, integral_const_mul, ← mul_assoc,
    inv_mul_cancel₀ (mul_pos hh₁ hh₂).ne', one_mul]
  rfl

private lemma unif_comp_closed_open_2 {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) {S V : Set E} (hS : IsClosed S) (hV : IsOpen V)
    {Φ : E → ℝ} (hΦ : ContinuousOn Φ (S ∩ V)) {g₀ : X → E} (hg₀ : ContinuousOn g₀ K)
    (hmaps₀ : Set.MapsTo g₀ K (S ∩ V)) {g : ℕ → X → E} (hgS : ∀ n, ∀ x ∈ K, g n x ∈ S)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K, dist (g n x) (g₀ x) < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K, g n x ∈ V ∧ |Φ (g n x) - Φ (g₀ x)| < ε := by
  have himg : IsCompact (g₀ '' K) := hK.image_of_continuousOn hg₀
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := himg.exists_cthickening_subset_open hV
    (Set.image_subset_iff.2 fun x hx ↦ (hmaps₀ hx).2)
  let C : Set E := Metric.cthickening r₀ (g₀ '' K) ∩ S
  have huc := Metric.uniformContinuousOn_iff.1 ((himg.cthickening.inter_right
    hS).uniformContinuousOn_of_continuous (hΦ.mono fun y hy ↦ ⟨hy.2, hr₀_sub hy.1⟩))
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  obtain ⟨N, hN⟩ := hg (min r₀ δ) (lt_min hr₀_pos hδ_pos)
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  have hd := hN n hn x hx
  have hmem_n : g n x ∈ C :=
    ⟨Metric.mem_cthickening_of_dist_le (g n x) (g₀ x) r₀ (g₀ '' K) ⟨x, hx, rfl⟩
      (hd.le.trans (min_le_left _ _)), hgS n x hx⟩
  have hmem_0 : g₀ x ∈ C := ⟨Metric.self_subset_cthickening _ ⟨x, hx, rfl⟩, (hmaps₀ hx).1⟩
  exact ⟨hr₀_sub hmem_n.1, by
    simpa [Real.dist_eq] using hδ _ hmem_n _ hmem_0 (hd.trans_le (min_le_right _ _))⟩

private lemma Ioc_prod_Ioc_ae_eq_Icc_prod_Icc (a₁ b₁ a₂ b₂ : ℝ) :
    (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ : Set (ℝ × ℝ)) =ᵐ[volume]
      Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := by
  have hsub : Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ ⊆ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  rw [ae_eq_set]
  refine ⟨measure_mono_null (Set.sdiff_eq_empty.2 hsub ▸ Set.Subset.rfl) measure_empty, ?_⟩
  have hdiff : (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) \ (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) ⊆
      ({a₁} ×ˢ Set.Icc a₂ b₂) ∪ (Set.Icc a₁ b₁ ×ˢ {a₂}) := by
    rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hnot⟩
    by_cases hs' : a₁ < s
    · have ht' : ¬(a₂ < t) := fun ht' ↦ hnot ⟨⟨hs', hs.2⟩, ⟨ht', ht.2⟩⟩
      exact Or.inr ⟨hs, le_antisymm (not_lt.1 ht') ht.1⟩
    · exact Or.inl ⟨le_antisymm (not_lt.1 hs') hs.1, ht⟩
  refine measure_mono_null hdiff (measure_union_null ?_ ?_)
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma tendsto_dyadic_riemann_sum_2d {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂))
    {q : ℕ → ℕ → ℕ → ℝ}
    (hq : ∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ j < 2 ^ p, ∀ k < 2 ^ p,
      |q p j k - g (dyadicGridPoint a₁ b₁ p j, dyadicGridPoint a₂ b₂ p k)| < ε) :
    Tendsto (fun p : ℕ ↦ ∑ j ∈ Finset.range (2 ^ p), ∑ k ∈ Finset.range (2 ^ p),
      ((b₁ - a₁) / (2 ^ p : ℝ)) * ((b₂ - a₂) / (2 ^ p : ℝ)) * q p j k)
      atTop (𝓝 (∫ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, g x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let L₁ := b₁ - a₁; let L₂ := b₂ - a₂
  have hL₁ : 0 < L₁ := sub_pos.2 h₁; have hL₂ : 0 < L₂ := sub_pos.2 h₂
  let ε₁ := ε / (2 * (L₁ * L₂))
  have hε₁ : 0 < ε₁ := by positivity
  let K := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg) ε₁ hε₁
  have hmax_pos : 0 < max L₁ L₂ := lt_max_of_lt_left hL₁
  obtain ⟨p₀, hp₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hmax_pos)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨p₁, hp₁⟩ := hq ε₁ hε₁
  refine ⟨max p₀ p₁, fun p hp ↦ ?_⟩
  let s₁ := L₁ / (2 ^ p : ℝ); let s₂ := L₂ / (2 ^ p : ℝ)
  have hs₁_pos : 0 < s₁ := div_pos hL₁ (by positivity)
  have hs₂_pos : 0 < s₂ := div_pos hL₂ (by positivity)
  have hmax_lt : max L₁ L₂ / (2 ^ p : ℝ) < δ := by
    have hpow : (2 ^ p₀ : ℝ) ≤ (2 ^ p : ℝ) :=
      by exact_mod_cast Nat.pow_le_pow_right (by norm_num) ((le_max_left _ _).trans hp)
    have hle := div_le_div_of_nonneg_left hmax_pos.le (by positivity : (0 : ℝ) < 2 ^ p₀) hpow
    have hm := (mul_lt_mul_of_pos_left hp₀ hmax_pos).trans_eq (mul_div_cancel₀ δ hmax_pos.ne')
    exact hle.trans_lt (by simpa [one_div_pow, div_eq_mul_inv] using hm)
  have hs₁_lt : s₁ < δ :=
    (div_le_div_of_nonneg_right (le_max_left L₁ L₂) (by positivity)).trans_lt hmax_lt
  have hs₂_lt : s₂ < δ :=
    (div_le_div_of_nonneg_right (le_max_right L₁ L₂) (by positivity)).trans_lt hmax_lt
  let R_oc : ℕ → ℕ → Set (ℝ × ℝ) := fun j k ↦
    Set.Ioc (dyadicGridPoint a₁ b₁ p j) (dyadicGridPoint a₁ b₁ p (j + 1)) ×ˢ
      Set.Ioc (dyadicGridPoint a₂ b₂ p k) (dyadicGridPoint a₂ b₂ p (k + 1))
  have hpart : Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ =
      ⋃ x ∈ Finset.range (2 ^ p) ×ˢ Finset.range (2 ^ p), R_oc x.1 x.2 := by
    have h1d : ∀ {u v : ℝ} (huv : u < v), Set.Ioc u v =
        ⋃ j ∈ Finset.range (2 ^ p),
          Set.Ioc (dyadicGridPoint u v p j) (dyadicGridPoint u v p (j + 1)) := by
      intro u v huv
      have hcov : ∀ n : ℕ, Set.Ioc (dyadicGridPoint u v p 0) (dyadicGridPoint u v p n) =
          ⋃ j ∈ Finset.range n,
            Set.Ioc (dyadicGridPoint u v p j) (dyadicGridPoint u v p (j + 1)) := fun n ↦ by
        induction n with
        | zero => simp [dyadicGridPoint_zero]
        | succ n ih =>
          have hsplit : (⋃ j ∈ Finset.range (n + 1),
              Set.Ioc (dyadicGridPoint u v p j) (dyadicGridPoint u v p (j + 1))) =
              (⋃ j ∈ Finset.range n,
                Set.Ioc (dyadicGridPoint u v p j) (dyadicGridPoint u v p (j + 1))) ∪
                Set.Ioc (dyadicGridPoint u v p n) (dyadicGridPoint u v p (n + 1)) := by
            ext z; simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
            exact ⟨fun ⟨i, hi, hz⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.1 hi).elim
                (fun hlt ↦ Or.inl ⟨i, hlt, hz⟩) (fun h ↦ h ▸ Or.inr hz),
              fun h ↦ h.elim (fun ⟨i, hi, hz⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hz⟩)
                (fun hz ↦ ⟨n, Nat.lt_succ_self n, hz⟩)⟩
          rw [hsplit, ← ih]
          exact (Set.Ioc_union_Ioc_eq_Ioc
            ((dyadicGridPoint_strictMono huv p).monotone (Nat.zero_le n))
            (dyadicGridPoint_strictMono huv p (Nat.lt_succ_self n)).le).symm
      simpa [dyadicGridPoint_zero, dyadicGridPoint_pow_two] using hcov (2 ^ p)
    ext ⟨u, v⟩
    simp only [Set.mem_prod, h1d h₁, h1d h₂, Set.mem_iUnion, Finset.mem_range, Finset.mem_product,
      Prod.exists, R_oc]
    tauto
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.range (2 ^ p) ×ˢ Finset.range (2 ^ p)) : Set (ℕ × ℕ))
      (fun x ↦ R_oc x.1 x.2) := by
    rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ hne
    change Disjoint (R_oc j₁ k₁) (R_oc j₂ k₂)
    rw [Set.disjoint_prod]
    by_cases hj : j₁ = j₂
    · subst hj; right; rw [Set.disjoint_iff]; rintro t ⟨ht1, ht2⟩
      rcases lt_or_gt_of_ne (fun hk ↦ hne (Prod.ext rfl hk)) with hlt | hgt
      · linarith [ht1.2, ht2.1, (dyadicGridPoint_strictMono h₂ p).monotone hlt]
      · linarith [ht2.2, ht1.1, (dyadicGridPoint_strictMono h₂ p).monotone hgt]
    · left; rw [Set.disjoint_iff]; rintro s ⟨hs1, hs2⟩
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · linarith [hs1.2, hs2.1, (dyadicGridPoint_strictMono h₁ p).monotone hlt]
      · linarith [hs2.2, hs1.1, (dyadicGridPoint_strictMono h₁ p).monotone hgt]
  have hint_K : IntegrableOn g K volume :=
    hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hR_sub : ∀ j < 2 ^ p, ∀ k < 2 ^ p, R_oc j k ⊆ K := fun j hj k hk ↦
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self).trans
      (Set.prod_mono
        (Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc h₁.le p (by omega)).1
          (dyadicGridPoint_mem_Icc h₁.le p (by omega)).2)
        (Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc h₂.le p (by omega)).1
          (dyadicGridPoint_mem_Icc h₂.le p (by omega)).2))
  have hint_eq : ∫ x in K, g x = ∑ j ∈ Finset.range (2 ^ p), ∑ k ∈ Finset.range (2 ^ p),
      ∫ x in R_oc j k, g x := by
    rw [← setIntegral_congr_set (Ioc_prod_Ioc_ae_eq_Icc_prod_Icc a₁ b₁ a₂ b₂), hpart,
      integral_biUnion_finset (Finset.range (2 ^ p) ×ˢ Finset.range (2 ^ p))
        (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc) hdisj
        (fun x hx ↦ hint_K.mono_set (hR_sub x.1 (Finset.mem_range.1 (Finset.mem_product.1 hx).1)
          x.2 (Finset.mem_range.1 (Finset.mem_product.1 hx).2))),
      Finset.sum_product]
  rw [Real.dist_eq, hint_eq, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (2 ^ p), ∀ k ∈ Finset.range (2 ^ p),
      |s₁ * s₂ * q p j k - ∫ x in R_oc j k, g x| < 2 * (s₁ * s₂) * ε₁ := by
    intro j hj k hk
    have hj_lt := Finset.mem_range.1 hj; have hk_lt := Finset.mem_range.1 hk
    let x₀ := (dyadicGridPoint a₁ b₁ p j, dyadicGridPoint a₂ b₂ p k)
    have hx₀_K : x₀ ∈ K := ⟨dyadicGridPoint_mem_Icc h₁.le p (by omega),
      dyadicGridPoint_mem_Icc h₂.le p (by omega)⟩
    have hsub1 : dyadicGridPoint a₁ b₁ p (j + 1) - dyadicGridPoint a₁ b₁ p j = s₁ :=
      dyadicGridPoint_sub a₁ b₁ p j
    have hsub2 : dyadicGridPoint a₂ b₂ p (k + 1) - dyadicGridPoint a₂ b₂ p k = s₂ :=
      dyadicGridPoint_sub a₂ b₂ p k
    have hvol_R : volume (R_oc j k) = ENNReal.ofReal (s₁ * s₂) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
        hsub1, hsub2, ENNReal.ofReal_mul hs₁_pos.le]
    have hvol_toReal : (volume (R_oc j k)).toReal = s₁ * s₂ := by
      rw [hvol_R, ENNReal.toReal_ofReal (mul_nonneg hs₁_pos.le hs₂_pos.le)]
    have hsub_int : s₁ * s₂ * g x₀ - ∫ x in R_oc j k, g x =
        ∫ x in R_oc j k, (g x₀ - g x) := by
      rw [integral_sub (integrableOn_const (by rw [hvol_R]; exact ENNReal.ofReal_ne_top))
          (hint_K.mono_set (hR_sub j hj_lt k hk_lt)),
        setIntegral_const, Measure.real_def, hvol_toReal, smul_eq_mul]
    have hdiff_le : |∫ x in R_oc j k, (g x₀ - g x)| ≤ s₁ * s₂ * ε₁ := by
      rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := ε₁)
        (by rw [hvol_R]; exact ENNReal.ofReal_lt_top) fun x hx ↦ ?_).trans_eq
        (by rw [Measure.real_def, hvol_toReal, mul_comm])
      refine (huc x₀ hx₀_K x (hR_sub j hj_lt k hk_lt hx) ?_).le
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (by linarith [hx.1.1]), abs_of_nonpos (by linarith [hx.2.1])]
      exact ⟨by linarith [hx.1.2, hsub1, hs₁_lt], by linarith [hx.2.2, hsub2, hs₂_lt]⟩
    have hq_err := mul_lt_mul_of_pos_left
      (hp₁ p ((le_max_right _ _).trans hp) j hj_lt k hk_lt) (mul_pos hs₁_pos hs₂_pos)
    have htri : |s₁ * s₂ * q p j k - ∫ x in R_oc j k, g x| ≤
        s₁ * s₂ * |q p j k - g x₀| + |∫ x in R_oc j k, (g x₀ - g x)| :=
      calc |s₁ * s₂ * q p j k - ∫ x in R_oc j k, g x|
          = |(s₁ * s₂) * (q p j k - g x₀) + (s₁ * s₂ * g x₀ - ∫ x in R_oc j k, g x)| := by ring_nf
        _ ≤ |(s₁ * s₂) * (q p j k - g x₀)| + |s₁ * s₂ * g x₀ - ∫ x in R_oc j k, g x| :=
            abs_add_le _ _
        _ = s₁ * s₂ * |q p j k - g x₀| + |∫ x in R_oc j k, (g x₀ - g x)| := by
            rw [abs_mul, abs_of_pos (mul_pos hs₁_pos hs₂_pos), hsub_int]
    linarith
  have houter_sum : |∑ j ∈ Finset.range (2 ^ p), ∑ k ∈ Finset.range (2 ^ p),
      (s₁ * s₂ * q p j k - ∫ x in R_oc j k, g x)| <
      ∑ _j ∈ Finset.range (2 ^ p), ∑ _k ∈ Finset.range (2 ^ p), 2 * (s₁ * s₂) * ε₁ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt
      (Finset.sum_lt_sum_of_nonempty (by simp) fun j hj ↦ ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt
      (Finset.sum_lt_sum_of_nonempty (by simp) fun k hk ↦ hterm j hj k hk)
  refine houter_sum.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  dsimp [s₁, s₂, ε₁]; field_simp [hL₁.ne', hL₂.ne', (by positivity : (2 : ℝ) ^ p ≠ 0)]

section SecondMoment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℝ → Ω → ℝ}
  {r : ℝ → ℝ → ℝ} {U : Set ℝ}

private lemma norm_covMatrix_quadDiffVec_sub_lt {a b : ℝ} (hab : a ≤ b)
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ h₁ h₂ : ℝ,
      h₁ ≠ 0 → h₂ ≠ 0 → |h₁| < δ → |h₂| < δ →
        ‖TauCeti.covMatrix (P.map (quadDiffVec Y s t h₁ h₂)) - kacCovQuad r s t‖ < ε := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hr_symm : ∀ u v, r u v = r v u := fun u v ↦ by simp_rw [hr, mul_comm]
  obtain ⟨δ, hδ_pos, hdq⟩ := exists_uniform_diff_quotients_c2 hab hU hab_U hr_symm hcov_reg ε hε
  refine ⟨δ, hδ_pos, fun s hs t ht h₁ h₂ hh₁_ne hh₂_ne hh₁ hh₂ ↦ ?_⟩
  obtain ⟨hgW, hm_coord, _⟩ := hasGaussianLaw_and_mean_quadDiffVec hY hmean s t h₁ h₂
  have hmem_coord : ∀ α, MemLp (fun ω ↦ quadDiffVec Y s t h₁ h₂ ω α) 2 P := fun α ↦ by
    simpa using hgW.memLp_two.continuousLinearMap_comp
      (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] ℝ)
  have hcov_entry : ∀ α β : Fin 2 ⊕ Fin 2,
      TauCeti.covMatrix (P.map (quadDiffVec Y s t h₁ h₂)) α β =
        ∫ ω, quadDiffVec Y s t h₁ h₂ ω α * quadDiffVec Y s t h₁ h₂ ω β ∂P := fun α β ↦ by
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hgW.aemeasurable]
    change cov[fun ω ↦ quadDiffVec Y s t h₁ h₂ ω α, fun ω ↦ quadDiffVec Y s t h₁ h₂ ω β; P] = _
    rw [covariance_eq_sub (hmem_coord α) (hmem_coord β), hm_coord α, hm_coord β, mul_zero,
      sub_zero]
    rfl
  have hint_mul : ∀ u v, Integrable (fun ω ↦ Y u ω * Y v ω) P := fun u v ↦
    (hY.hasGaussianLaw_eval u).memLp_two.integrable_mul (hY.hasGaussianLaw_eval v).memLp_two
  have hdiff_r : ∀ u v h, ∫ ω, Y u ω * (h⁻¹ * (Y (v + h) ω - Y v ω)) ∂P =
      h⁻¹ * (r u (v + h) - r u v) := fun u v h ↦ by
    have hpt : (fun ω ↦ Y u ω * (h⁻¹ * (Y (v + h) ω - Y v ω))) =
        fun ω ↦ h⁻¹ * (Y u ω * Y (v + h) ω - Y u ω * Y v ω) := by ext ω; ring
    rw [hpt, integral_const_mul, integral_sub (hint_mul u (v + h)) (hint_mul u v), ← hr, ← hr]
  have hdiff_l : ∀ u v h, ∫ ω, (h⁻¹ * (Y (u + h) ω - Y u ω)) * Y v ω ∂P =
      h⁻¹ * (r v (u + h) - r v u) := fun u v h ↦ by
    rw [show (fun ω ↦ (h⁻¹ * (Y (u + h) ω - Y u ω)) * Y v ω) =
      fun ω ↦ Y v ω * (h⁻¹ * (Y (u + h) ω - Y u ω)) by ext ω; ring, hdiff_r]
  have hdiff_2 : ∀ u v a₁ a₂,
      ∫ ω, (a₁⁻¹ * (Y (u + a₁) ω - Y u ω)) * (a₂⁻¹ * (Y (v + a₂) ω - Y v ω)) ∂P =
        (a₁ * a₂)⁻¹ * (r (u + a₁) (v + a₂) - r (u + a₁) v - r u (v + a₂) + r u v) :=
    fun u v a₁ a₂ ↦ by
      have hpt : (fun ω ↦ (a₁⁻¹ * (Y (u + a₁) ω - Y u ω)) * (a₂⁻¹ * (Y (v + a₂) ω - Y v ω))) =
          fun ω ↦ (a₁ * a₂)⁻¹ *
            ((Y (u + a₁) ω * Y (v + a₂) ω - Y (u + a₁) ω * Y v ω) -
              (Y u ω * Y (v + a₂) ω - Y u ω * Y v ω)) := by ext ω; ring
      rw [hpt, integral_const_mul,
        integral_sub (f := fun ω ↦ Y (u + a₁) ω * Y (v + a₂) ω - Y (u + a₁) ω * Y v ω)
          (g := fun ω ↦ Y u ω * Y (v + a₂) ω - Y u ω * Y v ω)
          ((hint_mul (u + a₁) (v + a₂)).sub (hint_mul (u + a₁) v))
          ((hint_mul u (v + a₂)).sub (hint_mul u v)),
        integral_sub (f := fun ω ↦ Y (u + a₁) ω * Y (v + a₂) ω)
          (g := fun ω ↦ Y (u + a₁) ω * Y v ω)
          (hint_mul (u + a₁) (v + a₂)) (hint_mul (u + a₁) v),
        integral_sub (f := fun ω ↦ Y u ω * Y (v + a₂) ω) (g := fun ω ↦ Y u ω * Y v ω)
          (hint_mul u (v + a₂)) (hint_mul u v), ← hr, ← hr, ← hr, ← hr]
      ring
  obtain ⟨_, _, _, hd01_ss, hd11_ss⟩ := hdq s hs s hs h₁ h₁ hh₁_ne hh₁_ne hh₁ hh₁
  obtain ⟨_, _, _, hd01_st, hd11_st⟩ := hdq s hs t ht h₁ h₂ hh₁_ne hh₂_ne hh₁ hh₂
  obtain ⟨_, _, _, hd01_ts, hd11_ts⟩ := hdq t ht s hs h₂ h₁ hh₂_ne hh₁_ne hh₂ hh₁
  obtain ⟨_, _, _, hd01_tt, hd11_tt⟩ := hdq t ht t ht h₂ h₂ hh₂_ne hh₂_ne hh₂ hh₂
  rw [Matrix.norm_lt_iff hε]
  intro α β
  rw [Matrix.sub_apply, hcov_entry α β, Real.norm_eq_abs]
  rcases α with i | i <;> rcases β with j | j <;> fin_cases i <;> fin_cases j <;>
    simp only [quadDiffVec, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, kacCovQuad_def,
      kacCovBlock11_def, kacCovBlock12_def, kacCovBlock22_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.transpose_apply]
  · change |∫ ω, Y s ω * Y s ω ∂P - r s s| < ε; rw [← hr s s, sub_self, abs_zero]; exact hε
  · change |∫ ω, Y s ω * Y t ω ∂P - r s t| < ε; rw [← hr s t, sub_self, abs_zero]; exact hε
  · change |∫ ω, Y t ω * Y s ω ∂P - r t s| < ε; rw [← hr t s, sub_self, abs_zero]; exact hε
  · change |∫ ω, Y t ω * Y t ω ∂P - r t t| < ε; rw [← hr t t, sub_self, abs_zero]; exact hε
  · change |∫ ω, Y s ω * (h₁⁻¹ * (Y (s + h₁) ω - Y s ω)) ∂P - r01 r s s| < ε
    rw [hdiff_r]; exact hd01_ss
  · change |∫ ω, Y s ω * (h₂⁻¹ * (Y (t + h₂) ω - Y t ω)) ∂P - r01 r s t| < ε
    rw [hdiff_r]; exact hd01_st
  · change |∫ ω, Y t ω * (h₁⁻¹ * (Y (s + h₁) ω - Y s ω)) ∂P - r01 r t s| < ε
    rw [hdiff_r]; exact hd01_ts
  · change |∫ ω, Y t ω * (h₂⁻¹ * (Y (t + h₂) ω - Y t ω)) ∂P - r01 r t t| < ε
    rw [hdiff_r]; exact hd01_tt
  · change |∫ ω, (h₁⁻¹ * (Y (s + h₁) ω - Y s ω)) * Y s ω ∂P - r01 r s s| < ε
    rw [hdiff_l]; exact hd01_ss
  · change |∫ ω, (h₁⁻¹ * (Y (s + h₁) ω - Y s ω)) * Y t ω ∂P - r01 r t s| < ε
    rw [hdiff_l]; exact hd01_ts
  · change |∫ ω, (h₂⁻¹ * (Y (t + h₂) ω - Y t ω)) * Y s ω ∂P - r01 r s t| < ε
    rw [hdiff_l]; exact hd01_st
  · change |∫ ω, (h₂⁻¹ * (Y (t + h₂) ω - Y t ω)) * Y t ω ∂P - r01 r t t| < ε
    rw [hdiff_l]; exact hd01_tt
  · change |∫ ω, (h₁⁻¹ * (Y (s + h₁) ω - Y s ω)) *
      (h₁⁻¹ * (Y (s + h₁) ω - Y s ω)) ∂P - r11 r s s| < ε
    rw [hdiff_2]; exact hd11_ss
  · change |∫ ω, (h₁⁻¹ * (Y (s + h₁) ω - Y s ω)) *
      (h₂⁻¹ * (Y (t + h₂) ω - Y t ω)) ∂P - r11 r s t| < ε
    rw [hdiff_2]; exact hd11_st
  · change |∫ ω, (h₂⁻¹ * (Y (t + h₂) ω - Y t ω)) *
      (h₁⁻¹ * (Y (s + h₁) ω - Y s ω)) ∂P - r11 r t s| < ε
    rw [hdiff_2]; exact hd11_ts
  · change |∫ ω, (h₂⁻¹ * (Y (t + h₂) ω - Y t ω)) *
      (h₂⁻¹ * (Y (t + h₂) ω - Y t ω)) ∂P - r11 r t t| < ε
    rw [hdiff_2]; exact hd11_tt

private lemma tendsto_quad_diffQuotient_kacRiceDensity2 {a b a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ b)
    (ha₂ : a ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ b)
    (hdisj : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂))
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    ∀ ε > 0, ∃ p₁, ∀ p ≥ p₁, ∀ j < 2 ^ p, ∀ k < 2 ^ p,
      |(((b₁ - a₁) / (2 ^ p : ℝ)) * ((b₂ - a₂) / (2 ^ p : ℝ)))⁻¹ *
          (P {ω | Y (dyadicGridPoint a₁ b₁ p j) ω * Y (dyadicGridPoint a₁ b₁ p (j + 1)) ω < 0 ∧
            Y (dyadicGridPoint a₂ b₂ p k) ω * Y (dyadicGridPoint a₂ b₂ p (k + 1)) ω < 0}).toReal -
        kacRiceDensity2 r (dyadicGridPoint a₁ b₁ p j) (dyadicGridPoint a₂ b₂ p k)| < ε := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hab : a ≤ b := ha₁.trans (hab₁.le.trans hb₁)
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  let K : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  have hK_sub : K ⊆ Set.Icc a b ×ˢ Set.Icc a b :=
    Set.prod_mono (Set.Icc_subset_Icc ha₁ hb₁) (Set.Icc_subset_Icc ha₂ hb₂)
  have hK_ne : ∀ x ∈ K, x.1 ≠ x.2 := fun ⟨s, t⟩ ⟨hs, ht⟩ hst ↦ by
    dsimp only at hs ht hst; subst hst; exact Set.disjoint_left.1 hdisj hs ht
  let E_param := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ × ℝ × ℝ
  let S_closed : Set E_param := {e | e.1.IsHermitian}
  let V_open : Set E_param :=
    {e | ∀ x : Fin 2 ⊕ Fin 2 → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ e.1 *ᵥ x)}
  have hS_closed : IsClosed S_closed :=
    isClosed_eq continuous_fst.matrix_conjTranspose continuous_fst
  have hV_open : IsOpen V_open :=
    (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin 2 ⊕ Fin 2) (𝕜 := ℝ)).preimage
      continuous_fst
  have hΦ_cont : ContinuousOn (fun e : E_param ↦ quadSignKernel e.1 e.2.1 e.2.2)
      (S_closed ∩ V_open) := fun e ⟨hH, hV⟩ ↦
    (continuousAt_quadSignKernel
      (Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ hV x hx)).continuousWithinAt
  let step₁ : ℕ → ℝ := fun p ↦ (b₁ - a₁) / (2 ^ p : ℝ)
  let step₂ : ℕ → ℝ := fun p ↦ (b₂ - a₂) / (2 ^ p : ℝ)
  let g₀ : ℝ × ℝ → E_param := fun x ↦ (kacCovQuad r x.1 x.2, 0, 0)
  let g_seq : ℕ → ℝ × ℝ → E_param := fun p x ↦
    (TauCeti.covMatrix (P.map (quadDiffVec Y x.1 x.2 (step₁ p) (step₂ p))), step₁ p, step₂ p)
  have hg₀_cont : ContinuousOn g₀ K :=
    ((continuousOn_kacCovQuad hU hr_symm hcov_reg).mono
      (hK_sub.trans (Set.prod_mono hab_U hab_U))).prodMk
      (continuousOn_const.prodMk continuousOn_const)
  have hg₀_maps : Set.MapsTo g₀ K (S_closed ∩ V_open) := fun x hx ↦ by
    have hp := hpos x.1 (hK_sub hx).1 x.2 (hK_sub hx).2 (hK_ne x hx)
    exact ⟨hp.isHermitian, fun v hv ↦ hp.re_dotProduct_pos hv⟩
  have hgS : ∀ p, ∀ x ∈ K, g_seq p x ∈ S_closed := fun p x _ ↦ by
    have hgW := (hasGaussianLaw_and_mean_quadDiffVec hY hmean x.1 x.2 (step₁ p) (step₂ p)).1
    have : IsGaussian (P.map (quadDiffVec Y x.1 x.2 (step₁ p) (step₂ p))) := hgW.isGaussian_map
    exact (TauCeti.posSemidef_covMatrix _ IsGaussian.memLp_two_id).isHermitian
  have hg_unif : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ x ∈ K, dist (g_seq p x) (g₀ x) < ε := by
    intro ε hε
    obtain ⟨δ_dq, hδ_dq_pos, hdq⟩ := norm_covMatrix_quadDiffVec_sub_lt hab hY hmean hr hU hab_U
      hcov_reg hε
    let δ_all := min δ_dq ε
    let L_max := max (b₁ - a₁) (b₂ - a₂)
    have hL_pos : 0 < L_max := lt_max_of_lt_left (sub_pos.2 hab₁)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (lt_min hδ_dq_pos hε) hL_pos)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun p hp ⟨s, t⟩ hx ↦ ?_⟩
    have hmax_lt : L_max / (2 ^ p : ℝ) < δ_all := by
      have hpow : (2 ^ N : ℝ) ≤ (2 ^ p : ℝ) :=
        by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hp
      have hle := div_le_div_of_nonneg_left hL_pos.le (by positivity : (0 : ℝ) < 2 ^ N) hpow
      have hm := (mul_lt_mul_of_pos_left hN hL_pos).trans_eq (mul_div_cancel₀ δ_all hL_pos.ne')
      exact hle.trans_lt (by simpa [one_div_pow, div_eq_mul_inv] using hm)
    have hh₁_pos : 0 < step₁ p := div_pos (sub_pos.2 hab₁) (by positivity)
    have hh₂_pos : 0 < step₂ p := div_pos (sub_pos.2 hab₂) (by positivity)
    have hh₁_lt : step₁ p < δ_all :=
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)).trans_lt hmax_lt
    have hh₂_lt : step₂ p < δ_all :=
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)).trans_lt hmax_lt
    have hm_err := hdq s (hK_sub hx).1 t (hK_sub hx).2 (step₁ p) (step₂ p)
      hh₁_pos.ne' hh₂_pos.ne'
      (by rw [abs_of_pos hh₁_pos]; exact hh₁_lt.trans_le (min_le_left _ _))
      (by rw [abs_of_pos hh₂_pos]; exact hh₂_lt.trans_le (min_le_left _ _))
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    refine ⟨?_, ?_, ?_⟩
    · simpa [g_seq, g₀, dist_eq_norm] using hm_err
    · simpa [g_seq, g₀, Real.dist_eq, abs_of_pos hh₁_pos] using
        hh₁_lt.trans_le (min_le_right _ _)
    · simpa [g_seq, g₀, Real.dist_eq, abs_of_pos hh₂_pos] using
        hh₂_lt.trans_le (min_le_right _ _)
  have hcomp := unif_comp_closed_open_2 (isCompact_Icc.prod isCompact_Icc) hS_closed hV_open
    hΦ_cont hg₀_cont hg₀_maps hgS hg_unif
  intro ε hε
  obtain ⟨p₁, hp₁⟩ := hcomp ε hε
  refine ⟨p₁, fun p hp j hj_lt k hk_lt ↦ ?_⟩
  let s := dyadicGridPoint a₁ b₁ p j
  let t := dyadicGridPoint a₂ b₂ p k
  have hx_K : (s, t) ∈ K := ⟨dyadicGridPoint_mem_Icc hab₁.le p (by omega),
    dyadicGridPoint_mem_Icc hab₂.le p (by omega)⟩
  obtain ⟨hV_mem, herr⟩ := hp₁ p hp (s, t) hx_K
  have hM_pos : (TauCeti.covMatrix (P.map (quadDiffVec Y s t (step₁ p) (step₂ p)))).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos (hgS p (s, t) hx_K) fun v hv ↦ hV_mem v hv
  have hs_next : dyadicGridPoint a₁ b₁ p (j + 1) = s + step₁ p := by
    linarith [dyadicGridPoint_sub a₁ b₁ p j]
  have ht_next : dyadicGridPoint a₂ b₂ p (k + 1) = t + step₂ p := by
    linarith [dyadicGridPoint_sub a₂ b₂ p k]
  have hh₁_pos : 0 < step₁ p := div_pos (sub_pos.2 hab₁) (by positivity)
  have hh₂_pos : 0 < step₂ p := div_pos (sub_pos.2 hab₂) (by positivity)
  rw [hs_next, ht_next, measure_quad_signChange_eq_quadSignKernel hY hmean hh₁_pos hh₂_pos hM_pos,
    ← quadSignKernel_zero_eq (hK_ne (s, t) hx_K)
      (hpos s (hK_sub hx_K).1 t (hK_sub hx_K).2 (hK_ne (s, t) hx_K))]
  exact herr

/-- **Step A (Separated-interval second-moment 1D Kac–Rice identity)**: for disjoint closed
subintervals `[a₁, b₁]` and `[a₂, b₂]` of `[a, b]`, the `ℝ≥0∞` expectation of the product of zero
counts equals the Lebesgue integral of `kacRiceDensity2 r` over `[a₁, b₁] ×ˢ [a₂, b₂]`. -/
theorem lintegral_ncard_zeroSet_mul_Icc_disjoint_eq {a b a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ b)
    (ha₂ : a ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ b)
    (hdisj : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂))
    (hY : IsGaussianProcess Y P) (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hr : ∀ s t, r s t = ∫ ω, Y s ω * Y t ω ∂P) (hU : IsOpen U) (hab_U : Set.Icc a b ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 2 (Y · ω) U)
    (hcov_reg : ContDiffOn ℝ 2 (Function.uncurry r) (U ×ˢ U))
    (hdet : ∀ s ∈ Set.Icc a b, 0 < (kacCovPair r s).det)
    (hpos : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≠ t → (kacCovQuad r s t).PosDef) :
    ∫⁻ ω, ((Set.ncard {t ∈ Set.Icc a₁ b₁ | Y t ω = 0} *
        Set.ncard {t ∈ Set.Icc a₂ b₂ | Y t ω = 0} : ℕ) : ℝ≥0∞) ∂P =
      ∫⁻ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, ENNReal.ofReal (kacRiceDensity2 r x.1 x.2) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hab : a ≤ b := ha₁.trans (hab₁.trans hb₁)
  rcases hab₁.eq_or_lt with rfl | hab₁_lt
  · have hae := ae_no_double_zero_and_ne_zero_countable_Icc hab hY hmean hr hU hab_U hpath
      hcov_reg hdet (Set.countable_singleton a₁) (Set.singleton_subset_iff.2 ⟨ha₁, hb₁⟩)
    have hlhs : ∫⁻ ω, ((Set.ncard {t ∈ Set.Icc a₁ a₁ | Y t ω = 0} *
        Set.ncard {t ∈ Set.Icc a₂ b₂ | Y t ω = 0} : ℕ) : ℝ≥0∞) ∂P = 0 := by
      rw [lintegral_congr_ae (hae.mono fun ω hω ↦ ?_), lintegral_zero]
      have hemp : {t ∈ Set.Icc a₁ a₁ | Y t ω = 0} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ hω.2 t (by simpa using ht.1) ht.2
      rw [hemp, Set.ncard_empty, zero_mul, Nat.cast_zero]
    have hvol0 : volume (Set.Icc a₁ a₁ ×ˢ Set.Icc a₂ b₂ : Set (ℝ × ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Set.Icc_self, Real.volume_singleton, zero_mul]
    rw [hlhs, Measure.restrict_eq_zero.2 hvol0, lintegral_zero_measure]
  rcases hab₂.eq_or_lt with rfl | hab₂_lt
  · have hae := ae_no_double_zero_and_ne_zero_countable_Icc hab hY hmean hr hU hab_U hpath
      hcov_reg hdet (Set.countable_singleton a₂) (Set.singleton_subset_iff.2 ⟨ha₂, hb₂⟩)
    have hlhs : ∫⁻ ω, ((Set.ncard {t ∈ Set.Icc a₁ b₁ | Y t ω = 0} *
        Set.ncard {t ∈ Set.Icc a₂ a₂ | Y t ω = 0} : ℕ) : ℝ≥0∞) ∂P = 0 := by
      rw [lintegral_congr_ae (hae.mono fun ω hω ↦ ?_), lintegral_zero]
      have hemp : {t ∈ Set.Icc a₂ a₂ | Y t ω = 0} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ hω.2 t (by simpa using ht.1) ht.2
      rw [hemp, Set.ncard_empty, mul_zero, Nat.cast_zero]
    have hvol0 : volume (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ a₂ : Set (ℝ × ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Set.Icc_self, Real.volume_singleton, mul_zero]
    rw [hlhs, Measure.restrict_eq_zero.2 hvol0, lintegral_zero_measure]
  let D₁ : Set ℝ := ⋃ p : ℕ, (fun j ↦ dyadicGridPoint a₁ b₁ p j) '' {j | j ≤ 2 ^ p}
  let D₂ : Set ℝ := ⋃ p : ℕ, (fun k ↦ dyadicGridPoint a₂ b₂ p k) '' {k | k ≤ 2 ^ p}
  have hD_cnt : (D₁ ∪ D₂).Countable :=
    (Set.countable_iUnion fun p ↦ ((Set.finite_le_nat (2 ^ p)).countable).image _).union
      (Set.countable_iUnion fun p ↦ ((Set.finite_le_nat (2 ^ p)).countable).image _)
  have hD_sub : D₁ ∪ D₂ ⊆ Set.Icc a b := Set.union_subset
    (Set.iUnion_subset fun p ↦ by
      rintro _ ⟨j, hj, rfl⟩
      exact Set.Icc_subset_Icc ha₁ hb₁ (dyadicGridPoint_mem_Icc hab₁ p hj))
    (Set.iUnion_subset fun p ↦ by
      rintro _ ⟨k, hk, rfl⟩
      exact Set.Icc_subset_Icc ha₂ hb₂ (dyadicGridPoint_mem_Icc hab₂ p hk))
  have hae := ae_no_double_zero_and_ne_zero_countable_Icc hab hY hmean hr hU hab_U hpath
    hcov_reg hdet hD_cnt hD_sub
  let S_prod : ℕ → Ω → ℝ≥0∞ := fun p ω ↦
    ((dyadicSignChanges a₁ b₁ p (Y · ω) * dyadicSignChanges a₂ b₂ p (Y · ω) : ℕ) : ℝ≥0∞)
  have hS_meas : ∀ p, AEMeasurable (S_prod p) P := fun p ↦
    (by fun_prop : Measurable fun n : ℕ ↦ (n : ℝ≥0∞)).comp_aemeasurable
      ((aemeasurable_dyadicSignChanges hY a₁ b₁ p).mul
        (aemeasurable_dyadicSignChanges hY a₂ b₂ p))
  have hS_mono : ∀ᵐ ω ∂P, Monotone fun p ↦ S_prod p ω := hae.mono fun ω ⟨_, hgrid⟩ ↦
    monotone_nat_of_le_succ fun p ↦ Nat.cast_le.2 (Nat.mul_le_mul
      (dyadicSignChanges_mono a₁ b₁ p (Y · ω)
        fun q j hj ↦ hgrid _ (Or.inl (Set.mem_iUnion.2 ⟨q, j, hj, rfl⟩)))
      (dyadicSignChanges_mono a₂ b₂ p (Y · ω)
        fun q k hk ↦ hgrid _ (Or.inr (Set.mem_iUnion.2 ⟨q, k, hk, rfl⟩))))
  have hS_tend : ∀ᵐ ω ∂P, Tendsto (fun p ↦ S_prod p ω) atTop
      (𝓝 ((Set.ncard {t ∈ Set.Icc a₁ b₁ | Y t ω = 0} *
        Set.ncard {t ∈ Set.Icc a₂ b₂ | Y t ω = 0} : ℕ) : ℝ≥0∞)) :=
    hae.mono fun ω ⟨hndz, hgrid⟩ ↦ by
      obtain ⟨p₁, hp₁⟩ := eventually_dyadicSignChanges_eq_ncard hab₁_lt
        ((hpath ω).continuousOn.mono ((Set.Icc_subset_Icc ha₁ hb₁).trans hab_U))
        (fun t ht ↦ hndz t (Set.Icc_subset_Icc ha₁ hb₁ ht))
        fun p j hj ↦ hgrid _ (Or.inl (Set.mem_iUnion.2 ⟨p, j, hj, rfl⟩))
      obtain ⟨p₂, hp₂⟩ := eventually_dyadicSignChanges_eq_ncard hab₂_lt
        ((hpath ω).continuousOn.mono ((Set.Icc_subset_Icc ha₂ hb₂).trans hab_U))
        (fun t ht ↦ hndz t (Set.Icc_subset_Icc ha₂ hb₂ ht))
        fun p k hk ↦ hgrid _ (Or.inr (Set.mem_iUnion.2 ⟨p, k, hk, rfl⟩))
      exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨max p₁ p₂, fun p hp ↦ by
        simp [S_prod, hp₁ p ((le_max_left _ _).trans hp), hp₂ p ((le_max_right _ _).trans hp)]⟩)
  have hmct := lintegral_tendsto_of_tendsto_of_monotone hS_meas hS_mono hS_tend
  let step₁ : ℕ → ℝ := fun p ↦ (b₁ - a₁) / (2 ^ p : ℝ)
  let step₂ : ℕ → ℝ := fun p ↦ (b₂ - a₂) / (2 ^ p : ℝ)
  let q : ℕ → ℕ → ℕ → ℝ := fun p j k ↦ (step₁ p * step₂ p)⁻¹ *
    (P {ω | Y (dyadicGridPoint a₁ b₁ p j) ω * Y (dyadicGridPoint a₁ b₁ p (j + 1)) ω < 0 ∧
      Y (dyadicGridPoint a₂ b₂ p k) ω * Y (dyadicGridPoint a₂ b₂ p (k + 1)) ω < 0}).toReal
  have hlint_eq : ∀ p, ∫⁻ ω, S_prod p ω ∂P =
      ENNReal.ofReal (∑ j ∈ Finset.range (2 ^ p), ∑ k ∈ Finset.range (2 ^ p),
        step₁ p * step₂ p * q p j k) := fun p ↦ by
    have hs₁ : 0 < step₁ p := div_pos (sub_pos.2 hab₁_lt) (by positivity)
    have hs₂ : 0 < step₂ p := div_pos (sub_pos.2 hab₂_lt) (by positivity)
    let ev : ℕ → ℕ → Set Ω := fun j k ↦
      {ω | Y (dyadicGridPoint a₁ b₁ p j) ω * Y (dyadicGridPoint a₁ b₁ p (j + 1)) ω < 0 ∧
        Y (dyadicGridPoint a₂ b₂ p k) ω * Y (dyadicGridPoint a₂ b₂ p (k + 1)) ω < 0}
    have hev_null : ∀ j k, NullMeasurableSet (ev j k) P := fun j k ↦
      (((hY.aemeasurable _).mul (hY.aemeasurable _)).nullMeasurable measurableSet_Iio).inter
        (((hY.aemeasurable _).mul (hY.aemeasurable _)).nullMeasurable measurableSet_Iio)
    have hpt : ∀ ω, S_prod p ω = ∑ j ∈ Finset.range (2 ^ p), ∑ k ∈ Finset.range (2 ^ p),
        (ev j k).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
      simp only [S_prod, dyadicSignChanges_def, Finset.sum_mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : Y (dyadicGridPoint a₁ b₁ p j) ω * Y (dyadicGridPoint a₁ b₁ p (j + 1)) ω < 0 <;>
        by_cases h2 : Y (dyadicGridPoint a₂ b₂ p k) ω * Y (dyadicGridPoint a₂ b₂ p (k + 1)) ω < 0
      · have hm : ω ∈ ev j k := ⟨h1, h2⟩; rw [Set.indicator_of_mem hm]; simp [h1, h2]
      · have hm : ω ∉ ev j k := fun h ↦ h2 h.2; rw [Set.indicator_of_notMem hm]; simp [h1, h2]
      · have hm : ω ∉ ev j k := fun h ↦ h1 h.1; rw [Set.indicator_of_notMem hm]; simp [h1, h2]
      · have hm : ω ∉ ev j k := fun h ↦ h1 h.1; rw [Set.indicator_of_notMem hm]; simp [h1, h2]
    simp_rw [hpt]
    rw [lintegral_finsetSum' _ fun j _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦
      aemeasurable_const.indicator₀ (hev_null j k)]
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg hs₁.le hs₂.le)
        (mul_nonneg (inv_nonneg.2 (mul_nonneg hs₁.le hs₂.le)) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lintegral_finsetSum' _ fun k _ ↦ aemeasurable_const.indicator₀ (hev_null j k),
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg hs₁.le hs₂.le)
          (mul_nonneg (inv_nonneg.2 (mul_nonneg hs₁.le hs₂.le)) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lintegral_indicator₀ (hev_null j k), setLIntegral_one]
    change P (ev j k) = ENNReal.ofReal (step₁ p * step₂ p * ((step₁ p * step₂ p)⁻¹ * _))
    rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hs₁ hs₂).ne', one_mul,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hr_symm : ∀ s t, r s t = r t s := fun s t ↦ by simp_rw [hr, mul_comm]
  have hcont_K : ContinuousOn (Function.uncurry (kacRiceDensity2 r))
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
    (continuousOn_offDiag_kacRiceDensity2 hU hab_U hr_symm hcov_reg hpos).mono
      fun ⟨s, t⟩ ⟨hs, ht⟩ ↦ ⟨⟨Set.Icc_subset_Icc ha₁ hb₁ hs, Set.Icc_subset_Icc ha₂ hb₂ ht⟩,
        fun hst ↦ by change s = t at hst; subst hst; exact Set.disjoint_left.1 hdisj hs ht⟩
  have hint_K : IntegrableOn (Function.uncurry (kacRiceDensity2 r))
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) volume :=
    hcont_K.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hrhs_eq : ENNReal.ofReal (∫ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂,
      Function.uncurry (kacRiceDensity2 r) x) =
      ∫⁻ x in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, ENNReal.ofReal (kacRiceDensity2 r x.1 x.2) :=
    ofReal_integral_eq_lintegral_ofReal hint_K
      (Eventually.of_forall fun x ↦ kacRiceDensity2_nonneg r x.1 x.2)
  rw [← hrhs_eq]
  exact tendsto_nhds_unique hmct
    (((ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_dyadic_riemann_sum_2d hab₁_lt hab₂_lt hcont_K
        (tendsto_quad_diffQuotient_kacRiceDensity2 ha₁ hab₁_lt hb₁ ha₂ hab₂_lt hb₂ hdisj
          hY hmean hr hU hab_U hcov_reg hpos))).congr fun p ↦ (hlint_eq p).symm)

end SecondMoment

end ProbabilityTheory

end
