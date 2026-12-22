module

public import PaperLib.Geometry.Finsler.AlphaBeta
public import PaperLib.Geometry.Finsler.ShenMeanCurvature
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Busemann--Hausdorff and Holmes--Thompson Volume Densities

Busemann--Hausdorff and Holmes--Thompson volume densities, dual Minkowski norm, Legendre map and
integral representation, `GL(n)`-equivariance, Riemannian normalization, and the
$(\alpha, \beta)$-metric fundamental determinant formula on `ℝⁿ`.

## Main declarations

- **Volume densities & bridge**: `indicatrixBall`, `unitBallVolume`, `unitBallVolume_eq`,
  `unitBallVolume_pos`, `busemannHausdorffSigma`, `inducedBHJetDensity_eq_busemannHausdorffSigma`,
  `minkowskiBHJetDensity_eq_busemannHausdorffSigma`,
  `pullback_busemannHausdorffSigma_eq_inducedBHJetDensity`, `dualNorm`, `dualIndicatrixBall`,
  `holmesThompsonSigma`, `holmesThompsonIntegralSigma`, `legendreMap`.
- **Legendre formula, equivariance & normalization**: `fundamentalMatrix_comp_mulVec`,
  `busemannHausdorffSigma_comp_mulVec`, `dualNorm_comp_mulVec`, `holmesThompsonSigma_comp_mulVec`,
  `holmesThompsonIntegralSigma_comp_mulVec`, `holmesThompsonSigma_eq_holmesThompsonIntegralSigma`,
  `busemannHausdorffSigma_riemannianNorm`, `holmesThompsonSigma_riemannianNorm`,
  `holmesThompsonIntegralSigma_riemannianNorm`.
- **$(\alpha, \beta)$-metric determinant & reduction**: `alphaBetaT`,
  `exists_alphaBeta_std_reduction`, `det_fundamentalMatrix_alphaBetaNorm`.
- **Witnesses**: `holmesThompsonSigma_norm`, `busemannHausdorffSigma_smul_one_two`,
  `holmesThompsonSigma_smul_one_two`, `busemannHausdorffSigma_zero_two`.
-/

@[expose] public section

open Filter Set Matrix MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace FinslerGeometry

attribute [local instance] elementwiseTopologicalSpace

/-! ### 1. Volume Densities, Dual Norm, and Bridge to 1-Jet Densities -/

section VolumeDefs
variable {n m : ℕ}

/-- The open Finsler unit ball (indicatrix interior) `{y | F y < 1}`. -/
def indicatrixBall (F : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | F y < 1}

/-- Definitional formula for `indicatrixBall`. -/
theorem indicatrixBall_def (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    indicatrixBall F = {y | F y < 1} := rfl

/-- Membership characterization for `indicatrixBall`. -/
@[simp, grind =] theorem mem_indicatrixBall {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} : y ∈ indicatrixBall F ↔ F y < 1 := Iff.rfl

/-- Lebesgue volume `ω_n` of the Euclidean unit ball in `ℝⁿ`. -/
noncomputable def unitBallVolume (n : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1)

/-- Definitional formula for `unitBallVolume`. -/
theorem unitBallVolume_def (n : ℕ) : unitBallVolume n =
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) := rfl

/-- Exact Gamma-function formula for the Euclidean unit ball volume `ω_n`. -/
theorem unitBallVolume_eq (n : ℕ) :
    unitBallVolume n = Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
  cases n with
  | zero =>
    have hb : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
      ext x; simp [Subsingleton.elim x 0]
    simp [unitBallVolume_def, Measure.real, hb, volume_euclideanSpace_eq_dirac, Real.Gamma_one]
  | succ k =>
    have h := EuclideanSpace.volume_ball (Fin (k + 1)) 0 1
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at h
    rw [unitBallVolume_def, Measure.real, h, ENNReal.toReal_ofReal
      (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.Gamma_pos_of_pos (by positivity)).le)]

/-- `ω_n > 0` for all `n : ℕ`. -/
theorem unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n := by
  rw [unitBallVolume_eq]
  exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))

/-- `ω_n ≠ 0` for all `n : ℕ`. -/
theorem unitBallVolume_ne_zero (n : ℕ) : unitBallVolume n ≠ 0 := (unitBallVolume_pos n).ne'

/-- In dimension `2`, `unitBallVolume 2 = π`. -/
theorem unitBallVolume_two : unitBallVolume 2 = Real.pi := by
  rw [unitBallVolume_eq, show ((2 : ℕ) : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num,
    Real.sq_sqrt Real.pi_nonneg, Real.Gamma_nat_eq_factorial]; simp

/-- In dimension `3`, `unitBallVolume 3 = 4 / 3 * π`. -/
theorem unitBallVolume_three : unitBallVolume 3 = 4 / 3 * Real.pi := by
  rw [unitBallVolume_def, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]; ring

/-- The **Busemann--Hausdorff volume density** `σ_BH(F) = ω_n / Vol(B_F)`. -/
noncomputable def busemannHausdorffSigma (F : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  unitBallVolume n / (volume : Measure (EuclideanSpace ℝ (Fin n))).real (indicatrixBall F)

/-- Definitional formula for `busemannHausdorffSigma`. -/
theorem busemannHausdorffSigma_def (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    busemannHausdorffSigma F = unitBallVolume n /
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (indicatrixBall F) := rfl

/-- Nonnegativity of `busemannHausdorffSigma`. -/
theorem busemannHausdorffSigma_nonneg (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ busemannHausdorffSigma F := div_nonneg (unitBallVolume_pos n).le ENNReal.toReal_nonneg

/-- For the Euclidean norm, `busemannHausdorffSigma (fun y ↦ ‖y‖) = 1`. -/
theorem busemannHausdorffSigma_norm :
    busemannHausdorffSigma (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) = 1 := by
  have hb : indicatrixBall (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) = Metric.ball 0 1 := by
    ext y; simp [indicatrixBall, Metric.mem_ball, dist_zero_right]
  rw [busemannHausdorffSigma_def, hb, ← unitBallVolume_def, div_self (unitBallVolume_ne_zero n)]

/-- Bridge to `ShenMeanCurvature.inducedBHJetDensity`. -/
theorem inducedBHJetDensity_eq_busemannHausdorffSigma
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (z : Matrix (Fin m) (Fin n) ℝ) :
    inducedBHJetDensity F p z =
      busemannHausdorffSigma (fun y ↦ F p (WithLp.toLp 2 (z.mulVec y.ofLp))) := rfl

/-- Bridge to `ShenMeanCurvature.minkowskiBHJetDensity`. -/
theorem minkowskiBHJetDensity_eq_busemannHausdorffSigma
    (F₀ : EuclideanSpace ℝ (Fin m) → ℝ) (z : Matrix (Fin m) (Fin n) ℝ) :
    minkowskiBHJetDensity F₀ z =
      busemannHausdorffSigma (fun y ↦ F₀ (WithLp.toLp 2 (z.mulVec y.ofLp))) := rfl

/-- Pulling back a Finsler metric along `φ` gives the induced BH 1-jet density at `(φ x, Dφ_x)`. -/
theorem pullback_busemannHausdorffSigma_eq_inducedBHJetDensity
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    busemannHausdorffSigma (pullback φ F x) =
      inducedBHJetDensity F (φ x) (jacobianMatrix φ x) := by
  rw [inducedBHJetDensity_eq_busemannHausdorffSigma]
  congr 1; ext y; exact pullback_apply_eq_jacobian φ x F y

/-- The **dual Minkowski norm** `F*(ξ) = sup {⟪ξ, y⟫ | F y = 1}` (on `(ℝⁿ)* ≅ ℝⁿ`). -/
noncomputable def dualNorm (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ := sSup ((fun y ↦ ⟪ξ, y⟫) '' {y | F y = 1})

/-- Definitional formula for `dualNorm`. -/
theorem dualNorm_def (F : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dualNorm F ξ = sSup ((fun y ↦ ⟪ξ, y⟫) '' {y | F y = 1}) := rfl

/-- The dual (co-unit) open ball `B*_F = {ξ | F*(ξ) < 1}`. -/
def dualIndicatrixBall (F : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ | dualNorm F ξ < 1}

/-- Definitional formula for `dualIndicatrixBall`. -/
theorem dualIndicatrixBall_def (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    dualIndicatrixBall F = {ξ | dualNorm F ξ < 1} := rfl

/-- Membership characterization for `dualIndicatrixBall`. -/
@[simp, grind =] theorem mem_dualIndicatrixBall {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} : ξ ∈ dualIndicatrixBall F ↔ dualNorm F ξ < 1 := Iff.rfl

/-- The **Holmes--Thompson volume density** `σ_HT(F) = Vol(B*_F) / ω_n`. -/
noncomputable def holmesThompsonSigma (F : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).real (dualIndicatrixBall F) / unitBallVolume n

/-- Definitional formula for `holmesThompsonSigma`. -/
theorem holmesThompsonSigma_def (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    holmesThompsonSigma F = (volume : Measure (EuclideanSpace ℝ (Fin n))).real
      (dualIndicatrixBall F) / unitBallVolume n := rfl

/-- Nonnegativity of `holmesThompsonSigma`. -/
theorem holmesThompsonSigma_nonneg (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ holmesThompsonSigma F := div_nonneg ENNReal.toReal_nonneg (unitBallVolume_pos n).le

/-- Integral form of the Holmes--Thompson volume density: `ω_n⁻¹ ∫_{B_F} det(g_{ij}(y)) dy`. -/
noncomputable def holmesThompsonIntegralSigma (F : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (unitBallVolume n)⁻¹ * ∫ y in indicatrixBall F, (fundamentalMatrix F y).det

/-- Definitional formula for `holmesThompsonIntegralSigma`. -/
theorem holmesThompsonIntegralSigma_def (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    holmesThompsonIntegralSigma F =
      (unitBallVolume n)⁻¹ * ∫ y in indicatrixBall F, (fundamentalMatrix F y).det := rfl

/-- The **Legendre map** `ℒ_F(y) = ∇(½ F²)(y)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def legendreMap (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := gradient (halfSq F) y

/-- Definitional formula for `legendreMap`. -/
theorem legendreMap_def (F : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    legendreMap F y = gradient (halfSq F) y := rfl

end VolumeDefs

/-! ### 2. Equivariance, Legendre Integral Formula, and Riemannian Normalization -/

section EquivarianceAndLegendre
variable {n : ℕ}

private noncomputable def matLin (P : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    (P.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)

private lemma det_matLin (P : Matrix (Fin n) (Fin n) ℝ) : LinearMap.det (matLin P) = P.det :=
  (LinearMap.det_conj P.mulVecLin (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).trans
    (Matrix.det_mulVecLin P)

private lemma matLin_inj {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) :
    Function.Injective (matLin P) := fun x y hxy ↦ by
  have h : P *ᵥ x.ofLp = P *ᵥ y.ofLp := congrArg WithLp.ofLp hxy
  exact WithLp.ofLp_injective 2 (by
    simpa [mulVec_mulVec, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP), one_mulVec] using
      congrArg (P⁻¹ *ᵥ ·) h)

private lemma inner_eq_dot (u v : EuclideanSpace ℝ (Fin n)) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inner_matLin (P : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, WithLp.toLp 2 (P.mulVec v.ofLp)⟫ = ⟪WithLp.toLp 2 (Pᵀ.mulVec u.ofLp), v⟫ := by
  rw [inner_eq_dot, inner_eq_dot, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

/-- Coordinate matrix transformation under linear precomposition `y ↦ F (P y)`. -/
theorem fundamentalMatrix_comp_mulVec {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (P : Matrix (Fin n) (Fin n) ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 (halfSq F) (WithLp.toLp 2 (P.mulVec y.ofLp))) :
    fundamentalMatrix (fun u ↦ F (WithLp.toLp 2 (P.mulVec u.ofLp))) y =
      Pᵀ * fundamentalMatrix F (WithLp.toLp 2 (P.mulVec y.ofLp)) * P := by
  let L := (matLin P).toContinuousLinearMap
  set G := fundamentalMatrix F (WithLp.toLp 2 (P.mulVec y.ofLp))
  ext i j
  rw [fundamentalMatrix_apply, show (fun u ↦ F (WithLp.toLp 2 (P.mulVec u.ofLp))) = F ∘ L from rfl,
    fundamentalTensor_comp_continuousLinearMap L hF, Matrix.mul_assoc]
  have hq : ∀ u v : Fin n → ℝ, u ⬝ᵥ ((Pᵀ * (G * P)) *ᵥ v) = (P *ᵥ u) ⬝ᵥ (G *ᵥ (P *ᵥ v)) :=
    fun u v ↦ by rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h1 : (Pᵀ * (G * P)) i j = (P *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) ⬝ᵥ
      (G *ᵥ (P *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp)) := by
    rw [← hq]; simp [dotProduct, mulVec, EuclideanSpace.single]
  rw [h1, dotProduct_mulVec_fundamentalMatrix_bilinear]; rfl

/-- `GL(n)`-equivariance of the Busemann--Hausdorff density. -/
theorem busemannHausdorffSigma_comp_mulVec (F : EuclideanSpace ℝ (Fin n) → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) :
    busemannHausdorffSigma (fun y ↦ F (WithLp.toLp 2 (P.mulVec y.ofLp))) =
      |P.det| * busemannHausdorffSigma F := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))).real (matLin P ⁻¹' indicatrixBall F) =
      |P.det|⁻¹ * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (indicatrixBall F) := by
    rw [Measure.real, Measure.addHaar_preimage_linearMap volume (det_matLin P ▸ hP), det_matLin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, Measure.real]
  change unitBallVolume n / (volume : Measure _).real (matLin P ⁻¹' indicatrixBall F) = _
  rw [busemannHausdorffSigma_def, hvol]
  by_cases hs : (volume : Measure (EuclideanSpace ℝ (Fin n))).real (indicatrixBall F) = 0
  · simp [hs]
  · field_simp [abs_ne_zero.mpr hP, hs]

/-- Transformation of the dual norm under an invertible linear map `P`. -/
theorem dualNorm_comp_mulVec (F : EuclideanSpace ℝ (Fin n) → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) (ξ : EuclideanSpace ℝ (Fin n)) :
    dualNorm (fun y ↦ F (WithLp.toLp 2 (P.mulVec y.ofLp))) ξ =
      dualNorm F (WithLp.toLp 2 ((Pᵀ)⁻¹.mulVec ξ.ofLp)) := by
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hPTu : IsUnit Pᵀ.det := by rwa [det_transpose]
  rw [dualNorm_def, dualNorm_def]; congr 1; ext r; constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨WithLp.toLp 2 (P.mulVec y.ofLp), hy, ?_⟩
    dsimp only; rw [inner_matLin, WithLp.ofLp_toLp, mulVec_mulVec,
      Matrix.mul_nonsing_inv Pᵀ hPTu, one_mulVec, WithLp.toLp_ofLp]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨WithLp.toLp 2 (P⁻¹.mulVec u.ofLp), ?_, by
      dsimp only; rw [inner_matLin, ← Matrix.transpose_nonsing_inv]⟩
    change F (WithLp.toLp 2 (P.mulVec (WithLp.toLp 2 (P⁻¹.mulVec u.ofLp)).ofLp)) = 1
    simpa only [WithLp.ofLp_toLp, mulVec_mulVec, Matrix.mul_nonsing_inv P hPu, one_mulVec,
      WithLp.toLp_ofLp] using show F u = 1 from hu

/-- `GL(n)`-equivariance of the Holmes--Thompson volume density. -/
theorem holmesThompsonSigma_comp_mulVec (F : EuclideanSpace ℝ (Fin n) → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) :
    holmesThompsonSigma (fun y ↦ F (WithLp.toLp 2 (P.mulVec y.ofLp))) =
      |P.det| * holmesThompsonSigma F := by
  have hdi : (Pᵀ)⁻¹.det = P.det⁻¹ := by
    rw [Matrix.det_nonsing_inv, det_transpose, Ring.inverse_eq_inv']
  have hpre : dualIndicatrixBall (fun y ↦ F (WithLp.toLp 2 (P.mulVec y.ofLp))) =
      matLin (Pᵀ)⁻¹ ⁻¹' dualIndicatrixBall F := by
    ext ξ; exact (congrArg (· < 1) (dualNorm_comp_mulVec F hP ξ)).to_iff
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))).real
      (matLin (Pᵀ)⁻¹ ⁻¹' dualIndicatrixBall F) =
      |P.det| * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (dualIndicatrixBall F) := by
    rw [Measure.real, Measure.addHaar_preimage_linearMap volume
      (det_matLin _ ▸ hdi.symm ▸ inv_ne_zero hP), det_matLin, hdi, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), abs_inv, abs_inv, inv_inv, Measure.real]
  rw [holmesThompsonSigma_def, holmesThompsonSigma_def, hpre, hvol, mul_div_assoc]

/-- Every Minkowski norm on `ℝⁿ` is equivalent to the Euclidean norm: `c₁ ‖y‖ ≤ F y ≤ c₂ ‖y‖`. -/
theorem IsMinkowskiNorm.exists_norm_bounds {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ y : EuclideanSpace ℝ (Fin n), c₁ * ‖y‖ ≤ F y ∧ F y ≤ c₂ * ‖y‖ := by
  cases n with
  | zero =>
    exact ⟨1, 1, zero_lt_one, le_rfl, fun y ↦ by rw [Subsingleton.elim y 0]; simp [hF.map_zero]⟩
  | succ k =>
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).Nonempty :=
      ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
    have hcont : ContinuousOn F (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
      hF.contDiffOn.continuousOn.mono fun y hy h0 ↦ by
        rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hy; norm_num at hy
    obtain ⟨u₁, hu₁, hmin⟩ := (isCompact_sphere 0 1).exists_isMinOn hne hcont
    obtain ⟨u₂, hu₂, hmax⟩ := (isCompact_sphere 0 1).exists_isMaxOn hne hcont
    have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₁; norm_num at hu₁
    refine ⟨F u₁, F u₂, hF.pos_of_ne_zero hu₁_ne, hmin hu₂, fun y ↦ ?_⟩
    by_cases hy : y = 0
    · subst hy; simp [hF.map_zero]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hu : (‖y‖⁻¹ • y) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hyn.le), inv_mul_cancel₀ hyn.ne']
      rw [show F y = F (‖y‖⁻¹ • y) * ‖y‖ by
        rw [hF.smul_pos (inv_pos.mpr hyn), mul_comm ‖y‖⁻¹, mul_assoc, inv_mul_cancel₀ hyn.ne',
          mul_one]]
      exact ⟨mul_le_mul_of_nonneg_right (hmin hu) hyn.le,
        mul_le_mul_of_nonneg_right (hmax hu) hyn.le⟩

/-- Every Minkowski norm on `ℝⁿ` is globally continuous (including at `0`). -/
theorem IsMinkowskiNorm.continuous {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F) :
    Continuous F := by
  obtain ⟨c₁, c₂, hc₁, hle, hb⟩ := hF.exists_norm_bounds
  rw [continuous_iff_continuousAt]; intro y; by_cases hy : y = 0
  · subst hy; rw [Metric.continuousAt_iff]; intro ε hε; have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hle
    refine ⟨ε / c₂, div_pos hε hc₂, fun x hx ↦ ?_⟩
    rw [dist_zero_right] at hx
    rw [hF.map_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hF.nonneg x)]
    exact lt_of_le_of_lt (hb x).2 ((lt_div_iff₀' hc₂).mp hx)
  · exact hF.contDiffOn.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)

/-- The open Finsler unit ball `indicatrixBall F` is open for any Minkowski norm `F`. -/
theorem IsMinkowskiNorm.isOpen_indicatrixBall {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : IsOpen (indicatrixBall F) := isOpen_lt hF.continuous continuous_const

/-- The indicatrix ball of a Minkowski norm has positive finite volume. -/
theorem IsMinkowskiNorm.volume_indicatrixBall_pos_and_ne_top {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (indicatrixBall F) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (indicatrixBall F) ≠ ⊤ := by
  obtain ⟨c₁, c₂, hc₁, hle, hb⟩ := hF.exists_norm_bounds
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hle
  have hsub1 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) c₂⁻¹ ⊆ indicatrixBall F := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hy
    calc F y ≤ c₂ * ‖y‖ := (hb y).2
      _ < c₂ * c₂⁻¹ := mul_lt_mul_of_pos_left hy hc₂
      _ = 1 := mul_inv_cancel₀ hc₂.ne'
  have hsub2 : indicatrixBall F ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) c₁⁻¹ := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    exact ((lt_div_iff₀' hc₁).mpr (by linarith [(hb y).1, mem_indicatrixBall.mp hy])).trans_eq
      (one_div c₁)
  have hne : volume (indicatrixBall F) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub2)
  exact ⟨ENNReal.toReal_pos (lt_of_lt_of_le (Metric.measure_ball_pos volume 0
    (inv_pos.mpr hc₂)) (measure_mono hsub1)).ne' hne, hne⟩

/-- Strict positivity of `busemannHausdorffSigma F` for any Minkowski norm `F`. -/
theorem IsMinkowskiNorm.busemannHausdorffSigma_pos {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : 0 < busemannHausdorffSigma F :=
  div_pos (unitBallVolume_pos n) hF.volume_indicatrixBall_pos_and_ne_top.1

/-- Inner-product evaluation of `legendreMap`. -/
theorem inner_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ} (y w : EuclideanSpace ℝ (Fin n)) :
    ⟪legendreMap F y, w⟫ = fderiv ℝ (halfSq F) y w := by simp [legendreMap, gradient]

/-- **Euler's Identity for the Legendre Map.** `⟪legendreMap F y, y⟫ = F y ^ 2` for `y ≠ 0`. -/
theorem IsMinkowskiNorm.inner_legendreMap_self {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    ⟪legendreMap F y, y⟫ = F y ^ 2 := by
  rw [inner_legendreMap]
  simpa only [two_mul_halfSq] using
    (isPosHomogeneousOn_halfSq hF.isPosHomogeneousOn).fderiv_apply_self_real hy
      ((hF.contDiffAt_halfSq hy).differentiableAt (by simp))

/-- **Strict Convexity First-Order Inequality.** For `y ≠ 0` and `u ≠ y`,
`⟪legendreMap F y, u - y⟫ < halfSq F u - halfSq F y`. -/
theorem IsMinkowskiNorm.inner_legendreMap_sub_lt {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {y u : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (huy : u ≠ y) :
    ⟪legendreMap F y, u - y⟫ < halfSq F u - halfSq F y := by
  set d := u - y; have hd : d ≠ 0 := sub_ne_zero.mpr huy
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y + t • d
  by_cases hhit : ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = 0
  · obtain ⟨t₀, ht₀, hγ0⟩ := hhit
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h0 ↦ hy (by simpa [γ, ← h0] using hγ0)
    have hdu : d = (-t₀⁻¹) • y := by
      rw [← one_smul ℝ d, ← inv_mul_cancel₀ ht₀_pos.ne', mul_smul, eq_neg_of_add_eq_zero_right hγ0,
        smul_neg, neg_smul]
    have hFy : 0 < F y ^ 2 := sq_pos_of_pos (hF.pos_of_ne_zero hy)
    have ht_inv : 1 ≤ t₀⁻¹ := (one_le_inv₀ ht₀_pos).mpr ht₀.2
    rw [hdu, real_inner_smul_right, hF.inner_legendreMap_self hy, halfSq_apply, halfSq_apply]
    nlinarith [sq_nonneg (F u)]
  · push Not at hhit
    let g : ℝ → ℝ := fun t ↦ halfSq F (γ t); let g' : ℝ → ℝ := fun t ↦ fderiv ℝ (halfSq F) (γ t) d
    have hγd : ∀ t, HasDerivAt γ d t := fun t ↦ by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add y
    have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦
      ((hF.contDiffAt_halfSq (hhit t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t (hγd t)
    have hg'd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (fundamentalTensor F (γ t) d d) t :=
      fun t ht ↦ (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp_hasDerivAt t
        ((((hF.contDiffAt_halfSq (hhit t ht)).of_le (by simp)).fderiv_right
          (m := 1) le_rfl).differentiableAt one_ne_zero |>.hasFDerivAt.comp_hasDerivAt t (hγd t))
    have hsm : StrictMonoOn g' (Set.Icc (0 : ℝ) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun t ht ↦ (hg'd t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
          rw [(hg'd t ht').deriv]; exact hF.fundamentalTensor_pos (hhit t ht') hd
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
      (fun t ht ↦ (hgd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hgd t (Ioo_subset_Icc_self ht))
    simp only [sub_zero, div_one, g, γ, zero_smul, add_zero, one_smul, d, add_sub_cancel] at hslope
    linarith [hsm ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hc) hc.1, hslope,
      show g' 0 = ⟪legendreMap F y, d⟫ by simp [g', γ, inner_legendreMap]]

/-- **Injectivity of the Legendre Map** on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.injOn_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) :
    Set.InjOn (legendreMap F) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  intro y₁ hy₁ y₂ hy₂ heq; by_contra hne
  have h1 := hF.inner_legendreMap_sub_lt hy₁ (Ne.symm hne)
  have h2 := hF.inner_legendreMap_sub_lt hy₂ hne; rw [heq] at h1
  have hadd : ⟪legendreMap F y₂, y₂ - y₁⟫ + ⟪legendreMap F y₂, y₁ - y₂⟫ = 0 := by
    rw [← inner_add_right, show (y₂ - y₁) + (y₁ - y₂) = 0 by abel, inner_zero_right]
  linarith

/-- **Fundamental Inequality.** `⟪legendreMap F y, w⟫ ≤ F y * F w` for `y ≠ 0`. -/
theorem IsMinkowskiNorm.inner_legendreMap_le {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (w : EuclideanSpace ℝ (Fin n)) : ⟪legendreMap F y, w⟫ ≤ F y * F w := by
  by_cases hw : w = 0
  · subst hw; simp [hF.map_zero]
  have hFy := hF.pos_of_ne_zero hy; have hFw := hF.pos_of_ne_zero hw
  let u : EuclideanSpace ℝ (Fin n) := (F y / F w) • w
  have hFu : F u = F y := by rw [hF.smul_pos (div_pos hFy hFw), div_mul_cancel₀ _ hFw.ne']
  have hle : ⟪legendreMap F y, u - y⟫ ≤ halfSq F u - halfSq F y :=
    if huy : u = y then by rw [huy, sub_self, inner_zero_right, sub_self]
    else (hF.inner_legendreMap_sub_lt hy huy).le
  rw [halfSq_apply, halfSq_apply, hFu, sub_self, inner_sub_right, hF.inner_legendreMap_self hy,
    sub_nonpos, show ⟪legendreMap F y, u⟫ = (F y / F w) * ⟪legendreMap F y, w⟫ by
      simp [u, real_inner_smul_right]] at hle
  have hmul : F w * (F y / F w * ⟪legendreMap F y, w⟫) ≤ F w * F y ^ 2 :=
    mul_le_mul_of_nonneg_left hle hFw.le
  rw [show F w * (F y / F w * ⟪legendreMap F y, w⟫) = F y * ⟪legendreMap F y, w⟫ by
    field_simp] at hmul
  exact le_of_mul_le_mul_left (by nlinarith [sq (F y)]) hFy

/-- **Legendre Isometry.** `dualNorm F (legendreMap F y) = F y` for every `y ≠ 0`. -/
theorem IsMinkowskiNorm.dualNorm_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    dualNorm F (legendreMap F y) = F y := by
  have hFy := hF.pos_of_ne_zero hy; let y₀ : EuclideanSpace ℝ (Fin n) := (F y)⁻¹ • y
  have hy₀ : F y₀ = 1 := by rw [hF.smul_pos (inv_pos.mpr hFy), inv_mul_cancel₀ hFy.ne']
  have hbd : ∀ r ∈ (fun w ↦ ⟪legendreMap F y, w⟫) '' {w | F w = 1}, r ≤ F y := by
    rintro _ ⟨w, hw, rfl⟩
    have h := hF.inner_legendreMap_le hy w
    rw [show F w = 1 from hw, mul_one] at h; exact h
  refine le_antisymm (csSup_le ⟨_, y₀, hy₀, rfl⟩ hbd)
    (le_trans ?_ (le_csSup ⟨F y, hbd⟩ ⟨y₀, hy₀, rfl⟩))
  simp [y₀, real_inner_smul_right, hF.inner_legendreMap_self hy, sq, inv_mul_cancel_left₀ hFy.ne']

/-- **Surjectivity of the Legendre Map** onto `{0}ᶜ`. -/
theorem IsMinkowskiNorm.surjOn_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) :
    Set.SurjOn (legendreMap F) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  intro ξ hξ; have hξ_ne : ξ ≠ 0 := hξ; obtain ⟨c₁, _, hc₁, _, hb⟩ := hF.exists_norm_bounds
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ halfSq F y - ⟪ξ, y⟫
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (hF.continuous.pow 2)).sub (continuous_const.inner continuous_id)
  set R : ℝ := max 1 (2 * ‖ξ‖ / c₁ ^ 2 + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    |>.exists_isMinOn ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hψ_cont.continuousOn
  have hψ_neg : ψ y₀ < 0 := by
    have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne; have hFξ := hF.pos_of_ne_zero hξ_ne
    let t : ℝ := min (R / (2 * ‖ξ‖)) (‖ξ‖ ^ 2 / F ξ ^ 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have hty_mem : t • ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hξn.le).trans (by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hξn.ne']; linarith)
    refine lt_of_le_of_lt (hy₀_min hty_mem) ?_
    simp only [ψ, halfSq_apply, hF.smul_pos ht_pos, real_inner_smul_right,
      real_inner_self_eq_norm_sq, mul_pow]
    have ht_le : t * F ξ ^ 2 ≤ ‖ξ‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans_eq (by field_simp)
    nlinarith [mul_pos ht_pos (sq_pos_of_pos hξn), mul_le_mul_of_nonneg_left ht_le ht_pos.le]
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by
    have hψ0 : ψ 0 = 0 := by simp [ψ, hF.map_zero]
    rw [h0, hψ0] at hψ_neg; exact lt_irrefl 0 hψ_neg
  have hy₀_lt : ‖y₀‖ < R := lt_of_le_of_ne
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hy₀_mem) fun heq ↦ by
      have h1 : c₁ * R ≤ F y₀ := heq ▸ (hb y₀).1
      have h2 : ⟪ξ, y₀⟫ ≤ ‖ξ‖ * R := heq ▸ real_inner_le_norm ξ y₀
      have h3 : (1 / 2 : ℝ) * (c₁ * R) ^ 2 ≤ halfSq F y₀ := by
        rw [halfSq_apply]; nlinarith [mul_nonneg hc₁.le hR_pos.le]
      have hR3 : 2 * ‖ξ‖ + c₁ ^ 2 ≤ c₁ ^ 2 * R := by
        have := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (2 * ‖ξ‖ / c₁ ^ 2 + 1))
          (sq_pos_of_pos hc₁).le
        rwa [mul_add, mul_div_cancel₀ _ (sq_pos_of_pos hc₁).ne', mul_one] at this
      change halfSq F y₀ - ⟪ξ, y₀⟫ < 0 at hψ_neg; nlinarith [sq_pos_of_pos hc₁]
  have hloc : IsLocalMin ψ y₀ := hy₀_min.isLocalMin (Filter.mem_of_superset
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hy₀_lt))
    Metric.ball_subset_closedBall)
  have hsub : fderiv ℝ ψ y₀ = fderiv ℝ (halfSq F) y₀ - innerSL ℝ ξ :=
    (((hF.contDiffAt_halfSq hy₀_ne).differentiableAt (by simp)).hasFDerivAt.sub
      (innerSL ℝ ξ).hasFDerivAt).fderiv
  refine ⟨y₀, hy₀_ne, ext_inner_right ℝ fun w ↦ ?_⟩
  have h0 : (fderiv ℝ (halfSq F) y₀ - innerSL ℝ ξ) w = 0 := by
    rw [← hsub, hloc.fderiv_eq_zero]; simp
  rw [inner_legendreMap]; simpa [sub_eq_zero] using h0

/-- The Legendre map sends `indicatrixBall F \ {0}` onto `dualIndicatrixBall F \ {0}`. -/
theorem IsMinkowskiNorm.image_legendreMap_indicatrixBall {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) :
    legendreMap F '' (indicatrixBall F \ {0}) = dualIndicatrixBall F \ {0} := by
  ext ξ; constructor
  · rintro ⟨y, ⟨hyB, hy0⟩, rfl⟩
    refine ⟨by rw [mem_dualIndicatrixBall, hF.dualNorm_legendreMap hy0]; exact hyB, fun h0 ↦ ?_⟩
    have := hF.inner_legendreMap_self hy0; rw [h0, inner_zero_left] at this
    exact (sq_pos_of_pos (hF.pos_of_ne_zero hy0)).ne this
  · rintro ⟨hξB, hξ0⟩; obtain ⟨y, hy0, rfl⟩ := hF.surjOn_legendreMap hξ0
    exact ⟨y, ⟨by rw [mem_indicatrixBall, ← hF.dualNorm_legendreMap hy0]; exact hξB, hy0⟩, rfl⟩

/-- At every `y ≠ 0`, `(fderiv ℝ (legendreMap F) y).det = (fundamentalMatrix F y).det`. -/
theorem IsMinkowskiNorm.det_fderiv_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    (fderiv ℝ (legendreMap F) y).det = (fundamentalMatrix F y).det := by
  have hdf := (((hF.contDiffAt_halfSq hy).of_le (by simp)).fderiv_right
    (m := 1) le_rfl).differentiableAt one_ne_zero
  let D : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have hfL : fderiv ℝ (legendreMap F) y = D.comp (fderiv ℝ (fderiv ℝ (halfSq F)) y) :=
    (D.hasFDerivAt.comp y hdf.hasFDerivAt).fderiv
  have hmat : (fderiv ℝ (legendreMap F) y).toLinearMap = matLin (fundamentalMatrix F y) := by
    refine LinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    have h1 : ⟪fderiv ℝ (legendreMap F) y u, v⟫ = fundamentalTensor F y u v := by
      rw [hfL]; exact InnerProductSpace.toDual_symm_apply
    change ⟪fderiv ℝ (legendreMap F) y u, v⟫ = ⟪WithLp.toLp 2 (fundamentalMatrix F y *ᵥ u.ofLp), v⟫
    rw [h1, inner_eq_dot, WithLp.ofLp_toLp, dotProduct_comm,
      dotProduct_mulVec_fundamentalMatrix_bilinear, WithLp.toLp_ofLp, WithLp.toLp_ofLp]
    exact hF.fundamentalTensor_symm hy u v
  rw [ContinuousLinearMap.det, hmat, det_matLin]

/-- **Legendre Integral Formula for Holmes--Thompson Volume Density.** -/
theorem holmesThompsonSigma_eq_holmesThompsonIntegralSigma {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : holmesThompsonSigma F = holmesThompsonIntegralSigma F := by
  cases n with
  | zero =>
    have h1 : indicatrixBall F = Set.univ := by
      ext y; rw [Subsingleton.elim y 0]; simp [hF.map_zero]
    have h2 : dualIndicatrixBall F = Set.univ := by
      ext ξ; rw [Subsingleton.elim ξ 0]
      have he : {y : EuclideanSpace ℝ (Fin 0) | F y = 1} = ∅ := by
        ext y; rw [Subsingleton.elim y 0]; simp [hF.map_zero]
      simp [dualIndicatrixBall, dualNorm, he]
    have hdet : ∀ y : EuclideanSpace ℝ (Fin 0), (fundamentalMatrix F y).det = 1 :=
      fun _ ↦ Matrix.det_isEmpty
    rw [holmesThompsonSigma_def, holmesThompsonIntegralSigma_def, h1, h2]
    simp [hdet, unitBallVolume_eq, Measure.real, volume_euclideanSpace_eq_dirac, Real.Gamma_one]
  | succ k =>
    let s : Set (EuclideanSpace ℝ (Fin (k + 1))) := indicatrixBall F \ {0}
    have hs_meas : MeasurableSet s :=
      (hF.isOpen_indicatrixBall.sdiff isClosed_singleton).measurableSet
    let D : StrongDual ℝ (EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ]
        EuclideanSpace ℝ (Fin (k + 1)) :=
      (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap
    have hderiv : ∀ y ∈ s, HasFDerivWithinAt (legendreMap F) (fderiv ℝ (legendreMap F) y) s y :=
      fun y hy ↦ (D.hasFDerivAt.comp y ((((hF.contDiffAt_halfSq hy.2).of_le
        (by simp)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)
        |>.differentiableAt.hasFDerivAt.hasFDerivWithinAt
    have hlint := lintegral_abs_det_fderiv_eq_addHaar_image volume hs_meas hderiv
      (hF.injOn_legendreMap.mono fun _ hy ↦ hy.2)
    have h0 : (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))) {0} = 0 := measure_singleton 0
    rw [hF.image_legendreMap_indicatrixBall, measure_sdiff_null h0] at hlint
    have hlint2 : ∫⁻ y in s, ENNReal.ofReal (fundamentalMatrix F y).det =
        volume (dualIndicatrixBall F) := by
      rw [← hlint]; exact setLIntegral_congr_fun hs_meas fun y hy ↦ by
        rw [hF.det_fderiv_legendreMap hy.2, abs_of_pos (hF.fundamentalMatrix_posDef hy.2).det_pos]
    have hcd2 : ContDiffOn ℝ 2 (halfSq F) ({0}ᶜ : Set _) :=
      hF.contDiffOn_halfSq.of_le (by simp)
    have hcdL : ContDiffOn ℝ 1 (legendreMap F) ({0}ᶜ : Set _) :=
      D.contDiff.comp_contDiffOn (hcd2.fderiv_of_isOpen isOpen_compl_singleton (by norm_num))
    have hcont_det : ContinuousOn (fun y ↦ (fundamentalMatrix F y).det) s :=
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        ((hcdL.fderiv_of_isOpen isOpen_compl_singleton (m := 0) (by norm_num)).continuousOn.mono
          fun _ (hy : _ ∈ s) ↦ hy.2)).congr
        fun y (hy : y ∈ s) ↦ (hF.det_fderiv_legendreMap hy.2).symm
    have hint_eq : ∫ y in indicatrixBall F, (fundamentalMatrix F y).det =
        ∫ y in s, (fundamentalMatrix F y).det :=
      (setIntegral_congr_set (sdiff_ae_eq_self.mpr
        (measure_mono_null Set.inter_subset_right h0))).symm
    have hnn_s : ∀ᵐ y ∂(volume.restrict s), 0 ≤ (fundamentalMatrix F y).det :=
      (ae_restrict_iff' hs_meas).mpr (ae_of_all _ fun y hy ↦
        (hF.fundamentalMatrix_posDef hy.2).det_pos.le)
    rw [holmesThompsonSigma_def, holmesThompsonIntegralSigma_def, hint_eq,
      integral_eq_lintegral_of_nonneg_ae hnn_s (hcont_det.aestronglyMeasurable hs_meas),
      hlint2, Measure.real, div_eq_inv_mul]

/-- `GL(n)`-equivariance of the integral Holmes--Thompson volume density for Minkowski norms. -/
theorem holmesThompsonIntegralSigma_comp_mulVec {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) :
    holmesThompsonIntegralSigma (fun y : EuclideanSpace ℝ (Fin n) ↦
      F (WithLp.toLp 2 (P.mulVec y.ofLp))) = |P.det| * holmesThompsonIntegralSigma F := by
  have hFP : IsMinkowskiNorm (fun y : EuclideanSpace ℝ (Fin n) ↦
      F (WithLp.toLp 2 (P.mulVec y.ofLp))) :=
    hF.comp_continuousLinearMap (L := (matLin P).toContinuousLinearMap) (matLin_inj hP)
  rw [← holmesThompsonSigma_eq_holmesThompsonIntegralSigma hFP,
    holmesThompsonSigma_comp_mulVec F hP, holmesThompsonSigma_eq_holmesThompsonIntegralSigma hF]

/-- The Euclidean norm's dual norm is the Euclidean norm itself. -/
theorem dualNorm_norm (ξ : EuclideanSpace ℝ (Fin n)) :
    dualNorm (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) ξ = ‖ξ‖ := by
  cases n with
  | zero =>
    rw [Subsingleton.elim ξ 0, norm_zero]
    have he : {y : EuclideanSpace ℝ (Fin 0) | ‖y‖ = 1} = ∅ := by
      ext y; rw [Subsingleton.elim y 0]; simp
    simp [dualNorm_def, he]
  | succ k =>
    by_cases hξ : ξ = 0
    · subst hξ; rw [dualNorm_def, norm_zero]
      have hm : (0 : ℝ) ∈ (fun y : EuclideanSpace ℝ (Fin (k + 1)) ↦ ⟪(0 : _), y⟫) ''
          {y | ‖y‖ = 1} := ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single], by simp⟩
      exact le_antisymm (csSup_le ⟨0, hm⟩ fun _ ⟨_, _, hr⟩ ↦ by simp at hr; linarith)
        (le_csSup ⟨0, fun _ ⟨_, _, hr⟩ ↦ by simp at hr; linarith⟩ hm)
    · have h := isMinkowskiNorm_norm.dualNorm_legendreMap hξ
      have hleg : legendreMap (fun y : EuclideanSpace ℝ (Fin (k + 1)) ↦ ‖y‖) ξ = ξ := by
        refine ext_inner_right ℝ fun w ↦ ?_; rw [inner_legendreMap]
        rw [show halfSq (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ ‖z‖) =
            (1 / 2 : ℝ) • fun z ↦ ‖z‖ ^ 2 from funext fun _ ↦ by simp [halfSq_apply],
          fderiv_const_smul_field, fderiv_norm_sq]; simp [smul_eq_mul]
      rwa [hleg] at h

/-- For the Euclidean norm, `holmesThompsonSigma (fun y ↦ ‖y‖) = 1`. -/
theorem holmesThompsonSigma_norm :
    holmesThompsonSigma (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) = 1 := by
  have hb : dualIndicatrixBall (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) = Metric.ball 0 1 := by
    ext ξ; simp [dualIndicatrixBall, dualNorm_norm, Metric.mem_ball, dist_zero_right]
  rw [holmesThompsonSigma_def, hb, ← unitBallVolume_def, div_self (unitBallVolume_ne_zero n)]

private lemma riemannianNorm_factor {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, M.det ≠ 0 ∧ |M.det| = Real.sqrt A.det ∧
      riemannianNorm A = fun y ↦ ‖WithLp.toLp 2 (M.mulVec y.ofLp)‖ := by
  obtain ⟨M, hMu, rfl⟩ := exists_isUnit_transpose_mul_self_eq hA
  refine ⟨M, ((Matrix.isUnit_iff_isUnit_det M).mp hMu).ne_zero,
    by rw [Matrix.det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs], funext fun y ↦ ?_⟩
  rw [← riemannianNorm_one, riemannianNorm_comp_jacobian, Matrix.mul_one]

/-- **Riemannian Normalization (Busemann--Hausdorff).** -/
theorem busemannHausdorffSigma_riemannianNorm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    busemannHausdorffSigma (riemannianNorm A) = Real.sqrt A.det := by
  obtain ⟨M, hM, hd, heq⟩ := riemannianNorm_factor hA
  rw [heq, busemannHausdorffSigma_comp_mulVec _ hM, busemannHausdorffSigma_norm, mul_one, hd]

/-- **Riemannian Normalization (Holmes--Thompson).** -/
theorem holmesThompsonSigma_riemannianNorm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    holmesThompsonSigma (riemannianNorm A) = Real.sqrt A.det := by
  obtain ⟨M, hM, hd, heq⟩ := riemannianNorm_factor hA
  rw [heq, holmesThompsonSigma_comp_mulVec _ hM, holmesThompsonSigma_norm, mul_one, hd]

/-- **Riemannian Normalization (Integral Holmes--Thompson).** -/
theorem holmesThompsonIntegralSigma_riemannianNorm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    holmesThompsonIntegralSigma (riemannianNorm A) = Real.sqrt A.det := by
  obtain ⟨M, hM, _, heq⟩ := riemannianNorm_factor hA
  have hmink : IsMinkowskiNorm (riemannianNorm A) := by
    rw [heq]
    exact isMinkowskiNorm_norm.comp_continuousLinearMap
      (L := (matLin M).toContinuousLinearMap) (matLin_inj hM)
  rw [← holmesThompsonSigma_eq_holmesThompsonIntegralSigma hmink,
    holmesThompsonSigma_riemannianNorm hA]

end EquivarianceAndLegendre

/-! ### 3. $(\alpha, \beta)$-Metric Standard Reduction and Determinant Identity -/

section AlphaBetaDeterminant

/-- Scalar determinant factor `T(s)` in the $(\alpha, \beta)$-metric fundamental determinant. -/
noncomputable def alphaBetaT (n : ℕ) (b : ℝ) (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  φ s * (φ s - s * deriv φ s) ^ (n - 2) *
    (φ s - s * deriv φ s + (b ^ 2 - s ^ 2) * deriv (deriv φ) s)

/-- Definitional formula for `alphaBetaT`. -/
theorem alphaBetaT_def (n : ℕ) (b : ℝ) (φ : ℝ → ℝ) (s : ℝ) : alphaBetaT n b φ s =
    φ s * (φ s - s * deriv φ s) ^ (n - 2) *
      (φ s - s * deriv φ s + (b ^ 2 - s ^ 2) * deriv (deriv φ) s) := rfl

private lemma exists_ortho_align_first {n : ℕ} (hn : 1 ≤ n) (b : EuclideanSpace ℝ (Fin n)) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 ∧
      WithLp.toLp 2 (Qᵀ *ᵥ b.ofLp) = EuclideanSpace.single ⟨0, by omega⟩ ‖b‖ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  by_cases hb : b = 0
  · subst hb; exact ⟨1, by simp, by ext i; simp [EuclideanSpace.single]⟩
  · have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
    let u₀ : EuclideanSpace ℝ (Fin n) := ‖b‖⁻¹ • b
    have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ hbn.ne']
    have hv : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict (fun _ ↦ u₀)) := by
      rw [orthonormal_iff_ite]; intro ⟨a, ha⟩ ⟨c, hc⟩
      simp only [Set.mem_singleton_iff] at ha hc; subst ha hc; simp [hu₀]
    obtain ⟨e, he⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
    refine ⟨Matrix.of fun i j ↦ (e j) i, ?_, ?_⟩
    · ext j k; change ∑ i : Fin n, (e j) i * (e k) i = if j = k then 1 else 0
      rw [← dotProduct, ← inner_eq_dot, orthonormal_iff_ite.mp e.orthonormal j k]
    · ext j
      have hbeq : b = ‖b‖ • e i₀ := by
        rw [he i₀ rfl, smul_smul, mul_inv_cancel₀ hbn.ne', one_smul]
      change ∑ i : Fin n, (e j) i * b i = EuclideanSpace.single i₀ ‖b‖ j
      rw [← dotProduct, ← inner_eq_dot, hbeq, real_inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal j i₀, norm_smul, Real.norm_of_nonneg hbn.le,
        e.orthonormal.1 i₀, mul_one]
      simp [EuclideanSpace.single, mul_ite]

/-- Linear reduction of `alphaBetaNorm A b φ` to the standard Euclidean coordinate form
`alphaBetaNorm 1 (‖b‖_A e₀) φ` via an invertible matrix `P` with `Pᵀ P = A`. -/
theorem exists_alphaBeta_std_reduction {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.det ≠ 0 ∧ |P.det| = Real.sqrt A.det ∧
      Pᵀ * P = A ∧
      Pᵀ *ᵥ (EuclideanSpace.single ⟨0, by omega⟩ (Real.sqrt (covectorNormSq A b))).ofLp = b.ofLp ∧
      ∀ (φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)),
        alphaBetaNorm A b φ y =
          alphaBetaNorm 1 (EuclideanSpace.single ⟨0, by omega⟩ (Real.sqrt (covectorNormSq A b))) φ
            (WithLp.toLp 2 (P.mulVec y.ofLp)) := by
  obtain ⟨M, hMu, rfl⟩ := exists_isUnit_transpose_mul_self_eq hA
  have hMd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMu
  have hMTd : IsUnit Mᵀ.det := by rwa [det_transpose]
  let b' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((Mᵀ)⁻¹ *ᵥ b.ofLp)
  have hMTb' : Mᵀ *ᵥ b'.ofLp = b.ofLp := by
    simp only [b', mulVec_mulVec, Matrix.mul_nonsing_inv Mᵀ hMTd, one_mulVec]
  have hb'_norm : ‖b'‖ = Real.sqrt (covectorNormSq (Mᵀ * M) b) := by
    have hc := covectorNormSq_congr_isUnit (1 : Matrix (Fin n) (Fin n) ℝ) hMu b'
    rw [Matrix.mul_one, hMTb', WithLp.toLp_ofLp, covectorNormSq_one] at hc
    rw [hc, Real.sqrt_sq (norm_nonneg b')]
  obtain ⟨Q, hQTQ, hQb⟩ := exists_ortho_align_first hn b'
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  have hQdet : |Q.det| = 1 := by
    have h := congrArg Matrix.det hQTQ; rw [Matrix.det_mul, det_transpose, det_one, ← sq] at h
    exact (sq_eq_one_iff.mp h).elim (fun h1 ↦ by simp [h1]) (fun h1 ↦ by simp [h1])
  have hPTP : (Qᵀ * M)ᵀ * (Qᵀ * M) = Mᵀ * M := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ,
      Matrix.one_mul]
  have hPb : (Qᵀ * M)ᵀ *ᵥ
      (EuclideanSpace.single ⟨0, by omega⟩ (Real.sqrt (covectorNormSq (Mᵀ * M) b))).ofLp =
      b.ofLp := by
    rw [← hb'_norm, ← hQb, WithLp.ofLp_toLp, transpose_mul, transpose_transpose, mulVec_mulVec,
      Matrix.mul_assoc Mᵀ, hQQ, Matrix.mul_one, hMTb']
  refine ⟨Qᵀ * M, ?_, ?_, hPTP, hPb, fun φ y ↦ by
    rw [alphaBetaNorm_comp_mulVec, Matrix.mul_one, hPTP, hPb, WithLp.toLp_ofLp]⟩
  · rw [Matrix.det_mul, det_transpose]
    exact mul_ne_zero (fun h0 ↦ by simp [h0] at hQdet) hMd.ne_zero
  · rw [Matrix.det_mul, det_transpose, abs_mul, hQdet, one_mul, Matrix.det_mul, det_transpose,
      ← sq, Real.sqrt_sq_eq_abs]

private lemma det_two_block_diag {n : ℕ} (hn : 2 ≤ n) (a c d e : ℝ) :
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    (Matrix.of fun i j : Fin n ↦
      if i = i₀ ∧ j = i₀ then a
      else if (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) then c
      else if i = i₁ ∧ j = i₁ then d else if i = j then e else 0).det =
      (a * d - c ^ 2) * e ^ (n - 2) := by
  intro i₀ i₁
  let σ : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦
    if i = i₀ ∧ j = i₀ then a else if (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) then c
    else if i = i₁ ∧ j = i₁ then d else if i = j then e else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then d else c
  have hsub : M.submatrix σ σ =
      Matrix.fromBlocks B 0 0 (Matrix.diagonal fun _ : Fin (n - 2) ↦ e) := by
    have hr0 : ∀ q : Fin (n - 2), σ (Sum.inr q) ≠ i₀ := fun q h ↦ by
      have := congrArg Fin.val h; simp [σ, i₀, finSumFinEquiv] at this
    have hr1 : ∀ q : Fin (n - 2), σ (Sum.inr q) ≠ i₁ := fun q h ↦ by
      have := congrArg Fin.val h; simp [σ, i₁, finSumFinEquiv] at this; omega
    ext x y; cases x with
    | inl p => cases y with
      | inl q =>
        have hσ0 : σ (Sum.inl 0) = i₀ := by ext; simp [σ, i₀, finSumFinEquiv]
        have hσ1 : σ (Sum.inl 1) = i₁ := by ext; simp [σ, i₁, finSumFinEquiv]
        have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
        fin_cases p <;> fin_cases q <;>
          simp [M, B, Matrix.fromBlocks, hσ0, hσ1, h01, h01.symm]
      | inr q =>
        have hne : σ (Sum.inl p) ≠ σ (Sum.inr q) := fun h ↦ by cases σ.injective h
        simp [M, Matrix.fromBlocks, hne, hr0 q, hr1 q]
    | inr p => cases y with
      | inl q =>
        have hne : σ (Sum.inr p) ≠ σ (Sum.inl q) := fun h ↦ by cases σ.injective h
        simp [M, Matrix.fromBlocks, hne, hr0 p, hr1 p]
      | inr q =>
        by_cases hpq : p = q
        · subst hpq; simp [M, Matrix.fromBlocks, Matrix.diagonal, hr0 p, hr1 p]
        · have hne : σ (Sum.inr p) ≠ σ (Sum.inr q) := fun h ↦ hpq (Sum.inr.inj (σ.injective h))
          simp [M, Matrix.fromBlocks, Matrix.diagonal, hr0 p, hr1 p, hpq, hne]
  rw [← Matrix.det_submatrix_equiv_self σ M, hsub, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fin_two, Matrix.det_diagonal]
  have hB00 : B 0 0 = a := by simp [B]
  have hB01 : B 0 1 = c := by simp [B]
  have hB10 : B 1 0 = c := by simp [B]
  have hB11 : B 1 1 = d := by simp [B]
  rw [hB00, hB01, hB10, hB11]
  simp only [Finset.prod_const, Finset.card_fin]
  ring

private lemma exists_ortho_basis_for_pair {n : ℕ} (hn : 2 ≤ n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (b : EuclideanSpace ℝ (Fin n)) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (r : ℝ),
      e ⟨0, by omega⟩ = ‖y‖⁻¹ • y ∧
      b = (⟪b, y⟫ / ‖y‖) • e ⟨0, by omega⟩ + r • e ⟨1, by omega⟩ ∧
      r ^ 2 = ‖b‖ ^ 2 - (⟪b, y⟫ / ‖y‖) ^ 2 := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let u₀ : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ hyn.ne']
  set s : ℝ := ⟪b, y⟫ / ‖y‖
  have hbs : ⟪b, u₀⟫ = s := by simp [u₀, s, real_inner_smul_right, div_eq_inv_mul, mul_comm]
  let bp : EuclideanSpace ℝ (Fin n) := b - s • u₀
  have hb_sq : ‖bp‖ ^ 2 = ‖b‖ ^ 2 - s ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu₀, mul_one, sq_abs,
      real_inner_smul_right, hbs]; ring
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  by_cases hbp : bp = 0
  · have hv : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict (fun _ ↦ u₀)) := by
      rw [orthonormal_iff_ite]; intro ⟨a, ha⟩ ⟨c, hc⟩
      simp only [Set.mem_singleton_iff] at ha hc; subst ha hc; simp [hu₀]
    obtain ⟨e, he⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
    refine ⟨e, 0, he i₀ rfl, ?_, by rw [← hb_sq, hbp, norm_zero]⟩
    rw [he i₀ rfl, zero_smul, add_zero]; exact sub_eq_zero.mp hbp
  · have hbpn : 0 < ‖bp‖ := norm_pos_iff.mpr hbp
    let u₁ : EuclideanSpace ℝ (Fin n) := ‖bp‖⁻¹ • bp
    have hu₁ : ‖u₁‖ = 1 := by simp [u₁, norm_smul, inv_mul_cancel₀ hbpn.ne']
    have horth : ⟪u₁, u₀⟫ = 0 := by
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu₀, hbs]; ring
    let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ if i = i₀ then u₀ else u₁
    have hv_orth : Orthonormal ℝ (({i₀, i₁} : Set (Fin n)).domRestrict v) := by
      rw [orthonormal_iff_ite]; intro ⟨a, ha⟩ ⟨c, hc⟩
      simp only [Set.domRestrict_apply, Subtype.mk.injEq]
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
      · simp [v, hu₀]
      · simp [v, hne01, hne01.symm, real_inner_comm u₁ u₀, horth]
      · simp [v, hne01.symm, horth]
      · simp [v, hne01.symm, hu₁]
    obtain ⟨e, he⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
    have he0 : e i₀ = u₀ := by simpa [v] using he i₀ (by simp)
    have he1 : e i₁ = u₁ := by simpa [v, hne01.symm] using he i₁ (by simp)
    refine ⟨e, ‖bp‖, he0, ?_, hb_sq⟩
    have hbp_eq : ‖bp‖ • u₁ = bp := by
      change ‖bp‖ • (‖bp‖⁻¹ • bp) = bp; rw [smul_smul, mul_inv_cancel₀ hbpn.ne', one_smul]
    rw [he0, he1, hbp_eq]; exact (add_sub_cancel (s • u₀) b).symm

private lemma det_fundamentalMatrix_alphaBetaNorm_one {n : ℕ} (hn : 2 ≤ n)
    (b : EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (hφ : ContDiffAt ℝ 2 φ (⟪b, y⟫ / ‖y‖)) :
    (fundamentalMatrix (alphaBetaNorm 1 b φ) y).det =
      φ (⟪b, y⟫ / ‖y‖) ^ n * alphaBetaT n ‖b‖ φ (⟪b, y⟫ / ‖y‖) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  set s := ⟪b, y⟫ / ‖y‖
  obtain ⟨e, r, he0, hbeq, hr2⟩ := exists_ortho_basis_for_pair hn hy b
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (e j) i
  have hQTQ : Qᵀ * Q = 1 := by
    ext j k; change ∑ i : Fin n, (e j) i * (e k) i = if j = k then 1 else 0
    rw [← dotProduct, ← inner_eq_dot, orthonormal_iff_ite.mp e.orthonormal j k]
  have hQdet2 : Q.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQTQ; rwa [Matrix.det_mul, det_transpose, det_one, ← sq] at h
  set G := fundamentalMatrix (alphaBetaNorm 1 b φ) y
  have hcd := contDiffAt_halfSq (contDiffAt_alphaBetaNorm_one (by simp) hy hφ)
  let M : Matrix (Fin n) (Fin n) ℝ := Qᵀ * G * Q
  have hMdet : M.det = G.det := by
    rw [show M = Qᵀ * G * Q from rfl, Matrix.det_mul, Matrix.det_mul, det_transpose]
    calc Q.det * G.det * Q.det = Q.det ^ 2 * G.det := by ring
      _ = G.det := by rw [hQdet2, one_mul]
  let ev := φ s * (φ s - s * deriv φ s); let a := φ s ^ 2; let c := r * φ s * deriv φ s
  let d := (r * deriv φ s) ^ 2 + ev + r ^ 2 * φ s * deriv (deriv φ) s
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hy_eq : y = ‖y‖ • e i₀ := by rw [he0, smul_smul, mul_inv_cancel₀ hyn.ne', one_smul]
  have hq_form : ∀ w : EuclideanSpace ℝ (Fin n),
      fundamentalTensor (alphaBetaNorm 1 b φ) y w w =
        (⟪e i₀, w⟫ * φ s + r * ⟪e i₁, w⟫ * deriv φ s) ^ 2 +
        ev * (‖w‖ ^ 2 - ⟪e i₀, w⟫ ^ 2) + φ s * deriv (deriv φ) s * (r * ⟪e i₁, w⟫) ^ 2 := fun w ↦ by
    have h := fundamentalTensor_alphaBetaNorm_one_apply_self hy hφ w; dsimp only at h
    have hyw : ⟪y, w⟫ / ‖y‖ = ⟪e i₀, w⟫ := by
      conv_lhs => arg 1; rw [hy_eq, real_inner_smul_left]
      exact mul_div_cancel_left₀ _ hyn.ne'
    have hv_eq : w - (⟪y, w⟫ / ‖y‖ ^ 2) • y = w - ⟪e i₀, w⟫ • e i₀ := by
      congr 1; calc (⟪y, w⟫ / ‖y‖ ^ 2) • y = (⟪y, w⟫ / ‖y‖ ^ 2) • (‖y‖ • e i₀) := by rw [← hy_eq]
        _ = (⟪y, w⟫ / ‖y‖) • e i₀ := by rw [smul_smul]; congr 1; field_simp [hyn.ne']
        _ = ⟪e i₀, w⟫ • e i₀ := by rw [hyw]
    have hv_norm : ‖w - ⟪e i₀, w⟫ • e i₀‖ ^ 2 = ‖w‖ ^ 2 - ⟪e i₀, w⟫ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, e.orthonormal.1 i₀, mul_one, sq_abs,
        real_inner_smul_right, real_inner_comm w (e i₀)]; ring
    have hbv : ⟪b, w - ⟪e i₀, w⟫ • e i₀⟫ = r * ⟪e i₁, w⟫ := by
      rw [hbeq, inner_sub_right, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_left,
        orthonormal_iff_ite.mp e.orthonormal i₀ i₀, orthonormal_iff_ite.mp e.orthonormal i₁ i₀]
      simp only [↓reduceIte, hne01.symm, mul_one, mul_zero, add_zero]; ring
    rw [h, hyw, hv_eq, hv_norm, hbv]
  have hM_entry : ∀ i j : Fin n, M i j = fundamentalTensor (alphaBetaNorm 1 b φ) y (e i) (e j) := by
    intro i j
    have hqe : ∀ k, Q *ᵥ (Pi.single k (1 : ℝ)) = (e k).ofLp := fun k ↦ by
      ext l; simp [Q, mulVec, dotProduct, Pi.single_apply]
    have hq2 : (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ (Pi.single j (1 : ℝ))) = M i j := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have hq3 : (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ (Pi.single j (1 : ℝ))) =
        (Q *ᵥ Pi.single i 1) ⬝ᵥ (G *ᵥ (Q *ᵥ Pi.single j 1)) := by
      simp only [M, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [← hq2, hq3, hqe i, hqe j, dotProduct_mulVec_fundamentalMatrix_bilinear,
      WithLp.toLp_ofLp, WithLp.toLp_ofLp]
  have hMD : M = Matrix.of fun i j : Fin n ↦
      if i = i₀ ∧ j = i₀ then a else if (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) then c
      else if i = i₁ ∧ j = i₁ then d else if i = j then ev else 0 := by
    ext i j
    have hpol : 2 * fundamentalTensor (alphaBetaNorm 1 b φ) y (e i) (e j) =
        fundamentalTensor (alphaBetaNorm 1 b φ) y (e i + e j) (e i + e j) -
        fundamentalTensor (alphaBetaNorm 1 b φ) y (e i) (e i) -
        fundamentalTensor (alphaBetaNorm 1 b φ) y (e j) (e j) := by
      simp only [map_add, add_apply]; rw [fundamentalTensor_symm hcd (e j) (e i)]; ring
    have hns : ‖e i + e j‖ ^ 2 = ‖e i‖ ^ 2 + ‖e j‖ ^ 2 + 2 * (if i = j then (1 : ℝ) else 0) := by
      rw [norm_add_sq_real, orthonormal_iff_ite.mp e.orthonormal i j]; ring
    have hi0 : ∀ k, ⟪e i₀, e k⟫ = if i₀ = k then 1 else 0 := orthonormal_iff_ite.mp e.orthonormal i₀
    have hi1 : ∀ k, ⟪e i₁, e k⟫ = if i₁ = k then 1 else 0 := orthonormal_iff_ite.mp e.orthonormal i₁
    rw [hq_form (e i + e j), hq_form (e i), hq_form (e j), inner_add_right, inner_add_right,
      hi0, hi0, hi1, hi1, hns] at hpol
    set a0 : ℝ := if i₀ = i then 1 else 0; set b0 : ℝ := if i₀ = j then 1 else 0
    set a1 : ℝ := if i₁ = i then 1 else 0; set b1 : ℝ := if i₁ = j then 1 else 0
    set dij : ℝ := if i = j then 1 else 0
    have hMij : M i j = (a0 * φ s + r * a1 * deriv φ s) * (b0 * φ s + r * b1 * deriv φ s) +
        ev * (dij - a0 * b0) + φ s * deriv (deriv φ) s * r ^ 2 * a1 * b1 := by
      have : 2 * M i j = 2 * ((a0 * φ s + r * a1 * deriv φ s) * (b0 * φ s + r * b1 * deriv φ s) +
          ev * (dij - a0 * b0) + φ s * deriv (deriv φ) s * r ^ 2 * a1 * b1) := by
        rw [hM_entry i j, hpol]; ring
      linarith
    rw [hMij]
    rcases eq_or_ne i i₀ with rfl | hi0' <;> rcases eq_or_ne j i₀ with rfl | hj0'
    · simp [a0, b0, a1, b1, dij, a, hne01.symm]; ring
    · rcases eq_or_ne j i₁ with rfl | hj1'
      · simp [a0, b0, a1, b1, dij, c, hne01, hne01.symm]; ring
      · simp [a0, b0, a1, b1, dij, hj0', hj0'.symm, hj1', hj1'.symm, hne01.symm]
    · rcases eq_or_ne i i₁ with rfl | hi1'
      · simp [a0, b0, a1, b1, dij, c, hne01, hne01.symm]; ring
      · simp [a0, b0, a1, b1, dij, hi0', hi0'.symm, hi1', hi1'.symm, hne01.symm]
    · rcases eq_or_ne i i₁ with rfl | hi1' <;> rcases eq_or_ne j i₁ with rfl | hj1'
      · simp [a0, b0, a1, b1, dij, d, hne01, hne01.symm]; ring
      · simp [a0, b0, a1, b1, dij, hj0', hj0'.symm, hj1', hj1'.symm, hne01.symm]
      · simp [a0, b0, a1, b1, dij, hi0', hi0'.symm, hi1', hi1'.symm, hne01.symm]
      · rcases eq_or_ne i j with rfl | hij
        · simp [a0, b0, a1, b1, dij, hi0', hi0'.symm, hi1', hi1'.symm]
        · simp [a0, b0, a1, b1, dij, hi0', hi0'.symm, hj0', hj0'.symm, hi1', hi1'.symm,
            hj1', hj1'.symm, hij]
  rw [← hMdet, hMD]
  have hdet := det_two_block_diag hn a c d ev; dsimp only at hdet; rw [hdet]
  have hpow : φ s ^ 3 * φ s ^ (n - 2) = φ s ^ n * φ s := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [alphaBetaT_def, ← hr2]
  calc (a * d - c ^ 2) * ev ^ (n - 2)
      = (φ s ^ 3 * (φ s - s * deriv φ s + r ^ 2 * deriv (deriv φ) s)) *
          (φ s ^ (n - 2) * (φ s - s * deriv φ s) ^ (n - 2)) := by
            simp only [a, c, d, ev, mul_pow]; ring
    _ = (φ s ^ 3 * φ s ^ (n - 2)) * (φ s - s * deriv φ s) ^ (n - 2) *
          (φ s - s * deriv φ s + r ^ 2 * deriv (deriv φ) s) := by ring
    _ = φ s ^ n * (φ s * (φ s - s * deriv φ s) ^ (n - 2) *
          (φ s - s * deriv φ s + r ^ 2 * deriv (deriv φ) s)) := by rw [hpow]; ring

/-- **Cheng--Shen--Wu Determinant Identity.** For `n ≥ 2`, `A.PosDef`, `y ≠ 0`, and `φ` `C^2` at
`s = ⟪b, y⟫ / riemannianNorm A y`:
`det (fundamentalMatrix (alphaBetaNorm A b φ) y) = φ(s)^n * T(s) * A.det`. -/
theorem det_fundamentalMatrix_alphaBetaNorm {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (hφ : ContDiffAt ℝ 2 φ (⟪b, y⟫ / riemannianNorm A y)) :
    let s := ⟪b, y⟫ / riemannianNorm A y
    (fundamentalMatrix (alphaBetaNorm A b φ) y).det =
      φ s ^ n * alphaBetaT n (Real.sqrt (covectorNormSq A b)) φ s * A.det := by
  intro s
  obtain ⟨P, hPne, _, hPTP, hPb, hPred⟩ := exists_alphaBeta_std_reduction (by omega : 1 ≤ n) hA b
  set β := Real.sqrt (covectorNormSq A b)
  set b0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ β
  let y' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (P.mulVec y.ofLp)
  have hy'_ne : y' ≠ 0 := fun h0 ↦ hy (matLin_inj hPne (by rw [map_zero]; exact h0))
  have hs_eq : ⟪b0, y'⟫ / ‖y'‖ = s := by
    have ha : ‖y'‖ = riemannianNorm A y := by
      change ‖WithLp.toLp 2 (P *ᵥ y.ofLp)‖ = _
      rw [← riemannianNorm_one, riemannianNorm_comp_jacobian, Matrix.mul_one, hPTP]
    have hb : ⟪b0, y'⟫ = ⟪b, y⟫ := by
      change ⟪b0, WithLp.toLp 2 (P *ᵥ y.ofLp)⟫ = ⟪b, y⟫; rw [inner_matLin, hPb, WithLp.toLp_ofLp]
    rw [ha, hb]
  have hφ' : ContDiffAt ℝ 2 φ (⟪b0, y'⟫ / ‖y'‖) := by rwa [hs_eq]
  have hcd := contDiffAt_halfSq (contDiffAt_alphaBetaNorm_one (by simp) hy'_ne hφ')
  have hfn : alphaBetaNorm A b φ = fun u ↦ alphaBetaNorm 1 b0 φ (WithLp.toLp 2 (P.mulVec u.ofLp)) :=
    funext (hPred φ)
  have hb0_norm : ‖b0‖ = β := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hAdet : P.det * P.det = A.det := by rw [← hPTP, Matrix.det_mul, det_transpose]
  rw [hfn, fundamentalMatrix_comp_mulVec P hcd, Matrix.det_mul, Matrix.det_mul, det_transpose,
    det_fundamentalMatrix_alphaBetaNorm_one hn b0 φ hy'_ne hφ', hs_eq, hb0_norm, ← hAdet]; ring

end AlphaBetaDeterminant

/-! ### 4. Non-Vacuity and Totalized-Value Witnesses -/

section Witnesses

/-- Concrete Riemannian Busemann--Hausdorff scaling witness on `ℝ²`: scaling the identity metric
by `c > 0` scales `busemannHausdorffSigma` to `c`. -/
theorem busemannHausdorffSigma_smul_one_two {c : ℝ} (hc : 0 < c) :
    busemannHausdorffSigma (riemannianNorm (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = c := by
  rw [busemannHausdorffSigma_riemannianNorm (Matrix.PosDef.one.smul hc),
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, Real.sqrt_sq hc.le]

/-- Concrete Riemannian Holmes--Thompson scaling witness on `ℝ²`: scaling the identity metric
by `c > 0` scales `holmesThompsonSigma` to `c`. -/
theorem holmesThompsonSigma_smul_one_two {c : ℝ} (hc : 0 < c) :
    holmesThompsonSigma (riemannianNorm (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = c := by
  rw [holmesThompsonSigma_riemannianNorm (Matrix.PosDef.one.smul hc),
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, Real.sqrt_sq hc.le]

/-- Totalized-value guard witness: for the degenerate zero functional on `ℝ²`, the indicatrix ball
is `univ` (infinite volume), so `.real` totalizes to `0` and `busemannHausdorffSigma 0 = 0`. -/
theorem busemannHausdorffSigma_zero_two :
    busemannHausdorffSigma (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = 0 := by
  have hb : indicatrixBall (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = Set.univ := by
    ext y; simp [indicatrixBall]
  rw [busemannHausdorffSigma_def, hb, Measure.real,
    measure_univ_of_isAddLeftInvariant, ENNReal.toReal_top, div_zero]

end Witnesses

end FinslerGeometry
