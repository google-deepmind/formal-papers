module

public import PaperLib.Probability.Distributions.Elliptical
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Density, Affine Equivariance, and Moment Calculus for Elliptically Contoured Laws

Lebesgue density representation, polar/radial integral bridge, invertible affine pushforward and
Jacobian pullback identities, mean and second-moment matrix formulas, and canonical Gaussian and
multivariate Student-`t` density generators for elliptically contoured distributions on
`EuclideanSpace ℝ ι` (Fang, Kotz & Ng, *Symmetric Multivariate and Related Distributions*, Chapman
& Hall, 1990).

## Main declarations

* `ProbabilityTheory.IsEllipticalGenerator`: radial density generator predicate in dimension `d`.
* `ProbabilityTheory.ellipticalPDFReal`, `ProbabilityTheory.ellipticalPDF`,
  `ProbabilityTheory.ellipticalMeasure`, `ProbabilityTheory.ellipticalVarFactor`: elliptically
  contoured densities, weighted Lebesgue measure, and scalar covariance factor.
* `ProbabilityTheory.posDef_mul_mul_transpose`, `ProbabilityTheory.ellipticalPDFReal_pullback_eq`,
  `ProbabilityTheory.map_ellipticalTransform_ellipticalMeasure`: invertible affine equivariance and
  Jacobian pullback identity.
* `ProbabilityTheory.integral_fun_norm_sq`, `ProbabilityTheory.integrable_fun_norm_sq_iff`,
  `ProbabilityTheory.ellipticalVarFactor_eq_radial`, `ProbabilityTheory.ellipticalVarFactor_pos`,
  `ProbabilityTheory.ellipticalMeasure_eq_map_sqrt`,
  `ProbabilityTheory.isProbabilityMeasure_ellipticalMeasure`: radial integral bridge, spherical and
  elliptical symmetry, and total-mass normalization.
* `ProbabilityTheory.integral_id_ellipticalMeasure`,
  `ProbabilityTheory.integral_smul_ellipticalPDFReal`,
  `ProbabilityTheory.integral_centered_outer_ellipticalPDFReal`,
  `ProbabilityTheory.integral_outer_ellipticalPDFReal`: mean and second-moment matrix formulas.
* `ProbabilityTheory.gaussianEllipticalGen`, `ProbabilityTheory.studentTEllipticalGen`,
  `ProbabilityTheory.isEllipticalGenerator_gaussianEllipticalGen`,
  `ProbabilityTheory.isEllipticalGenerator_studentTEllipticalGen`,
  `ProbabilityTheory.not_isEllipticalGenerator_studentTEllipticalGen_two`: Gaussian and multivariate
  Student-`t` generators, variance factors `1` and `ν / (ν - 2)`, and `ν = 2` sharpness.

## References

* Viktor Stein, Wuchen Li, Gabriele Steidl, *SympFormer: Accelerated attention blocks via
  Inertial Dynamics on Density Manifolds*, arXiv:2603.16535 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal NNReal InnerProductSpace MatrixOrder

namespace ProbabilityTheory

/-! ### 1. Radial Density Generator Predicate -/

section Generator

/-- Elliptical radial density generator in dimension `d`: Borel measurable, strictly positive on
`[0, ∞)`, normalized so `∫_{r > 0} r^{d/2 - 1} g(r) dr = Γ(d/2) / π^{d/2}`, with finite radial
moments of orders `(d - 1) / 2` and `d / 2` on `(0, ∞)`. -/
def IsEllipticalGenerator (d : ℕ) (g : ℝ → ℝ) : Prop :=
  Measurable g ∧ (∀ r : ℝ, 0 ≤ r → 0 < g r) ∧
  (∫ r in Set.Ioi (0 : ℝ), r ^ ((d : ℝ) / 2 - 1) * g r =
    Real.Gamma ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) ∧
  IntegrableOn (fun r : ℝ ↦ r ^ (((d : ℝ) - 1) / 2) * g r) (Set.Ioi 0) ∧
  IntegrableOn (fun r : ℝ ↦ r ^ ((d : ℝ) / 2) * g r) (Set.Ioi 0)

/-- Definitional expansion of `IsEllipticalGenerator d g`. -/
theorem isEllipticalGenerator_def {d : ℕ} {g : ℝ → ℝ} :
    IsEllipticalGenerator d g ↔
      Measurable g ∧ (∀ r : ℝ, 0 ≤ r → 0 < g r) ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ ((d : ℝ) / 2 - 1) * g r =
        Real.Gamma ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (((d : ℝ) - 1) / 2) * g r) (Set.Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ ((d : ℝ) / 2) * g r) (Set.Ioi 0) := by rfl

/-- Characterization of `IsEllipticalGenerator d g`. -/
@[simp, grind =]
theorem isEllipticalGenerator_iff {d : ℕ} {g : ℝ → ℝ} :
    IsEllipticalGenerator d g ↔
      Measurable g ∧ (∀ r : ℝ, 0 ≤ r → 0 < g r) ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ ((d : ℝ) / 2 - 1) * g r =
        Real.Gamma ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (((d : ℝ) - 1) / 2) * g r) (Set.Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ ((d : ℝ) / 2) * g r) (Set.Ioi 0) := by rfl

/-- An elliptical density generator is Borel measurable. -/
theorem IsEllipticalGenerator.measurable {d : ℕ} {g : ℝ → ℝ} (hg : IsEllipticalGenerator d g) :
    Measurable g := hg.1

/-- An elliptical density generator is strictly positive on `[0, ∞)`. -/
theorem IsEllipticalGenerator.pos {d : ℕ} {g : ℝ → ℝ} (hg : IsEllipticalGenerator d g) {r : ℝ}
    (hr : 0 ≤ r) : 0 < g r := hg.2.1 r hr

/-- An elliptical density generator is nonnegative on `[0, ∞)`. -/
theorem IsEllipticalGenerator.nonneg {d : ℕ} {g : ℝ → ℝ} (hg : IsEllipticalGenerator d g) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ g r := (hg.pos hr).le

/-- Radial normalization identity of an elliptical density generator. -/
theorem IsEllipticalGenerator.integral_eq {d : ℕ} {g : ℝ → ℝ} (hg : IsEllipticalGenerator d g) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ ((d : ℝ) / 2 - 1) * g r =
      Real.Gamma ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2) := hg.2.2.1

/-- First-moment radial integrability of an elliptical density generator. -/
theorem IsEllipticalGenerator.integrableOn_first_moment {d : ℕ} {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator d g) :
    IntegrableOn (fun r : ℝ ↦ r ^ (((d : ℝ) - 1) / 2) * g r) (Set.Ioi 0) := hg.2.2.2.1

/-- Second-moment radial integrability of an elliptical density generator. -/
theorem IsEllipticalGenerator.integrableOn_second_moment {d : ℕ} {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator d g) :
    IntegrableOn (fun r : ℝ ↦ r ^ ((d : ℝ) / 2) * g r) (Set.Ioi 0) := hg.2.2.2.2

/-- Total-mass radial integrability in positive dimension `0 < d`, derived from positivity of
`Γ(d / 2) / π ^ (d / 2)` via `MeasureTheory.integral_undef`. -/
theorem IsEllipticalGenerator.integrableOn_norm {d : ℕ} {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator d g) (hd : 0 < d) :
    IntegrableOn (fun r : ℝ ↦ r ^ ((d : ℝ) / 2 - 1) * g r) (Set.Ioi 0) := by
  by_contra hnot
  have hzero := hg.integral_eq.symm.trans (MeasureTheory.integral_undef hnot)
  exact (div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.rpow_pos_of_pos Real.pi_pos _)).ne' hzero

end Generator

/-! ### 2. Elliptically Contoured Density, Measure, Variance Factor, and Affine Equivariance -/

section Carriers

/-- Scalar variance factor `(card ι)⁻¹ * ∫ ‖y‖ ^ 2 * g (‖y‖ ^ 2)` converting dispersion into
covariance. -/
def ellipticalVarFactor (ι : Type*) [Fintype ι] (g : ℝ → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 * g (‖y‖ ^ 2)

/-- Definitional expansion of `ellipticalVarFactor`. -/
theorem ellipticalVarFactor_def (ι : Type*) [Fintype ι] (g : ℝ → ℝ) :
    ellipticalVarFactor ι g =
      (Fintype.card ι : ℝ)⁻¹ * ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 * g (‖y‖ ^ 2) := by rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-valued Lebesgue density `(det S) ^ (-1 / 2) * g ⟪x - m, S⁻¹ (x - m)⟫_ℝ` on
`EuclideanSpace ℝ ι`. -/
def ellipticalPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  S.det ^ (-(1 : ℝ) / 2) * g ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ

/-- Unapplied definitional expansion of `ellipticalPDFReal`. -/
theorem ellipticalPDFReal_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) :
    ellipticalPDFReal m S g =
      fun x ↦ S.det ^ (-(1 : ℝ) / 2) * g ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ := by rfl

/-- Pointwise evaluation of `ellipticalPDFReal`. -/
@[simp, grind =]
theorem ellipticalPDFReal_apply (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) :
    ellipticalPDFReal m S g x =
      S.det ^ (-(1 : ℝ) / 2) * g ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ := by rfl

/-- `ℝ≥0∞`-valued Lebesgue density companion to `ellipticalPDFReal`. -/
def ellipticalPDF (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (ellipticalPDFReal m S g x)

/-- Unapplied definitional expansion of `ellipticalPDF`. -/
theorem ellipticalPDF_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) :
    ellipticalPDF m S g = fun x ↦ ENNReal.ofReal (ellipticalPDFReal m S g x) := by rfl

/-- Pointwise evaluation of `ellipticalPDF`. -/
@[simp, grind =]
theorem ellipticalPDF_apply (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) :
    ellipticalPDF m S g x = ENNReal.ofReal (ellipticalPDFReal m S g x) := by rfl

/-- Measure on `EuclideanSpace ℝ ι` weighted against Lebesgue volume by `ellipticalPDF m S g`. -/
def ellipticalMeasure (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity (ellipticalPDF m S g)

/-- Definitional `withDensity` presentation of `ellipticalMeasure`. -/
theorem ellipticalMeasure_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (g : ℝ → ℝ) :
    ellipticalMeasure m S g = volume.withDensity (ellipticalPDF m S g) := by rfl

/-- Evaluation of `ellipticalMeasure` on a measurable set. -/
@[simp, grind =]
theorem ellipticalMeasure_apply (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (g : ℝ → ℝ)
    {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    ellipticalMeasure m S g s = ∫⁻ x in s, ellipticalPDF m S g x := withDensity_apply _ hs

private lemma inner_posSemidef_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (z : EuclideanSpace ℝ ι) : 0 ≤ ⟪z, A.toEuclideanLin z⟫_ℝ := by
  have hR : (CFC.sqrt A).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)
  have hconj : (CFC.sqrt A)ᴴ * (1 : Matrix ι ι ℝ) * CFC.sqrt A = A := by
    rw [mul_one, hR.isHermitian.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  rw [← hconj, ← Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt A) 1 z]; simp

/-- Strict positivity of `ellipticalPDFReal` for positive-definite `S` and positive `g`. -/
theorem ellipticalPDFReal_pos (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {g : ℝ → ℝ} (hg : ∀ r : ℝ, 0 ≤ r → 0 < g r) (x : EuclideanSpace ℝ ι) :
    0 < ellipticalPDFReal m S g x :=
  mul_pos (Real.rpow_pos_of_pos hS.det_pos _)
    (hg _ (inner_posSemidef_nonneg hS.inv.posSemidef (x - m)))

/-- Nonnegativity of `ellipticalPDFReal` for positive-definite `S` and nonnegative `g`. -/
theorem ellipticalPDFReal_nonneg (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {g : ℝ → ℝ} (hg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r) (x : EuclideanSpace ℝ ι) :
    0 ≤ ellipticalPDFReal m S g x :=
  mul_nonneg (Real.rpow_nonneg hS.det_pos.le _)
    (hg _ (inner_posSemidef_nonneg hS.inv.posSemidef (x - m)))

/-- Strict positivity of `ellipticalPDF` for positive-definite `S` and positive `g`. -/
theorem ellipticalPDF_pos (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {g : ℝ → ℝ} (hg : ∀ r : ℝ, 0 ≤ r → 0 < g r) (x : EuclideanSpace ℝ ι) :
    0 < ellipticalPDF m S g x :=
  ENNReal.ofReal_pos.mpr (ellipticalPDFReal_pos m hS hg x)

/-- `ellipticalPDF` never takes the value `⊤`. -/
theorem ellipticalPDF_ne_top (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) : ellipticalPDF m S g x ≠ ⊤ := ENNReal.ofReal_ne_top

/-- `ellipticalPDF` is everywhere strictly less than `⊤`. -/
theorem ellipticalPDF_lt_top (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) : ellipticalPDF m S g x < ⊤ := ENNReal.ofReal_lt_top

/-- `ENNReal.toReal` recovers `ellipticalPDFReal` for positive-definite `S` and nonnegative `g`. -/
theorem toReal_ellipticalPDF (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {g : ℝ → ℝ} (hg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r) (x : EuclideanSpace ℝ ι) :
    (ellipticalPDF m S g x).toReal = ellipticalPDFReal m S g x := by
  rw [ellipticalPDF_apply, ENNReal.toReal_ofReal (ellipticalPDFReal_nonneg m hS hg x)]

/-- `ellipticalPDFReal m S g` is Borel measurable whenever `g` is Borel measurable. -/
@[fun_prop]
theorem measurable_ellipticalPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) : Measurable (ellipticalPDFReal m S g) := by
  rw [ellipticalPDFReal_def]
  exact measurable_const.mul (hg.comp ((continuous_id.sub continuous_const).inner
    (S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const))).measurable)

/-- `ellipticalPDF m S g` is Borel measurable whenever `g` is Borel measurable. -/
@[fun_prop]
theorem measurable_ellipticalPDF (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) : Measurable (ellipticalPDF m S g) :=
  (measurable_ellipticalPDFReal m S hg).ennreal_ofReal

/-- Standard-case simplification of `ellipticalPDFReal` at location `0` and dispersion `1`. -/
theorem ellipticalPDFReal_zero_one (g : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    ellipticalPDFReal (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g x = g (‖x‖ ^ 2) := by
  simp [ellipticalPDFReal_apply]

/-- Standard-case simplification of `ellipticalPDF` at location `0` and dispersion `1`. -/
theorem ellipticalPDF_zero_one (g : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    ellipticalPDF (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g x =
      ENNReal.ofReal (g (‖x‖ ^ 2)) := by
  rw [ellipticalPDF_apply, ellipticalPDFReal_zero_one]

/-- Congruence `G * S * Gᵀ` preserves positive definiteness for invertible `G` (`G.det ≠ 0`). -/
theorem posDef_mul_mul_transpose {S G : Matrix ι ι ℝ} (hS : S.PosDef) (hG : G.det ≠ 0) :
    (G * S * Gᵀ).PosDef := by
  have hunit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hG)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hunit)

/-- **General Jacobian pullback identity for `ellipticalPDFReal`** when `G.det ≠ 0`. -/
theorem ellipticalPDFReal_pullback_abs_eq (m b : EuclideanSpace ℝ ι) {S G : Matrix ι ι ℝ}
    (hS : S.PosDef) (hG : G.det ≠ 0) (g : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    |G.det|⁻¹ * ellipticalPDFReal m S g (G⁻¹.toEuclideanLin (x - b)) =
      ellipticalPDFReal (ellipticalTransform b G m) (G * S * Gᵀ) g x := by
  have hdet_mul : (G * S * Gᵀ).det = G.det ^ 2 * S.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hG2_pos : 0 < G.det ^ 2 := sq_pos_of_ne_zero hG
  have hdet_factor : (G * S * Gᵀ).det ^ (-(1 : ℝ) / 2) =
      |G.det|⁻¹ * S.det ^ (-(1 : ℝ) / 2) := by
    rw [hdet_mul, Real.mul_rpow hG2_pos.le hS.det_pos.le, ← Real.sqrt_sq_eq_abs,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hG2_pos.le]; congr 2; ring
  have hsub : G⁻¹.toEuclideanLin (x - b) - m =
      G⁻¹.toEuclideanLin (x - ellipticalTransform b G m) := by
    have hGm : G⁻¹.toEuclideanLin (G.toEuclideanLin m) = m := by
      simpa [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_symm_apply] using
        (G.toEuclideanCLE hG).symm_apply_apply m
    conv_rhs => rw [show x - ellipticalTransform b G m = (x - b) - G.toEuclideanLin m by
      rw [ellipticalTransform_apply]; abel, map_sub, hGm]
  have hinv_trip : (G * S * Gᵀ)⁻¹ = (G⁻¹)ᴴ * S⁻¹ * G⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_nonsing_inv, mul_assoc]
  rw [ellipticalPDFReal_apply, ellipticalPDFReal_apply, hdet_factor, hsub,
    Matrix.inner_toEuclideanLin_toEuclideanLin, hinv_trip]; ring

/-- **Orientation-preserving Jacobian pullback identity for `ellipticalPDFReal`** (`0 < G.det`). -/
theorem ellipticalPDFReal_pullback_eq (m b : EuclideanSpace ℝ ι) {S G : Matrix ι ι ℝ}
    (hS : S.PosDef) (hG : 0 < G.det) (g : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    (G.det)⁻¹ * ellipticalPDFReal m S g (G⁻¹.toEuclideanLin (x - b)) =
      ellipticalPDFReal (ellipticalTransform b G m) (G * S * Gᵀ) g x := by
  simpa [abs_of_pos hG] using ellipticalPDFReal_pullback_abs_eq m b hS hG.ne' g x

/-- **Invertible affine pushforward of `ellipticalMeasure`** along `ellipticalTransform b G`. -/
theorem map_ellipticalTransform_ellipticalMeasure (m b : EuclideanSpace ℝ ι) {S G : Matrix ι ι ℝ}
    (hS : S.PosDef) (hG : G.det ≠ 0) (g : ℝ → ℝ) :
    (ellipticalMeasure m S g).map (ellipticalTransform b G) =
      ellipticalMeasure (ellipticalTransform b G m) (G * S * Gᵀ) g := by
  conv_lhs => rw [ellipticalMeasure_def,
    show ellipticalTransform b G = fun x ↦ b + Matrix.toEuclideanCLE G hG x from
      funext fun x ↦ by rw [ellipticalTransform_apply, Matrix.toEuclideanCLE_apply, add_comm]]
  rw [ellipticalMeasure_def, Measure.map_affine_withDensity, Matrix.det_toEuclideanCLE]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ellipticalPDF_apply, ellipticalPDF_apply, Matrix.toEuclideanCLE_symm_apply, abs_inv,
    ← ENNReal.ofReal_mul (by positivity), ellipticalPDFReal_pullback_abs_eq m b hS hG g x]

end Carriers

/-! ### 3. Radial Integral Bridge, Symmetry, and Probability Normalization -/

section RadialBridge

private lemma image_sq_Ioi : (fun s : ℝ ↦ s ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext r; simp only [Set.mem_image, Set.mem_Ioi]
  exact ⟨fun ⟨s, hs, hr⟩ ↦ hr ▸ sq_pos_of_pos hs,
    fun hr ↦ ⟨Real.sqrt r, Real.sqrt_pos.mpr hr, Real.sq_sqrt hr.le⟩⟩

private lemma injOn_sq_Ioi : Set.InjOn (fun s : ℝ ↦ s ^ 2) (Set.Ioi (0 : ℝ)) :=
  fun u hu v hv (huv : u ^ 2 = v ^ 2) ↦ by
    rw [← Real.sqrt_sq (Set.mem_Ioi.mp hu).le, huv, Real.sqrt_sq (Set.mem_Ioi.mp hv).le]

private lemma sq_rpow_jacobian {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ))
    (h : ℝ → ℝ) :
    |2 * s| • ((s ^ 2) ^ ((d : ℝ) / 2 - 1) * h (s ^ 2)) = 2 * (s ^ (d - 1) * h (s ^ 2)) := by
  have hs0 : 0 < s := hs
  have h1 : (s ^ 2) ^ ((d : ℝ) / 2 - 1) = s ^ ((d : ℝ) - 2) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le]; congr 1; ring
  have h2 : s * s ^ ((d : ℝ) - 2) = s ^ (d - 1) := by
    nth_rw 1 [← Real.rpow_one s]
    rw [← Real.rpow_add hs0, show (1 : ℝ) + ((d : ℝ) - 2) = ((d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hd]; ring, Real.rpow_natCast]
  rw [smul_eq_mul, abs_of_pos (by positivity), h1]
  calc 2 * s * (s ^ ((d : ℝ) - 2) * h (s ^ 2))
      = 2 * ((s * s ^ ((d : ℝ) - 2)) * h (s ^ 2)) := by ring
    _ = 2 * (s ^ (d - 1) * h (s ^ 2)) := by rw [h2]

private lemma nontrivial_euclideanSpace {ι : Type*} [Nonempty ι] :
    Nontrivial (EuclideanSpace ℝ ι) :=
  ⟨0, WithLp.toLp 2 (fun _ ↦ 1),
    fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp (Classical.arbitrary ι)) h)⟩

/-- **Radial squared-norm integrability criterion on `EuclideanSpace ℝ ι`**. -/
theorem integrable_fun_norm_sq_iff {ι : Type*} [Fintype ι] [Nonempty ι] (h : ℝ → ℝ) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ h (‖y‖ ^ 2)) volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ ((Fintype.card ι : ℝ) / 2 - 1) * h r) (Set.Ioi 0) := by
  have : Nontrivial (EuclideanSpace ℝ ι) := nontrivial_euclideanSpace
  rw [MeasureTheory.integrable_fun_norm_addHaar volume (f := fun s : ℝ ↦ h (s ^ 2)),
    finrank_euclideanSpace]
  conv_rhs => rw [← image_sq_Ioi]
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun s _ ↦ by simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt) injOn_sq_Ioi,
    integrableOn_congr_fun (fun s hs ↦ sq_rpow_jacobian Fintype.card_pos hs h) measurableSet_Ioi]
  simp only [smul_eq_mul, IntegrableOn]
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr two_ne_zero) _).symm

/-- **Polar/radial squared-norm integration formula on `EuclideanSpace ℝ ι`**. -/
theorem integral_fun_norm_sq {ι : Type*} [Fintype ι] [Nonempty ι] (h : ℝ → ℝ) :
    ∫ y : EuclideanSpace ℝ ι, h (‖y‖ ^ 2) =
      (Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.Gamma ((Fintype.card ι : ℝ) / 2)) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ ((Fintype.card ι : ℝ) / 2 - 1) * h r := by
  have : Nontrivial (EuclideanSpace ℝ ι) := nontrivial_euclideanSpace
  rw [MeasureTheory.integral_fun_norm_addHaar volume (fun s : ℝ ↦ h (s ^ 2)),
    finrank_euclideanSpace]
  set d : ℕ := Fintype.card ι
  have hd : 0 < d := Fintype.card_pos
  have hd2_pos : 0 < (d : ℝ) / 2 := by positivity
  have hball : (volume : Measure (EuclideanSpace ℝ ι)).real (Metric.ball 0 1) =
      Real.pi ^ ((d : ℝ) / 2) / (((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, d]
    have hpi : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
    rw [hpi, Real.Gamma_add_one hd2_pos.ne', ENNReal.toReal_ofReal (by positivity)]
  have hchg : ∫ r in Set.Ioi (0 : ℝ), r ^ ((d : ℝ) / 2 - 1) * h r =
      2 * ∫ s in Set.Ioi (0 : ℝ), s ^ (d - 1) * h (s ^ 2) := by
    conv_lhs => rw [← image_sq_Ioi]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s _ ↦ by simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt) injOn_sq_Ioi,
      setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ sq_rpow_jacobian hd hs h),
      integral_const_mul]
  rw [nsmul_eq_mul, smul_eq_mul, hball, show ∫ s in Set.Ioi (0 : ℝ), s ^ (d - 1) • h (s ^ 2) =
    2⁻¹ * ∫ r in Set.Ioi (0 : ℝ), r ^ ((d : ℝ) / 2 - 1) * h r by
      simp only [smul_eq_mul, hchg]; ring]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hgam_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd2_pos).ne'
  field_simp

/-- **Radial representation of `ellipticalVarFactor`** on a nonempty finite index type `ι`. -/
theorem ellipticalVarFactor_eq_radial {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℝ → ℝ) :
    ellipticalVarFactor ι g =
      (Real.pi ^ ((Fintype.card ι : ℝ) / 2) /
        ((Fintype.card ι : ℝ) * Real.Gamma ((Fintype.card ι : ℝ) / 2))) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ ((Fintype.card ι : ℝ) / 2) * g r := by
  rw [ellipticalVarFactor_def, integral_fun_norm_sq (ι := ι) (fun r : ℝ ↦ r * g r)]
  have hcongr : ∫ r in Set.Ioi (0 : ℝ), r ^ ((Fintype.card ι : ℝ) / 2 - 1) * (r * g r) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ ((Fintype.card ι : ℝ) / 2) * g r :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      have hr0 : 0 < r := hr
      rw [← mul_assoc, ← Real.rpow_add_one hr0.ne', sub_add_cancel]
  rw [hcongr]; ring

/-- Strict positivity of `ellipticalVarFactor ι g` for any elliptical generator `g`. -/
theorem ellipticalVarFactor_pos {ι : Type*} [Fintype ι] [Nonempty ι] {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) : 0 < ellipticalVarFactor ι g := by
  rw [ellipticalVarFactor_eq_radial]
  have hd_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine mul_pos (div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (mul_pos hd_pos (Real.Gamma_pos_of_pos (by positivity)))) ?_
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.out.le _) (hg.nonneg hr.out.le))
    hg.integrableOn_second_moment]
  have hsupp : Function.support
      (fun r : ℝ ↦ r ^ ((Fintype.card ι : ℝ) / 2) * g r) ∩ Set.Ioi 0 = Set.Ioi 0 := by
    ext r; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
    exact fun hr ↦ (mul_pos (Real.rpow_pos_of_pos hr _) (hg.pos hr.le)).ne'
  rw [hsupp]; exact IsOpen.measure_pos volume isOpen_Ioi ⟨1, zero_lt_one⟩

end RadialBridge

section Normalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standard isotropic measure `ellipticalMeasure 0 1 g` is spherically symmetric. -/
theorem isSphericallySymmetric_ellipticalMeasure_zero_one (g : ℝ → ℝ) :
    IsSphericallySymmetric
      (ellipticalMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g) := by
  intro U
  rw [ellipticalMeasure_def, ← U.coe_toHomeomorph, ← Homeomorph.toMeasurableEquiv_coe,
    MeasurableEquiv.map_withDensity]
  simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.toMeasurableEquiv_symm_coe,
    LinearIsometryEquiv.coe_toHomeomorph, LinearIsometryEquiv.coe_symm_toHomeomorph]
  rw [U.measurePreserving.map_eq]; congr 1; funext x; simp [U.symm.norm_map]

/-- **Square-root pushforward representation**: for positive-definite `S`, `ellipticalMeasure m S g`
is the pushforward of `ellipticalMeasure 0 1 g` along `ellipticalTransform m (CFC.sqrt S)`. -/
theorem ellipticalMeasure_eq_map_sqrt (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (g : ℝ → ℝ) :
    ellipticalMeasure m S g =
      (ellipticalMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g).map
        (ellipticalTransform m (CFC.sqrt S)) := by
  have hdet : (CFC.sqrt S).det ≠ 0 := by
    rw [show (CFC.sqrt S).det = Real.sqrt S.det by simpa using hS.posSemidef.det_sqrt]
    exact (Real.sqrt_pos.mpr hS.det_pos).ne'
  rw [map_ellipticalTransform_ellipticalMeasure 0 m Matrix.PosDef.one hdet g]
  simp [ellipticalTransform_apply, hS.posSemidef.sqrt_mul_transpose_sqrt]

/-- `ellipticalMeasure m S g` satisfies `IsEllipticalWith m (CFC.sqrt S) (ellipticalMeasure 0 1 g)`
whenever `S` is positive definite. -/
theorem isEllipticalWith_ellipticalMeasure (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (g : ℝ → ℝ) :
    IsEllipticalWith m (CFC.sqrt S)
      (ellipticalMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g)
      (ellipticalMeasure m S g) :=
  ⟨isSphericallySymmetric_ellipticalMeasure_zero_one g, ellipticalMeasure_eq_map_sqrt m hS g⟩

/-- The isotropic measure `ellipticalMeasure 0 1 g` is a Borel probability measure. -/
theorem isProbabilityMeasure_ellipticalMeasure_zero_one [Nonempty ι] {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) :
    IsProbabilityMeasure
      (ellipticalMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g) := by
  constructor
  rw [ellipticalMeasure_apply _ _ _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_congr fun y ↦ ellipticalPDF_zero_one g y,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_fun_norm_sq_iff g).mpr (hg.integrableOn_norm Fintype.card_pos))
      (Filter.Eventually.of_forall fun y ↦ hg.nonneg (sq_nonneg ‖y‖)),
    integral_fun_norm_sq, hg.integral_eq]
  have hgam_ne : Real.Gamma ((Fintype.card ι : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi_ne : Real.pi ^ ((Fintype.card ι : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [show (Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.Gamma ((Fintype.card ι : ℝ) / 2)) *
    (Real.Gamma ((Fintype.card ι : ℝ) / 2) / Real.pi ^ ((Fintype.card ι : ℝ) / 2)) = 1 by
      field_simp, ENNReal.ofReal_one]

/-- **Probability normalization of `ellipticalMeasure`** for `[Nonempty ι]` and `S.PosDef`. -/
theorem isProbabilityMeasure_ellipticalMeasure [Nonempty ι] (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) :
    IsProbabilityMeasure (ellipticalMeasure m S g) := by
  rw [ellipticalMeasure_eq_map_sqrt m hS g]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_ellipticalTransform m (CFC.sqrt S)).aemeasurable).mpr
    (isProbabilityMeasure_ellipticalMeasure_zero_one hg)

/-- `ellipticalMeasure m S g` is elliptically symmetric. -/
theorem isEllipticallySymmetric_ellipticalMeasure [Nonempty ι] (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) :
    IsEllipticallySymmetric (ellipticalMeasure m S g) :=
  ⟨m, CFC.sqrt S, ellipticalMeasure 0 1 g, isProbabilityMeasure_ellipticalMeasure_zero_one hg,
    isEllipticalWith_ellipticalMeasure m hS g⟩

/-- Lebesgue integrability of `ellipticalPDFReal m S g`. -/
theorem integrable_ellipticalPDFReal [Nonempty ι] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {g : ℝ → ℝ} (hg : IsEllipticalGenerator (Fintype.card ι) g) :
    Integrable (ellipticalPDFReal m S g) volume := by
  have hprob := isProbabilityMeasure_ellipticalMeasure m hS hg
  refine ⟨(measurable_ellipticalPDFReal m S hg.measurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x ↦ ellipticalPDFReal_nonneg m hS (fun _ hr ↦ hg.nonneg hr) x),
    show (∫⁻ x, ENNReal.ofReal (ellipticalPDFReal m S g x)) = ellipticalMeasure m S g Set.univ by
      rw [ellipticalMeasure_apply _ _ _ MeasurableSet.univ, Measure.restrict_univ]; rfl,
    measure_univ]
  exact ENNReal.one_lt_top

/-- Total-mass normalization `∫ x, ellipticalPDFReal m S g x = 1`. -/
theorem integral_ellipticalPDFReal_eq_one [Nonempty ι] (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) :
    ∫ x : EuclideanSpace ℝ ι, ellipticalPDFReal m S g x = 1 := by
  have hprob := isProbabilityMeasure_ellipticalMeasure m hS hg
  have hnn : 0 ≤ᵐ[volume] ellipticalPDFReal m S g :=
    Filter.Eventually.of_forall fun x ↦ ellipticalPDFReal_nonneg m hS (fun _ hr ↦ hg.nonneg hr) x
  have hof : ENNReal.ofReal (∫ x, ellipticalPDFReal m S g x) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_ellipticalPDFReal m hS hg) hnn]
    change (∫⁻ x, ellipticalPDF m S g x) = 1
    rw [← Measure.restrict_univ (μ := volume), ← ellipticalMeasure_apply _ _ _ MeasurableSet.univ,
      measure_univ]
  have htr := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), ENNReal.toReal_one] at htr

end Normalization

/-! ### 4. Mean Vector, Covariance Matrix, and Second-Moment Matrix -/

section Moments

private lemma integrable_finset_sum_real {α κ : Type*} [MeasurableSpace α] (s : Finset κ)
    {μ : Measure α} {f : κ → α → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, f k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [show (fun x ↦ ∑ k ∈ insert a t, f k x) = fun x ↦ f a x + ∑ k ∈ t, f k x from
      funext fun _ ↦ Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integral_finset_sum_real {α κ : Type*} [MeasurableSpace α] (s : Finset κ)
    {μ : Measure α} {f : κ → α → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ x, (∑ k ∈ s, f k x) ∂μ = ∑ k ∈ s, ∫ x, f k x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [show (fun x ↦ ∑ k ∈ insert a t, f k x) = fun x ↦ f a x + ∑ k ∈ t, f k x from
      funext fun _ ↦ Finset.sum_insert hat, Finset.sum_insert hat,
      integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_real t fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma integrable_coord_mul_of_norm_sq {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : Continuous f) (hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) (i j : ι) :
    Integrable (fun x ↦ (f x).ofLp i * (f x).ofLp j) μ := by
  refine hsq.mono'
    (((EuclideanSpace.proj i).continuous.comp hf).mul
      ((EuclideanSpace.proj j).continuous.comp hf)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, abs_mul]
  have hi : |(f x).ofLp i| ≤ ‖f x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (f x) i
  have hj : |(f x).ofLp j| ≤ ‖f x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (f x) j
  exact (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)).trans_eq (sq ‖f x‖).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
private lemma integrable_ellipticalMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) (f : EuclideanSpace ℝ ι → E) :
    Integrable f (ellipticalMeasure m S g) ↔
      Integrable (fun x ↦ ellipticalPDFReal m S g x • f x) volume := by
  rw [ellipticalMeasure_def, MeasureTheory.integrable_withDensity_iff_integrable_smul'
    (measurable_ellipticalPDF m S hg.measurable)
    (Filter.Eventually.of_forall fun x ↦ ellipticalPDF_lt_top m S g x)]
  exact integrable_congr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [toReal_ellipticalPDF m hS (fun _ hr ↦ hg.nonneg hr) x])

omit [Nonempty ι] in
private lemma integral_ellipticalMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) (f : EuclideanSpace ℝ ι → E) :
    ∫ x, f x ∂(ellipticalMeasure m S g) = ∫ x, ellipticalPDFReal m S g x • f x := by
  rw [ellipticalMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_ellipticalPDF m S hg.measurable)
    (Filter.Eventually.of_forall fun x ↦ ellipticalPDF_lt_top m S g x)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [toReal_ellipticalPDF m hS (fun _ hr ↦ hg.nonneg hr) x])

private lemma integrable_id_ellipticalMeasure_zero_one {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) :
    Integrable id (ellipticalMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g) := by
  rw [integrable_ellipticalMeasure_iff 0 Matrix.PosDef.one hg]
  have hcongr : IntegrableOn
      (fun r : ℝ ↦ r ^ ((Fintype.card ι : ℝ) / 2 - 1) * (Real.sqrt r * g r)) (Set.Ioi 0) :=
    (integrableOn_congr_fun (fun r hr ↦ by
      have hr0 : 0 < r := hr
      rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hr0]
      congr 2; ring) measurableSet_Ioi).mp hg.integrableOn_first_moment
  have hrad : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ * g (‖y‖ ^ 2)) volume := by
    simpa [Real.sqrt_sq] using
      (integrable_fun_norm_sq_iff (ι := ι) (fun r : ℝ ↦ Real.sqrt r * g r)).mpr hcongr
  refine hrad.mono'
    ((measurable_ellipticalPDFReal 0 1 hg.measurable).smul measurable_id).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [ellipticalPDFReal_zero_one, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (hg.nonneg (sq_nonneg ‖y‖)), id_eq, mul_comm]

/-- First-moment integrability `Integrable id (ellipticalMeasure m S g)`. -/
theorem integrable_id_ellipticalMeasure (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {g : ℝ → ℝ} (hg : IsEllipticalGenerator (Fintype.card ι) g) :
    Integrable id (ellipticalMeasure m S g) := by
  have hprob0 := isProbabilityMeasure_ellipticalMeasure_zero_one (ι := ι) hg
  rw [ellipticalMeasure_eq_map_sqrt m hS g, integrable_map_measure aestronglyMeasurable_id
    (measurable_ellipticalTransform m (CFC.sqrt S)).aemeasurable]
  refine (((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).integrable_comp
    (integrable_id_ellipticalMeasure_zero_one hg)).add (integrable_const m)).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [ellipticalTransform_apply, Matrix.toEuclideanCLM_apply]

/-- Lebesgue integrability of `x ↦ ellipticalPDFReal m S g x • x`. -/
theorem integrable_smul_ellipticalPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {g : ℝ → ℝ} (hg : IsEllipticalGenerator (Fintype.card ι) g) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ellipticalPDFReal m S g x • x) volume :=
  (integrable_ellipticalMeasure_iff m hS hg (fun x ↦ x)).mp
    (integrable_id_ellipticalMeasure m hS hg)

private lemma integrable_norm_sq_ellipticalMeasure_zero_one {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2)
      (ellipticalMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g) := by
  rw [integrable_ellipticalMeasure_iff 0 Matrix.PosDef.one hg]
  have hcongr : IntegrableOn
      (fun r : ℝ ↦ r ^ ((Fintype.card ι : ℝ) / 2 - 1) * (r * g r)) (Set.Ioi 0) :=
    (integrableOn_congr_fun (fun r hr ↦ by
      have hr0 : 0 < r := hr
      rw [← mul_assoc, ← Real.rpow_add_one hr0.ne', sub_add_cancel])
      measurableSet_Ioi).mp hg.integrableOn_second_moment
  refine ((integrable_fun_norm_sq_iff (ι := ι) (fun r : ℝ ↦ r * g r)).mpr hcongr).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [ellipticalPDFReal_zero_one, smul_eq_mul, mul_comm]

/-- Second-moment integrability `Integrable (fun x ↦ ‖x‖ ^ 2) (ellipticalMeasure m S g)`. -/
theorem integrable_norm_sq_ellipticalMeasure (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {g : ℝ → ℝ} (hg : IsEllipticalGenerator (Fintype.card ι) g) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) (ellipticalMeasure m S g) := by
  have hprob0 := isProbabilityMeasure_ellipticalMeasure_zero_one (ι := ι) hg
  have hcont_sq : Continuous (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) := by fun_prop
  rw [ellipticalMeasure_eq_map_sqrt m hS g,
    integrable_map_measure hcont_sq.aestronglyMeasurable
      (measurable_ellipticalTransform m (CFC.sqrt S)).aemeasurable]
  set L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  refine (((integrable_norm_sq_ellipticalMeasure_zero_one hg).const_mul (2 * ‖L‖ ^ 2)).add
    (integrable_const (2 * ‖m‖ ^ 2))).mono'
    (hcont_sq.comp (continuous_ellipticalTransform m (CFC.sqrt S))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply, Function.comp_apply, Real.norm_eq_abs, ellipticalTransform_apply,
    ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
  rw [abs_of_nonneg (sq_nonneg _)]
  have htri : ‖L y + m‖ ≤ ‖L‖ * ‖y‖ + ‖m‖ :=
    (norm_add_le (L y) m).trans (add_le_add (L.le_opNorm y) (le_refl ‖m‖))
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (by nlinarith [sq_nonneg (‖L‖ * ‖y‖ - ‖m‖)])

/-- **Mean vector of `ellipticalMeasure`**: `∫ x, x ∂(ellipticalMeasure m S g) = m`. -/
theorem integral_id_ellipticalMeasure (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {g : ℝ → ℝ} (hg : IsEllipticalGenerator (Fintype.card ι) g) :
    ∫ x : EuclideanSpace ℝ ι, x ∂(ellipticalMeasure m S g) = m := by
  let Q₀ := ellipticalMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g
  have hprob0 : IsProbabilityMeasure Q₀ := isProbabilityMeasure_ellipticalMeasure_zero_one hg
  have hid0 : Integrable id Q₀ := integrable_id_ellipticalMeasure_zero_one hg
  have hmeas_id : ∀ μ : Measure (EuclideanSpace ℝ ι),
      AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ x) μ := fun _ ↦ aestronglyMeasurable_id
  have hzero : ∫ y : EuclideanSpace ℝ ι, y ∂Q₀ = 0 := by
    have hsymm : Q₀.map (fun x ↦ -x) = Q₀ :=
      (isSphericallySymmetric_ellipticalMeasure_zero_one (ι := ι) g).map_neg_eq_self
    have hneg : ∫ y : EuclideanSpace ℝ ι, y ∂Q₀ = -(∫ y : EuclideanSpace ℝ ι, y ∂Q₀) := by
      conv_lhs => rw [← hsymm]
      rw [integral_map measurable_neg.aemeasurable (hmeas_id _), integral_neg]
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hneg
    simp only [PiLp.neg_apply, PiLp.zero_apply] at hi ⊢; linarith
  rw [ellipticalMeasure_eq_map_sqrt m hS g,
    integral_map (measurable_ellipticalTransform m (CFC.sqrt S)).aemeasurable (hmeas_id _)]
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hLint : Integrable (fun y ↦ L y) Q₀ := L.integrable_comp hid0
  have hLcomm : ∫ y, L y ∂Q₀ = L (∫ y, y ∂Q₀) := L.integral_comp_comm hid0
  rw [show (fun y : EuclideanSpace ℝ ι ↦ ellipticalTransform m (CFC.sqrt S) y) = fun y ↦ L y + m
    from funext fun y ↦ by rw [ellipticalTransform_apply, Matrix.toEuclideanCLM_apply],
    integral_add hLint (integrable_const m), hLcomm, hzero, map_zero, zero_add,
    integral_const, probReal_univ, one_smul]

/-- **Mean vector via `ellipticalPDFReal`**: `∫ x, ellipticalPDFReal m S g x • x = m`. -/
theorem integral_smul_ellipticalPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {g : ℝ → ℝ} (hg : IsEllipticalGenerator (Fintype.card ι) g) :
    ∫ x : EuclideanSpace ℝ ι, ellipticalPDFReal m S g x • x = m := by
  rw [← integral_ellipticalMeasure_eq m hS hg (fun x ↦ x), integral_id_ellipticalMeasure m hS hg]

private lemma integrable_coord_mul_zero_one {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) (k l : ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ y.ofLp k * y.ofLp l)
      (ellipticalMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g) :=
  integrable_coord_mul_of_norm_sq continuous_id
    (integrable_norm_sq_ellipticalMeasure_zero_one hg) k l

private lemma integral_coord_mul_zero_one {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) (k l : ι) :
    ∫ y : EuclideanSpace ℝ ι, y.ofLp k * y.ofLp l
        ∂(ellipticalMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g) =
      if k = l then ellipticalVarFactor ι g else 0 := by
  let Q₀ := ellipticalMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g
  have hsymm : IsSphericallySymmetric Q₀ :=
    isSphericallySymmetric_ellipticalMeasure_zero_one (ι := ι) g
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
    have hswap : ∀ j : ι, ∫ y : EuclideanSpace ℝ ι, y.ofLp k * y.ofLp k ∂Q₀ =
        ∫ y : EuclideanSpace ℝ ι, y.ofLp j * y.ofLp j ∂Q₀ := fun j ↦ by
      let U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k j)
      have hcont : Continuous (fun y : EuclideanSpace ℝ ι ↦ y.ofLp j * y.ofLp j) :=
        (EuclideanSpace.proj j).continuous.mul (EuclideanSpace.proj j).continuous
      conv_rhs => rw [← hsymm U]
      rw [integral_map U.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hval : (U y).ofLp j = y.ofLp k := by
        change LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k j) y j = y k
        rw [LinearIsometryEquiv.piLpCongrLeft_apply]; simp [Equiv.piCongrLeft'_apply]
      rw [hval]
    have hsum : (Fintype.card ι : ℝ) * ∫ y : EuclideanSpace ℝ ι, y.ofLp k * y.ofLp k ∂Q₀ =
        ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 * g (‖y‖ ^ 2) := by
      calc (Fintype.card ι : ℝ) * ∫ y : EuclideanSpace ℝ ι, y.ofLp k * y.ofLp k ∂Q₀
          = ∑ j : ι, ∫ y : EuclideanSpace ℝ ι, y.ofLp j * y.ofLp j ∂Q₀ := by
              rw [Finset.sum_congr rfl fun j _ ↦ (hswap j).symm, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul]
        _ = ∫ y : EuclideanSpace ℝ ι, (∑ j : ι, y.ofLp j * y.ofLp j) ∂Q₀ :=
              (integral_finset_sum_real Finset.univ
                fun j _ ↦ integrable_coord_mul_zero_one hg j j).symm
        _ = ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 ∂Q₀ :=
              integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
                dsimp only; rw [EuclideanSpace.norm_sq_eq]
                exact Finset.sum_congr rfl fun j _ ↦ by
                  change y.ofLp j * y.ofLp j = ‖y.ofLp j‖ ^ 2; rw [Real.norm_eq_abs, sq_abs, sq])
        _ = ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 * g (‖y‖ ^ 2) := by
              rw [integral_ellipticalMeasure_eq 0 Matrix.PosDef.one hg]
              exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
                dsimp only; rw [ellipticalPDFReal_zero_one, smul_eq_mul, mul_comm])
    rw [ellipticalVarFactor_def, ← hsum]
    have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ (hkl h).elim]
    let R : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
      LinearIsometryEquiv.piLpCongrRight 2
        (fun j : ι ↦ if j = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    have hcont : Continuous (fun y : EuclideanSpace ℝ ι ↦ y.ofLp k * y.ofLp l) :=
      (EuclideanSpace.proj k).continuous.mul (EuclideanSpace.proj l).continuous
    have hneg : ∫ y : EuclideanSpace ℝ ι, y.ofLp k * y.ofLp l ∂Q₀ =
        -(∫ y : EuclideanSpace ℝ ι, y.ofLp k * y.ofLp l ∂Q₀) := by
      conv_lhs => rw [← hsymm R]
      rw [integral_map R.continuous.measurable.aemeasurable hcont.aestronglyMeasurable,
        ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hk : (R y).ofLp k = -y.ofLp k := by
        change (if k = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
          (y.ofLp k) = -y.ofLp k; simp
      have hl : (R y).ofLp l = y.ofLp l := by
        change (if l = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
          (y.ofLp l) = y.ofLp l
        rw [ite_eq_right_iff.mpr fun h ↦ (hkl h.symm).elim]; rfl
      rw [hk, hl, neg_mul]
    linarith

/-- Lebesgue integrability of `x ↦ ((x - m).ofLp i * (x - m).ofLp j) * ellipticalPDFReal m S g x`.
-/
theorem integrable_centered_outer_ellipticalPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) (i j : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      ((x - m).ofLp i * (x - m).ofLp j) * ellipticalPDFReal m S g x) volume := by
  have hprob := isProbabilityMeasure_ellipticalMeasure m hS hg
  have hsq : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x - m‖ ^ 2) (ellipticalMeasure m S g) := by
    refine (((integrable_norm_sq_ellipticalMeasure m hS hg).const_mul 2).add
      (integrable_const (2 * ‖m‖ ^ 2))).mono'
      (((continuous_id.sub continuous_const).norm).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]; rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x m) 2).trans
      (by nlinarith [sq_nonneg (‖x‖ - ‖m‖)])
  have hprod := (integrable_ellipticalMeasure_iff m hS hg
    (fun x : EuclideanSpace ℝ ι ↦ (x - m).ofLp i * (x - m).ofLp j)).mp
    (integrable_coord_mul_of_norm_sq (continuous_id.sub continuous_const) hsq i j)
  refine hprod.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]

/-- **Centered covariance matrix formula**:
`∫ x, ((x - m)_i * (x - m)_j) * ellipticalPDFReal m S g x = ellipticalVarFactor ι g * S i j`. -/
theorem integral_centered_outer_ellipticalPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {g : ℝ → ℝ}
    (hg : IsEllipticalGenerator (Fintype.card ι) g) (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι,
        ((x - m).ofLp i * (x - m).ofLp j) * ellipticalPDFReal m S g x =
      ellipticalVarFactor ι g * S i j := by
  set Q₀ := ellipticalMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) g
  set P := CFC.sqrt S
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ (x - m).ofLp i * (x - m).ofLp j) :=
    ((EuclideanSpace.proj i).continuous.comp (continuous_id.sub continuous_const)).mul
      ((EuclideanSpace.proj j).continuous.comp (continuous_id.sub continuous_const))
  have hmed : ∫ x : EuclideanSpace ℝ ι,
      ((x - m).ofLp i * (x - m).ofLp j) * ellipticalPDFReal m S g x =
      ∫ x : EuclideanSpace ℝ ι, (x - m).ofLp i * (x - m).ofLp j ∂(ellipticalMeasure m S g) := by
    rw [integral_ellipticalMeasure_eq m hS hg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [smul_eq_mul, mul_comm])
  rw [hmed, ellipticalMeasure_eq_map_sqrt m hS g,
    integral_map (measurable_ellipticalTransform m P).aemeasurable hcont.aestronglyMeasurable]
  have hexpand : ∀ y : EuclideanSpace ℝ ι,
      ((ellipticalTransform m P y - m).ofLp i * (ellipticalTransform m P y - m).ofLp j) =
        ∑ k : ι, ∑ l : ι, (P i k * P j l) * (y.ofLp k * y.ofLp l) := fun y ↦ by
    rw [ellipticalTransform_apply, add_sub_cancel_right]
    have hlin : ∀ r : ι, (P.toEuclideanLin y).ofLp r = ∑ k : ι, P r k * y.ofLp k := fun r ↦ by
      simpa [Matrix.toEuclideanCLM_apply] using Matrix.toEuclideanCLM_apply_apply P y r
    rw [hlin i, hlin j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finset_sum_real Finset.univ fun k _ ↦
    integrable_finset_sum_real Finset.univ fun l _ ↦
      (integrable_coord_mul_zero_one hg k l).const_mul (P i k * P j l)]
  have hsum : (∑ k : ι, ∫ y : EuclideanSpace ℝ ι,
      (∑ l : ι, (P i k * P j l) * (y.ofLp k * y.ofLp l)) ∂Q₀) =
      ellipticalVarFactor ι g * ∑ k : ι, P i k * P j k := by
    calc (∑ k : ι, ∫ y : EuclideanSpace ℝ ι,
            (∑ l : ι, (P i k * P j l) * (y.ofLp k * y.ofLp l)) ∂Q₀)
        = ∑ k : ι, ∑ l : ι, (P i k * P j l) *
            ∫ y : EuclideanSpace ℝ ι, y.ofLp k * y.ofLp l ∂Q₀ :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [integral_finset_sum_real Finset.univ fun l _ ↦
                (integrable_coord_mul_zero_one hg k l).const_mul (P i k * P j l)]
              exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
      _ = ∑ k : ι, (P i k * P j k) * ellipticalVarFactor ι g :=
            Finset.sum_congr rfl fun k _ ↦ by
              dsimp only [Q₀]; simp_rw [integral_coord_mul_zero_one hg k]; simp
      _ = ellipticalVarFactor ι g * ∑ k : ι, P i k * P j k := by rw [← Finset.sum_mul, mul_comm]
  rw [hsum, show (∑ k : ι, P i k * P j k) = S i j by
    rw [← hS.posSemidef.sqrt_mul_transpose_sqrt, Matrix.mul_apply]; rfl]

/-- Lebesgue integrability of `y ↦ (y.ofLp i * y.ofLp j) * ellipticalPDFReal m S g y`. -/
theorem integrable_outer_ellipticalPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {g : ℝ → ℝ} (hg : IsEllipticalGenerator (Fintype.card ι) g) (i j : ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦
      (y.ofLp i * y.ofLp j) * ellipticalPDFReal m S g y) volume := by
  have hprod := (integrable_ellipticalMeasure_iff m hS hg
    (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i * y.ofLp j)).mp
    (integrable_coord_mul_of_norm_sq continuous_id
      (integrable_norm_sq_ellipticalMeasure m hS hg) i j)
  refine hprod.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]

/-- **Uncentered second-moment matrix formula**:
`∫ y, (y_i * y_j) * ellipticalPDFReal m S g y = ellipticalVarFactor ι g * S i j + m_i * m_j`. -/
theorem integral_outer_ellipticalPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {g : ℝ → ℝ} (hg : IsEllipticalGenerator (Fintype.card ι) g) (i j : ι) :
    ∫ y : EuclideanSpace ℝ ι, (y.ofLp i * y.ofLp j) * ellipticalPDFReal m S g y =
      ellipticalVarFactor ι g * S i j + m.ofLp i * m.ofLp j := by
  have hcoord_int : ∀ k : ι, Integrable
      (fun y : EuclideanSpace ℝ ι ↦ y.ofLp k * ellipticalPDFReal m S g y) volume := fun k ↦
    ((EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ).integrable_comp
      (integrable_smul_ellipticalPDFReal m hS hg)).congr
      (Filter.Eventually.of_forall fun y ↦ by
        change ellipticalPDFReal m S g y * y.ofLp k = y.ofLp k * ellipticalPDFReal m S g y; ring)
  have hcoord_eval : ∀ k : ι,
      ∫ y : EuclideanSpace ℝ ι, y.ofLp k * ellipticalPDFReal m S g y = m.ofLp k := fun k ↦ by
    have h := (EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ).integral_comp_comm
      (integrable_smul_ellipticalPDFReal m hS hg)
    rw [integral_smul_ellipticalPDFReal m hS hg] at h
    exact (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      change y.ofLp k * ellipticalPDFReal m S g y = ellipticalPDFReal m S g y * y.ofLp k
      ring)).trans h
  have hcent := integrable_centered_outer_ellipticalPDFReal m hS hg i j
  have hi_int : Integrable
      (fun y : EuclideanSpace ℝ ι ↦ m.ofLp j * (y.ofLp i * ellipticalPDFReal m S g y)) volume :=
    (hcoord_int i).const_mul (m.ofLp j)
  have hj_int : Integrable
      (fun y : EuclideanSpace ℝ ι ↦ m.ofLp i * (y.ofLp j * ellipticalPDFReal m S g y)) volume :=
    (hcoord_int j).const_mul (m.ofLp i)
  have hc_int : Integrable
      (fun y : EuclideanSpace ℝ ι ↦ (m.ofLp i * m.ofLp j) * ellipticalPDFReal m S g y) volume :=
    (integrable_ellipticalPDFReal m hS hg).const_mul (m.ofLp i * m.ofLp j)
  have hsum1 : Integrable (fun y : EuclideanSpace ℝ ι ↦
      ((y - m).ofLp i * (y - m).ofLp j) * ellipticalPDFReal m S g y +
        m.ofLp j * (y.ofLp i * ellipticalPDFReal m S g y)) volume := hcent.add hi_int
  have hsum2 : Integrable (fun y : EuclideanSpace ℝ ι ↦
      m.ofLp i * (y.ofLp j * ellipticalPDFReal m S g y) -
        (m.ofLp i * m.ofLp j) * ellipticalPDFReal m S g y) volume := hj_int.sub hc_int
  rw [show (fun y : EuclideanSpace ℝ ι ↦ (y.ofLp i * y.ofLp j) * ellipticalPDFReal m S g y) =
      fun y ↦ (((y - m).ofLp i * (y - m).ofLp j) * ellipticalPDFReal m S g y +
        m.ofLp j * (y.ofLp i * ellipticalPDFReal m S g y)) +
        (m.ofLp i * (y.ofLp j * ellipticalPDFReal m S g y) -
          (m.ofLp i * m.ofLp j) * ellipticalPDFReal m S g y) from funext fun y ↦ by
    change (y.ofLp i * y.ofLp j) * ellipticalPDFReal m S g y =
      (((y.ofLp i - m.ofLp i) * (y.ofLp j - m.ofLp j)) * ellipticalPDFReal m S g y +
        m.ofLp j * (y.ofLp i * ellipticalPDFReal m S g y)) +
      (m.ofLp i * (y.ofLp j * ellipticalPDFReal m S g y) -
        (m.ofLp i * m.ofLp j) * ellipticalPDFReal m S g y); ring,
    integral_add hsum1 hsum2, integral_add hcent hi_int, integral_sub hj_int hc_int,
    integral_centered_outer_ellipticalPDFReal m hS hg i j,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hcoord_eval i, hcoord_eval j, integral_ellipticalPDFReal_eq_one m hS hg]; ring

end Moments

/-! ### 5. Canonical Gaussian and Multivariate Student-`t` Generators -/

section Examples

/-- Radial density generator `(2π) ^ (-d / 2) * exp (-r / 2)` of the `d`-dimensional Gaussian
distribution. -/
def gaussianEllipticalGen (d : ℕ) (r : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-r / 2)

/-- Unapplied definitional expansion of `gaussianEllipticalGen`. -/
theorem gaussianEllipticalGen_def (d : ℕ) :
    gaussianEllipticalGen d = fun r ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-r / 2) := by rfl

/-- Pointwise evaluation of `gaussianEllipticalGen`. -/
@[simp, grind =]
theorem gaussianEllipticalGen_apply (d : ℕ) (r : ℝ) :
    gaussianEllipticalGen d r = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-r / 2) := by rfl

private lemma gaussian_radial_integral {a : ℝ} (ha : 0 < a) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (a - 1) * Real.exp (-r / 2) = (2 : ℝ) ^ a * Real.Gamma a := by
  rw [show (fun r : ℝ ↦ r ^ (a - 1) * Real.exp (-r / 2)) =
    fun r ↦ r ^ (a - 1) * Real.exp (-((1 / 2 : ℝ) * r)) from funext fun r ↦ by congr 2; ring,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha (by positivity)]; norm_num

private lemma gaussian_radial_integrableOn {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ (a - 1) * Real.exp (-r / 2)) (Set.Ioi 0) := by
  by_contra hnot
  have hzero := (gaussian_radial_integral ha).symm.trans (MeasureTheory.integral_undef hnot)
  exact (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos ha)).ne' hzero

/-- `gaussianEllipticalGen d` is an elliptical density generator for every `0 < d`. -/
theorem isEllipticalGenerator_gaussianEllipticalGen {d : ℕ} (hd : 0 < d) :
    IsEllipticalGenerator d (gaussianEllipticalGen d) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨by rw [gaussianEllipticalGen_def]; fun_prop,
    fun r _ ↦ by rw [gaussianEllipticalGen_apply]; positivity, ?_, ?_, ?_⟩
  · rw [show (fun r : ℝ ↦ r ^ ((d : ℝ) / 2 - 1) * gaussianEllipticalGen d r) =
      fun r ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * (r ^ ((d : ℝ) / 2 - 1) * Real.exp (-r / 2)) from
        funext fun r ↦ by rw [gaussianEllipticalGen_apply]; ring,
      integral_const_mul, gaussian_radial_integral (by positivity),
      Real.mul_rpow two_pos.le Real.pi_pos.le, neg_div, Real.rpow_neg Real.pi_pos.le]
    have h2 : (2 : ℝ) ^ (-((d : ℝ) / 2)) * (2 : ℝ) ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    linear_combination (Real.Gamma ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) * h2
  · refine (integrableOn_congr_fun (fun r _ ↦ ?_) measurableSet_Ioi).mp
      ((gaussian_radial_integrableOn (a := ((d : ℝ) + 1) / 2) (by positivity)).const_mul
        ((2 * Real.pi) ^ (-(d : ℝ) / 2)))
    rw [gaussianEllipticalGen_apply, show ((d : ℝ) + 1) / 2 - 1 = ((d : ℝ) - 1) / 2 by ring]; ring
  · refine (integrableOn_congr_fun (fun r _ ↦ ?_) measurableSet_Ioi).mp
      ((gaussian_radial_integrableOn (a := (d : ℝ) / 2 + 1) (by positivity)).const_mul
        ((2 * Real.pi) ^ (-(d : ℝ) / 2)))
    rw [gaussianEllipticalGen_apply, show (d : ℝ) / 2 + 1 - 1 = (d : ℝ) / 2 by ring]; ring

/-- With the Gaussian generator, `ellipticalPDFReal` coincides with
`TauCeti.Probability.multivariateGaussianPDFReal`. -/
theorem ellipticalPDFReal_gaussianEllipticalGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ellipticalPDFReal m S (gaussianEllipticalGen (Fintype.card ι)) x =
      TauCeti.Probability.multivariateGaussianPDFReal m S x := by
  rw [ellipticalPDFReal_apply, gaussianEllipticalGen_apply,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def m S) x]; ring

/-- For positive-definite `S`, `ellipticalMeasure` with the Gaussian generator equals
`multivariateGaussian m S`. -/
theorem ellipticalMeasure_gaussianEllipticalGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ellipticalMeasure m S (gaussianEllipticalGen (Fintype.card ι)) =
      multivariateGaussian m S := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m, ellipticalMeasure_def]
  congr 1; funext x
  rw [ellipticalPDF_apply, congrFun (TauCeti.Probability.multivariateGaussianPDF_def m S) x,
    ellipticalPDFReal_gaussianEllipticalGen]

/-- The Gaussian elliptical generator has unit variance factor `ellipticalVarFactor = 1`. -/
theorem ellipticalVarFactor_gaussianEllipticalGen {ι : Type*} [Fintype ι] [Nonempty ι] :
    ellipticalVarFactor ι (gaussianEllipticalGen (Fintype.card ι)) = 1 := by
  set d : ℕ := Fintype.card ι
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd2_pos : 0 < (d : ℝ) / 2 := by positivity
  rw [ellipticalVarFactor_eq_radial,
    show (fun r : ℝ ↦ r ^ ((d : ℝ) / 2) * gaussianEllipticalGen d r) =
      fun r ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (r ^ (((d : ℝ) / 2 + 1) - 1) * Real.exp (-r / 2)) from funext fun r ↦ by
      rw [gaussianEllipticalGen_apply, show (d : ℝ) / 2 + 1 - 1 = (d : ℝ) / 2 by ring]; ring,
    integral_const_mul, gaussian_radial_integral (by positivity),
    Real.Gamma_add_one hd2_pos.ne', Real.mul_rpow two_pos.le Real.pi_pos.le]
  have h2 : (2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 + 1) = 2 := by
    rw [← Real.rpow_add two_pos, show -(d : ℝ) / 2 + ((d : ℝ) / 2 + 1) = 1 by ring, Real.rpow_one]
  have hpi : Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add Real.pi_pos, show (d : ℝ) / 2 + (-(d : ℝ) / 2) = 0 by ring, Real.rpow_zero]
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hgam_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd2_pos).ne'
  calc (Real.pi ^ ((d : ℝ) / 2) / ((d : ℝ) * Real.Gamma ((d : ℝ) / 2))) *
        (((2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2)) *
          ((2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))))
      = ((Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2)) *
          ((2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 + 1))) *
        ((((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) /
          ((d : ℝ) * Real.Gamma ((d : ℝ) / 2))) := by ring
    _ = 2 * ((((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) /
          ((d : ℝ) * Real.Gamma ((d : ℝ) / 2))) := by rw [hpi, h2, one_mul]
    _ = 1 := by field_simp

/-- Radial density generator
`(Γ((ν + d) / 2) / Γ(ν / 2)) * (ν * π) ^ (-d / 2) * (1 + r / ν) ^ (-(ν + d) / 2)`
of the `d`-dimensional multivariate Student-`t` distribution with `ν` degrees of freedom. -/
def studentTEllipticalGen (d : ℕ) (ν : ℝ) (r : ℝ) : ℝ :=
  (Real.Gamma ((ν + (d : ℝ)) / 2) / Real.Gamma (ν / 2)) *
    (ν * Real.pi) ^ (-(d : ℝ) / 2) * (1 + r / ν) ^ (-(ν + (d : ℝ)) / 2)

/-- Unapplied definitional expansion of `studentTEllipticalGen`. -/
theorem studentTEllipticalGen_def (d : ℕ) (ν : ℝ) :
    studentTEllipticalGen d ν = fun r ↦
      (Real.Gamma ((ν + (d : ℝ)) / 2) / Real.Gamma (ν / 2)) *
        (ν * Real.pi) ^ (-(d : ℝ) / 2) * (1 + r / ν) ^ (-(ν + (d : ℝ)) / 2) := by rfl

/-- Pointwise evaluation of `studentTEllipticalGen`. -/
@[simp, grind =]
theorem studentTEllipticalGen_apply (d : ℕ) (ν : ℝ) (r : ℝ) :
    studentTEllipticalGen d ν r =
      (Real.Gamma ((ν + (d : ℝ)) / 2) / Real.Gamma (ν / 2)) *
        (ν * Real.pi) ^ (-(d : ℝ) / 2) * (1 + r / ν) ^ (-(ν + (d : ℝ)) / 2) := by rfl

private lemma image_const_mul_Ioi {ν : ℝ} (hν : 0 < ν) :
    (fun x : ℝ ↦ ν * x) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext r; simp only [Set.mem_image, Set.mem_Ioi]
  exact ⟨fun ⟨x, hx, hr⟩ ↦ hr ▸ mul_pos hν hx,
    fun hr ↦ ⟨r / ν, div_pos hr hν, mul_div_cancel₀ r hν.ne'⟩⟩

private lemma studentT_beta_jacobian {ν a s : ℝ} (hν : 0 < ν) {x : ℝ}
    (hx : x ∈ Set.Ioi (0 : ℝ)) :
    |ν| • ((ν * x) ^ (a - 1) * (1 + (ν * x) / ν) ^ (-s)) =
      ν ^ a * (x ^ (a - 1) * (1 + x) ^ (-(a + (s - a)))) := by
  have hx0 : 0 < x := hx
  rw [smul_eq_mul, abs_of_pos hν, Real.mul_rpow hν.le hx0.le, mul_div_cancel_left₀ x hν.ne']
  have hνpow : ν * ν ^ (a - 1) = ν ^ a := by
    nth_rw 1 [← Real.rpow_one ν]; rw [← Real.rpow_add hν]; congr 1; ring
  rw [show -s = -(a + (s - a)) by ring]
  linear_combination (x ^ (a - 1) * (1 + x) ^ (-(a + (s - a)))) * hνpow

private lemma integrableOn_rpow_mul_one_add_div_rpow_iff {ν a s : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ (a - 1) * (1 + r / ν) ^ (-s)) (Set.Ioi 0) ↔ a < s := by
  conv_lhs => rw [← image_const_mul_Ioi hν]
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul ν).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hν.ne' h),
    integrableOn_congr_fun (fun x hx ↦ studentT_beta_jacobian hν hx) measurableSet_Ioi]
  rw [IntegrableOn, integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hν a).ne'), ← IntegrableOn,
    TauCeti.integrableOn_rpow_mul_one_add_rpow_iff ha, sub_pos]

private lemma integral_rpow_mul_one_add_div_rpow {ν a s : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (has : a < s) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (a - 1) * (1 + r / ν) ^ (-s) =
      ν ^ a * (Real.Gamma a * Real.Gamma (s - a) / Real.Gamma s) := by
  conv_lhs => rw [← image_const_mul_Ioi hν]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul ν).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hν.ne' h),
    setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ studentT_beta_jacobian hν hx),
    integral_const_mul, TauCeti.integral_rpow_mul_one_add_rpow ha (sub_pos.mpr has),
    ProbabilityTheory.beta, show a + (s - a) = s by ring]

private lemma studentT_radial_fun (d : ℕ) (ν a : ℝ) :
    (fun r : ℝ ↦ r ^ (a - 1) * studentTEllipticalGen d ν r) =
      fun r ↦ ((Real.Gamma ((ν + (d : ℝ)) / 2) / Real.Gamma (ν / 2)) *
        (ν * Real.pi) ^ (-(d : ℝ) / 2)) *
        (r ^ (a - 1) * (1 + r / ν) ^ (-((ν + (d : ℝ)) / 2))) :=
  funext fun r ↦ by rw [studentTEllipticalGen_apply, neg_div 2 (ν + (d : ℝ))]; ring

/-- `studentTEllipticalGen d ν` is an elliptical density generator for `0 < d` and `2 < ν`. -/
theorem isEllipticalGenerator_studentTEllipticalGen {d : ℕ} (hd : 0 < d) {ν : ℝ} (hν : 2 < ν) :
    IsEllipticalGenerator d (studentTEllipticalGen d ν) := by
  have hν0 : 0 < ν := by linarith
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  set c : ℝ := (Real.Gamma ((ν + (d : ℝ)) / 2) / Real.Gamma (ν / 2)) *
    (ν * Real.pi) ^ (-(d : ℝ) / 2) with hc_def
  have hc_pos : 0 < c := mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [studentTEllipticalGen_def]
    exact measurable_const.mul
      ((continuous_const.add (continuous_id.div_const ν)).measurable.pow_const _)
  · intro r _; rw [studentTEllipticalGen_apply]
    exact mul_pos hc_pos (Real.rpow_pos_of_pos (by positivity) _)
  · rw [studentT_radial_fun, integral_const_mul,
      integral_rpow_mul_one_add_div_rpow hν0 (by positivity) (by linarith),
      show (ν + (d : ℝ)) / 2 - (d : ℝ) / 2 = ν / 2 by ring,
      Real.mul_rpow hν0.le Real.pi_pos.le, neg_div, Real.rpow_neg Real.pi_pos.le]
    have hν_canc : ν ^ (-((d : ℝ) / 2)) * ν ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hν0, neg_add_cancel, Real.rpow_zero]
    have hG1_ne : Real.Gamma ((ν + (d : ℝ)) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2_ne : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    calc (Real.Gamma ((ν + (d : ℝ)) / 2) / Real.Gamma (ν / 2)) *
          (ν ^ (-((d : ℝ) / 2)) * (Real.pi ^ ((d : ℝ) / 2))⁻¹) *
          (ν ^ ((d : ℝ) / 2) *
            (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (ν / 2) / Real.Gamma ((ν + (d : ℝ)) / 2)))
        = (ν ^ (-((d : ℝ) / 2)) * ν ^ ((d : ℝ) / 2)) *
            ((Real.Gamma ((ν + (d : ℝ)) / 2) / Real.Gamma (ν / 2)) *
              (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (ν / 2) /
                Real.Gamma ((ν + (d : ℝ)) / 2)) / Real.pi ^ ((d : ℝ) / 2)) := by ring
      _ = Real.Gamma ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2) := by
            rw [hν_canc, one_mul]; field_simp
  · rw [show (fun r : ℝ ↦ r ^ (((d : ℝ) - 1) / 2) * studentTEllipticalGen d ν r) =
      fun r ↦ r ^ (((d : ℝ) + 1) / 2 - 1) * studentTEllipticalGen d ν r from
        funext fun r ↦ by rw [show ((d : ℝ) + 1) / 2 - 1 = ((d : ℝ) - 1) / 2 by ring],
      studentT_radial_fun]
    exact ((integrableOn_rpow_mul_one_add_div_rpow_iff hν0 (by positivity)).mpr
      (by linarith)).const_mul c
  · rw [show (fun r : ℝ ↦ r ^ ((d : ℝ) / 2) * studentTEllipticalGen d ν r) =
      fun r ↦ r ^ (((d : ℝ) / 2 + 1) - 1) * studentTEllipticalGen d ν r from
        funext fun r ↦ by rw [add_sub_cancel_right],
      studentT_radial_fun]
    exact ((integrableOn_rpow_mul_one_add_div_rpow_iff hν0 (by positivity)).mpr
      (by linarith)).const_mul c

/-- For `2 < ν`, the multivariate Student-`t` generator has variance factor `ν / (ν - 2)`. -/
theorem ellipticalVarFactor_studentTEllipticalGen {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : ℝ} (hν : 2 < ν) :
    ellipticalVarFactor ι (studentTEllipticalGen (Fintype.card ι) ν) = ν / (ν - 2) := by
  set d : ℕ := Fintype.card ι
  have hν0 : 0 < ν := by linarith
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd2_pos : 0 < (d : ℝ) / 2 := by positivity
  have hν2_pos : 0 < (ν - 2) / 2 := by linarith
  rw [ellipticalVarFactor_eq_radial,
    show (fun r : ℝ ↦ r ^ ((d : ℝ) / 2) * studentTEllipticalGen d ν r) =
      fun r ↦ r ^ (((d : ℝ) / 2 + 1) - 1) * studentTEllipticalGen d ν r from
        funext fun r ↦ by rw [add_sub_cancel_right],
    studentT_radial_fun, integral_const_mul,
    integral_rpow_mul_one_add_div_rpow hν0 (by positivity) (by linarith),
    show (ν + (d : ℝ)) / 2 - ((d : ℝ) / 2 + 1) = (ν - 2) / 2 by ring,
    Real.Gamma_add_one hd2_pos.ne',
    show Real.Gamma (ν / 2) = ((ν - 2) / 2) * Real.Gamma ((ν - 2) / 2) by
      rw [show ν / 2 = (ν - 2) / 2 + 1 by ring, Real.Gamma_add_one hν2_pos.ne'],
    Real.mul_rpow hν0.le Real.pi_pos.le]
  have hν_pow : ν ^ (-(d : ℝ) / 2) * ν ^ ((d : ℝ) / 2 + 1) = ν := by
    rw [← Real.rpow_add hν0, show -(d : ℝ) / 2 + ((d : ℝ) / 2 + 1) = 1 by ring, Real.rpow_one]
  have hpi_pow : Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add Real.pi_pos, show (d : ℝ) / 2 + (-(d : ℝ) / 2) = 0 by ring,
      Real.rpow_zero]
  set Gsum := Real.Gamma ((ν + (d : ℝ)) / 2)
  set Gd := Real.Gamma ((d : ℝ) / 2)
  set Gν2 := Real.Gamma ((ν - 2) / 2)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hνsub_ne : ν - 2 ≠ 0 := sub_ne_zero.mpr hν.ne'
  have hG_sum_ne : Gsum ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG_d_ne : Gd ≠ 0 := (Real.Gamma_pos_of_pos hd2_pos).ne'
  have hG_ν2_ne : Gν2 ≠ 0 := (Real.Gamma_pos_of_pos hν2_pos).ne'
  have hstep1 : Gsum / (((ν - 2) / 2) * Gν2) *
      (ν ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2)) *
      (ν ^ ((d : ℝ) / 2 + 1) * (((d : ℝ) / 2) * Gd * Gν2 / Gsum)) =
      (ν ^ (-(d : ℝ) / 2) * ν ^ ((d : ℝ) / 2 + 1)) * Real.pi ^ (-(d : ℝ) / 2) *
        ((d : ℝ) * Gd / (ν - 2)) := by field_simp
  rw [hstep1, hν_pow]
  have hstep2 : (Real.pi ^ ((d : ℝ) / 2) / ((d : ℝ) * Gd)) *
      (ν * Real.pi ^ (-(d : ℝ) / 2) * ((d : ℝ) * Gd / (ν - 2))) =
      (Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2)) * (ν / (ν - 2)) := by field_simp
  rw [hstep2, hpi_pow, one_mul]

/-- **Sharpness at `ν = 2`**: for every `0 < d`, `studentTEllipticalGen d 2` fails
`IsEllipticalGenerator d` because its radial second moment diverges on `(0, ∞)`. -/
theorem not_isEllipticalGenerator_studentTEllipticalGen_two {d : ℕ} (hd : 0 < d) :
    ¬ IsEllipticalGenerator d (studentTEllipticalGen d 2) := by
  intro hg
  have hc_pos : 0 < (Real.Gamma ((2 + (d : ℝ)) / 2) / Real.Gamma (2 / 2)) *
      (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
    mul_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity))) (Real.rpow_pos_of_pos (by positivity) _)
  have h := hg.integrableOn_second_moment
  rw [show (fun r : ℝ ↦ r ^ ((d : ℝ) / 2) * studentTEllipticalGen d 2 r) =
      fun r ↦ r ^ (((d : ℝ) / 2 + 1) - 1) * studentTEllipticalGen d 2 r from
        funext fun r ↦ by rw [add_sub_cancel_right],
    studentT_radial_fun, IntegrableOn,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc_pos.ne'), ← IntegrableOn,
    integrableOn_rpow_mul_one_add_div_rpow_iff two_pos (by positivity)] at h
  linarith

end Examples

end ProbabilityTheory
