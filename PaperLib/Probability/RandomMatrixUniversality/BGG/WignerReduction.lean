module

public import PaperLib.Probability.Concentration.HansonWright.Decoupling
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Canonical Hermitian Coordinate Model, Product-Space Reduction, and Hanson--Wright Bounds

Under standard Lean axioms, canonical real/complex Hermitian coordinate model and reduction toolkit
for generalized Wigner matrices:

1. **Canonical complex Hermitian and real symmetric coordinate model**:
   `hermitianMatrixOfCoords` / `coordsOfHermitianMatrix` identify `Fin N × Fin N → ℝ` with
   complex Hermitian `N × N` matrices, while `upperToHermitianCoords` / `hermitianToUpperCoords`,
   `realSymMatrixOfUpper` / `realUpperCoordOfReal`, and `symMatrixOfUpper` / `realUpperCoord`
   restrict to upper-triangular real vectors `{ij : Fin N × Fin N // ij.1 ≤ ij.2}`. Pushing forward
   any real symmetric asymptotic Wigner ensemble `(Ω, P, H)` in any universe `u` yields a `Type 0`
   product probability space `Measure.pi ν` preserving `IsAsymptoticWignerMatrix`,
   `IsRealSymmetricEnsemble`, uniform moments, and expectations of continuous bounded spectral
   observables.
2. **Entrywise truncation and recentering**: `bggTruncR`, `truncCentered`, and `truncSymMatrix`
   truncate entries at scale `R = K / √N` and recenter them, producing bounded zero-mean
   independent entries with explicit Hoeffding sub-Gaussian parameter `R ^ 2`, `O(K^{-(k-2)} / N)`
   variance defect, and `O(N^2 K^{-k} + K^{-(k-1)})` spectral-observable coupling error.
3. **Complex linear, quadratic, and bilinear sub-Gaussian concentration**: combining Mathlib's
   sub-Gaussian Hoeffding inequality with `HansonWright.Decoupling` yields complex-valued linear,
   quadratic, and bilinear tail bounds ready for Schur leave-one-out resolvent analysis.

## Main declarations

* `ProbabilityTheory.hermitianMatrixOfCoords`, `ProbabilityTheory.coordsOfHermitianMatrix`,
  `ProbabilityTheory.upperToHermitianCoords`, `ProbabilityTheory.hermitianToUpperCoords`,
  `ProbabilityTheory.realSymMatrixOfUpper`, `ProbabilityTheory.realUpperCoordOfReal`.
* `ProbabilityTheory.symMatrixOfUpper`, `ProbabilityTheory.realUpperCoord`,
  `ProbabilityTheory.map_realUpperCoord_eq_pi`,
  `ProbabilityTheory.integral_eq_integral_pi_symMatrixOfUpper`,
  `ProbabilityTheory.isAsymptoticWignerMatrix_pi_symMatrixOfUpper`.
* `ProbabilityTheory.bggTruncR`, `ProbabilityTheory.truncCentered`,
  `ProbabilityTheory.truncSymMatrix`, `ProbabilityTheory.hasSubgaussianMGF_truncCentered`,
  `ProbabilityTheory.bgg_abs_int_truncR_le`,
  `ProbabilityTheory.var_sub_var_truncCentered_le`,
  `ProbabilityTheory.abs_integral_sub_truncSymMatrix_le`,
  `ProbabilityTheory.exists_bound_and_lipschitz_of_contDiff_hasCompactSupport`.
* `ProbabilityTheory.l2_opNorm_le_sqrt_sum_sq`,
  `ProbabilityTheory.measureReal_norm_sum_mul_ofReal_ge_le`,
  `ProbabilityTheory.measureReal_norm_complexQuadForm_sub_ge_le`,
  `ProbabilityTheory.measureReal_norm_complexQuadForm_sub_ge_le_of_ge`,
  `ProbabilityTheory.measureReal_norm_complexBilinForm_ge_le_of_ge`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Canonical real/complex Hermitian coordinate model -/

section HermitianCoords

/-- Canonical complex Hermitian `N × N` matrix reconstructed from real coordinates
`x : Fin N × Fin N → ℝ`, using `x (i, j)` for the real part (`i ≤ j`) and `x (j, i)` for the
imaginary part (`i < j`). -/
def hermitianMatrixOfCoords {N : ℕ} (x : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (x (i, i) : ℂ)
    else if i < j then (x (i, j) : ℂ) + (x (j, i) : ℂ) * Complex.I
    else (x (j, i) : ℂ) - (x (i, j) : ℂ) * Complex.I

/-- Definitional expansion of `ProbabilityTheory.hermitianMatrixOfCoords`. -/
theorem hermitianMatrixOfCoords_def {N : ℕ} (x : Fin N × Fin N → ℝ) :
    hermitianMatrixOfCoords x = Matrix.of fun i j ↦
      if i = j then (x (i, i) : ℂ)
      else if i < j then (x (i, j) : ℂ) + (x (j, i) : ℂ) * Complex.I
      else (x (j, i) : ℂ) - (x (i, j) : ℂ) * Complex.I := (rfl)

@[simp] theorem hermitianMatrixOfCoords_zero {N : ℕ} :
    hermitianMatrixOfCoords (0 : Fin N × Fin N → ℝ) = 0 := by
  ext i j; simp [hermitianMatrixOfCoords_def]

@[simp, grind =] theorem hermitianMatrixOfCoords_apply_self {N : ℕ} (x : Fin N × Fin N → ℝ)
    (i : Fin N) : hermitianMatrixOfCoords x i i = (x (i, i) : ℂ) := by
  simp [hermitianMatrixOfCoords_def]

@[simp, grind =] theorem hermitianMatrixOfCoords_apply_of_lt {N : ℕ} (x : Fin N × Fin N → ℝ)
    {i j : Fin N} (hij : i < j) :
    hermitianMatrixOfCoords x i j = (x (i, j) : ℂ) + (x (j, i) : ℂ) * Complex.I := by
  simp [hermitianMatrixOfCoords_def, hij.ne, hij]

@[simp, grind =] theorem hermitianMatrixOfCoords_apply_of_gt {N : ℕ} (x : Fin N × Fin N → ℝ)
    {i j : Fin N} (hji : j < i) :
    hermitianMatrixOfCoords x i j = (x (j, i) : ℂ) - (x (i, j) : ℂ) * Complex.I := by
  simp [hermitianMatrixOfCoords_def, hji.ne', not_lt.mpr hji.le]

theorem hermitianMatrixOfCoords_apply_re_of_le {N : ℕ} (x : Fin N × Fin N → ℝ) {i j : Fin N}
    (hij : i ≤ j) : (hermitianMatrixOfCoords x i j).re = x (i, j) := by
  rcases eq_or_lt_of_le hij with rfl | hlt <;> simp [*]

theorem hermitianMatrixOfCoords_apply_im_of_le {N : ℕ} (x : Fin N × Fin N → ℝ) {i j : Fin N}
    (hij : i ≤ j) : (hermitianMatrixOfCoords x i j).im = if i = j then 0 else x (j, i) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp
  · simp [hlt, hlt.ne]

theorem norm_sq_hermitianMatrixOfCoords_of_lt {N : ℕ} (x : Fin N × Fin N → ℝ) {i j : Fin N}
    (hij : i < j) : ‖hermitianMatrixOfCoords x i j‖ ^ 2 = x (i, j) ^ 2 + x (j, i) ^ 2 := by
  rw [hermitianMatrixOfCoords_apply_of_lt x hij, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [pow_two]

theorem norm_sq_hermitianMatrixOfCoords_of_gt {N : ℕ} (x : Fin N × Fin N → ℝ) {i j : Fin N}
    (hji : j < i) : ‖hermitianMatrixOfCoords x i j‖ ^ 2 = x (j, i) ^ 2 + x (i, j) ^ 2 := by
  rw [hermitianMatrixOfCoords_apply_of_gt x hji, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [pow_two]

/-- Every matrix constructed by `hermitianMatrixOfCoords` is Hermitian. -/
theorem isHermitian_hermitianMatrixOfCoords {N : ℕ} (x : Fin N × Fin N → ℝ) :
    (hermitianMatrixOfCoords x).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply]
  rcases lt_trichotomy i j with hij | rfl | hji <;> simp [*, sub_eq_add_neg]

/-- `hermitianMatrixOfCoords` is additive. -/
theorem hermitianMatrixOfCoords_add {N : ℕ} (x y : Fin N × Fin N → ℝ) :
    hermitianMatrixOfCoords (x + y) = hermitianMatrixOfCoords x + hermitianMatrixOfCoords y := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji <;> simp [*] <;> ring

/-- `hermitianMatrixOfCoords` commutes with real scalar multiplication. -/
theorem hermitianMatrixOfCoords_smul {N : ℕ} (r : ℝ) (x : Fin N × Fin N → ℝ) :
    hermitianMatrixOfCoords (r • x) = (r : ℂ) • hermitianMatrixOfCoords x := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji <;> simp [*] <;> ring

/-- Entrywise continuity of `hermitianMatrixOfCoords`. -/
@[fun_prop] theorem continuous_hermitianMatrixOfCoords_apply {N : ℕ} (i j : Fin N) :
    Continuous fun x : Fin N × Fin N → ℝ ↦ hermitianMatrixOfCoords x i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [hermitianMatrixOfCoords_apply_of_lt _ hij]; fun_prop
  · simp_rw [hermitianMatrixOfCoords_apply_self]; fun_prop
  · simp_rw [hermitianMatrixOfCoords_apply_of_gt _ hji]; fun_prop

/-- Continuity of `hermitianMatrixOfCoords` into `Matrix (Fin N) (Fin N) ℂ`. -/
@[fun_prop] theorem continuous_hermitianMatrixOfCoords (N : ℕ) :
    Continuous (hermitianMatrixOfCoords (N := N)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_hermitianMatrixOfCoords_apply i j

/-- Continuity of `hermitianMatrixOfCoords` into the Hermitian matrix subtype. -/
@[fun_prop] theorem continuous_hermitianMatrixOfCoords_hermitian (N : ℕ) :
    Continuous fun x : Fin N × Fin N → ℝ ↦
      (⟨hermitianMatrixOfCoords x, isHermitian_hermitianMatrixOfCoords x⟩ :
        {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian}) :=
  (continuous_hermitianMatrixOfCoords N).subtype_mk _

/-- Entrywise measurability of `hermitianMatrixOfCoords`. -/
theorem measurable_hermitianMatrixOfCoords_apply {N : ℕ} (i j : Fin N) :
    Measurable fun x : Fin N × Fin N → ℝ ↦ hermitianMatrixOfCoords x i j :=
  (continuous_hermitianMatrixOfCoords_apply i j).measurable

/-- Extract canonical real coordinates `Fin N × Fin N → ℝ` from a complex matrix:
`(A p.1 p.2).re` for `p.1 ≤ p.2` and `(A p.2 p.1).im` for `p.2 < p.1`. -/
def coordsOfHermitianMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) : ℝ :=
  if p.1 ≤ p.2 then (A p.1 p.2).re else (A p.2 p.1).im

/-- Definitional expansion of `ProbabilityTheory.coordsOfHermitianMatrix`. -/
theorem coordsOfHermitianMatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) :
    coordsOfHermitianMatrix A p = if p.1 ≤ p.2 then (A p.1 p.2).re else (A p.2 p.1).im := (rfl)

@[simp, grind =] theorem coordsOfHermitianMatrix_of_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {p : Fin N × Fin N} (h : p.1 ≤ p.2) : coordsOfHermitianMatrix A p = (A p.1 p.2).re := by
  simp [coordsOfHermitianMatrix_def, h]

@[simp, grind =] theorem coordsOfHermitianMatrix_of_gt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {p : Fin N × Fin N} (h : p.2 < p.1) : coordsOfHermitianMatrix A p = (A p.2 p.1).im := by
  simp [coordsOfHermitianMatrix_def, not_le.mpr h]

/-- Left-inverse reconstruction for Hermitian complex matrices. -/
theorem hermitianMatrixOfCoords_coordsOfHermitianMatrix {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) : hermitianMatrixOfCoords (coordsOfHermitianMatrix A) = A := by
  ext i j; rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [hermitianMatrixOfCoords_apply_of_lt _ hlt, coordsOfHermitianMatrix_of_le _ hlt.le,
      coordsOfHermitianMatrix_of_gt _ hlt, Complex.re_add_im]
  · rw [hermitianMatrixOfCoords_apply_self, coordsOfHermitianMatrix_of_le _ le_rfl]
    have him : (A i i).im = 0 := by
      have hc := congr_fun (congr_fun hA.eq i) i
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, Complex.ext_iff]
        at hc
      linarith
    exact Complex.ext rfl (by simp [him])
  · rw [hermitianMatrixOfCoords_apply_of_gt _ hgt, coordsOfHermitianMatrix_of_le _ hgt.le,
      coordsOfHermitianMatrix_of_gt _ hgt]
    have hc := congr_fun (congr_fun hA.eq i) j
    have hre : (A j i).re = (A i j).re := by
      simpa [Matrix.conjTranspose_apply] using congr_arg Complex.re hc
    have him : -(A j i).im = (A i j).im := by
      simpa [Matrix.conjTranspose_apply] using congr_arg Complex.im hc
    exact Complex.ext (by simp [hre]) (by simp [him])

/-- Right-inverse coordinate extraction on `hermitianMatrixOfCoords`. -/
theorem coordsOfHermitianMatrix_hermitianMatrixOfCoords {N : ℕ} (x : Fin N × Fin N → ℝ) :
    coordsOfHermitianMatrix (hermitianMatrixOfCoords x) = x := by
  ext p; by_cases h : p.1 ≤ p.2
  · rw [coordsOfHermitianMatrix_of_le _ h, hermitianMatrixOfCoords_apply_re_of_le x h]
  · have hlt : p.2 < p.1 := lt_of_not_ge h
    rw [coordsOfHermitianMatrix_of_gt _ hlt, hermitianMatrixOfCoords_apply_im_of_le x hlt.le]
    simp [hlt.ne]

/-- Measurability of extracting a coordinate `coordsOfHermitianMatrix (H ω) p`. -/
theorem measurable_coordsOfHermitianMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (p : Fin N × Fin N) : Measurable fun ω ↦ coordsOfHermitianMatrix (H ω) p := by
  by_cases h : p.1 ≤ p.2
  · simp_rw [coordsOfHermitianMatrix_of_le _ h]
    exact Complex.continuous_re.measurable.comp (hH _ _)
  · simp_rw [coordsOfHermitianMatrix_of_gt _ (lt_of_not_ge h)]
    exact Complex.continuous_im.measurable.comp (hH _ _)

end HermitianCoords

section UpperTri

/-- Embed upper-triangular real coordinates `{ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ` into
full Hermitian coordinates `Fin N × Fin N → ℝ` by zero-padding the strict lower triangle. -/
def upperToHermitianCoords {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    Fin N × Fin N → ℝ := fun p ↦ if h : p.1 ≤ p.2 then x ⟨p, h⟩ else 0

/-- Definitional expansion of `ProbabilityTheory.upperToHermitianCoords`. -/
theorem upperToHermitianCoords_def {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    upperToHermitianCoords x = fun p ↦ if h : p.1 ≤ p.2 then x ⟨p, h⟩ else 0 := (rfl)

@[simp] theorem upperToHermitianCoords_of_le {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)
    {p : Fin N × Fin N} (h : p.1 ≤ p.2) : upperToHermitianCoords x p = x ⟨p, h⟩ := by
  simp [upperToHermitianCoords_def, h]

@[simp] theorem upperToHermitianCoords_of_gt {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)
    {p : Fin N × Fin N} (h : p.2 < p.1) : upperToHermitianCoords x p = 0 := by
  simp [upperToHermitianCoords_def, not_le.mpr h]

/-- `upperToHermitianCoords` is additive. -/
theorem upperToHermitianCoords_add {N : ℕ} (x y : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    upperToHermitianCoords (x + y) = upperToHermitianCoords x + upperToHermitianCoords y := by
  ext p; by_cases h : p.1 ≤ p.2 <;> simp [upperToHermitianCoords_def, h]

/-- `upperToHermitianCoords` commutes with scalar multiplication. -/
theorem upperToHermitianCoords_smul {N : ℕ} (r : ℝ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    upperToHermitianCoords (r • x) = r • upperToHermitianCoords x := by
  ext p; by_cases h : p.1 ≤ p.2 <;> simp [upperToHermitianCoords_def, h]

/-- Continuity of `upperToHermitianCoords`. -/
@[fun_prop] theorem continuous_upperToHermitianCoords (N : ℕ) :
    Continuous (upperToHermitianCoords (N := N)) :=
  continuous_pi fun p ↦ by
    by_cases h : p.1 ≤ p.2
    · simp_rw [upperToHermitianCoords_of_le _ h]
      exact continuous_apply (⟨p, h⟩ : {ij : Fin N × Fin N // ij.1 ≤ ij.2})
    · simp_rw [upperToHermitianCoords_of_gt _ (lt_of_not_ge h)]; exact continuous_const

/-- Restrict full Hermitian coordinates `Fin N × Fin N → ℝ` to upper-triangular indices. -/
def hermitianToUpperCoords {N : ℕ} (x : Fin N × Fin N → ℝ) :
    {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ := fun p ↦ x p.val

/-- Definitional expansion of `ProbabilityTheory.hermitianToUpperCoords`. -/
theorem hermitianToUpperCoords_def {N : ℕ} (x : Fin N × Fin N → ℝ) :
    hermitianToUpperCoords x = fun p ↦ x p.val := (rfl)

@[simp] theorem hermitianToUpperCoords_upperToHermitianCoords {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    hermitianToUpperCoords (upperToHermitianCoords x) = x := by
  ext p; simp [hermitianToUpperCoords_def, p.property]

/-- Canonical real symmetric `N × N` matrix built from upper-triangular real coordinates. -/
def realSymMatrixOfUpper {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (hermitianMatrixOfCoords (upperToHermitianCoords x)).map Complex.re

/-- Definitional expansion of `ProbabilityTheory.realSymMatrixOfUpper`. -/
theorem realSymMatrixOfUpper_def {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    realSymMatrixOfUpper x = Matrix.of fun i j ↦
      if h : i ≤ j then x ⟨(i, j), h⟩ else x ⟨(j, i), le_of_not_ge h⟩ := by
  ext i j; rw [realSymMatrixOfUpper, Matrix.map_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hermitianMatrixOfCoords_apply_of_lt _ hij, hij.le]
  · simp [hermitianMatrixOfCoords_apply_self]
  · simp [hermitianMatrixOfCoords_apply_of_gt _ hji, not_le.mpr hji, hji.le]

@[simp, grind =] theorem realSymMatrixOfUpper_apply_of_le {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) {i j : Fin N} (hij : i ≤ j) :
    realSymMatrixOfUpper x i j = x ⟨(i, j), hij⟩ := by simp [realSymMatrixOfUpper_def, hij]

@[simp, grind =] theorem realSymMatrixOfUpper_apply_of_gt {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) {i j : Fin N} (hji : j < i) :
    realSymMatrixOfUpper x i j = x ⟨(j, i), hji.le⟩ := by
  simp [realSymMatrixOfUpper_def, not_le.mpr hji]

/-- Every matrix constructed by `realSymMatrixOfUpper` is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_realSymMatrixOfUpper {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) : (realSymMatrixOfUpper x).IsHermitian := by
  ext i j
  have hc := congr_fun (congr_fun (isHermitian_hermitianMatrixOfCoords
    (upperToHermitianCoords x)).eq i) j
  simpa [realSymMatrixOfUpper, Matrix.conjTranspose_apply, star_trivial] using
    congr_arg Complex.re hc

/-- `realSymMatrixOfUpper` is additive. -/
theorem realSymMatrixOfUpper_add {N : ℕ} (x y : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    realSymMatrixOfUpper (x + y) = realSymMatrixOfUpper x + realSymMatrixOfUpper y := by
  ext i j; simp [realSymMatrixOfUpper, upperToHermitianCoords_add, hermitianMatrixOfCoords_add]

/-- `realSymMatrixOfUpper` commutes with scalar multiplication. -/
theorem realSymMatrixOfUpper_smul {N : ℕ} (r : ℝ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    realSymMatrixOfUpper (r • x) = r • realSymMatrixOfUpper x := by
  ext i j; simp [realSymMatrixOfUpper, upperToHermitianCoords_smul, hermitianMatrixOfCoords_smul]

/-- Continuity of `realSymMatrixOfUpper` into `Matrix (Fin N) (Fin N) ℝ`. -/
@[fun_prop] theorem continuous_realSymMatrixOfUpper (N : ℕ) :
    Continuous (realSymMatrixOfUpper (N := N)) := by
  change Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
    fun i j ↦ (hermitianMatrixOfCoords (upperToHermitianCoords x) i j).re
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ Complex.continuous_re.comp
    ((continuous_hermitianMatrixOfCoords_apply i j).comp (continuous_upperToHermitianCoords N))

/-- Extract the upper-triangular entries of a real `N × N` matrix. -/
def realUpperCoordOfReal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ :=
  hermitianToUpperCoords (coordsOfHermitianMatrix (A.map Complex.ofReal))

/-- Definitional expansion of `ProbabilityTheory.realUpperCoordOfReal`. -/
theorem realUpperCoordOfReal_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    realUpperCoordOfReal A = fun p ↦ A p.val.1 p.val.2 := by
  ext p; simp [realUpperCoordOfReal, hermitianToUpperCoords_def, p.property]

/-- `realUpperCoordOfReal` is a left inverse of `realSymMatrixOfUpper`. -/
@[simp] theorem realUpperCoordOfReal_realSymMatrixOfUpper {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    realUpperCoordOfReal (realSymMatrixOfUpper x) = x := by
  ext p; rw [realUpperCoordOfReal_def]; exact realSymMatrixOfUpper_apply_of_le _ p.property

/-- `realSymMatrixOfUpper` is a left inverse of `realUpperCoordOfReal` on symmetric matrices. -/
theorem realSymMatrixOfUpper_realUpperCoordOfReal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) : realSymMatrixOfUpper (realUpperCoordOfReal A) = A := by
  ext i j; rcases le_total i j with hij | hji
  · rw [realSymMatrixOfUpper_apply_of_le _ hij, realUpperCoordOfReal_def]
  · rcases eq_or_lt_of_le hji with rfl | hlt
    · rw [realSymMatrixOfUpper_apply_of_le _ le_rfl, realUpperCoordOfReal_def]
    · rw [realSymMatrixOfUpper_apply_of_gt _ hlt, realUpperCoordOfReal_def]
      simpa [Matrix.conjTranspose_apply, star_trivial] using congr_fun (congr_fun hA.eq i) j

/-- Exact trace of the product of two real symmetric matrices in upper-triangular coordinates. -/
theorem trace_mul_realSymMatrixOfUpper {N : ℕ}
    (a b : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    (realSymMatrixOfUpper a * realSymMatrixOfUpper b).trace =
      (∑ i : Fin N, a ⟨(i, i), le_rfl⟩ * b ⟨(i, i), le_rfl⟩) +
      2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, a ⟨p.val, p.property.le⟩ * b ⟨p.val,
          p.property.le⟩ := by
  let f : Fin N × Fin N → ℝ := fun p ↦
    realSymMatrixOfUpper a p.1 p.2 * realSymMatrixOfUpper b p.2 p.1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [← Fintype.sum_prod_type (f := f)]
  let D := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 = p.2)
  let U := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2)
  let L := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.2 < p.1)
  have hpart : (Finset.univ : Finset (Fin N × Fin N)) = D ∪ (U ∪ L) := by
    ext ⟨i, j⟩
    rcases lt_trichotomy i j with h | rfl | h
    · simp [D, U, L, h, h.ne]
    · simp [D, U, L]
    · simp [D, U, L, h, h.ne']
  have hd1 : Disjoint D (U ∪ L) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_filter.mpr fun p _ heq hlt ↦ ne_of_lt hlt heq,
     Finset.disjoint_filter.mpr fun p _ heq hgt ↦ ne_of_gt hgt heq⟩
  have hd2 : Disjoint U L := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hdiag : ∑ p ∈ D, f p = ∑ i : Fin N, a ⟨(i, i), le_rfl⟩ * b ⟨(i, i), le_rfl⟩ := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 h ↦ ?_) (fun i _ ↦ ⟨(i, i), by simp [D], rfl⟩)
      (fun ⟨i, j⟩ h ↦ ?_)
    · have hij1 : i₁ = j₁ := (Finset.mem_filter.mp h1).2
      have hij2 : i₂ = j₂ := (Finset.mem_filter.mp h2).2
      subst hij1; subst hij2; cases h; rfl
    · have hij : i = j := (Finset.mem_filter.mp h).2; subst hij; simp [f]
  have hupper : ∑ p ∈ U, f p =
      ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, a ⟨p.val, p.property.le⟩ * b ⟨p.val,
          p.property.le⟩ := by
    rw [← Finset.sum_coe_sort]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp [U])) _ _ fun p ↦ ?_
    have hlt : p.val.1 < p.val.2 := (Finset.mem_filter.mp p.property).2
    simp [f, realSymMatrixOfUpper_apply_of_le _ hlt.le, realSymMatrixOfUpper_apply_of_gt _ hlt]
  have hlower : ∑ p ∈ L, f p = ∑ p ∈ U, f p := by
    refine Finset.sum_bij (fun p _ ↦ Prod.swap p)
      (fun ⟨i, j⟩ h ↦ by simpa [U] using (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ⟨i, j⟩ h ↦ ⟨(j, i), by simpa [L] using (Finset.mem_filter.mp h).2, rfl⟩)
      (fun ⟨i, j⟩ h ↦ ?_)
    have hgt : j < i := (Finset.mem_filter.mp h).2
    simp [f, realSymMatrixOfUpper_apply_of_le _ hgt.le, realSymMatrixOfUpper_apply_of_gt _ hgt]
  rw [hdiag, hlower, hupper]; ring

/-- Build a real symmetric `N × N` complex matrix from its upper-triangular real coordinates. -/
def symMatrixOfUpper {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    Matrix (Fin N) (Fin N) ℂ := hermitianMatrixOfCoords (upperToHermitianCoords x)

/-- Casting `realSymMatrixOfUpper x` to `ℂ` yields `symMatrixOfUpper x`. -/
theorem map_ofReal_realSymMatrixOfUpper {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    (realSymMatrixOfUpper x).map Complex.ofReal = symMatrixOfUpper x := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · simp [symMatrixOfUpper, hij, hij.le]
  · simp [symMatrixOfUpper]
  · simp [symMatrixOfUpper, hji, hji.le]

/-- Definitional expansion of `ProbabilityTheory.symMatrixOfUpper`. -/
theorem symMatrixOfUpper_def {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    symMatrixOfUpper x = Matrix.of fun i j ↦
      if h : i ≤ j then (x ⟨(i, j), h⟩ : ℂ) else (x ⟨(j, i), le_of_not_ge h⟩ : ℂ) := by
  rw [← map_ofReal_realSymMatrixOfUpper]; ext i j
  rw [Matrix.map_apply, realSymMatrixOfUpper_def, Matrix.of_apply, Matrix.of_apply]
  split_ifs <;> rfl

@[simp, grind =] theorem symMatrixOfUpper_apply_of_le {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) {i j : Fin N} (hij : i ≤ j) :
    symMatrixOfUpper x i j = (x ⟨(i, j), hij⟩ : ℂ) := by simp [symMatrixOfUpper_def, hij]

@[simp, grind =] theorem symMatrixOfUpper_apply_of_gt {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) {i j : Fin N} (hji : j < i) :
    symMatrixOfUpper x i j = (x ⟨(j, i), hji.le⟩ : ℂ) := by
  simp [symMatrixOfUpper_def, not_le.mpr hji]

/-- Every matrix constructed by `symMatrixOfUpper` is Hermitian. -/
theorem isHermitian_symMatrixOfUpper {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    (symMatrixOfUpper x).IsHermitian :=
  isHermitian_hermitianMatrixOfCoords (upperToHermitianCoords x)

/-- Every matrix constructed by `symMatrixOfUpper` has vanishing imaginary parts. -/
theorem isRealSymmetricEnsemble_symMatrixOfUpper (N : ℕ) :
    IsRealSymmetricEnsemble (symMatrixOfUpper (N := N)) :=
  (isRealSymmetricEnsemble_def _).mpr fun x i j ↦ by
    rw [symMatrixOfUpper_def, Matrix.of_apply]; split_ifs <;> simp

/-- Entrywise continuity of `symMatrixOfUpper`. -/
@[fun_prop] theorem continuous_symMatrixOfUpper_apply {N : ℕ} (i j : Fin N) :
    Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ symMatrixOfUpper x i j :=
  (continuous_hermitianMatrixOfCoords_apply i j).comp (continuous_upperToHermitianCoords N)

/-- Continuity of `symMatrixOfUpper` into `Matrix (Fin N) (Fin N) ℂ`. -/
@[fun_prop] theorem continuous_symMatrixOfUpper (N : ℕ) : Continuous (symMatrixOfUpper (N := N)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_symMatrixOfUpper_apply i j

/-- Continuity of `symMatrixOfUpper` into the Hermitian matrix subtype. -/
@[fun_prop] theorem continuous_symMatrixOfUpper_hermitian (N : ℕ) :
    Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      (⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ :
        {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian}) :=
  (continuous_symMatrixOfUpper N).subtype_mk _

/-- Extract the real parts of the upper-triangular entries of an `N × N` complex matrix. -/
def realUpperCoord {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ :=
  hermitianToUpperCoords (coordsOfHermitianMatrix A)

/-- Definitional expansion of `ProbabilityTheory.realUpperCoord`. -/
theorem realUpperCoord_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    realUpperCoord A = fun p ↦ (A p.val.1 p.val.2).re := by
  ext p; simp [realUpperCoord, hermitianToUpperCoords_def, p.property]

/-- Reconstruction of a real symmetric Hermitian matrix from its upper-triangular real entries. -/
theorem symMatrixOfUpper_realUpperCoord {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hR : ∀ i j, (A i j).im = 0) :
    symMatrixOfUpper (realUpperCoord A) = A := by
  have hcoord : upperToHermitianCoords (realUpperCoord A) = coordsOfHermitianMatrix A := by
    ext p; by_cases h : p.1 ≤ p.2
    · simp [realUpperCoord_def, h]
    · have hlt : p.2 < p.1 := lt_of_not_ge h; simp [hlt, hR p.2 p.1]
  rw [symMatrixOfUpper, hcoord]
  exact hermitianMatrixOfCoords_coordsOfHermitianMatrix hA

end UpperTri

/-! ### 2. Product-space pushforward removing the ambient universe `u` -/

section ProductPushforward

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}

/-- Pushing forward independent upper-triangular real entries yields the product measure
`Measure.pi (fun p ↦ P.map (fun ω ↦ (H ω p.1.1 p.1.2).re))`. -/
theorem map_realUpperCoord_eq_pi {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) :
    P.map (fun ω ↦ realUpperCoord (H ω)) =
      Measure.pi fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
        P.map fun ω ↦ (H ω p.val.1 p.val.2).re := by
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
    ⟨_, _, _, _, hmeas, hindep, _, _, _, _, _⟩
  have hindep_re :
      iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤
          ij.2} ↦ fun ω ↦ (H ω p.val.1 p.val.2).re) P :=
    hindep.comp (fun _ z ↦ z.re) (fun _ ↦ Complex.continuous_re.measurable)
  simpa only [realUpperCoord_def, Function.comp_def] using
    (iIndepFun_iff_map_fun_eq_pi_map (fun (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) ↦
      (Complex.continuous_re.measurable.comp (hmeas p.val.1 p.val.2)).aemeasurable)).mp hindep_re

/-- Spectral expectations of a real symmetric asymptotic Wigner matrix equal the corresponding
product-measure expectations of `symMatrixOfUpper` in `Type 0`. -/
theorem integral_eq_integral_pi_symMatrixOfUpper {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hR : IsRealSymmetricEnsemble H)
    {F : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} → ℝ} (hF : Continuous F) :
    ∫ ω, F ⟨H ω, hW.isHermitian ω⟩ ∂P =
      ∫ x, F ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ ∂(Measure.pi
        fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ P.map fun ω ↦ (H ω p.val.1 p.val.2).re) := by
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
    ⟨_, _, _, hherm, hmeas, _, _, _, _, _, _⟩
  have hcoord_meas : Measurable fun ω ↦ realUpperCoord (H ω) := by
    simp only [realUpperCoord_def]
    exact Measurable.of_eval fun p ↦ Complex.continuous_re.measurable.comp (hmeas p.val.1 p.val.2)
  have hcomp_meas : Measurable fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      F ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ :=
    (hF.comp (continuous_symMatrixOfUpper_hermitian N)).measurable
  rw [← map_realUpperCoord_eq_pi hW, integral_map hcoord_meas.aemeasurable
    hcomp_meas.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have heq : symMatrixOfUpper (realUpperCoord (H ω)) = H ω :=
    symMatrixOfUpper_realUpperCoord (hherm ω) fun i j ↦
      (isRealSymmetricEnsemble_def _).mp hR ω i j
  exact congrArg F (Subtype.ext heq.symm)

/-- Entrywise coordinate pushforward preserves `IsAsymptoticWignerMatrix` on `Measure.pi ν`. -/
theorem isAsymptoticWignerMatrix_pi_symMatrixOfUpper {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hR : IsRealSymmetricEnsemble H) :
    IsAsymptoticWignerMatrix (symMatrixOfUpper (N := N))
      (Measure.pi fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
        P.map fun ω ↦ (H ω p.val.1 p.val.2).re) c₁ c₂ c₃ := by
  set ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ :=
    fun p ↦ P.map fun ω ↦ (H ω p.val.1 p.val.2).re
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
    ⟨hc₁, hc₂, hc₃, hherm, hmeas, _, hlp, hmean, hrow, hlo, hhi⟩
  have hcoord_meas : Measurable fun ω ↦ realUpperCoord (H ω) := by
    simp only [realUpperCoord_def]
    exact Measurable.of_eval fun p ↦ Complex.continuous_re.measurable.comp (hmeas p.val.1 p.val.2)
  have hmp : MeasurePreserving (fun ω ↦ realUpperCoord (H ω)) P (Measure.pi ν) :=
    ⟨hcoord_meas, map_realUpperCoord_eq_pi hW⟩
  have hrec (ω : Ω) : symMatrixOfUpper (realUpperCoord (H ω)) = H ω :=
    symMatrixOfUpper_realUpperCoord (hherm ω) fun i j ↦
      (isRealSymmetricEnsemble_def _).mp hR ω i j
  have hnorm_eq (i j : Fin N) :
      ∫ x, ‖symMatrixOfUpper x i j‖ ^ 2 ∂(Measure.pi ν) = ∫ ω, ‖H ω i j‖ ^ 2 ∂P := by
    rw [← hmp.map_eq, integral_map (f := fun x ↦ ‖symMatrixOfUpper x i j‖ ^ 2)
      hcoord_meas.aemeasurable
      ((continuous_symMatrixOfUpper_apply i j).norm.pow 2).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hrec ω])
  refine (isAsymptoticWignerMatrix_def _ _ _ _ _).mpr ⟨hc₁, hc₂, hc₃,
    isHermitian_symMatrixOfUpper,
    fun i j ↦ (continuous_symMatrixOfUpper_apply i j).measurable, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpi := iIndepFun_pi (μ := ν) (X := fun _ (t : ℝ) ↦ (t : ℂ))
      (fun _ ↦ Complex.continuous_ofReal.measurable.aemeasurable)
    exact hpi.congr fun p ↦ .of_forall fun x ↦ (symMatrixOfUpper_apply_of_le x p.property).symm
  · intro i j
    have hcomp : MemLp ((fun x ↦ symMatrixOfUpper x i j) ∘ fun ω ↦ realUpperCoord (H ω)) 2 P := by
      simpa only [Function.comp_def, hrec] using hlp i j
    have hmap := (memLp_map_measure_iff
      (continuous_symMatrixOfUpper_apply i j).measurable.aestronglyMeasurable
      hcoord_meas.aemeasurable).mpr hcomp
    rwa [hmp.map_eq] at hmap
  · intro i j
    rw [← hmp.map_eq, integral_map hcoord_meas.aemeasurable
      (continuous_symMatrixOfUpper_apply i j).measurable.aestronglyMeasurable]
    simpa only [hrec] using hmean i j
  · intro i; simp_rw [hnorm_eq i _]; exact hrow i
  · intro i j hij; rw [hnorm_eq i j]; exact hlo i j hij
  · intro i j; rw [hnorm_eq i j]; exact hhi i j

/-- Each marginal `ν p` of the pushed-forward ensemble has mean zero and the same `L^q` moments as
`H` on `P`. -/
theorem marginal_moments_of_wigner {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hR : IsRealSymmetricEnsemble H)
    (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
    let νp := P.map fun ω ↦ (H ω p.val.1 p.val.2).re
    IsProbabilityMeasure νp ∧
    (∫ y, y ∂νp = 0) ∧
    (∫ y, y ^ 2 ∂νp = ∫ ω, ‖H ω p.val.1 p.val.2‖ ^ 2 ∂P) ∧
    (∀ q : ℕ, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω p.val.1 p.val.2) q P →
      MemLp (fun y : ℝ ↦ Real.sqrt N * y) q νp ∧
      ∫ y, |Real.sqrt N * y| ^ q ∂νp =
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω p.val.1 p.val.2‖ ^ q ∂P) := by
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
    ⟨_, _, _, _, hmeas, _, hlp2, hmean, _, _, _⟩
  have hmp : Measurable fun ω ↦ (H ω p.val.1 p.val.2).re :=
    Complex.continuous_re.measurable.comp (hmeas p.val.1 p.val.2)
  have hre (ω : Ω) : ((H ω p.val.1 p.val.2).re : ℂ) = H ω p.val.1 p.val.2 :=
    Complex.ext rfl (by simp [(isRealSymmetricEnsemble_def _).mp hR ω p.val.1 p.val.2])
  have hnorm (ω : Ω) : ‖H ω p.val.1 p.val.2‖ = |(H ω p.val.1 p.val.2).re| := by
    conv_lhs => rw [← hre ω]
    rw [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨inferInstance, ?_, ?_, fun q hq ↦ ?_⟩
  · rw [integral_map (f := fun y : ℝ ↦ y) hmp.aemeasurable aestronglyMeasurable_id]
    have h0 := congr_arg Complex.re (hmean p.val.1 p.val.2)
    have hre_int : (∫ ω, H ω p.val.1 p.val.2 ∂P).re = ∫ ω, (H ω p.val.1 p.val.2).re ∂P := by
      simpa using (Complex.reCLM.integral_comp_comm
          ((hlp2 p.val.1 p.val.2).integrable one_le_two)).symm
    linarith [h0, hre_int, Complex.zero_re]
  · rw [integral_map (f := fun y : ℝ ↦ y ^ 2) hmp.aemeasurable
      (continuous_pow 2).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hnorm ω, sq_abs])
  · have hscaled (ω : Ω) : ‖((Real.sqrt N : ℝ) : ℂ) * H ω p.val.1 p.val.2‖ =
        |Real.sqrt N * (H ω p.val.1 p.val.2).re| := by
      conv_lhs => rw [← hre ω]
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    have hlp_real : MemLp (fun ω ↦ Real.sqrt N * (H ω p.val.1 p.val.2).re) q P := by
      refine MemLp.of_le_mul (c := 1) hq (measurable_const.mul hmp).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [one_mul, Real.norm_eq_abs, hscaled ω]
    have hlp_map : MemLp (fun y : ℝ ↦ Real.sqrt N * y) q
        (P.map fun ω ↦ (H ω p.val.1 p.val.2).re) :=
      (memLp_map_measure_iff (measurable_const.mul measurable_id).aestronglyMeasurable
        hmp.aemeasurable).mpr hlp_real
    refine ⟨hlp_map, ?_⟩
    rw [integral_map (f := fun y : ℝ ↦ |Real.sqrt N * y| ^ q) hmp.aemeasurable
      ((continuous_abs.comp (continuous_const.mul continuous_id)).pow q).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hscaled ω])

end ProductPushforward

/-! ### 3. Entrywise truncation, recentering, and bounded sub-Gaussian coupling -/

section Truncation

/-- Symmetric cutoff at radius `R`: retains `x` when `|x| ≤ R` and zeros out larger values. -/
def bggTruncR (R x : ℝ) : ℝ := if |x| ≤ R then x else 0

/-- Definitional expansion of `ProbabilityTheory.bggTruncR`. -/
theorem bgg_truncR_def (R x : ℝ) : bggTruncR R x = if |x| ≤ R then x else 0 := (rfl)

@[simp, grind =]
theorem truncReal_of_le {R x : ℝ} (h : |x| ≤ R) : bggTruncR R x = x := by
  simp [bgg_truncR_def, h]

@[simp, grind =]
theorem truncReal_of_gt {R x : ℝ} (h : R < |x|) : bggTruncR R x = 0 := by
  simp [bgg_truncR_def, not_le.mpr h]

/-- Pointwise norm bound `|bggTruncR R x| ≤ |x|`. -/
theorem bgg_abs_truncR_le_abs (R x : ℝ) : |bggTruncR R x| ≤ |x| := by
  rw [bgg_truncR_def]; split_ifs <;> simp [abs_nonneg]

/-- Pointwise bound `|bggTruncR R x| ≤ R` whenever `0 ≤ R`. -/
theorem bgg_abs_truncR_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |bggTruncR R x| ≤ R := by
  rw [bgg_truncR_def]; split_ifs with h
  · exact h
  · simpa using hR

/-- Measurability of `bggTruncR R`. -/
@[fun_prop]
theorem bgg_measurable_truncR (R : ℝ) : Measurable (bggTruncR R) := by
  unfold bggTruncR
  exact measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const

/-- Centered truncated coordinate `bggTruncR R x - ∫ bggTruncR R ∂μ`. -/
def truncCentered (R : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  bggTruncR R x - ∫ y, bggTruncR R y ∂μ

/-- Definitional expansion of `ProbabilityTheory.truncCentered`. -/
theorem truncCentered_def (R : ℝ) (μ : Measure ℝ) (x : ℝ) :
    truncCentered R μ x = bggTruncR R x - ∫ y, bggTruncR R y ∂μ := (rfl)

/-- Measurability of `truncCentered R μ`. -/
@[fun_prop]
theorem measurable_truncCentered (R : ℝ) (μ : Measure ℝ) : Measurable (truncCentered R μ) :=
  (bgg_measurable_truncR R).sub measurable_const

/-- Truncated coordinate is integrable on any probability measure when `0 ≤ R`. -/
theorem integrable_truncReal {R : ℝ} (hR : 0 ≤ R) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (bggTruncR R) μ :=
  Integrable.of_bound (bgg_measurable_truncR R).aestronglyMeasurable R
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact bgg_abs_truncR_le hR x)

/-- Mean of `truncCentered R μ` vanishes on any probability measure when `0 ≤ R`. -/
@[simp]
theorem integral_truncCentered {R : ℝ} (hR : 0 ≤ R) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ x, truncCentered R μ x ∂μ = 0 := by
  simp only [truncCentered_def]
  rw [integral_sub (integrable_truncReal hR μ) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self]

/-- Pointwise bound `|truncCentered R μ x| ≤ 2 * R` whenever `0 ≤ R`. -/
theorem abs_truncCentered_le {R : ℝ} (hR : 0 ≤ R) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) : |truncCentered R μ x| ≤ 2 * R := by
  have hm : |∫ y, bggTruncR R y ∂μ| ≤ R := by
    calc |∫ y, bggTruncR R y ∂μ| ≤ ∫ y, |bggTruncR R y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, R ∂μ := integral_mono (integrable_truncReal hR μ).abs (integrable_const R)
            (bgg_abs_truncR_le hR)
      _ = R := by simp
  rw [truncCentered_def]
  calc |bggTruncR R x - ∫ y, bggTruncR R y ∂μ|
      ≤ |bggTruncR R x| + |∫ y, bggTruncR R y ∂μ| := abs_sub _ _
    _ ≤ R + R := add_le_add (bgg_abs_truncR_le hR x) hm
    _ = 2 * R := by ring

/-- Hoeffding sub-Gaussian MGF bound for `truncCentered R μ` with variance proxy `R ^ 2`. -/
theorem hasSubgaussianMGF_truncCentered {R : ℝ} (hR : 0 ≤ R) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    HasSubgaussianMGF (truncCentered R μ) ⟨R ^ 2, sq_nonneg R⟩ μ := by
  have hmem : ∀ᵐ x ∂μ, bggTruncR R x ∈ Icc (-R) R :=
    .of_forall fun x ↦ abs_le.mp (bgg_abs_truncR_le hR x)
  have hsub := hasSubgaussianMGF_of_mem_Icc (bgg_measurable_truncR R).aemeasurable hmem
  have hpar : (‖R - -R‖₊ / 2 : ℝ≥0) ^ 2 = ⟨R ^ 2, sq_nonneg R⟩ := by
    apply NNReal.eq
    change (‖R - -R‖ / 2) ^ 2 = R ^ 2
    rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by linarith)]
    ring
  rw [hpar] at hsub
  exact hsub.congr (.of_forall fun _ ↦ rfl)

/-- Markov tail bound from a `k`-th moment of `√N * y`: `μ.real {y | K / √N < |y|} ≤ M / K^k`. -/
theorem measureReal_abs_gt_le_of_moment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {N k : ℕ} (hN : 1 ≤ N) {K M : ℝ} (hK : 0 < K)
    (hlp : MemLp (fun y : ℝ ↦ Real.sqrt N * y) k μ)
    (hmom : ∫ y, |Real.sqrt N * y| ^ k ∂μ ≤ M) :
    μ.real {y | K / Real.sqrt N < |y|} ≤ M / K ^ k := by
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hsub : {y : ℝ | K / Real.sqrt N < |y|} ⊆ {y : ℝ | K ^ k ≤ |Real.sqrt N * y| ^ k} := by
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    have hmul : K < |Real.sqrt N * y| := by
      rw [abs_mul, abs_of_pos hsqN, mul_comm]; exact (div_lt_iff₀ hsqN).mp hy
    exact pow_le_pow_left₀ hK.le hmul.le k
  have hint : Integrable (fun y : ℝ ↦ |Real.sqrt N * y| ^ k) μ := by
    simpa only [Real.norm_eq_abs] using hlp.integrable_norm_pow'
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun y ↦ pow_nonneg (abs_nonneg _) k)
    hint (K ^ k)
  have hle : K ^ k * μ.real {y | K / Real.sqrt N < |y|} ≤ M :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg hK.le k)).trans
      (hmarkov.trans hmom)
  exact (le_div_iff₀' (pow_pos hK k)).mpr hle

/-- Tail-moment bound on `∫_{|y| > K/√N} |y|^r ∂μ` for `r ≤ k`. -/
theorem setIntegral_abs_pow_gt_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {N k r : ℕ} (hN : 1 ≤ N) (hrk : r ≤ k) {K M : ℝ} (hK : 0 < K)
    (hlp : MemLp (fun y : ℝ ↦ Real.sqrt N * y) k μ)
    (hmom : ∫ y, |Real.sqrt N * y| ^ k ∂μ ≤ M) :
    ∫ y in {y : ℝ | K / Real.sqrt N < |y|}, |y| ^ r ∂μ ≤
      M / ((Real.sqrt N) ^ r * K ^ (k - r)) := by
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hint_k : Integrable (fun y : ℝ ↦ |Real.sqrt N * y| ^ k) μ := by
    simpa only [Real.norm_eq_abs] using hlp.integrable_norm_pow'
  have hdom : ∀ y ∈ {y : ℝ | K / Real.sqrt N < |y|},
      |y| ^ r ≤ |Real.sqrt N * y| ^ k / ((Real.sqrt N) ^ r * K ^ (k - r)) := by
    intro y hy
    simp only [mem_ofPred_eq] at hy
    have hmul : K ≤ |Real.sqrt N * y| := by
      rw [abs_mul, abs_of_pos hsqN, mul_comm]; exact ((div_lt_iff₀ hsqN).mp hy).le
    rw [le_div_iff₀ (mul_pos (pow_pos hsqN r) (pow_pos hK (k - r)))]
    calc |y| ^ r * (Real.sqrt N ^ r * K ^ (k - r))
        = (Real.sqrt N * |y|) ^ r * K ^ (k - r) := by rw [mul_pow]; ring
      _ = |Real.sqrt N * y| ^ r * K ^ (k - r) := by rw [abs_mul, abs_of_pos hsqN]
      _ ≤ |Real.sqrt N * y| ^ r * |Real.sqrt N * y| ^ (k - r) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le hmul (k - r))
            (pow_nonneg (abs_nonneg _) r)
      _ = |Real.sqrt N * y| ^ k := by rw [← pow_add, Nat.add_sub_of_le hrk]
  have hmeas_set : MeasurableSet {y : ℝ | K / Real.sqrt N < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hint_rhs : IntegrableOn
      (fun y : ℝ ↦ |Real.sqrt N * y| ^ k / ((Real.sqrt N) ^ r * K ^ (k - r)))
      {y : ℝ | K / Real.sqrt N < |y|} μ :=
    (hint_k.div_const _).integrableOn
  have hint_lhs : IntegrableOn (fun y : ℝ ↦ |y| ^ r) {y : ℝ | K / Real.sqrt N < |y|} μ := by
    refine hint_rhs.mono' (continuous_abs.measurable.pow_const r).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hmeas_set] with y hy
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) r)]
    exact hdom y hy
  calc ∫ y in {y : ℝ | K / Real.sqrt N < |y|}, |y| ^ r ∂μ
      ≤ ∫ y in {y : ℝ | K / Real.sqrt N < |y|},
          |Real.sqrt N * y| ^ k / ((Real.sqrt N) ^ r * K ^ (k - r)) ∂μ :=
        setIntegral_mono_on hint_lhs hint_rhs hmeas_set hdom
    _ ≤ ∫ y, |Real.sqrt N * y| ^ k / ((Real.sqrt N) ^ r * K ^ (k - r)) ∂μ :=
        setIntegral_le_integral (hint_k.div_const _)
          (.of_forall fun y ↦ div_nonneg (pow_nonneg (abs_nonneg _) k) (by positivity))
    _ = (∫ y, |Real.sqrt N * y| ^ k ∂μ) / ((Real.sqrt N) ^ r * K ^ (k - r)) :=
        integral_div _ _
    _ ≤ M / ((Real.sqrt N) ^ r * K ^ (k - r)) :=
        div_le_div_of_nonneg_right hmom (by positivity)

/-- Mean-shift bound for `bggTruncR (K / √N)` on a zero-mean law with finite `k`-th moment. -/
theorem bgg_abs_int_truncR_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {K M : ℝ} (hK : 0 < K)
    (hmean : ∫ y, y ∂μ = 0)
    (hlp : MemLp (fun y : ℝ ↦ Real.sqrt N * y) k μ)
    (hmom : ∫ y, |Real.sqrt N * y| ^ k ∂μ ≤ M) :
    |∫ y, bggTruncR (K / Real.sqrt N) y ∂μ| ≤ M / (Real.sqrt N * K ^ (k - 1)) := by
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hR : 0 ≤ K / Real.sqrt N := div_nonneg hK.le hsqN.le
  have hint_y : Integrable (fun y : ℝ ↦ y) μ := by
    have h1 : Integrable (fun y : ℝ ↦ Real.sqrt N * y) μ :=
      (hlp.mono_exponent (by exact_mod_cast hk : (1 : ℝ≥0∞) ≤ k)).integrable le_rfl
    simpa [inv_mul_cancel_left₀ hsqN.ne'] using h1.const_mul (Real.sqrt N)⁻¹
  have hmeas_gt : MeasurableSet {y : ℝ | K / Real.sqrt N < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hdiff : ∀ y : ℝ, bggTruncR (K / Real.sqrt N) y - y =
      -Set.indicator {y : ℝ | K / Real.sqrt N < |y|} (fun y ↦ y) y := fun y ↦ by
    by_cases h : |y| ≤ K / Real.sqrt N
    · have hn : y ∉ {y : ℝ | K / Real.sqrt N < |y|} := by simp [not_lt.mpr h]
      simp [truncReal_of_le h, Set.indicator_of_notMem hn]
    · have hm : y ∈ {y : ℝ | K / Real.sqrt N < |y|} := lt_of_not_ge h
      simp [truncReal_of_gt hm, Set.indicator_of_mem hm]
  have heq : ∫ y, bggTruncR (K / Real.sqrt N) y ∂μ =
      -∫ y in {y : ℝ | K / Real.sqrt N < |y|}, y ∂μ := by
    have h1 : ∫ y, bggTruncR (K / Real.sqrt N) y ∂μ =
        ∫ y, (bggTruncR (K / Real.sqrt N) y - y) ∂μ := by
      rw [integral_sub (integrable_truncReal hR μ) hint_y, hmean, sub_zero]
    rw [h1]
    simp_rw [hdiff, integral_neg, integral_indicator hmeas_gt]
  rw [heq, abs_neg]
  calc |∫ y in {y : ℝ | K / Real.sqrt N < |y|}, y ∂μ|
      ≤ ∫ y in {y : ℝ | K / Real.sqrt N < |y|}, |y| ∂μ := abs_integral_le_integral_abs
    _ ≤ M / ((Real.sqrt N) ^ 1 * K ^ (k - 1)) := by
        simpa only [pow_one] using setIntegral_abs_pow_gt_le hN hk hK hlp hmom
    _ = M / (Real.sqrt N * K ^ (k - 1)) := by rw [pow_one]

/-- Variance perturbation of `truncCentered (K / √N) μ` on a zero-mean law with `k ≥ 2` moment. -/
theorem var_sub_var_truncCentered_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {N k : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) {K M : ℝ} (hK : 0 < K)
    (hmean : ∫ y, y ∂μ = 0)
    (hlp : MemLp (fun y : ℝ ↦ Real.sqrt N * y) k μ)
    (hmom : ∫ y, |Real.sqrt N * y| ^ k ∂μ ≤ M) :
    0 ≤ (∫ y, y ^ 2 ∂μ) - (∫ y, truncCentered (K / Real.sqrt N) μ y ^ 2 ∂μ) ∧
    (∫ y, y ^ 2 ∂μ) - (∫ y, truncCentered (K / Real.sqrt N) μ y ^ 2 ∂μ) ≤
      (M / K ^ (k - 2) + M ^ 2 / K ^ (2 * (k - 1))) / (N : ℝ) := by
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hR : 0 ≤ K / Real.sqrt N := div_nonneg hK.le hsqN.le
  set m : ℝ := ∫ y, bggTruncR (K / Real.sqrt N) y ∂μ
  have hlp2 : MemLp (fun y : ℝ ↦ y) 2 μ := by
    have h2 : MemLp (fun y : ℝ ↦ Real.sqrt N * y) 2 μ :=
      hlp.mono_exponent (by exact_mod_cast hk : (2 : ℝ≥0∞) ≤ k)
    simpa [inv_mul_cancel_left₀ hsqN.ne'] using h2.const_mul (Real.sqrt N)⁻¹
  have hint_y2 : Integrable (fun y : ℝ ↦ y ^ 2) μ := hlp2.integrable_sq
  have hint_tr : Integrable (bggTruncR (K / Real.sqrt N)) μ := integrable_truncReal hR μ
  have hint_tr2 : Integrable (fun y : ℝ ↦ bggTruncR (K / Real.sqrt N) y ^ 2) μ :=
    Integrable.of_bound ((bgg_measurable_truncR _).pow_const 2).aestronglyMeasurable
      ((K / Real.sqrt N) ^ 2) (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (bgg_abs_truncR_le hR y) 2)
  have hexp : ∫ y, truncCentered (K / Real.sqrt N) μ y ^ 2 ∂μ =
      (∫ y, bggTruncR (K / Real.sqrt N) y ^ 2 ∂μ) - m ^ 2 := by
    have hfun : (fun y : ℝ ↦ truncCentered (K / Real.sqrt N) μ y ^ 2) =
        fun y ↦ (bggTruncR (K / Real.sqrt N) y ^ 2 - 2 * m * bggTruncR (K / Real.sqrt N) y) +
          m ^ 2 := funext fun y ↦ by rw [truncCentered_def]; ring
    rw [hfun,
      integral_add (f := fun y ↦ bggTruncR (K / Real.sqrt N) y ^ 2 -
          2 * m * bggTruncR (K / Real.sqrt N) y) (g := fun _ ↦ m ^ 2)
        (hint_tr2.sub (hint_tr.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub (f := fun y ↦ bggTruncR (K / Real.sqrt N) y ^ 2)
        (g := fun y ↦ 2 * m * bggTruncR (K / Real.sqrt N) y)
        hint_tr2 (hint_tr.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [m]; ring
  have hmeas_gt : MeasurableSet {y : ℝ | K / Real.sqrt N < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have htail_eq : (∫ y, y ^ 2 ∂μ) - (∫ y, bggTruncR (K / Real.sqrt N) y ^ 2 ∂μ) =
      ∫ y in {y : ℝ | K / Real.sqrt N < |y|}, |y| ^ 2 ∂μ := by
    rw [← integral_sub hint_y2 hint_tr2, ← integral_indicator hmeas_gt]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases h : |y| ≤ K / Real.sqrt N
    · have hn : y ∉ {y : ℝ | K / Real.sqrt N < |y|} := by simp [not_lt.mpr h]
      simp [truncReal_of_le h, Set.indicator_of_notMem hn]
    · have hm : y ∈ {y : ℝ | K / Real.sqrt N < |y|} := lt_of_not_ge h
      simp [truncReal_of_gt hm, Set.indicator_of_mem hm, sq_abs]
  have hdiff_eq : (∫ y, y ^ 2 ∂μ) - (∫ y, truncCentered (K / Real.sqrt N) μ y ^ 2 ∂μ) =
      (∫ y in {y : ℝ | K / Real.sqrt N < |y|}, |y| ^ 2 ∂μ) + m ^ 2 := by
    linarith [hexp, htail_eq]
  rw [hdiff_eq]
  refine ⟨add_nonneg (setIntegral_nonneg hmeas_gt fun _ _ ↦ sq_nonneg _) (sq_nonneg m), ?_⟩
  have htail := setIntegral_abs_pow_gt_le hN hk hK hlp hmom
  have hm_abs := bgg_abs_int_truncR_le hN (by omega) hK hmean hlp hmom
  have hMnn : 0 ≤ M :=
    (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) k).trans hmom
  have hm_sq : m ^ 2 ≤ M ^ 2 / ((N : ℝ) * K ^ (2 * (k - 1))) := by
    rw [← sq_abs m]
    calc |m| ^ 2 ≤ (M / (Real.sqrt N * K ^ (k - 1))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hm_abs 2
      _ = M ^ 2 / ((Real.sqrt N) ^ 2 * (K ^ (k - 1)) ^ 2) := by rw [div_pow, mul_pow]
      _ = M ^ 2 / ((N : ℝ) * K ^ (2 * (k - 1))) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg N), ← pow_mul, mul_comm (k - 1) 2]
  rw [Real.sq_sqrt (Nat.cast_nonneg N)] at htail
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc (∫ y in {y : ℝ | K / Real.sqrt N < |y|}, |y| ^ 2 ∂μ) + m ^ 2
      ≤ M / ((N : ℝ) * K ^ (k - 2)) + M ^ 2 / ((N : ℝ) * K ^ (2 * (k - 1))) :=
        add_le_add htail hm_sq
    _ = (M / K ^ (k - 2) + M ^ 2 / K ^ (2 * (k - 1))) / (N : ℝ) := by
        field_simp [hN_pos.ne', (pow_pos hK (k - 2)).ne', (pow_pos hK (2 * (k - 1))).ne']

/-- Moment preservation for `truncCentered`: `∫ |√N * truncCentered| ^ q ≤ 2^q * M`. -/
theorem integral_abs_truncCentered_pow_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {N q : ℕ} (hq : 1 ≤ q) {R M : ℝ} (hR : 0 ≤ R)
    (hlp : MemLp (fun y : ℝ ↦ Real.sqrt N * y) q μ)
    (hmom : ∫ y, |Real.sqrt N * y| ^ q ∂μ ≤ M) :
    ∫ y, |Real.sqrt N * truncCentered R μ y| ^ q ∂μ ≤ 2 ^ q * M := by
  have hint_q : Integrable (fun y : ℝ ↦ |Real.sqrt N * y| ^ q) μ := by
    simpa only [Real.norm_eq_abs] using hlp.integrable_norm_pow'
  have hint_tr : Integrable (bggTruncR R) μ := integrable_truncReal hR μ
  have hint_tr_q : Integrable (fun y : ℝ ↦ |Real.sqrt N * bggTruncR R y| ^ q) μ :=
    hint_q.mono'
      ((continuous_abs.measurable.comp
        (measurable_const.mul (bgg_measurable_truncR R))).pow_const q).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ q
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (bgg_abs_truncR_le_abs R y) (abs_nonneg _))
  have hm_pow : |Real.sqrt N * ∫ y, bggTruncR R y ∂μ| ^ q ≤ M := by
    have h1 : |Real.sqrt N * ∫ y, bggTruncR R y ∂μ| ≤ ∫ y, |Real.sqrt N * bggTruncR R y| ∂μ := by
      rw [← integral_const_mul]; exact abs_integral_le_integral_abs
    have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ q) := convexOn_pow q
    have hjensen := hconv.map_integral_le (continuousOn_pow q) isClosed_Ici
      (.of_forall fun y ↦ abs_nonneg _)
      (hint_tr.const_mul (Real.sqrt N)).abs hint_tr_q
    calc |Real.sqrt N * ∫ y, bggTruncR R y ∂μ| ^ q
        ≤ (∫ y, |Real.sqrt N * bggTruncR R y| ∂μ) ^ q :=
          pow_le_pow_left₀ (abs_nonneg _) h1 q
      _ ≤ ∫ y, |Real.sqrt N * bggTruncR R y| ^ q ∂μ := hjensen
      _ ≤ ∫ y, |Real.sqrt N * y| ^ q ∂μ := integral_mono hint_tr_q hint_q fun y ↦ by
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ q
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (bgg_abs_truncR_le_abs R y) (abs_nonneg _)
      _ ≤ M := hmom
  have hpt (y : ℝ) : |Real.sqrt N * truncCentered R μ y| ^ q ≤
      2 ^ (q - 1) * |Real.sqrt N * bggTruncR R y| ^ q +
        2 ^ (q - 1) * |Real.sqrt N * ∫ t, bggTruncR R t ∂μ| ^ q := by
    have htri : |Real.sqrt N * truncCentered R μ y| ≤
        |Real.sqrt N * bggTruncR R y| + |Real.sqrt N * ∫ t, bggTruncR R t ∂μ| := by
      rw [truncCentered_def, mul_sub]; exact abs_sub _ _
    have hconv_ab : ((|Real.sqrt N * bggTruncR R y| +
        |Real.sqrt N * ∫ t, bggTruncR R t ∂μ|) / 2) ^ q ≤
        (|Real.sqrt N * bggTruncR R y| ^ q +
          |Real.sqrt N * ∫ t, bggTruncR R t ∂μ| ^ q) / 2 := by
      have hc := (convexOn_pow q).2 (abs_nonneg (Real.sqrt N * bggTruncR R y))
        (abs_nonneg (Real.sqrt N * ∫ t, bggTruncR R t ∂μ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [smul_eq_mul, div_eq_inv_mul, one_div, mul_one, ← mul_add] using hc
    have h2 : (2 : ℝ) ^ q = 2 * 2 ^ (q - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
    calc |Real.sqrt N * truncCentered R μ y| ^ q
        ≤ (|Real.sqrt N * bggTruncR R y| + |Real.sqrt N * ∫ t, bggTruncR R t ∂μ|) ^ q :=
          pow_le_pow_left₀ (abs_nonneg _) htri q
      _ = 2 ^ q * ((|Real.sqrt N * bggTruncR R y| +
            |Real.sqrt N * ∫ t, bggTruncR R t ∂μ|) / 2) ^ q := by
          rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero q two_ne_zero)]
      _ ≤ 2 ^ q * ((|Real.sqrt N * bggTruncR R y| ^ q +
            |Real.sqrt N * ∫ t, bggTruncR R t ∂μ| ^ q) / 2) :=
          mul_le_mul_of_nonneg_left hconv_ab (by positivity)
      _ = 2 ^ (q - 1) * |Real.sqrt N * bggTruncR R y| ^ q +
            2 ^ (q - 1) * |Real.sqrt N * ∫ t, bggTruncR R t ∂μ| ^ q := by
          rw [h2]; ring
  have hint_lhs : Integrable (fun y : ℝ ↦ |Real.sqrt N * truncCentered R μ y| ^ q) μ :=
    ((hint_tr_q.const_mul (2 ^ (q - 1))).add (integrable_const _)).mono'
      ((continuous_abs.measurable.comp
        (measurable_const.mul (measurable_truncCentered R μ))).pow_const q).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q)]; exact hpt y)
  have h2 : (2 : ℝ) ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
  calc ∫ y, |Real.sqrt N * truncCentered R μ y| ^ q ∂μ
      ≤ ∫ y, (2 ^ (q - 1) * |Real.sqrt N * bggTruncR R y| ^ q +
          2 ^ (q - 1) * |Real.sqrt N * ∫ t, bggTruncR R t ∂μ| ^ q) ∂μ :=
        integral_mono hint_lhs ((hint_tr_q.const_mul _).add (integrable_const _)) hpt
    _ = 2 ^ (q - 1) * (∫ y, |Real.sqrt N * bggTruncR R y| ^ q ∂μ) +
          2 ^ (q - 1) * |Real.sqrt N * ∫ t, bggTruncR R t ∂μ| ^ q := by
        rw [integral_add (hint_tr_q.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 2 ^ (q - 1) * M + 2 ^ (q - 1) * M := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (mul_le_mul_of_nonneg_left hm_pow (by positivity))
        exact (integral_mono hint_tr_q hint_q fun y ↦ by
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ q
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (bgg_abs_truncR_le_abs R y) (abs_nonneg _)).trans hmom
    _ = 2 ^ q * M := by rw [h2]; ring

/-- Truncated and recentered real symmetric matrix on product space `({ij // i ≤ j} → ℝ)`. -/
def truncSymMatrix {N : ℕ} (R : ℝ) (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  symMatrixOfUpper fun p ↦ truncCentered R (ν p) (x p)

/-- Definitional expansion of `ProbabilityTheory.truncSymMatrix`. -/
theorem truncSymMatrix_def {N : ℕ} (R : ℝ) (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    truncSymMatrix R ν x = symMatrixOfUpper fun p ↦ truncCentered R (ν p) (x p) := (rfl)

/-- Every matrix produced by `truncSymMatrix` is Hermitian. -/
theorem isHermitian_truncSymMatrix {N : ℕ} (R : ℝ)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    (truncSymMatrix R ν x).IsHermitian :=
  isHermitian_symMatrixOfUpper _

/-- Measurability of `truncSymMatrix R ν` into the Hermitian matrix subtype. -/
@[fun_prop]
theorem measurable_truncSymMatrix_hermitian {N : ℕ} (R : ℝ)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) :
    Measurable fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      (⟨truncSymMatrix R ν x, isHermitian_truncSymMatrix R ν x⟩ :
        {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian}) :=
  (continuous_symMatrixOfUpper_hermitian N).measurable.comp
    (Measurable.of_eval fun p ↦ (measurable_truncCentered R (ν p)).comp (measurable_pi_apply p))

/-- Cardinality of the upper-triangular index set is at most `N ^ 2`. -/
theorem card_upperIdx_le_sq (N : ℕ) :
    Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} ≤ N ^ 2 := by
  calc Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2}
      ≤ Fintype.card (Fin N × Fin N) := Fintype.card_subtype_le _
    _ = N ^ 2 := by simp [sq]

/-- Expectation coupling between `symMatrixOfUpper` and `truncSymMatrix` for any bounded
continuous Hermitian observable that is Lipschitz in entrywise perturbations. -/
theorem abs_integral_sub_truncSymMatrix_le {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)]
    {K M M_F L_F : ℝ} (hK : 0 < K) (hM_F : 0 ≤ M_F) (hL_F : 0 ≤ L_F)
    (hmean : ∀ p, ∫ y, y ∂(ν p) = 0)
    (hlp : ∀ p, MemLp (fun y : ℝ ↦ Real.sqrt N * y) k (ν p))
    (hmom : ∀ p, ∫ y, |Real.sqrt N * y| ^ k ∂(ν p) ≤ M)
    {F : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} → ℝ}
    (hF_cont : Continuous F)
    (hF_bd : ∀ A, |F A| ≤ M_F)
    (hF_lip : ∀ A B, ∀ ε : ℝ, 0 ≤ ε → (∀ i j, ‖A.val i j - B.val i j‖ ≤ ε) →
      |F A - F B| ≤ L_F * ε) :
    |∫ x, F ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ ∂(Measure.pi ν) -
      ∫ x, F ⟨truncSymMatrix (K / Real.sqrt N) ν x,
        isHermitian_truncSymMatrix (K / Real.sqrt N) ν x⟩ ∂(Measure.pi ν)| ≤
      2 * M_F * ((N : ℝ) ^ 2 * (M / K ^ k)) + L_F * (M / (Real.sqrt N * K ^ (k - 1))) := by
  set R : ℝ := K / Real.sqrt N
  set P : Measure ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) := Measure.pi ν
  set f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℝ :=
    fun x ↦ F ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩
  set g : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℝ :=
    fun x ↦ F ⟨truncSymMatrix R ν x, isHermitian_truncSymMatrix R ν x⟩
  have hf_int : Integrable f P :=
    Integrable.of_bound
      (hF_cont.comp (continuous_symMatrixOfUpper_hermitian N)).aestronglyMeasurable
      M_F (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
  have hg_int : Integrable g P :=
    Integrable.of_bound (hF_cont.measurable.comp
      (measurable_truncSymMatrix_hermitian R ν)).aestronglyMeasurable
      M_F (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
  set bad : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :=
    ⋃ p, {x | R < |x p|}
  have hbad_meas : MeasurableSet bad :=
    MeasurableSet.iUnion fun p ↦
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply p))
  have hMnn : 0 ≤ M :=
    (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) k).trans (hmom ⟨(⟨0, hN⟩, ⟨0, hN⟩), le_rfl⟩)
  have hbad_prob : P.real bad ≤ (N : ℝ) ^ 2 * (M / K ^ k) := by
    calc P.real bad
        ≤ ∑ p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, P.real {x | R < |x p|} :=
          measureReal_iUnion_fintype_le _
      _ = ∑ p, (ν p).real {y | R < |y|} := Finset.sum_congr rfl fun p _ ↦ by
          have hmp := measurePreserving_eval ν p
          exact hmp.measureReal_preimage
            (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
      _ ≤ ∑ _p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (M / K ^ k) :=
          Finset.sum_le_sum fun p _ ↦ measureReal_abs_gt_le_of_moment hN hK (hlp p) (hmom p)
      _ = (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) * (M / K ^ k) := by simp
      _ ≤ (N : ℝ) ^ 2 * (M / K ^ k) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_upperIdx_le_sq N) (div_nonneg hMnn (pow_nonneg hK.le k))
  set δ : ℝ := M / (Real.sqrt N * K ^ (k - 1))
  have hδ : 0 ≤ δ := div_nonneg hMnn (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hK.le _))
  have hpt (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      |f x - g x| ≤ bad.indicator (fun _ ↦ 2 * M_F) x + L_F * δ := by
    by_cases hx : x ∈ bad
    · rw [Set.indicator_of_mem hx]
      have hsub : |f x - g x| ≤ 2 * M_F := by
        calc |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
          _ ≤ M_F + M_F := add_le_add (hF_bd _) (hF_bd _)
          _ = 2 * M_F := by ring
      linarith [mul_nonneg hL_F hδ]
    · rw [Set.indicator_of_notMem hx, zero_add]
      have hall : ∀ p, |x p| ≤ R := fun p ↦
        not_lt.mp fun hlt ↦ hx (Set.mem_iUnion.mpr ⟨p, hlt⟩)
      refine hF_lip ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩
        ⟨truncSymMatrix R ν x, isHermitian_truncSymMatrix R ν x⟩ δ hδ fun i j ↦ ?_
      dsimp only
      have hentry (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
          ‖(x p : ℂ) - (truncCentered R (ν p) (x p) : ℂ)‖ ≤ δ := by
        rw [truncCentered_def, truncReal_of_le (hall p), ← Complex.ofReal_sub,
          sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs]
        exact bgg_abs_int_truncR_le hN hk hK (hmean p) (hlp p) (hmom p)
      rcases le_total i j with hij | hji
      · rw [symMatrixOfUpper_apply_of_le _ hij, truncSymMatrix_def,
          symMatrixOfUpper_apply_of_le _ hij]
        exact hentry ⟨(i, j), hij⟩
      · rcases eq_or_lt_of_le hji with rfl | hlt
        · rw [symMatrixOfUpper_apply_of_le _ le_rfl, truncSymMatrix_def,
            symMatrixOfUpper_apply_of_le _ le_rfl]
          exact hentry ⟨(j, j), le_rfl⟩
        · rw [symMatrixOfUpper_apply_of_gt _ hlt, truncSymMatrix_def,
            symMatrixOfUpper_apply_of_gt _ hlt]
          exact hentry ⟨(j, i), hlt.le⟩
  calc |∫ x, f x ∂P - ∫ x, g x ∂P|
      = |∫ x, (f x - g x) ∂P| := by rw [integral_sub hf_int hg_int]
    _ ≤ ∫ x, |f x - g x| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ x, (bad.indicator (fun _ ↦ 2 * M_F) x + L_F * δ) ∂P :=
        integral_mono (hf_int.sub hg_int).abs
          (((integrable_const (2 * M_F)).indicator hbad_meas).add (integrable_const _)) hpt
    _ = 2 * M_F * P.real bad + L_F * δ := by
        rw [integral_add ((integrable_const _).indicator hbad_meas) (integrable_const _),
          integral_indicator_const _ hbad_meas, smul_eq_mul, mul_comm, integral_const,
          probReal_univ, one_smul]
    _ ≤ 2 * M_F * ((N : ℝ) ^ 2 * (M / K ^ k)) + L_F * δ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hbad_prob (by linarith)) _

end Truncation

section SmoothBound

open scoped ContDiff

/-- Every smooth compactly supported function `O : (Fin m → ℝ) → ℝ` is uniformly bounded and
globally Lipschitz with positive constants. -/
theorem exists_bound_and_lipschitz_of_contDiff_hasCompactSupport {m : ℕ}
    {O : (Fin m → ℝ) → ℝ} (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) :
    ∃ M > (0 : ℝ), ∃ L > (0 : ℝ),
      (∀ x, |O x| ≤ M) ∧ (∀ x y, |O x - O y| ≤ L * ‖x - y‖) := by
  have hne0 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨M₀, hM₀⟩ := hO_supp.exists_bound_of_continuous hO_smooth.continuous
  have hfd_cont : Continuous (fderiv ℝ O) := hO_smooth.continuous_fderiv hne0
  have hfd_supp : HasCompactSupport (fderiv ℝ O) := hO_supp.fderiv ℝ
  obtain ⟨L₀, hL₀⟩ := hfd_supp.exists_bound_of_continuous hfd_cont
  refine ⟨max M₀ 1, by positivity, max L₀ 1, by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simpa [Real.norm_eq_abs] using (hM₀ x).trans (le_max_left _ _)
  · have hbound : ∀ z ∈ (univ : Set (Fin m → ℝ)), ‖fderiv ℝ O z‖ ≤ max L₀ 1 := fun z _ ↦
      (hL₀ z).trans (le_max_left _ _)
    have hdiff : ∀ z ∈ (univ : Set (Fin m → ℝ)), DifferentiableAt ℝ O z := fun z _ ↦
      (hO_smooth.differentiable hne0).differentiableAt
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (mem_univ y) (mem_univ x)

end SmoothBound

/-! ### 4. Complex linear, quadratic, and bilinear sub-Gaussian concentration -/

section ComplexConcentration

/-- The Euclidean `L^2` operator norm of a real matrix is bounded by its Frobenius norm. -/
theorem l2_opNorm_le_sqrt_sum_sq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i : n, ∑ j : n, A i j ^ 2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A).opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  have hsum_nn : 0 ≤ ∑ i : n, ∑ j : n, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [mul_pow, Real.sq_sqrt hsum_nn, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp_rw [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
  calc ∑ i : n, (∑ j : n, A i j * v.ofLp j) ^ 2
      ≤ ∑ i : n, (∑ j : n, A i j ^ 2) * (∑ j : n, v.ofLp j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) v.ofLp
    _ = (∑ i : n, ∑ j : n, A i j ^ 2) * ∑ j : n, v.ofLp j ^ 2 := by rw [← Finset.sum_mul]

/-- Complex linear sub-Gaussian tail bound: for mutually independent `K`-sub-Gaussian real
variables `X : n → Ω → ℝ` and complex weights `v : n → ℂ`,
`P(|∑ v_i X_i| ≥ t) ≤ 4 exp(-t^2 / (4 c))` for any `c > 0` dominating `K * ∑ ‖v_i‖^2`. -/
theorem measureReal_norm_sum_mul_ofReal_ge_le {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {P : Measure Ω} {X : n → Ω → ℝ} {K : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) K P)
    (v : n → ℂ) {c t : ℝ} (hvc : (K : ℝ) * ∑ i : n, ‖v i‖ ^ 2 ≤ c) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i : n, v i * (X i ω : ℂ)‖} ≤ 4 * Real.exp (-(t ^ 2 / (4 * c))) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hreal_tail (a : n → ℝ) (ha : (K : ℝ) * ∑ i : n, a i ^ 2 ≤ c) :
      P.real {ω | t / Real.sqrt 2 ≤ |∑ i : n, a i * X i ω|} ≤
        2 * Real.exp (-(t ^ 2 / (4 * c))) := by
    let c_i : n → ℝ≥0 := fun i ↦ ⟨a i ^ 2, sq_nonneg _⟩
    have hsum : HasSubgaussianMGF (fun ω ↦ ∑ i : n, a i * X i ω)
        (∑ i : n, c_i i * K) P :=
      HasSubgaussianMGF.sum_of_iIndepFun
        (hindep.comp (fun i x ↦ a i * x) fun _ ↦ measurable_const.mul measurable_id)
        fun i _ ↦ (hX i).const_mul (a i)
    set Cnn : ℝ≥0 := ∑ i : n, c_i i * K
    have hC_le : (Cnn : ℝ) ≤ c := by
      calc (Cnn : ℝ) = (∑ i : n, a i ^ 2) * (K : ℝ) := by
            dsimp only [Cnn]
            rw [← Finset.sum_mul, NNReal.coe_mul, NNReal.coe_sum]
            rfl
        _ = (K : ℝ) * ∑ i : n, a i ^ 2 := mul_comm _ _
        _ ≤ c := ha
    have hsub : {ω | t / Real.sqrt 2 ≤ |∑ i : n, a i * X i ω|} ⊆
        {ω | t / Real.sqrt 2 ≤ ∑ i : n, a i * X i ω} ∪
        {ω | t / Real.sqrt 2 ≤ -(∑ i : n, a i * X i ω)} := fun ω hω ↦ by
      simpa only [mem_ofPred_eq, mem_union, le_abs] using hω
    have hpos_ge : P.real {ω | t / Real.sqrt 2 ≤ ∑ i : n, a i * X i ω} ≤
        Real.exp (-(t ^ 2 / (4 * c))) := by
      have hm := hsum.measure_ge_le (div_nonneg ht (Real.sqrt_nonneg 2))
      by_cases hC0 : (Cnn : ℝ) = 0
      · have hae := HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero
          (by rwa [show Cnn = 0 from NNReal.eq hC0] at hsum)
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simp only [zero_div, zero_pow two_ne_zero, neg_zero, Real.exp_zero]
          exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        · rw [measureReal_def, measure_mono_null (fun ω hω ↦ by
            simp only [mem_ofPred_eq, Pi.zero_apply] at hω ⊢
            intro h0; rw [h0] at hω
            exact not_lt_of_ge hω (div_pos ht_pos (Real.sqrt_pos.mpr zero_lt_two)))
            (ae_iff.mp hae), ENNReal.toReal_zero]
          exact (Real.exp_pos _).le
      · have hCpos : 0 < (Cnn : ℝ) := lt_of_le_of_ne Cnn.coe_nonneg (Ne.symm hC0)
        refine hm.trans (Real.exp_le_exp.mpr ?_)
        rw [div_pow, Real.sq_sqrt zero_le_two, neg_div, neg_le_neg_iff]
        calc t ^ 2 / (4 * c) ≤ t ^ 2 / (4 * (Cnn : ℝ)) :=
              div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
          _ = t ^ 2 / 2 / (2 * (Cnn : ℝ)) := by ring
    have hneg_ge : P.real {ω | t / Real.sqrt 2 ≤ -(∑ i : n, a i * X i ω)} ≤
        Real.exp (-(t ^ 2 / (4 * c))) := by
      have hm := hsum.neg.measure_ge_le (div_nonneg ht (Real.sqrt_nonneg 2))
      by_cases hC0 : (Cnn : ℝ) = 0
      · have hae := HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero
          (by rwa [show Cnn = 0 from NNReal.eq hC0] at hsum)
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simp only [zero_div, zero_pow two_ne_zero, neg_zero, Real.exp_zero]
          exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        · rw [measureReal_def, measure_mono_null (fun ω hω ↦ by
            simp only [mem_ofPred_eq, Pi.zero_apply] at hω ⊢
            intro h0; rw [h0, neg_zero] at hω
            exact not_lt_of_ge hω (div_pos ht_pos (Real.sqrt_pos.mpr zero_lt_two)))
            (ae_iff.mp hae), ENNReal.toReal_zero]
          exact (Real.exp_pos _).le
      · have hCpos : 0 < (Cnn : ℝ) := lt_of_le_of_ne Cnn.coe_nonneg (Ne.symm hC0)
        refine hm.trans (Real.exp_le_exp.mpr ?_)
        rw [div_pow, Real.sq_sqrt zero_le_two, neg_div, neg_le_neg_iff]
        calc t ^ 2 / (4 * c) ≤ t ^ 2 / (4 * (Cnn : ℝ)) :=
              div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
          _ = t ^ 2 / 2 / (2 * (Cnn : ℝ)) := by ring
    calc P.real {ω | t / Real.sqrt 2 ≤ |∑ i : n, a i * X i ω|}
        ≤ P.real {ω | t / Real.sqrt 2 ≤ ∑ i : n, a i * X i ω} +
            P.real {ω | t / Real.sqrt 2 ≤ -(∑ i : n, a i * X i ω)} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ Real.exp (-(t ^ 2 / (4 * c))) + Real.exp (-(t ^ 2 / (4 * c))) :=
          add_le_add hpos_ge hneg_ge
      _ = 2 * Real.exp (-(t ^ 2 / (4 * c))) := by ring
  have hsub : {ω | t ≤ ‖∑ i : n, v i * (X i ω : ℂ)‖} ⊆
      {ω | t / Real.sqrt 2 ≤ |∑ i : n, (v i).re * X i ω|} ∪
      {ω | t / Real.sqrt 2 ≤ |∑ i : n, (v i).im * X i ω|} := by
    intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hnot; push Not at hnot
    have hre : (∑ i : n, v i * (X i ω : ℂ)).re = ∑ i : n, (v i).re * X i ω := by
      simp [Complex.re_sum]
    have him : (∑ i : n, v i * (X i ω : ℂ)).im = ∑ i : n, (v i).im * X i ω := by
      simp [Complex.im_sum]
    have hsq1 : (∑ i : n, (v i).re * X i ω) ^ 2 < t ^ 2 / 2 := by
      rw [← sq_abs]
      calc |∑ i : n, (v i).re * X i ω| ^ 2 < (t / Real.sqrt 2) ^ 2 :=
            pow_lt_pow_left₀ hnot.1 (abs_nonneg _) two_ne_zero
        _ = t ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
    have hsq2 : (∑ i : n, (v i).im * X i ω) ^ 2 < t ^ 2 / 2 := by
      rw [← sq_abs]
      calc |∑ i : n, (v i).im * X i ω| ^ 2 < (t / Real.sqrt 2) ^ 2 :=
            pow_lt_pow_left₀ hnot.2 (abs_nonneg _) two_ne_zero
        _ = t ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
    have hnorm_sq : ‖∑ i : n, v i * (X i ω : ℂ)‖ ^ 2 =
        (∑ i : n, (v i).re * X i ω) ^ 2 + (∑ i : n, (v i).im * X i ω) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
    linarith [pow_le_pow_left₀ ht hω 2, hnorm_sq, hsq1, hsq2]
  have hre_c : (K : ℝ) * ∑ i : n, (v i).re ^ 2 ≤ c :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (v i)) 2)
      K.coe_nonneg).trans hvc
  have him_c : (K : ℝ) * ∑ i : n, (v i).im ^ 2 ≤ c :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (v i)) 2)
      K.coe_nonneg).trans hvc
  calc P.real {ω | t ≤ ‖∑ i : n, v i * (X i ω : ℂ)‖}
      ≤ P.real {ω | t / Real.sqrt 2 ≤ |∑ i : n, (v i).re * X i ω|} +
          P.real {ω | t / Real.sqrt 2 ≤ |∑ i : n, (v i).im * X i ω|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 2 * Real.exp (-(t ^ 2 / (4 * c))) + 2 * Real.exp (-(t ^ 2 / (4 * c))) :=
        add_le_add (hreal_tail (fun i ↦ (v i).re) hre_c) (hreal_tail (fun i ↦ (v i).im) him_c)
    _ = 4 * Real.exp (-(t ^ 2 / (4 * c))) := by ring

/-- Complex quadratic Hanson--Wright inequality: for mutually independent `K`-sub-Gaussian real
variables `X : n → Ω → ℝ` and complex matrix `A : Matrix n n ℂ` with `∑∑ ‖A i j‖^2 ≤ S` (`0 < S`),
the centered quadratic form `Xᵀ A X - ∑ (E X_i²) A_{ii}` obeys a sub-gamma Bernstein tail. -/
theorem measureReal_norm_complexQuadForm_sub_ge_le {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {P : Measure Ω} {X : n → Ω → ℝ} {K : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) K P)
    (A : Matrix n n ℂ) {S t : ℝ} (hS : 0 < S)
    (hAS : ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 ≤ S) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖(∑ i : n, ∑ j : n, (X i ω : ℂ) * A i j * (X j ω : ℂ)) -
        ∑ i : n, ((∫ ω', X i ω' ^ 2 ∂P : ℝ) : ℂ) * A i i‖} ≤
      4 * Real.exp (-(t ^ 2 / (4 * (512 * (K : ℝ) ^ 2 * S + 8 * (K : ℝ) * Real.sqrt S * t)))) := by
  classical
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Are : Matrix n n ℝ := Matrix.of fun i j ↦ (A i j).re
  let Aim : Matrix n n ℝ := Matrix.of fun i j ↦ (A i j).im
  have hQ_re (ω : Ω) :
      ((∑ i : n, ∑ j : n, (X i ω : ℂ) * A i j * (X j ω : ℂ)) -
        ∑ i : n, ((∫ ω', X i ω' ^ 2 ∂P : ℝ) : ℂ) * A i i).re =
      quadForm Are X ω - ∫ ω', quadForm Are X ω' ∂P := by
    rw [integral_quadForm_eq_sum_diag Are hindep (fun i ↦ (hX i).integrable)
      (fun i ↦ ((hX i).memLp 2).integrable_sq) (fun i ↦ (hX i).integral_eq_zero)]
    simp only [Complex.sub_re, Complex.re_sum, quadForm_def, Are, Matrix.of_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hQ_im (ω : Ω) :
      ((∑ i : n, ∑ j : n, (X i ω : ℂ) * A i j * (X j ω : ℂ)) -
        ∑ i : n, ((∫ ω', X i ω' ^ 2 ∂P : ℝ) : ℂ) * A i i).im =
      quadForm Aim X ω - ∫ ω', quadForm Aim X ω' ∂P := by
    rw [integral_quadForm_eq_sum_diag Aim hindep (fun i ↦ (hX i).integrable)
      (fun i ↦ ((hX i).memLp 2).integrable_sq) (fun i ↦ (hX i).integral_eq_zero)]
    simp only [Complex.sub_im, Complex.im_sum, quadForm_def, Aim, Matrix.of_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hbound_real (B : Matrix n n ℝ) (hB : ∑ i : n, ∑ j : n, B i j ^ 2 ≤ S) :
      P.real {ω | t / Real.sqrt 2 ≤ |quadForm B X ω - ∫ ω', quadForm B X ω' ∂P|} ≤
        2 * Real.exp (-(t ^ 2 / (4 * (512 * (K : ℝ) ^ 2 * S +
          8 * (K : ℝ) * Real.sqrt S * t)))) := by
    by_cases hB0 : B = 0
    · subst hB0
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp only [zero_div, zero_pow two_ne_zero, neg_zero, Real.exp_zero, mul_one]
        have h1 : P.real {ω | (0 : ℝ) ≤ |quadForm (0 : Matrix n n ℝ) X ω -
            ∫ ω', quadForm (0 : Matrix n n ℝ) X ω' ∂P|} ≤ 1 :=
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        linarith
      · have hempty : {ω | t / Real.sqrt 2 ≤ |quadForm (0 : Matrix n n ℝ) X ω -
            ∫ ω', quadForm (0 : Matrix n n ℝ) X ω' ∂P|} = ∅ := by
          ext ω; simp only [mem_ofPred_eq, quadForm_zero, integral_zero, sub_self, abs_zero,
            mem_empty_iff_false, iff_false, not_le]
          exact div_pos ht_pos (Real.sqrt_pos.mpr zero_lt_two)
        rw [hempty, measureReal_empty]; positivity
    · by_cases hK0 : (K : ℝ) = 0
      · simp only [hK0, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, div_zero, neg_zero,
          Real.exp_zero, mul_one]
        have h1 : P.real {ω | t / Real.sqrt 2 ≤ |quadForm B X ω - ∫ ω', quadForm B X ω' ∂P|} ≤ 1 :=
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        linarith
      · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK0)
        have hBsum_pos : 0 < ∑ i : n, ∑ j : n, B i j ^ 2 := by
          by_contra hle; push Not at hle; apply hB0; ext i j
          have h0 : ∑ i : n, ∑ j : n, B i j ^ 2 = 0 :=
            le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            sq_nonneg _).mp h0 i (Finset.mem_univ i)
          exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
            h1 j (Finset.mem_univ j))
        have hhw := hindep.measureReal_abs_quadForm_sub_integral_ge_le hX B
          (div_nonneg ht (Real.sqrt_nonneg 2))
        refine hhw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
        have hBop : ‖B‖ ≤ Real.sqrt S := (l2_opNorm_le_sqrt_sum_sq B).trans (Real.sqrt_le_sqrt hB)
        have htsq : (t / Real.sqrt 2) ^ 2 = t ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
        have htdiv : t / Real.sqrt 2 ≤ t :=
          div_le_self ht ((Real.le_sqrt zero_le_one zero_le_two).mpr (by norm_num))
        rw [htsq, neg_div, neg_le_neg_iff]
        have hden_pos : 0 < 2 * (512 * (K : ℝ) ^ 2 * (∑ i : n, ∑ j : n, B i j ^ 2) +
            8 * (K : ℝ) * ‖B‖ * (t / Real.sqrt 2)) := by positivity
        have hden_le : 2 * (512 * (K : ℝ) ^ 2 * (∑ i : n, ∑ j : n, B i j ^ 2) +
            8 * (K : ℝ) * ‖B‖ * (t / Real.sqrt 2)) ≤
            2 * (512 * (K : ℝ) ^ 2 * S + 8 * (K : ℝ) * Real.sqrt S * t) := by
          have h1 : 512 * (K : ℝ) ^ 2 * (∑ i : n, ∑ j : n, B i j ^ 2) ≤ 512 * (K : ℝ) ^ 2 * S :=
            mul_le_mul_of_nonneg_left hB (by positivity)
          have h2 : 8 * (K : ℝ) * ‖B‖ * (t / Real.sqrt 2) ≤ 8 * (K : ℝ) * Real.sqrt S * t :=
            mul_le_mul (mul_le_mul_of_nonneg_left hBop (by positivity)) htdiv
              (div_nonneg ht (Real.sqrt_nonneg 2)) (by positivity)
          linarith
        have hdenS_pos : 0 < 512 * (K : ℝ) ^ 2 * S + 8 * (K : ℝ) * Real.sqrt S * t := by positivity
        calc t ^ 2 / (4 * (512 * (K : ℝ) ^ 2 * S + 8 * (K : ℝ) * Real.sqrt S * t))
            = (t ^ 2 / 2) / (2 * (512 * (K : ℝ) ^ 2 * S + 8 * (K : ℝ) * Real.sqrt S * t)) := by
              field_simp [hdenS_pos.ne']; ring
          _ ≤ (t ^ 2 / 2) / (2 * (512 * (K : ℝ) ^ 2 * (∑ i : n, ∑ j : n, B i j ^ 2) +
                8 * (K : ℝ) * ‖B‖ * (t / Real.sqrt 2))) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hAre : ∑ i : n, ∑ j : n, Are i j ^ 2 ≤ S :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      dsimp only [Are, Matrix.of_apply]; rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (A i j)) 2).trans hAS
  have hAim : ∑ i : n, ∑ j : n, Aim i j ^ 2 ≤ S :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      dsimp only [Aim, Matrix.of_apply]; rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (A i j)) 2).trans hAS
  have hsub : {ω | t ≤ ‖(∑ i : n, ∑ j : n, (X i ω : ℂ) * A i j * (X j ω : ℂ)) -
      ∑ i : n, ((∫ ω', X i ω' ^ 2 ∂P : ℝ) : ℂ) * A i i‖} ⊆
      {ω | t / Real.sqrt 2 ≤ |quadForm Are X ω - ∫ ω', quadForm Are X ω' ∂P|} ∪
      {ω | t / Real.sqrt 2 ≤ |quadForm Aim X ω - ∫ ω', quadForm Aim X ω' ∂P|} := by
    intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hnot; push Not at hnot
    have hsq1 : (quadForm Are X ω - ∫ ω', quadForm Are X ω' ∂P) ^ 2 < t ^ 2 / 2 := by
      rw [← sq_abs]
      calc |quadForm Are X ω - ∫ ω', quadForm Are X ω' ∂P| ^ 2 < (t / Real.sqrt 2) ^ 2 :=
            pow_lt_pow_left₀ hnot.1 (abs_nonneg _) two_ne_zero
        _ = t ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
    have hsq2 : (quadForm Aim X ω - ∫ ω', quadForm Aim X ω' ∂P) ^ 2 < t ^ 2 / 2 := by
      rw [← sq_abs]
      calc |quadForm Aim X ω - ∫ ω', quadForm Aim X ω' ∂P| ^ 2 < (t / Real.sqrt 2) ^ 2 :=
            pow_lt_pow_left₀ hnot.2 (abs_nonneg _) two_ne_zero
        _ = t ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
    have hnorm_sq : ‖(∑ i : n, ∑ j : n, (X i ω : ℂ) * A i j * (X j ω : ℂ)) -
        ∑ i : n, ((∫ ω', X i ω' ^ 2 ∂P : ℝ) : ℂ) * A i i‖ ^ 2 =
        (quadForm Are X ω - ∫ ω', quadForm Are X ω' ∂P) ^ 2 +
        (quadForm Aim X ω - ∫ ω', quadForm Aim X ω' ∂P) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hQ_re ω, hQ_im ω]; ring
    linarith [pow_le_pow_left₀ ht hω 2, hnorm_sq, hsq1, hsq2]
  calc P.real {ω | t ≤ ‖(∑ i : n, ∑ j : n, (X i ω : ℂ) * A i j * (X j ω : ℂ)) -
          ∑ i : n, ((∫ ω', X i ω' ^ 2 ∂P : ℝ) : ℂ) * A i i‖}
      ≤ P.real {ω | t / Real.sqrt 2 ≤ |quadForm Are X ω - ∫ ω', quadForm Are X ω' ∂P|} +
          P.real {ω | t / Real.sqrt 2 ≤ |quadForm Aim X ω - ∫ ω', quadForm Aim X ω' ∂P|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 2 * Real.exp (-(t ^ 2 / (4 * (512 * (K : ℝ) ^ 2 * S +
          8 * (K : ℝ) * Real.sqrt S * t)))) +
        2 * Real.exp (-(t ^ 2 / (4 * (512 * (K : ℝ) ^ 2 * S +
          8 * (K : ℝ) * Real.sqrt S * t)))) :=
        add_le_add (hbound_real Are hAre) (hbound_real Aim hAim)
    _ = 4 * Real.exp (-(t ^ 2 / (4 * (512 * (K : ℝ) ^ 2 * S +
          8 * (K : ℝ) * Real.sqrt S * t)))) := by ring

/-- Simplified exponential tail for complex quadratic forms at threshold `u * K * √S` (`u ≥ 64`). -/
theorem measureReal_norm_complexQuadForm_sub_ge_le_of_ge {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] {P : Measure Ω} {X : n → Ω → ℝ} {K : ℝ≥0}
    (hindep : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) K P) (hK : 0 < (K : ℝ))
    (A : Matrix n n ℂ) {S u : ℝ} (hS : 0 < S)
    (hAS : ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 ≤ S) (hu : 64 ≤ u) :
    P.real {ω | u * (K : ℝ) * Real.sqrt S ≤
        ‖(∑ i : n, ∑ j : n, (X i ω : ℂ) * A i j * (X j ω : ℂ)) -
          ∑ i : n, ((∫ ω', X i ω' ^ 2 ∂P : ℝ) : ℂ) * A i i‖} ≤
      4 * Real.exp (-(u / 64)) := by
  have ht : 0 ≤ u * (K : ℝ) * Real.sqrt S := by positivity
  refine (measureReal_norm_complexQuadForm_sub_ge_le hindep hX A hS hAS ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num))
  have hKS : 0 < (K : ℝ) ^ 2 * S := by positivity
  have hsqS : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS.le
  have hden : 4 * (512 * (K : ℝ) ^ 2 * S +
      8 * (K : ℝ) * Real.sqrt S * (u * (K : ℝ) * Real.sqrt S)) =
      (2048 + 32 * u) * ((K : ℝ) ^ 2 * S) := by
    calc 4 * (512 * (K : ℝ) ^ 2 * S +
            8 * (K : ℝ) * Real.sqrt S * (u * (K : ℝ) * Real.sqrt S))
        = 4 * (512 * (K : ℝ) ^ 2 * S +
            8 * u * (K : ℝ) ^ 2 * (Real.sqrt S * Real.sqrt S)) := by ring
      _ = (2048 + 32 * u) * ((K : ℝ) ^ 2 * S) := by rw [hsqS]; ring
  have hnum : (u * (K : ℝ) * Real.sqrt S) ^ 2 = u ^ 2 * ((K : ℝ) ^ 2 * S) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hS.le]; ring
  rw [hden, hnum, mul_div_mul_right _ _ hKS.ne']
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 64) (by linarith : (0 : ℝ) < 2048 + 32 * u)]
  nlinarith

/-- Complex bilinear Hanson--Wright inequality for two jointly independent vectors `X` and `Y`
at threshold `u * K * √S` (`u ≥ 64`). -/
theorem measureReal_norm_complexBilinForm_ge_le_of_ge {Ω n m : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype m]
    {P : Measure Ω} {X : n → Ω → ℝ} {Y : m → Ω → ℝ} {K : ℝ≥0}
    (hindep : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, HasSubgaussianMGF (X i) K P) (hY : ∀ j, HasSubgaussianMGF (Y j) K P)
    (hK : 0 < (K : ℝ)) (A : Matrix n m ℂ) {S u : ℝ} (hS : 0 < S)
    (hAS : ∑ i : n, ∑ j : m, ‖A i j‖ ^ 2 ≤ S) (hu : 64 ≤ u) :
    P.real {ω | u * (K : ℝ) * Real.sqrt S ≤
        ‖∑ i : n, ∑ j : m, (X i ω : ℂ) * A i j * (Y j ω : ℂ)‖} ≤
      4 * Real.exp (-(u / 64)) := by
  let M : Matrix (n ⊕ m) (n ⊕ m) ℂ := Matrix.of fun a b ↦
    match a, b with
    | Sum.inl i, Sum.inr j => A i j
    | _, _ => 0
  have hXY : ∀ z : n ⊕ m, HasSubgaussianMGF (Sum.elim X Y z) K P := fun z ↦
    match z with
    | Sum.inl i => hX i
    | Sum.inr j => hY j
  have hdiag : ∀ z : n ⊕ m, M z z = 0 := fun z ↦ by cases z <;> rfl
  have hMS : ∑ a : n ⊕ m, ∑ b : n ⊕ m, ‖M a b‖ ^ 2 ≤ S := by
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    simpa [M] using hAS
  have hquad (ω : Ω) :
      (∑ a : n ⊕ m, ∑ b : n ⊕ m,
          (Sum.elim X Y a ω : ℂ) * M a b * (Sum.elim X Y b ω : ℂ)) -
        ∑ z : n ⊕ m, ((∫ ω', Sum.elim X Y z ω' ^ 2 ∂P : ℝ) : ℂ) * M z z =
      ∑ i : n, ∑ j : m, (X i ω : ℂ) * A i j * (Y j ω : ℂ) := by
    simp_rw [hdiag, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    simp [M]
  simpa only [hquad] using
    measureReal_norm_complexQuadForm_sub_ge_le_of_ge hindep hXY hK M hS hMS hu

end ComplexConcentration

end ProbabilityTheory
