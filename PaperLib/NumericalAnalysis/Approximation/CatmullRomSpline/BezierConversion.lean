module

public import PaperLib.NumericalAnalysis.Approximation.BezierBlossom.Univariate
public import PaperLib.NumericalAnalysis.Approximation.BezierCurve
public import PaperLib.NumericalAnalysis.Approximation.CatmullRomSpline.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Conversion Between Cubic Bézier Curves and Catmull–Rom Splines

This module develops exact algebraic and differential conversion formulas between cubic Bézier
curves and tension-parameterized cubic Catmull–Rom splines under standard Lean axioms, bridging
Bernstein-basis cubic Bézier curves (`NumericalAnalysis.cubicBezier`,
`NumericalAnalysis.bezierEval 3`, and `Bezier.evalCurve 3`) with `NumericalAnalysis.catmullRom`.

## Main declarations

* `NumericalAnalysis.cubicBezier`: degree-`3` Bézier curve over an arbitrary commutative ring `R`
  and `R`-module `V`, together with explicit expansion, bridges to
  `NumericalAnalysis.bezierEval 3` and `Bezier.evalCurve 3`, monomial matrix form, endpoint
  interpolation, convex-hull containment, and derivative formulas.
* `NumericalAnalysis.cubicBezierInvMatrix`: explicit inverse of
  `NumericalAnalysis.cubicBezierMatrix`.
* `NumericalAnalysis.catmullRomToBezierMatrix` and `NumericalAnalysis.catmullRomToBezierPoints`:
  conversion matrix and control-point map from Catmull–Rom control points to cubic Bézier control
  points for arbitrary tension `τ`, with exact curve identity and uniqueness.
* `NumericalAnalysis.bezierToCatmullRomMatrix`, `NumericalAnalysis.bezierToCatmullRomPoints`,
  and `NumericalAnalysis.catmullRomToBezierEquiv`: inverse conversion and `K`-linear equivalence
  for nonzero tension `τ ≠ 0`.
* Endpoint tangent preservation, `C¹` concatenation across single joins and multi-segment chains,
  cubic Hermite uniqueness, and characterization of the zero-tension (`τ = 0`) degeneracy.

## References

* Soroosh Tayebi Arasteh, Adam Kalisz, *Conversion Between Cubic Bezier Curves and Catmull-Rom
  Splines*, arXiv:2011.08232 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

open scoped Matrix

/-! ### 1. Cubic Bézier Curves and Bridges to General Bézier Evaluators -/

section CubicBezierBridge

/-- Cubic Bézier curve with control points `P : Fin 4 → V` over a commutative ring `R`, defined
via Mathlib's degree-`3` Bernstein polynomials `bernsteinPolynomial R 3 i`. -/
@[expose] noncomputable def cubicBezier {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (P : Fin 4 → V) (t : R) : V :=
  ∑ i : Fin 4, (bernsteinPolynomial R 3 i).eval t • P i

/-- Definitional unfolding of `cubicBezier`. -/
theorem cubicBezier_def {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (P : Fin 4 → V) :
    cubicBezier P = fun t ↦ ∑ i : Fin 4, (bernsteinPolynomial R 3 i).eval t • P i := rfl

/-- Pointwise evaluation of `cubicBezier`. -/
theorem cubicBezier_apply {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (P : Fin 4 → V) (t : R) :
    cubicBezier P t = ∑ i : Fin 4, (bernsteinPolynomial R 3 i).eval t • P i := rfl

/-- Explicit Bernstein-basis expansion of a cubic Bézier curve. -/
theorem cubicBezier_eq_explicit {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (P : Fin 4 → V) (t : R) :
    cubicBezier P t =
      (1 - t) ^ 3 • P 0 + (3 * t * (1 - t) ^ 2) • P 1 +
        (3 * t ^ 2 * (1 - t)) • P 2 + t ^ 3 • P 3 := by
  rw [cubicBezier_apply, Fin.sum_univ_four]
  simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  norm_num

/-- Bridge identifying real `cubicBezier P t` with `bezierEval 3 P t`. -/
theorem cubicBezier_eq_bezierEval {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Fin 4 → V) (t : ℝ) :
    cubicBezier P t = bezierEval 3 P t := by
  rw [cubicBezier_apply, bezierEval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bezierBasis_def]

/-- Bridge identifying real `cubicBezier P t` with `Bezier.evalCurve 3 P t`. -/
theorem cubicBezier_eq_evalCurve {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Fin 4 → V) (t : ℝ) :
    cubicBezier P t = Bezier.evalCurve 3 P t := by
  rw [cubicBezier_apply, Bezier.evalCurve_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Bezier.bernsteinEval_eq_eval_bernsteinPolynomial]

/-- Monomial power-basis matrix representation of `cubicBezier` in an `R`-module `V`. -/
theorem cubicBezier_eq_matrix {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (P : Fin 4 → V) (t : R) :
    cubicBezier P t =
      ∑ i : Fin 4, cubicPowerBasisVec t i • (∑ j : Fin 4, cubicBezierMatrix R i j • P j) := by
  rw [cubicBezier_eq_explicit, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, cubicPowerBasisVec_apply, cubicBezierMatrix_apply, Fin.isValue]
  dsimp
  module

/-- Scalar dot-product matrix form of `cubicBezier`. -/
theorem cubicBezier_eq_dotProduct {R : Type*} [CommRing R] (P : Fin 4 → R) (t : R) :
    cubicBezier P t = dotProduct (cubicPowerBasisVec t) (cubicBezierMatrix R *ᵥ P) := by
  rw [cubicBezier_eq_matrix]
  simp only [dotProduct, Matrix.mulVec, smul_eq_mul]

/-- Endpoint interpolation of `cubicBezier` at `t = 0`. -/
@[simp, grind =]
theorem cubicBezier_zero {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (P : Fin 4 → V) : cubicBezier P (0 : R) = P 0 := by
  rw [cubicBezier_eq_explicit]
  simp

/-- Endpoint interpolation of `cubicBezier` at `t = 1`. -/
@[simp, grind =]
theorem cubicBezier_one {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (P : Fin 4 → V) : cubicBezier P (1 : R) = P 3 := by
  rw [cubicBezier_eq_explicit]
  simp

/-- A cubic Bézier curve with constant control points evaluates to that constant point. -/
@[simp]
theorem cubicBezier_const {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (v : V) (t : R) : cubicBezier (fun _ ↦ v) t = v := by
  rw [cubicBezier_eq_explicit]
  module

/-- Convex-hull containment: for `t ∈ [0, 1]`, `cubicBezier P t` lies in the convex hull of its
control points. -/
theorem cubicBezier_mem_convexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Fin 4 → V) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cubicBezier P t ∈ convexHull ℝ (Set.range P) := by
  let tI : unitInterval := ⟨t, ht0, ht1⟩
  have hconv : Convex ℝ (convexHull ℝ (Set.range P)) := convex_convexHull ℝ (Set.range P)
  have hmem : cubicBezier P (tI : ℝ) = ∑ i : Fin 4, bernstein 3 i tI • P i := by
    rw [cubicBezier_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bernstein_apply]
    simp [bernsteinPolynomial]
  rw [show t = (tI : ℝ) by rfl, hmem]
  refine hconv.sum_mem (fun i _ ↦ bernstein_nonneg) ?_
    (fun i _ ↦ subset_convexHull ℝ (Set.range P) ⟨i, rfl⟩)
  simp

/-- Explicit derivative of a real-parameter cubic Bézier curve in any real normed space `V`. -/
theorem hasDerivAt_cubicBezier {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Fin 4 → V) (t : ℝ) :
    HasDerivAt (cubicBezier P)
      ((3 * (1 - t) ^ 2) • (P 1 - P 0) + (6 * t * (1 - t)) • (P 2 - P 1) +
        (3 * t ^ 2) • (P 3 - P 2)) t := by
  have hfun : cubicBezier P = fun s : ℝ ↦
      (1 - s) ^ 3 • P 0 + (3 * s * (1 - s) ^ 2) • P 1 +
        (3 * s ^ 2 * (1 - s)) • P 2 + s ^ 3 • P 3 :=
    funext (cubicBezier_eq_explicit P)
  rw [hfun]
  have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hd0 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3) (-(3 * (1 - t) ^ 2)) t := by
    have h := h1s.fun_pow 3
    norm_num at h
    exact h
  have hd1s : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
    simpa using (hasDerivAt_id t).const_mul 3
  have hd1p : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-(2 * (1 - t))) t := by
    have h := h1s.fun_pow 2
    norm_num at h
    exact h
  have hd1 : HasDerivAt (fun s : ℝ ↦ 3 * s * (1 - s) ^ 2)
      (3 * (1 - t) ^ 2 + 3 * t * (-(2 * (1 - t)))) t :=
    hd1s.fun_mul hd1p
  have hd2base : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_id t).fun_pow 2
  have hd2p : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
    have h := hd2base.const_mul 3
    rwa [show (3 : ℝ) * (2 * t) = 6 * t by ring] at h
  have hd2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 * (1 - s))
      (6 * t * (1 - t) + 3 * t ^ 2 * (-1)) t :=
    hd2p.fun_mul h1s
  have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
    simpa using (hasDerivAt_id t).fun_pow 3
  have hsum := (((hd0.smul_const (P 0)).fun_add (hd1.smul_const (P 1))).fun_add
    (hd2.smul_const (P 2))).fun_add (hd3.smul_const (P 3))
  convert hsum using 1
  module

/-- Initial tangent vector of a cubic Bézier curve at `t = 0`: `3 • (P 1 - P 0)`. -/
theorem hasDerivAt_cubicBezier_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Fin 4 → V) :
    HasDerivAt (cubicBezier P) ((3 : ℝ) • (P 1 - P 0)) (0 : ℝ) := by
  simpa using hasDerivAt_cubicBezier P (0 : ℝ)

/-- Terminal tangent vector of a cubic Bézier curve at `t = 1`: `3 • (P 3 - P 2)`. -/
theorem hasDerivAt_cubicBezier_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Fin 4 → V) :
    HasDerivAt (cubicBezier P) ((3 : ℝ) • (P 3 - P 2)) (1 : ℝ) := by
  simpa using hasDerivAt_cubicBezier P (1 : ℝ)

end CubicBezierBridge

/-! ### 2. Conversion Matrix Equation and Inverse of `cubicBezierMatrix` -/

section MatrixConversion

/-- Equivalence between pointwise curve equality `cubicBezier (A *ᵥ P') t = catmullRom τ P' t`
and the linear matrix equation `cubicBezierMatrix K * A = catmullRomMatrix K τ`. -/
theorem cubicBezier_eq_catmullRom_iff_matrix_eq {K : Type*} [Field K] [CharZero K] (τ : K)
    (A : Matrix (Fin 4) (Fin 4) K) :
    (∀ P' : Fin 4 → K, ∀ t : K, cubicBezier (A *ᵥ P') t = catmullRom τ P' t) ↔
      cubicBezierMatrix K * A = catmullRomMatrix K τ := by
  constructor
  · intro h
    ext i j
    have hj : ∀ t : K,
        cubicBezier (A *ᵥ Pi.single j (1 : K)) t = catmullRom τ (Pi.single j (1 : K)) t :=
      h (Pi.single j 1)
    have hcoef :
        (cubicBezierMatrix K * A) *ᵥ Pi.single j (1 : K) =
          catmullRomMatrix K τ *ᵥ Pi.single j (1 : K) := by
      refine (cubicPowerBasisVec_sum_eq_iff (K := K) (V := K)
        ((cubicBezierMatrix K * A) *ᵥ Pi.single j 1)
        (catmullRomMatrix K τ *ᵥ Pi.single j 1)).mp fun t ↦ ?_
      have h1 := hj t
      rw [cubicBezier_eq_dotProduct, catmullRom_eq_dotProduct, Matrix.mulVec_mulVec] at h1
      simpa [dotProduct, smul_eq_mul] using h1
    have hi := congrFun hcoef i
    simpa [Matrix.mulVec_single] using hi
  · intro h P' t
    rw [cubicBezier_eq_dotProduct, catmullRom_eq_dotProduct, Matrix.mulVec_mulVec, h]

/-- Explicit inverse of `cubicBezierMatrix` over a field `K`. -/
def cubicBezierInvMatrix (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then (3 : K)⁻¹ else 0)
    else if i.val = 2 then
      (if j.val = 0 then 1 else if j.val = 1 then 2 * (3 : K)⁻¹ else if j.val =
          2 then (3 : K)⁻¹ else 0)
    else 1

/-- Definitional unfolding of `cubicBezierInvMatrix`. -/
theorem cubicBezierInvMatrix_def (K : Type*) [Field K] :
    cubicBezierInvMatrix K = Matrix.of fun i j ↦
      if i.val = 0 then (if j.val = 0 then 1 else 0)
      else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then (3 : K)⁻¹ else 0)
      else if i.val = 2 then
        (if j.val = 0 then 1
        else if j.val = 1 then 2 * (3 : K)⁻¹
        else if j.val = 2 then (3 : K)⁻¹
        else 0)
      else 1 := by
  unfold cubicBezierInvMatrix; rfl

/-- Entrywise evaluation of `cubicBezierInvMatrix`. -/
@[simp, grind =]
theorem cubicBezierInvMatrix_apply (K : Type*) [Field K] (i j : Fin 4) :
    cubicBezierInvMatrix K i j =
      if i.val = 0 then (if j.val = 0 then 1 else 0)
      else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then (3 : K)⁻¹ else 0)
      else if i.val = 2 then
        (if j.val = 0 then 1
        else if j.val = 1 then 2 * (3 : K)⁻¹
        else if j.val = 2 then (3 : K)⁻¹
        else 0)
      else 1 := by
  unfold cubicBezierInvMatrix; rfl

/-- Left-inverse identity `cubicBezierInvMatrix K * cubicBezierMatrix K = 1`. -/
theorem cubicBezierInvMatrix_mul_cubicBezierMatrix (K : Type*) [Field K] [CharZero K] :
    cubicBezierInvMatrix K * cubicBezierMatrix K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Right-inverse identity `cubicBezierMatrix K * cubicBezierInvMatrix K = 1`. -/
theorem cubicBezierMatrix_mul_cubicBezierInvMatrix (K : Type*) [Field K] [CharZero K] :
    cubicBezierMatrix K * cubicBezierInvMatrix K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Determinant of the lower-triangular cubic Bézier matrix `cubicBezierMatrix R` is `9`. -/
theorem det_cubicBezierMatrix (R : Type*) [CommRing R] :
    (cubicBezierMatrix R).det = 9 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  norm_num

/-- Invertibility of `cubicBezierMatrix K` over a characteristic-zero field `K`. -/
theorem isUnit_cubicBezierMatrix (K : Type*) [Field K] [CharZero K] :
    IsUnit (cubicBezierMatrix K) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_cubicBezierMatrix]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Matrix inverse `(cubicBezierMatrix K)⁻¹` equals `cubicBezierInvMatrix K`. -/
theorem inv_cubicBezierMatrix (K : Type*) [Field K] [CharZero K] :
    (cubicBezierMatrix K)⁻¹ = cubicBezierInvMatrix K :=
  Matrix.inv_eq_left_inv (cubicBezierInvMatrix_mul_cubicBezierMatrix K)

/-- Conversion matrix from Catmull–Rom control points to cubic Bézier control points for
tension `τ`. -/
def catmullRomToBezierMatrix (K : Type*) [Field K] (τ : K) : Matrix (Fin 4) (Fin 4) K :=
  (6 : K)⁻¹ • Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 1 then 6 else 0)
    else if i.val = 1 then (if j.val = 0 then -τ else if j.val = 1 then 6 else if j.val =
        2 then τ else 0)
    else if i.val = 2 then (if j.val = 1 then τ else if j.val = 2 then 6 else if j.val =
        3 then -τ else 0)
    else (if j.val = 2 then 6 else 0)

/-- Definitional unfolding of `catmullRomToBezierMatrix`. -/
theorem catmullRomToBezierMatrix_def (K : Type*) [Field K] (τ : K) :
    catmullRomToBezierMatrix K τ = (6 : K)⁻¹ • Matrix.of fun i j ↦
      if i.val = 0 then (if j.val = 1 then 6 else 0)
      else if i.val = 1 then
        (if j.val = 0 then -τ else if j.val = 1 then 6 else if j.val = 2 then τ else 0)
      else if i.val = 2 then
        (if j.val = 1 then τ else if j.val = 2 then 6 else if j.val = 3 then -τ else 0)
      else (if j.val = 2 then 6 else 0) := by
  unfold catmullRomToBezierMatrix; rfl

/-- Entrywise evaluation of `catmullRomToBezierMatrix`. -/
@[simp, grind =]
theorem catmullRomToBezierMatrix_apply (K : Type*) [Field K] (τ : K) (i j : Fin 4) :
    catmullRomToBezierMatrix K τ i j = (6 : K)⁻¹ *
      if i.val = 0 then (if j.val = 1 then 6 else 0)
      else if i.val = 1 then
        (if j.val = 0 then -τ else if j.val = 1 then 6 else if j.val = 2 then τ else 0)
      else if i.val = 2 then
        (if j.val = 1 then τ else if j.val = 2 then 6 else if j.val = 3 then -τ else 0)
      else (if j.val = 2 then 6 else 0) := by
  unfold catmullRomToBezierMatrix; rfl

/-- Explicit product `cubicBezierInvMatrix K * catmullRomMatrix K τ = catmullRomToBezierMatrix K τ`.
-/
theorem cubicBezierInvMatrix_mul_catmullRomMatrix (K : Type*) [Field K] [CharZero K] (τ : K) :
    cubicBezierInvMatrix K * catmullRomMatrix K τ = catmullRomToBezierMatrix K τ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

/-- Fundamental matrix equation `cubicBezierMatrix K * catmullRomToBezierMatrix K τ =
catmullRomMatrix K τ`. -/
theorem cubicBezierMatrix_mul_catmullRomToBezierMatrix (K : Type*) [Field K] [CharZero K] (τ : K) :
    cubicBezierMatrix K * catmullRomToBezierMatrix K τ = catmullRomMatrix K τ := by
  calc
    cubicBezierMatrix K * catmullRomToBezierMatrix K τ
      = cubicBezierMatrix K * (cubicBezierInvMatrix K * catmullRomMatrix K τ) := by
          rw [cubicBezierInvMatrix_mul_catmullRomMatrix]
    _ = (cubicBezierMatrix K * cubicBezierInvMatrix K) * catmullRomMatrix K τ := by
          rw [Matrix.mul_assoc]
    _ = catmullRomMatrix K τ := by
          rw [cubicBezierMatrix_mul_cubicBezierInvMatrix, Matrix.one_mul]

/-- Determinant of `catmullRomToBezierMatrix K τ` is `τ ^ 2 / 36`. -/
theorem det_catmullRomToBezierMatrix (K : Type*) [Field K] [CharZero K] (τ : K) :
    (catmullRomToBezierMatrix K τ).det = τ ^ 2 / 36 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  field_simp
  ring

end MatrixConversion

/-! ### 3. Catmull–Rom to Bézier Control-Point Conversion -/

section CatmullRomToBezier

private theorem fin4_eq_iff {α : Type*} (f g : Fin 4 → α) :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩,
   fun ⟨h0, h1, h2, h3⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩

/-- Control-point conversion map from Catmull–Rom control points `P' : Fin 4 → V` with tension
`τ` to cubic Bézier control points. -/
def catmullRomToBezierPoints {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) : Fin 4 → V :=
  fun i ↦
    if i.val = 0 then P' 1
    else if i.val = 1 then P' 1 + (τ / 6) • (P' 2 - P' 0)
    else if i.val = 2 then P' 2 - (τ / 6) • (P' 3 - P' 1)
    else P' 2

/-- Definitional unfolding of `catmullRomToBezierPoints`. -/
theorem catmullRomToBezierPoints_def {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) :
    catmullRomToBezierPoints τ P' = fun i ↦
      if i.val = 0 then P' 1
      else if i.val = 1 then P' 1 + (τ / 6) • (P' 2 - P' 0)
      else if i.val = 2 then P' 2 - (τ / 6) • (P' 3 - P' 1)
      else P' 2 := by
  unfold catmullRomToBezierPoints; rfl

/-- Entrywise evaluation of `catmullRomToBezierPoints`. -/
@[simp, grind =]
theorem catmullRomToBezierPoints_apply {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) (i : Fin 4) :
    catmullRomToBezierPoints τ P' i =
      if i.val = 0 then P' 1
      else if i.val = 1 then P' 1 + (τ / 6) • (P' 2 - P' 0)
      else if i.val = 2 then P' 2 - (τ / 6) • (P' 3 - P' 1)
      else P' 2 := by
  unfold catmullRomToBezierPoints; rfl

/-- Component `0` of `catmullRomToBezierPoints`. -/
theorem catmullRomToBezierPoints_idx0 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) :
    catmullRomToBezierPoints τ P' 0 = P' 1 := by simp

/-- Component `1` of `catmullRomToBezierPoints`. -/
theorem catmullRomToBezierPoints_idx1 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) :
    catmullRomToBezierPoints τ P' 1 = P' 1 + (τ / 6) • (P' 2 - P' 0) := by simp

/-- Component `2` of `catmullRomToBezierPoints`. -/
theorem catmullRomToBezierPoints_idx2 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) :
    catmullRomToBezierPoints τ P' 2 = P' 2 - (τ / 6) • (P' 3 - P' 1) := by simp

/-- Component `3` of `catmullRomToBezierPoints`. -/
theorem catmullRomToBezierPoints_idx3 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P' : Fin 4 → V) :
    catmullRomToBezierPoints τ P' 3 = P' 2 := by simp

/-- Entrywise matrix action of `catmullRomToBezierPoints` on any `K`-module `V`. -/
theorem catmullRomToBezierPoints_eq_matrix_smul {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (τ : K) (P' : Fin 4 → V) (i : Fin 4) :
    catmullRomToBezierPoints τ P' i = ∑ j : Fin 4, catmullRomToBezierMatrix K τ i j • P' j := by
  have h6p : (6 : K)⁻¹ * τ = τ / 6 := by field_simp
  have h6n : (6 : K)⁻¹ * -τ = -(τ / 6) := by field_simp
  fin_cases i
  · simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four, h6p, h6n]
    module
  · simp [Fin.sum_univ_four, h6p, h6n]
    module
  · simp [Fin.sum_univ_four]

/-- Scalar matrix-vector form `catmullRomToBezierPoints τ P' = catmullRomToBezierMatrix K τ *ᵥ P'`.
-/
theorem catmullRomToBezierPoints_eq_mulVec {K : Type*} [Field K] [CharZero K] (τ : K)
    (P' : Fin 4 → K) :
    catmullRomToBezierPoints τ P' = catmullRomToBezierMatrix K τ *ᵥ P' := by
  ext i
  simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using
    catmullRomToBezierPoints_eq_matrix_smul τ P' i

/-- Main Catmull–Rom-to-Bézier conversion theorem: for every tension `τ : K`, control-point
quadruple `P' : Fin 4 → V`, and parameter `t : K`, the cubic Bézier curve on
`catmullRomToBezierPoints τ P'` equals `catmullRom τ P' t`. -/
theorem cubicBezier_catmullRomToBezierPoints {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (τ : K) (P' : Fin 4 → V) (t : K) :
    cubicBezier (catmullRomToBezierPoints τ P') t = catmullRom τ P' t := by
  rw [cubicBezier_eq_matrix, catmullRom_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp_rw [catmullRomToBezierPoints_eq_matrix_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M i k)
    (cubicBezierMatrix_mul_catmullRomToBezierMatrix K τ)

/-- Real Catmull–Rom-to-Bézier conversion identity for `bezierEval 3`. -/
theorem bezierEval_catmullRomToBezierPoints {V : Type*} [AddCommGroup V] [Module ℝ V]
    (τ : ℝ) (P' : Fin 4 → V) (t : ℝ) :
    bezierEval 3 (catmullRomToBezierPoints τ P') t = catmullRom τ P' t := by
  rw [← cubicBezier_eq_bezierEval]
  exact cubicBezier_catmullRomToBezierPoints τ P' t

/-- Real Catmull–Rom-to-Bézier conversion identity for `Bezier.evalCurve 3`. -/
theorem evalCurve_catmullRomToBezierPoints {V : Type*} [AddCommGroup V] [Module ℝ V]
    (τ : ℝ) (P' : Fin 4 → V) (t : ℝ) :
    Bezier.evalCurve 3 (catmullRomToBezierPoints τ P') t = catmullRom τ P' t := by
  rw [← cubicBezier_eq_evalCurve]
  exact cubicBezier_catmullRomToBezierPoints τ P' t

/-- Uniqueness of the converted Bézier control points: if `cubicBezier P t = catmullRom τ P' t`
for all `t : K`, then `P = catmullRomToBezierPoints τ P'`. -/
theorem eq_catmullRomToBezierPoints_of_cubicBezier_eq_catmullRom {K : Type*} {V : Type*}
    [Field K] [CharZero K] [AddCommGroup V] [Module K V] (τ : K) (P P' : Fin 4 → V)
    (h : ∀ t : K, cubicBezier P t = catmullRom τ P' t) :
    P = catmullRomToBezierPoints τ P' := by
  have hdiff : ∀ t : K,
      ∑ i : Fin 4, cubicPowerBasisVec t i •
        (∑ j : Fin 4, cubicBezierMatrix K i j • (P j - catmullRomToBezierPoints τ P' j)) = 0 := by
    intro t
    have ht : cubicBezier P t = cubicBezier (catmullRomToBezierPoints τ P') t := by
      rw [h t, cubicBezier_catmullRomToBezierPoints]
    rw [cubicBezier_eq_matrix, cubicBezier_eq_matrix] at ht
    calc
      ∑ i : Fin 4, cubicPowerBasisVec t i •
          ∑ j : Fin 4, cubicBezierMatrix K i j • (P j - catmullRomToBezierPoints τ P' j)
        = ∑ i : Fin 4, (cubicPowerBasisVec t i • ∑ j : Fin 4, cubicBezierMatrix K i j • P j -
            cubicPowerBasisVec t i •
              ∑ j : Fin 4, cubicBezierMatrix K i j • catmullRomToBezierPoints τ P' j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [smul_sub, Finset.sum_sub_distrib]
      _ = 0 := by rw [Finset.sum_sub_distrib, ht, sub_self]
  have hcoef : ∀ i : Fin 4,
      (∑ j : Fin 4, cubicBezierMatrix K i j • (P j - catmullRomToBezierPoints τ P' j)) = 0 := by
    have hz :=
      cubicPowerBasisVec_sum_eq_zero_of_eval (hdiff 0) (hdiff 1) (hdiff 2) (hdiff 3)
    exact congrFun hz
  ext k
  rw [← sub_eq_zero]
  have hinv := congrArg (fun x : Fin 4 → V ↦ ∑ i : Fin 4, cubicBezierInvMatrix K k i • x i)
    (funext hcoef)
  simp only [smul_zero, Finset.sum_const_zero] at hinv
  have hid :
      (∑ i : Fin 4, cubicBezierInvMatrix K k i •
        ∑ j : Fin 4, cubicBezierMatrix K i j • (P j - catmullRomToBezierPoints τ P' j)) =
      P k - catmullRomToBezierPoints τ P' k := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hmul : ∀ j : Fin 4,
        (∑ i : Fin 4, cubicBezierInvMatrix K k i * cubicBezierMatrix K i j) =
          if k = j then 1 else 0 := by
      intro j
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M k j)
          (cubicBezierInvMatrix_mul_cubicBezierMatrix K)
    simp_rw [← Finset.sum_smul, hmul]
    simp
  exact hid ▸ hinv

/-- Uniqueness of the converted Bézier control points for `bezierEval 3`. -/
theorem eq_catmullRomToBezierPoints_of_bezierEval_eq_catmullRom {V : Type*}
    [AddCommGroup V] [Module ℝ V] (τ : ℝ) (P P' : Fin 4 → V)
    (h : ∀ t : ℝ, bezierEval 3 P t = catmullRom τ P' t) :
    P = catmullRomToBezierPoints τ P' := by
  refine eq_catmullRomToBezierPoints_of_cubicBezier_eq_catmullRom τ P P' fun t ↦ ?_
  rw [cubicBezier_eq_bezierEval]
  exact h t

/-- Specialization of `catmullRomToBezierPoints` at zero tension `τ = 0`. -/
@[simp]
theorem catmullRomToBezierPoints_zero_tension {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (P' : Fin 4 → V) :
    catmullRomToBezierPoints (0 : K) P' = ![P' 1, P' 1, P' 2, P' 2] := by
  rw [fin4_eq_iff]
  simp

/-- Specialization of `catmullRomToBezierPoints` at unit tension `τ = 1`. -/
theorem catmullRomToBezierPoints_one_eq {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (P' : Fin 4 → V) :
    catmullRomToBezierPoints (1 : K) P' =
      ![P' 1, P' 1 + (1 / 6 : K) • (P' 2 - P' 0), P' 2 - (1 / 6 : K) • (P' 3 - P' 1),
        P' 2] := by
  rw [fin4_eq_iff]
  simp

end CatmullRomToBezier

/-! ### 4. Bézier to Catmull–Rom Conversion and Linear Equivalence (`τ ≠ 0`) -/

section BezierToCatmullRom

/-- Inverse conversion matrix from cubic Bézier control points to Catmull–Rom control points for
nonzero tension `τ`. -/
def bezierToCatmullRomMatrix (K : Type*) [Field K] (τ : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 6 / τ | 0, 1 => -(6 / τ) | 0, 3 => 1
    | 1, 0 => (1 : K)
    | 2, 3 => 1
    | 3, 0 => 1     | 3, 2 => -(6 / τ) | 3, 3 => 6 / τ
    | _, _ => 0

/-- Definitional unfolding of `bezierToCatmullRomMatrix`. -/
theorem bezierToCatmullRomMatrix_def (K : Type*) [Field K] (τ : K) :
    bezierToCatmullRomMatrix K τ = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => 6 / τ | 0, 1 => -(6 / τ) | 0, 3 => 1
      | 1, 0 => (1 : K)
      | 2, 3 => 1
      | 3, 0 => 1     | 3, 2 => -(6 / τ) | 3, 3 => 6 / τ
      | _, _ => 0 := by
  unfold bezierToCatmullRomMatrix; rfl

/-- Entrywise evaluation of `bezierToCatmullRomMatrix`. -/
@[simp, grind =]
theorem bezierToCatmullRomMatrix_apply (K : Type*) [Field K] (τ : K) (i j : Fin 4) :
    bezierToCatmullRomMatrix K τ i j = match i.val, j.val with
      | 0, 0 => 6 / τ | 0, 1 => -(6 / τ) | 0, 3 => 1
      | 1, 0 => (1 : K)
      | 2, 3 => 1
      | 3, 0 => 1     | 3, 2 => -(6 / τ) | 3, 3 => 6 / τ
      | _, _ => 0 := by
  unfold bezierToCatmullRomMatrix; rfl

/-- Left-inverse identity `bezierToCatmullRomMatrix K τ * catmullRomToBezierMatrix K τ = 1` for
`τ ≠ 0`. -/
theorem bezierToCatmullRomMatrix_mul_catmullRomToBezierMatrix (K : Type*) [Field K] [CharZero K]
    {τ : K} (hτ : τ ≠ 0) :
    bezierToCatmullRomMatrix K τ * catmullRomToBezierMatrix K τ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

/-- Right-inverse identity `catmullRomToBezierMatrix K τ * bezierToCatmullRomMatrix K τ = 1` for
`τ ≠ 0`. -/
theorem catmullRomToBezierMatrix_mul_bezierToCatmullRomMatrix (K : Type*) [Field K] [CharZero K]
    {τ : K} (hτ : τ ≠ 0) :
    catmullRomToBezierMatrix K τ * bezierToCatmullRomMatrix K τ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

/-- Matrix inverse `(catmullRomToBezierMatrix K τ)⁻¹ = bezierToCatmullRomMatrix K τ` for `τ ≠ 0`.
-/
theorem inv_catmullRomToBezierMatrix (K : Type*) [Field K] [CharZero K] {τ : K} (hτ : τ ≠ 0) :
    (catmullRomToBezierMatrix K τ)⁻¹ = bezierToCatmullRomMatrix K τ :=
  Matrix.inv_eq_left_inv (bezierToCatmullRomMatrix_mul_catmullRomToBezierMatrix K hτ)

/-- Control-point conversion map from cubic Bézier control points `P : Fin 4 → V` to tension-`τ`
Catmull–Rom control points. -/
def bezierToCatmullRomPoints {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) : Fin 4 → V :=
  fun i ↦
    if i.val = 0 then P 3 + (6 / τ) • (P 0 - P 1)
    else if i.val = 1 then P 0
    else if i.val = 2 then P 3
    else P 0 + (6 / τ) • (P 3 - P 2)

/-- Definitional unfolding of `bezierToCatmullRomPoints`. -/
theorem bezierToCatmullRomPoints_def {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) :
    bezierToCatmullRomPoints τ P = fun i ↦
      if i.val = 0 then P 3 + (6 / τ) • (P 0 - P 1)
      else if i.val = 1 then P 0
      else if i.val = 2 then P 3
      else P 0 + (6 / τ) • (P 3 - P 2) := by
  unfold bezierToCatmullRomPoints; rfl

/-- Entrywise evaluation of `bezierToCatmullRomPoints`. -/
@[simp, grind =]
theorem bezierToCatmullRomPoints_apply {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) (i : Fin 4) :
    bezierToCatmullRomPoints τ P i =
      if i.val = 0 then P 3 + (6 / τ) • (P 0 - P 1)
      else if i.val = 1 then P 0
      else if i.val = 2 then P 3
      else P 0 + (6 / τ) • (P 3 - P 2) := by
  unfold bezierToCatmullRomPoints; rfl

/-- Component `0` of `bezierToCatmullRomPoints`. -/
theorem bezierToCatmullRomPoints_idx0 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) :
    bezierToCatmullRomPoints τ P 0 = P 3 + (6 / τ) • (P 0 - P 1) := by simp

/-- Component `1` of `bezierToCatmullRomPoints`. -/
theorem bezierToCatmullRomPoints_idx1 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) :
    bezierToCatmullRomPoints τ P 1 = P 0 := by simp

/-- Component `2` of `bezierToCatmullRomPoints`. -/
theorem bezierToCatmullRomPoints_idx2 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) :
    bezierToCatmullRomPoints τ P 2 = P 3 := by simp

/-- Component `3` of `bezierToCatmullRomPoints`. -/
theorem bezierToCatmullRomPoints_idx3 {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (τ : K) (P : Fin 4 → V) :
    bezierToCatmullRomPoints τ P 3 = P 0 + (6 / τ) • (P 3 - P 2) := by simp

/-- Specialization of `bezierToCatmullRomPoints` at unit tension `τ = 1`. -/
theorem bezierToCatmullRomPoints_one_eq {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (P : Fin 4 → V) :
    bezierToCatmullRomPoints (1 : K) P =
      ![P 3 + (6 : K) • (P 0 - P 1), P 0, P 3, P 0 + (6 : K) • (P 3 - P 2)] := by
  rw [fin4_eq_iff]
  simp

/-- Scalar matrix-vector form `bezierToCatmullRomPoints τ P = bezierToCatmullRomMatrix K τ *ᵥ P`.
-/
theorem bezierToCatmullRomPoints_eq_mulVec {K : Type*} [Field K] (τ : K) (P : Fin 4 → K) :
    bezierToCatmullRomPoints τ P = bezierToCatmullRomMatrix K τ *ᵥ P := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Left round-trip identity: converting Catmull–Rom control points to Bézier and back recovers
the original control points whenever `τ ≠ 0`. -/
theorem bezierToCatmullRomPoints_catmullRomToBezierPoints {K : Type*} {V : Type*} [Field K]
    [CharZero K] [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0) (P' : Fin 4 → V) :
    bezierToCatmullRomPoints τ (catmullRomToBezierPoints τ P') = P' := by
  have hmul : (6 / τ) * (τ / 6) = 1 := by field_simp
  rw [fin4_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bezierToCatmullRomPoints_idx0, catmullRomToBezierPoints_idx3,
      catmullRomToBezierPoints_idx0, catmullRomToBezierPoints_idx1]
    rw [show P' 1 - (P' 1 + (τ / 6) • (P' 2 - P' 0)) = -((τ / 6) • (P' 2 - P' 0)) by module,
      smul_neg, smul_smul, hmul]
    module
  · rw [bezierToCatmullRomPoints_idx1, catmullRomToBezierPoints_idx0]
  · rw [bezierToCatmullRomPoints_idx2, catmullRomToBezierPoints_idx3]
  · rw [bezierToCatmullRomPoints_idx3, catmullRomToBezierPoints_idx0,
      catmullRomToBezierPoints_idx3, catmullRomToBezierPoints_idx2]
    rw [show P' 2 - (P' 2 - (τ / 6) • (P' 3 - P' 1)) = (τ / 6) • (P' 3 - P' 1) by module,
      smul_smul, hmul]
    module

/-- Right round-trip identity: converting Bézier control points to Catmull–Rom and back recovers
the original Bézier control points whenever `τ ≠ 0`. -/
theorem catmullRomToBezierPoints_bezierToCatmullRomPoints {K : Type*} {V : Type*} [Field K]
    [CharZero K] [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0) (P : Fin 4 → V) :
    catmullRomToBezierPoints τ (bezierToCatmullRomPoints τ P) = P := by
  have hmul : (τ / 6) * (6 / τ) = 1 := by field_simp
  rw [fin4_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [catmullRomToBezierPoints_idx0, bezierToCatmullRomPoints_idx1]
  · rw [catmullRomToBezierPoints_idx1, bezierToCatmullRomPoints_idx1,
      bezierToCatmullRomPoints_idx2, bezierToCatmullRomPoints_idx0]
    rw [show P 3 - (P 3 + (6 / τ) • (P 0 - P 1)) = -((6 / τ) • (P 0 - P 1)) by module,
      smul_neg, smul_smul, hmul]
    module
  · rw [catmullRomToBezierPoints_idx2, bezierToCatmullRomPoints_idx2,
      bezierToCatmullRomPoints_idx3, bezierToCatmullRomPoints_idx1]
    rw [show P 0 + (6 / τ) • (P 3 - P 2) - P 0 = (6 / τ) • (P 3 - P 2) by module,
      smul_smul, hmul]
    module
  · rw [catmullRomToBezierPoints_idx3, bezierToCatmullRomPoints_idx2]

/-- Main Bézier-to-Catmull–Rom conversion theorem: for every `τ ≠ 0`, control-point quadruple
`P : Fin 4 → V`, and parameter `t : K`, the Catmull–Rom spline on `bezierToCatmullRomPoints τ P`
equals `cubicBezier P t`. -/
theorem catmullRom_bezierToCatmullRomPoints {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0) (P : Fin 4 → V) (t : K) :
    catmullRom τ (bezierToCatmullRomPoints τ P) t = cubicBezier P t := by
  rw [← cubicBezier_catmullRomToBezierPoints τ (bezierToCatmullRomPoints τ P) t,
    catmullRomToBezierPoints_bezierToCatmullRomPoints hτ P]

/-- Specialization of `catmullRom_bezierToCatmullRomPoints` at unit tension `τ = 1`. -/
theorem catmullRom_one_bezierToCatmullRomPoints {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (P : Fin 4 → V) (t : K) :
    catmullRom (1 : K) (bezierToCatmullRomPoints (1 : K) P) t = cubicBezier P t :=
  catmullRom_bezierToCatmullRomPoints (one_ne_zero : (1 : K) ≠ 0) P t

/-- Uniqueness of the converted Catmull–Rom control points for `τ ≠ 0`. -/
theorem eq_bezierToCatmullRomPoints_of_catmullRom_eq_cubicBezier {K : Type*} {V : Type*}
    [Field K] [CharZero K] [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0)
    (P' P : Fin 4 → V) (h : ∀ t : K, catmullRom τ P' t = cubicBezier P t) :
    P' = bezierToCatmullRomPoints τ P := by
  have h1 : P = catmullRomToBezierPoints τ P' :=
    eq_catmullRomToBezierPoints_of_cubicBezier_eq_catmullRom τ P P' (fun t ↦ (h t).symm)
  rw [h1, bezierToCatmullRomPoints_catmullRomToBezierPoints hτ P']

/-- Uniqueness of the converted Catmull–Rom control points relative to `bezierEval 3` for `τ ≠ 0`.
-/
theorem eq_bezierToCatmullRomPoints_of_catmullRom_eq_bezierEval {V : Type*}
    [AddCommGroup V] [Module ℝ V] {τ : ℝ} (hτ : τ ≠ 0)
    (P' P : Fin 4 → V) (h : ∀ t : ℝ, catmullRom τ P' t = bezierEval 3 P t) :
    P' = bezierToCatmullRomPoints τ P := by
  refine eq_bezierToCatmullRomPoints_of_catmullRom_eq_cubicBezier hτ P' P fun t ↦ ?_
  rw [cubicBezier_eq_bezierEval]
  exact h t

/-- Bundled `K`-linear equivalence `catmullRomToBezierEquiv hτ : (Fin 4 → V) ≃ₗ[K] (Fin 4 → V)`
between Catmull–Rom control-point quadruples and cubic Bézier control-point quadruples for `τ ≠ 0`.
-/
@[expose] def catmullRomToBezierEquiv {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0) : (Fin 4 → V) ≃ₗ[K] (Fin 4 → V) where
  toFun := catmullRomToBezierPoints τ
  invFun := bezierToCatmullRomPoints τ
  map_add' P Q := by
    rw [fin4_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, catmullRomToBezierPoints_idx0]
    · simp only [Pi.add_apply, catmullRomToBezierPoints_idx1]; module
    · simp only [Pi.add_apply, catmullRomToBezierPoints_idx2]; module
    · simp only [Pi.add_apply, catmullRomToBezierPoints_idx3]
  map_smul' c P := by
    rw [fin4_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, RingHom.id_apply, catmullRomToBezierPoints_idx0]
    · simp only [Pi.smul_apply, RingHom.id_apply, catmullRomToBezierPoints_idx1]; module
    · simp only [Pi.smul_apply, RingHom.id_apply, catmullRomToBezierPoints_idx2]; module
    · simp only [Pi.smul_apply, RingHom.id_apply, catmullRomToBezierPoints_idx3]
  left_inv := bezierToCatmullRomPoints_catmullRomToBezierPoints hτ
  right_inv := catmullRomToBezierPoints_bezierToCatmullRomPoints hτ

/-- Evaluation of `catmullRomToBezierEquiv`. -/
@[simp]
theorem catmullRomToBezierEquiv_apply {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0) (P' : Fin 4 → V) :
    catmullRomToBezierEquiv hτ P' = catmullRomToBezierPoints τ P' := rfl

/-- Inverse evaluation of `catmullRomToBezierEquiv`. -/
@[simp]
theorem catmullRomToBezierEquiv_symm_apply {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {τ : K} (hτ : τ ≠ 0) (P : Fin 4 → V) :
    (catmullRomToBezierEquiv (V := V) hτ).symm P = bezierToCatmullRomPoints τ P := rfl

end BezierToCatmullRom

/-! ### 5. Tangent Preservation, `C¹` Concatenation, Hermite Uniqueness, and Zero Tension -/

section SmoothnessAndDegeneracy

/-- Initial tangent of a converted cubic Bézier curve at `t = 0` matches the Catmull–Rom
departure tangent `(τ / 2) • (P' 2 - P' 0)`. -/
theorem hasDerivAt_cubicBezier_catmullRomToBezierPoints_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (τ : ℝ) (P' : Fin 4 → V) :
    HasDerivAt (cubicBezier (catmullRomToBezierPoints τ P'))
      ((τ / 2) • (P' 2 - P' 0)) (0 : ℝ) := by
  have h := hasDerivAt_cubicBezier_zero (catmullRomToBezierPoints τ P')
  convert h using 1
  rw [catmullRomToBezierPoints_idx1, catmullRomToBezierPoints_idx0]
  rw [show P' 1 + (τ / 6) • (P' 2 - P' 0) - P' 1 = (τ / 6) • (P' 2 - P' 0) by module, smul_smul]
  congr 1
  ring

/-- Terminal tangent of a converted cubic Bézier curve at `t = 1` matches the Catmull–Rom
arrival tangent `(τ / 2) • (P' 3 - P' 1)`. -/
theorem hasDerivAt_cubicBezier_catmullRomToBezierPoints_one {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (τ : ℝ) (P' : Fin 4 → V) :
    HasDerivAt (cubicBezier (catmullRomToBezierPoints τ P'))
      ((τ / 2) • (P' 3 - P' 1)) (1 : ℝ) := by
  have h := hasDerivAt_cubicBezier_one (catmullRomToBezierPoints τ P')
  convert h using 1
  rw [catmullRomToBezierPoints_idx3, catmullRomToBezierPoints_idx2]
  rw [show P' 2 - (P' 2 - (τ / 6) • (P' 3 - P' 1)) = (τ / 6) • (P' 3 - P' 1) by module, smul_smul]
  congr 1
  ring

/-- Initial tangent of `bezierEval 3 (catmullRomToBezierPoints τ P')` at `t = 0`. -/
theorem hasDerivAt_bezierEval_catmullRomToBezierPoints_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (τ : ℝ) (P' : Fin 4 → V) :
    HasDerivAt (bezierEval 3 (catmullRomToBezierPoints τ P'))
      ((τ / 2) • (P' 2 - P' 0)) (0 : ℝ) := by
  have hfn : bezierEval 3 (catmullRomToBezierPoints τ P') =
      cubicBezier (catmullRomToBezierPoints τ P') :=
    funext fun t ↦ (cubicBezier_eq_bezierEval _ t).symm
  rw [hfn]
  exact hasDerivAt_cubicBezier_catmullRomToBezierPoints_zero τ P'

/-- Terminal tangent of `bezierEval 3 (catmullRomToBezierPoints τ P')` at `t = 1`. -/
theorem hasDerivAt_bezierEval_catmullRomToBezierPoints_one {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (τ : ℝ) (P' : Fin 4 → V) :
    HasDerivAt (bezierEval 3 (catmullRomToBezierPoints τ P'))
      ((τ / 2) • (P' 3 - P' 1)) (1 : ℝ) := by
  have hfn : bezierEval 3 (catmullRomToBezierPoints τ P') =
      cubicBezier (catmullRomToBezierPoints τ P') :=
    funext fun t ↦ (cubicBezier_eq_bezierEval _ t).symm
  rw [hfn]
  exact hasDerivAt_cubicBezier_catmullRomToBezierPoints_one τ P'

/-- Adjacent cubic Bézier segments converted from five consecutive Catmull–Rom control points
`Q : Fin 5 → V` join with `C¹` continuity at `Q 2`. -/
theorem cubicBezier_concat_C1_of_catmullRom {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : ℝ) (Q : Fin 5 → V) :
    let bez₁ := cubicBezier (catmullRomToBezierPoints τ (fun i : Fin 4 ↦ Q i.castSucc))
    let bez₂ := cubicBezier (catmullRomToBezierPoints τ (fun i : Fin 4 ↦ Q i.succ))
    bez₁ (1 : ℝ) = bez₂ (0 : ℝ) ∧
      ∃ d : V, HasDerivAt bez₁ d (1 : ℝ) ∧ HasDerivAt bez₂ d (0 : ℝ) := by
  refine ⟨by simp, (τ / 2) • (Q 3 - Q 1), ?_, ?_⟩
  · simpa using
      hasDerivAt_cubicBezier_catmullRomToBezierPoints_one τ (fun i : Fin 4 ↦ Q i.castSucc)
  · simpa using
      hasDerivAt_cubicBezier_catmullRomToBezierPoints_zero τ (fun i : Fin 4 ↦ Q i.succ)

/-- Adjacent `bezierEval 3` segments converted from five consecutive Catmull–Rom control points
`Q : Fin 5 → V` join with `C¹` continuity at `Q 2`. -/
theorem bezierEval_concat_C1_of_catmullRom {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : ℝ) (Q : Fin 5 → V) :
    let bez₁ := bezierEval 3 (catmullRomToBezierPoints τ (fun i : Fin 4 ↦ Q i.castSucc))
    let bez₂ := bezierEval 3 (catmullRomToBezierPoints τ (fun i : Fin 4 ↦ Q i.succ))
    bez₁ (1 : ℝ) = bez₂ (0 : ℝ) ∧
      ∃ d : V, HasDerivAt bez₁ d (1 : ℝ) ∧ HasDerivAt bez₂ d (0 : ℝ) := by
  refine ⟨by simp, (τ / 2) • (Q 3 - Q 1), ?_, ?_⟩
  · simpa using
      hasDerivAt_bezierEval_catmullRomToBezierPoints_one τ (fun i : Fin 4 ↦ Q i.castSucc)
  · simpa using
      hasDerivAt_bezierEval_catmullRomToBezierPoints_zero τ (fun i : Fin 4 ↦ Q i.succ)

/-- Global `C¹` continuity across a multi-segment chain of cubic Bézier curves converted from a
Catmull–Rom control chain `Q : Fin (m + 3) → V`. -/
theorem cubicBezier_chain_C1_of_catmullRom {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ} (τ : ℝ) (Q : Fin (m + 3) → V) (k : ℕ) (hk : k + 1 < m) :
    let bez₁ := cubicBezier (catmullRomToBezierPoints τ
      (catmullRomWindow Q ⟨k, Nat.lt_of_succ_lt hk⟩))
    let bez₂ := cubicBezier (catmullRomToBezierPoints τ
      (catmullRomWindow Q ⟨k + 1, hk⟩))
    bez₁ (1 : ℝ) = Q ⟨k + 2, by omega⟩ ∧
      bez₂ (0 : ℝ) = Q ⟨k + 2, by omega⟩ ∧
      HasDerivAt bez₁ ((τ / 2) • (Q ⟨k + 3, by omega⟩ - Q ⟨k + 1, by omega⟩)) (1 : ℝ) ∧
      HasDerivAt bez₂ ((τ / 2) • (Q ⟨k + 3, by omega⟩ - Q ⟨k + 1, by omega⟩)) (0 : ℝ) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cubicBezier_one, catmullRomToBezierPoints_idx3, catmullRomWindow_apply]
    rfl
  · rw [cubicBezier_zero, catmullRomToBezierPoints_idx0, catmullRomWindow_apply]
    rfl
  · have h1 : catmullRomWindow Q ⟨k, Nat.lt_of_succ_lt hk⟩ 3 = Q ⟨k + 3, by omega⟩ := rfl
    have h2 : catmullRomWindow Q ⟨k, Nat.lt_of_succ_lt hk⟩ 1 = Q ⟨k + 1, by omega⟩ := rfl
    rw [← h1, ← h2]
    exact hasDerivAt_cubicBezier_catmullRomToBezierPoints_one τ
      (catmullRomWindow Q ⟨k, Nat.lt_of_succ_lt hk⟩)
  · have h1 : catmullRomWindow Q ⟨k + 1, hk⟩ 2 = Q ⟨k + 3, by omega⟩ := rfl
    have h2 : catmullRomWindow Q ⟨k + 1, hk⟩ 0 = Q ⟨k + 1, by omega⟩ := rfl
    rw [← h1, ← h2]
    exact hasDerivAt_cubicBezier_catmullRomToBezierPoints_zero τ
      (catmullRomWindow Q ⟨k + 1, hk⟩)

/-- Cubic Hermite uniqueness for `cubicBezier`: two cubic Bézier curves agreeing in value and
derivative at `t = 0` and `t = 1` have identical control points. -/
theorem eq_of_cubicBezier_endpoint_derivs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P Q : Fin 4 → V} (h0 : cubicBezier P (0 : ℝ) = cubicBezier Q (0 : ℝ))
    (h1 : cubicBezier P (1 : ℝ) = cubicBezier Q (1 : ℝ))
    (hd0 : deriv (cubicBezier P) (0 : ℝ) = deriv (cubicBezier Q) (0 : ℝ))
    (hd1 : deriv (cubicBezier P) (1 : ℝ) = deriv (cubicBezier Q) (1 : ℝ)) :
    P = Q := by
  have hp0 : P 0 = Q 0 := by simpa using h0
  have hp3 : P 3 = Q 3 := by simpa using h1
  have hdp0 : (3 : ℝ) • (P 1 - P 0) = (3 : ℝ) • (Q 1 - Q 0) := by
    rw [← (hasDerivAt_cubicBezier_zero P).deriv, ← (hasDerivAt_cubicBezier_zero Q).deriv]
    exact hd0
  have hdp1 : (3 : ℝ) • (P 3 - P 2) = (3 : ℝ) • (Q 3 - Q 2) := by
    rw [← (hasDerivAt_cubicBezier_one P).deriv, ← (hasDerivAt_cubicBezier_one Q).deriv]
    exact hd1
  have hp1d : P 1 - P 0 = Q 1 - Q 0 := smul_right_injective V (by norm_num) hdp0
  have hp2d : P 3 - P 2 = Q 3 - Q 2 := smul_right_injective V (by norm_num) hdp1
  have hp1 : P 1 = Q 1 := by
    calc
      P 1 = (P 1 - P 0) + P 0 := by module
      _ = (Q 1 - Q 0) + Q 0 := by rw [hp1d, hp0]
      _ = Q 1 := by module
  have hp2 : P 2 = Q 2 := by
    calc
      P 2 = P 3 - (P 3 - P 2) := by module
      _ = Q 3 - (Q 3 - Q 2) := by rw [hp2d, hp3]
      _ = Q 2 := by module
  ext i
  fin_cases i <;> assumption

/-- Cubic Hermite uniqueness for `bezierEval 3`: two cubic Bézier curves agreeing in value and
derivative at `t = 0` and `t = 1` have identical control points. -/
theorem eq_of_bezierEval_endpoint_derivs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P Q : Fin 4 → V} (h0 : bezierEval 3 P (0 : ℝ) = bezierEval 3 Q (0 : ℝ))
    (h1 : bezierEval 3 P (1 : ℝ) = bezierEval 3 Q (1 : ℝ))
    (hd0 : deriv (bezierEval 3 P) (0 : ℝ) = deriv (bezierEval 3 Q) (0 : ℝ))
    (hd1 : deriv (bezierEval 3 P) (1 : ℝ) = deriv (bezierEval 3 Q) (1 : ℝ)) :
    P = Q := by
  have hfnP : bezierEval 3 P = cubicBezier P :=
    funext fun t ↦ (cubicBezier_eq_bezierEval P t).symm
  have hfnQ : bezierEval 3 Q = cubicBezier Q :=
    funext fun t ↦ (cubicBezier_eq_bezierEval Q t).symm
  rw [hfnP, hfnQ] at h0 h1 hd0 hd1
  exact eq_of_cubicBezier_endpoint_derivs h0 h1 hd0 hd1

/-- At zero tension `τ = 0`, the conversion matrix `catmullRomToBezierMatrix K 0` is singular. -/
theorem not_isUnit_catmullRomToBezierMatrix_zero (K : Type*) [Field K] :
    ¬ IsUnit (catmullRomToBezierMatrix K 0) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (catmullRomToBezierMatrix K 0).det = 0 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Fin.succAbove]
  rw [hdet]
  exact not_isUnit_zero

/-- Zero-tension representability criterion for `cubicBezier`: a cubic Bézier curve with control
points `P : Fin 4 → V` agrees everywhere with some zero-tension Catmull–Rom spline if and only if
`P 0 = P 1 ∧ P 2 = P 3`. -/
theorem exists_catmullRom_zero_eq_cubicBezier_iff {K : Type*} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (P : Fin 4 → V) :
    (∃ P' : Fin 4 → V, ∀ t : K, catmullRom (0 : K) P' t = cubicBezier P t) ↔
      P 0 = P 1 ∧ P 2 = P 3 := by
  constructor
  · rintro ⟨P', hP'⟩
    have hP : P = catmullRomToBezierPoints (0 : K) P' :=
      eq_catmullRomToBezierPoints_of_cubicBezier_eq_catmullRom (0 : K) P P'
        fun t ↦ (hP' t).symm
    rw [hP, catmullRomToBezierPoints_zero_tension]
    simp
  · rintro ⟨h01, h23⟩
    refine ⟨P, fun t ↦ ?_⟩
    rw [← cubicBezier_catmullRomToBezierPoints (0 : K) P t, catmullRomToBezierPoints_zero_tension]
    have hvec : ![P 1, P 1, P 2, P 2] = P := by
      ext i
      fin_cases i <;> simp [h01, h23]
    rw [hvec]

/-- Zero-tension representability criterion for `bezierEval 3`: a real cubic Bézier curve with
control points `P : Fin 4 → V` agrees everywhere with some zero-tension Catmull–Rom spline if and
only if `P 0 = P 1 ∧ P 2 = P 3`. -/
theorem exists_catmullRom_zero_eq_bezierEval_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Fin 4 → V) :
    (∃ P' : Fin 4 → V, ∀ t : ℝ, catmullRom (0 : ℝ) P' t = bezierEval 3 P t) ↔
      P 0 = P 1 ∧ P 2 = P 3 := by
  simp_rw [← cubicBezier_eq_bezierEval]
  exact exists_catmullRom_zero_eq_cubicBezier_iff P

end SmoothnessAndDegeneracy

end NumericalAnalysis
