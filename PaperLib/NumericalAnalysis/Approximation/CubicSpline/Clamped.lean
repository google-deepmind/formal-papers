module

public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Hermite
public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Kershaw

import PaperLib.Order.Interval.Subdivision
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Twice Continuously Differentiable Clamped Cubic Splines and Hall--Meyer Convergence

This module constructs the global $C^2(\mathbb{R})$ clamped cubic spline interpolant on an
arbitrary strict knot subdivision `x : Fin (m + 2) → ℝ` by coupling piecewise cubic Hermite gluing
(`CubicSpline.piecewiseHermite`) with Kershaw's unit-split tridiagonal inverse bounds
(`CubicSpline.kershawMatrix`), establishing exponential interior attenuation of boundary-slope
perturbations and the optimal Hall--Meyer fourth-order convergence theorem:

1. **Spline tridiagonal system and interpolant (`CubicSpline.clampedSpline`)**: panel steps
   `splineStep`, maximum mesh step `maxSplineStep`, secant slopes `splineSecant`, unit-split
   weights `splineLambda` and `splineMu`, system matrix `splineMatrix`, right-hand side `splineRhs`,
   interior derivatives `splineInteriorDerivs`, full nodal derivatives `splineDerivs`, and global
   clamped spline `clampedSpline`.
2. **Existence and uniqueness of the $C^2$ cubic spline**: global $C^2(\mathbb{R})$ smoothness,
   knot value and endpoint derivative interpolation, and uniqueness among piecewise cubic Hermite
   curves that are $C^2$ on `[x 0, x (Fin.last (m + 1))]` with matching boundary slopes.
3. **Exponential interior decay of boundary-condition perturbations**: exact interior derivative
   difference formula via columns `0` and `m - 1` of `(splineMatrix x)⁻¹`, all-panel exponential
   decay bound with constant `2 / 3`, and weighted interior-panel bounds (`2 / 3` and `8`).
4. **Hall--Meyer optimal fourth-order convergence**: Peano-kernel cubic nodal derivative
   superconvergence `|d_i - f'(x_i)| ≤ L / 24 * (maxSplineStep x) ^ 3`, optimal uniform quartic
   error bound `|S(t) - f(t)| ≤ 5 / 384 * L * (maxSplineStep x) ^ 4`, and exact global cubic
   reproduction.

## Main declarations

* `CubicSpline.splineStep`, `CubicSpline.maxSplineStep`, `CubicSpline.splineSecant`,
  `CubicSpline.splineLambda`, `CubicSpline.splineMu`, `CubicSpline.splineMatrix`,
  `CubicSpline.splineRhs`, `CubicSpline.splineInteriorDerivs`, `CubicSpline.splineDerivs`,
  `CubicSpline.clampedSpline`
* `CubicSpline.isStrictlyRowDiagDominant_splineMatrix`, `CubicSpline.isUnit_splineMatrix`,
  `CubicSpline.norm_inv_splineMatrix_mulVec_le`,
  `CubicSpline.splineMatrix_mulVec_splineInteriorDerivs`
* `CubicSpline.contDiff_two_clampedSpline`, `CubicSpline.clampedSpline_interpolates`,
  `CubicSpline.eq_splineDerivs_of_contDiffOn_two`,
  `CubicSpline.piecewiseHermite_eq_clampedSpline_of_contDiffOn_two`,
  `CubicSpline.existsUnique_splineDerivs_contDiffOn_two`
* `CubicSpline.splineInteriorDerivs_sub`, `CubicSpline.splineDerivs_interior_sub`,
  `CubicSpline.abs_splineDerivs_sub_le`, `CubicSpline.abs_clampedSpline_sub_le`,
  `CubicSpline.abs_clampedSpline_sub_le_interior`,
  `CubicSpline.abs_clampedSpline_sub_le_eight_interior`
* `CubicSpline.abs_splineDerivs_sub_derivWithin_le`,
  `CubicSpline.abs_clampedSpline_sub_le_hallMeyer`,
  `CubicSpline.splineDerivs_eq_of_natDegree_le_three`,
  `CubicSpline.clampedSpline_eq_eval_of_natDegree_le_three`,
  `CubicSpline.clampedSpline_eq_eval_of_eqOn_natDegree_le_three`

## References

* Antonio Baeza, Dionisio F. Yáñez, *A note on some bounds between cubic spline interpolants
  depending on the boundary conditions: Application to a monotonicity property*,
  arXiv:2402.01324 (2024) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.CubicSpline Polynomial Set
open scoped Matrix Polynomial Topology

namespace CubicSpline

/-! ### Cubic spline tridiagonal system and interpolant -/

section SystemDef

/-- Panel spacing `h_k = x (k + 1) - x k` on panel `k : Fin (m + 1)`. -/
noncomputable def splineStep {m : ℕ} (x : Fin (m + 2) → ℝ) (k : Fin (m + 1)) : ℝ :=
  x k.succ - x k.castSucc

/-- Definitional expansion of `CubicSpline.splineStep`. -/
theorem splineStep_def {m : ℕ} (x : Fin (m + 2) → ℝ) (k : Fin (m + 1)) :
    splineStep x k = x k.succ - x k.castSucc := by rfl

/-- Every panel step of a strictly increasing knot vector is strictly positive. -/
theorem splineStep_pos {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (k : Fin (m + 1)) :
    0 < splineStep x k := by exact sub_pos.mpr (hx k.castSucc_lt_succ)

/-- Every panel step of a strictly increasing knot vector is nonnegative. -/
theorem splineStep_nonneg {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (k : Fin (m + 1)) :
    0 ≤ splineStep x k := (splineStep_pos hx k).le

/-- Maximum panel step `max_{0 ≤ k ≤ m} (x (k + 1) - x k)` of a knot vector `x`. -/
noncomputable def maxSplineStep {m : ℕ} (x : Fin (m + 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 1) ↦ splineStep x k)

/-- Definitional expansion of `CubicSpline.maxSplineStep`. -/
theorem maxSplineStep_def {m : ℕ} (x : Fin (m + 2) → ℝ) : maxSplineStep x =
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 1) ↦ splineStep x k) := by rfl

/-- Every panel step is bounded above by `CubicSpline.maxSplineStep`. -/
theorem splineStep_le_maxSplineStep {m : ℕ} (x : Fin (m + 2) → ℝ) (k : Fin (m + 1)) :
    splineStep x k ≤ maxSplineStep x := by
  exact Finset.le_sup' (fun j : Fin (m + 1) ↦ splineStep x j) (Finset.mem_univ k)

/-- Upper-bound characterization of `CubicSpline.maxSplineStep`. -/
@[simp, grind =] theorem maxSplineStep_le_iff {m : ℕ} {x : Fin (m + 2) → ℝ} {c : ℝ} :
    maxSplineStep x ≤ c ↔ ∀ k : Fin (m + 1), splineStep x k ≤ c := by simp [maxSplineStep_def]

/-- Strict positivity of `CubicSpline.maxSplineStep` for strictly increasing knots. -/
theorem maxSplineStep_pos {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) :
    0 < maxSplineStep x := (splineStep_pos hx 0).trans_le (splineStep_le_maxSplineStep x 0)

/-- Nonnegativity of `CubicSpline.maxSplineStep` for strictly increasing knots. -/
theorem maxSplineStep_nonneg {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) :
    0 ≤ maxSplineStep x := (maxSplineStep_pos hx).le

/-- Panel secant slope `(f (k + 1) - f k) / (x (k + 1) - x k)` on panel `k : Fin (m + 1)`. -/
noncomputable def splineSecant {m : ℕ} (x f : Fin (m + 2) → ℝ) (k : Fin (m + 1)) : ℝ :=
  (f k.succ - f k.castSucc) / splineStep x k

/-- Definitional expansion of `CubicSpline.splineSecant`. -/
theorem splineSecant_def {m : ℕ} (x f : Fin (m + 2) → ℝ) (k : Fin (m + 1)) :
    splineSecant x f k = (f k.succ - f k.castSucc) / splineStep x k := by rfl

/-- Subdiagonal spline weight `λ_r = h_{r + 1} / (h_r + h_{r + 1})` at interior knot `r`. -/
noncomputable def splineLambda {m : ℕ} (x : Fin (m + 2) → ℝ) (r : Fin m) : ℝ :=
  splineStep x r.succ / (splineStep x r.castSucc + splineStep x r.succ)

/-- Definitional expansion of `CubicSpline.splineLambda`. -/
theorem splineLambda_def {m : ℕ} (x : Fin (m + 2) → ℝ) (r : Fin m) : splineLambda x r =
    splineStep x r.succ / (splineStep x r.castSucc + splineStep x r.succ) := by rfl

/-- Superdiagonal spline weight `μ_r = h_r / (h_r + h_{r + 1})` at interior knot `r`. -/
noncomputable def splineMu {m : ℕ} (x : Fin (m + 2) → ℝ) (r : Fin m) : ℝ :=
  splineStep x r.castSucc / (splineStep x r.castSucc + splineStep x r.succ)

/-- Definitional expansion of `CubicSpline.splineMu`. -/
theorem splineMu_def {m : ℕ} (x : Fin (m + 2) → ℝ) (r : Fin m) : splineMu x r =
    splineStep x r.castSucc / (splineStep x r.castSucc + splineStep x r.succ) := by rfl

/-- Strict positivity of `CubicSpline.splineLambda` for strictly increasing knots. -/
theorem splineLambda_pos {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (r : Fin m) :
    0 < splineLambda x r := by
  exact div_pos (splineStep_pos hx r.succ) (add_pos (splineStep_pos hx r.castSucc)
    (splineStep_pos hx r.succ))

/-- Nonnegativity of `CubicSpline.splineLambda` for strictly increasing knots. -/
theorem splineLambda_nonneg {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (r : Fin m) :
    0 ≤ splineLambda x r := (splineLambda_pos hx r).le

/-- Strict positivity of `CubicSpline.splineMu` for strictly increasing knots. -/
theorem splineMu_pos {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (r : Fin m) :
    0 < splineMu x r := by
  exact div_pos (splineStep_pos hx r.castSucc) (add_pos (splineStep_pos hx r.castSucc)
    (splineStep_pos hx r.succ))

/-- Nonnegativity of `CubicSpline.splineMu` for strictly increasing knots. -/
theorem splineMu_nonneg {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (r : Fin m) :
    0 ≤ splineMu x r := (splineMu_pos hx r).le

/-- Unit-split identity `splineLambda x r + splineMu x r = 1` for strictly increasing knots. -/
theorem splineLambda_add_splineMu {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (r : Fin m) :
    splineLambda x r + splineMu x r = 1 := by
  rw [splineLambda_def, splineMu_def, ← add_div, add_comm]
  exact div_self (add_pos (splineStep_pos hx r.castSucc) (splineStep_pos hx r.succ)).ne'

/-- Upper bound `splineLambda x r < 1` for strictly increasing knots. -/
theorem splineLambda_lt_one {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (r : Fin m) :
    splineLambda x r < 1 := by linarith [splineLambda_add_splineMu hx r, splineMu_pos hx r]

/-- Upper bound `splineMu x r < 1` for strictly increasing knots. -/
theorem splineMu_lt_one {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (r : Fin m) :
    splineMu x r < 1 := by linarith [splineLambda_add_splineMu hx r, splineLambda_pos hx r]

/-- Step-balancing identity `λ_r * h_r = μ_r * h_{r + 1}` at every interior knot `r`. -/
theorem splineLambda_mul_splineStep_eq {m : ℕ} (x : Fin (m + 2) → ℝ) (r : Fin m) :
    splineLambda x r * splineStep x r.castSucc = splineMu x r * splineStep x r.succ := by
  rw [splineLambda_def, splineMu_def]; ring

/-- The `m × m` cubic spline tridiagonal system matrix `A(x) = A(λ, μ)` on interior knots. -/
noncomputable def splineMatrix {m : ℕ} (x : Fin (m + 2) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  kershawMatrix (splineLambda x) (splineMu x)

/-- Definitional expansion of `CubicSpline.splineMatrix`. -/
theorem splineMatrix_def {m : ℕ} (x : Fin (m + 2) → ℝ) :
    splineMatrix x = kershawMatrix (splineLambda x) (splineMu x) := by rfl

/-- Strict row diagonal dominance of `CubicSpline.splineMatrix` for strictly increasing knots. -/
theorem isStrictlyRowDiagDominant_splineMatrix {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) :
    (splineMatrix x).IsStrictlyRowDiagDominant := by
  rw [splineMatrix_def]
  exact isStrictlyRowDiagDominant_kershawMatrix (splineLambda_nonneg hx) (splineMu_nonneg hx)
    (splineLambda_add_splineMu hx)

/-- Invertibility (`IsUnit`) of `CubicSpline.splineMatrix` for strictly increasing knots. -/
theorem isUnit_splineMatrix {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) :
    IsUnit (splineMatrix x) := (isStrictlyRowDiagDominant_splineMatrix hx).isUnit

/-- Nonvanishing determinant of `CubicSpline.splineMatrix` for strictly increasing knots. -/
theorem det_splineMatrix_ne_zero {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) :
    (splineMatrix x).det ≠ 0 := (isStrictlyRowDiagDominant_splineMatrix hx).det_ne_zero

/-- Varah's `ℓ_∞` inverse bound `‖(splineMatrix x)⁻¹ *ᵥ y‖ ≤ ‖y‖` for strictly increasing knots. -/
theorem norm_inv_splineMatrix_mulVec_le {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (y : Fin m → ℝ) : ‖(splineMatrix x)⁻¹ *ᵥ y‖ ≤ ‖y‖ := by
  rw [splineMatrix_def]
  exact norm_inv_kershawMatrix_mulVec_le (splineLambda_nonneg hx) (splineMu_nonneg hx)
    (splineLambda_add_splineMu hx) y

/-- Kershaw's exponential off-diagonal decay bound for `(splineMatrix x)⁻¹`. -/
theorem abs_inv_splineMatrix_le {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (i j : Fin m) :
    |(splineMatrix x)⁻¹ i j| ≤ (2 / 3) * (2 : ℝ) ^ (-(((i : ℤ) - (j : ℤ)).natAbs : ℤ)) := by
  rw [splineMatrix_def]
  exact abs_inv_kershawMatrix_le (splineLambda_nonneg hx) (splineMu_nonneg hx)
    (splineLambda_add_splineMu hx) i j

/-- Strict sign alternation of `(splineMatrix x)⁻¹` for strictly increasing knots. -/
theorem inv_splineMatrix_sign_pos {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (i j : Fin m) :
    0 < (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) * (splineMatrix x)⁻¹ i j := by
  rw [splineMatrix_def]
  exact inv_kershawMatrix_sign_pos (splineLambda_pos hx) (splineMu_pos hx)
    (splineLambda_add_splineMu hx) i j

/-- Right-hand side vector `b(x, f, d0, dLast) : Fin m → ℝ` of the clamped cubic spline system. -/
noncomputable def splineRhs {m : ℕ} (x f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) (r : Fin m) : ℝ :=
  3 * (splineLambda x r * splineSecant x f r.castSucc + splineMu x r * splineSecant x f r.succ) -
    (if r.val = 0 then splineLambda x r * d0 else 0) -
    (if r.val + 1 = m then splineMu x r * dLast else 0)

/-- Definitional expansion of `CubicSpline.splineRhs`. -/
theorem splineRhs_def {m : ℕ} (x f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) (r : Fin m) :
    splineRhs x f d0 dLast r =
      3 * (splineLambda x r * splineSecant x f r.castSucc +
          splineMu x r * splineSecant x f r.succ) -
        (if r.val = 0 then splineLambda x r * d0 else 0) -
        (if r.val + 1 = m then splineMu x r * dLast else 0) := by rfl

/-- Interior nodal first-derivative vector `A(x)⁻¹ *ᵥ b(x, f, d0, dLast) : Fin m → ℝ`. -/
noncomputable def splineInteriorDerivs {m : ℕ} (x f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) :
    Fin m → ℝ := (splineMatrix x)⁻¹ *ᵥ splineRhs x f d0 dLast

/-- Definitional expansion of `CubicSpline.splineInteriorDerivs`. -/
theorem splineInteriorDerivs_def {m : ℕ} (x f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) :
    splineInteriorDerivs x f d0 dLast = (splineMatrix x)⁻¹ *ᵥ splineRhs x f d0 dLast := by rfl

/-- `splineInteriorDerivs` solves `A(x) *ᵥ u = b(x, f, d0, dLast)` for strictly increasing `x`. -/
theorem splineMatrix_mulVec_splineInteriorDerivs {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) :
    splineMatrix x *ᵥ splineInteriorDerivs x f d0 dLast = splineRhs x f d0 dLast := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_splineMatrix hx)
  rw [splineInteriorDerivs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Full nodal first-derivative vector `d(x, f, d0, dLast) : Fin (m + 2) → ℝ` with endpoints `d0`,
`dLast` and interior entries `splineInteriorDerivs`. -/
noncomputable def splineDerivs {m : ℕ} (x f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) : Fin (m + 2) → ℝ :=
  Fin.cases d0 (Fin.lastCases dLast (splineInteriorDerivs x f d0 dLast))

/-- Definitional expansion of `CubicSpline.splineDerivs`. -/
theorem splineDerivs_def {m : ℕ} (x f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) :
    splineDerivs x f d0 dLast =
      Fin.cases d0 (Fin.lastCases dLast (splineInteriorDerivs x f d0 dLast)) := by rfl

@[simp, grind =] theorem splineDerivs_zero {m : ℕ} (x f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) :
    splineDerivs x f d0 dLast 0 = d0 := by simp [splineDerivs]

@[simp, grind =] theorem splineDerivs_last {m : ℕ} (x f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) :
    splineDerivs x f d0 dLast (Fin.last (m + 1)) = dLast := by simp [splineDerivs, ← Fin.succ_last]

/-- Interior entry evaluation of `CubicSpline.splineDerivs` at `r.succ.castSucc`. -/
@[grind =] theorem splineDerivs_interior {m : ℕ} (x f : Fin (m + 2) → ℝ) (d0 dLast : ℝ)
    (r : Fin m) : splineDerivs x f d0 dLast r.succ.castSucc = splineInteriorDerivs x f d0 dLast r :=
  by simp [splineDerivs, Fin.castSucc_succ]

@[simp, grind =] theorem splineDerivs_castSucc_succ {m : ℕ} (x f : Fin (m + 2) → ℝ)
    (d0 dLast : ℝ) (r : Fin m) :
    splineDerivs x f d0 dLast r.castSucc.succ = splineInteriorDerivs x f d0 dLast r := by
  simp [splineDerivs]

/-- Global clamped cubic spline interpolant `S(x, f, d0, dLast) : ℝ → ℝ` with knots `x`, nodal
values `f`, and boundary first derivatives `d0` and `dLast`. -/
noncomputable def clampedSpline {m : ℕ} (x f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) (t : ℝ) : ℝ :=
  piecewiseHermite x f (splineDerivs x f d0 dLast) t

/-- Definitional expansion of `CubicSpline.clampedSpline`. -/
theorem clampedSpline_def {m : ℕ} (x f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) :
    clampedSpline x f d0 dLast = piecewiseHermite x f (splineDerivs x f d0 dLast) := by rfl

/-- Pointwise definitional expansion of `CubicSpline.clampedSpline`. -/
theorem clampedSpline_apply {m : ℕ} (x f : Fin (m + 2) → ℝ) (d0 dLast t : ℝ) :
    clampedSpline x f d0 dLast t = piecewiseHermite x f (splineDerivs x f d0 dLast) t := by rfl

end SystemDef

/-! ### Existence and uniqueness of the `C^2` clamped cubic spline -/

section ExistenceUniqueness

private lemma splineMatrix_mulVec_interiorSlice {m : ℕ} (x d : Fin (m + 2) → ℝ) (r : Fin m) :
    (splineMatrix x *ᵥ fun s : Fin m ↦ d s.succ.castSucc) r =
      splineLambda x r * d r.castSucc.castSucc + 2 * d r.succ.castSucc +
        splineMu x r * d r.succ.succ -
        (if r.val = 0 then splineLambda x r * d 0 else 0) -
        (if r.val + 1 = m then splineMu x r * d (Fin.last (m + 1)) else 0) := by
  rw [splineMatrix_def, kershawMatrix_mulVec]
  have hleft : (if 0 < r.val then
        splineLambda x r * d (⟨r.val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩ : Fin m).succ.castSucc
      else 0) + (if r.val = 0 then splineLambda x r * d 0 else 0) =
      splineLambda x r * d r.castSucc.castSucc := by
    by_cases hr0 : r.val = 0
    · rw [ite_eq_right (by omega : ¬ 0 < r.val), ite_eq_left hr0,
        show r.castSucc.castSucc = 0 from Fin.ext (by simp [hr0]), zero_add]
    · rw [ite_eq_left (Nat.pos_of_ne_zero hr0), ite_eq_right hr0,
        show (⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.val 1) r.isLt⟩ :
          Fin m).succ.castSucc = r.castSucc.castSucc from Fin.ext (by simp; omega), add_zero]
  have hright : (if hr₁ : r.val + 1 < m then
        splineMu x r * d (⟨r.val + 1, hr₁⟩ : Fin m).succ.castSucc
      else 0) + (if r.val + 1 = m then splineMu x r * d (Fin.last (m + 1)) else 0) =
      splineMu x r * d r.succ.succ := by
    by_cases hr1 : r.val + 1 < m
    · rw [dite_eq_left hr1, ite_eq_right (Nat.ne_of_lt hr1),
        show (⟨r.val + 1, hr1⟩ : Fin m).succ.castSucc = r.succ.succ from Fin.ext (by simp),
        add_zero]
    · rw [dite_eq_right hr1, ite_eq_left (by omega : r.val + 1 = m),
        show r.succ.succ = Fin.last (m + 1) from Fin.ext (by simp; omega), zero_add]
  linarith

private lemma ext_fin_two_endpoints {m : ℕ} {u v : Fin (m + 2) → ℝ}
    (h0 : u 0 = v 0) (hLast : u (Fin.last (m + 1)) = v (Fin.last (m + 1)))
    (hint : ∀ r : Fin m, u r.succ.castSucc = v r.succ.castSucc) : u = v := by
  ext i; refine Fin.cases h0 (Fin.lastCases ?_ fun r ↦ ?_) i
  · simpa [Fin.succ_last] using hLast
  · rw [← Fin.castSucc_succ]; exact hint r

/-- On every closed panel `[x k.castSucc, x k.succ]`, `CubicSpline.clampedSpline` coincides with
the corresponding panel Hermite polynomial. -/
theorem clampedSpline_eq_eval_panelHermitePoly {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) (k : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (x k.castSucc) (x k.succ)) :
    clampedSpline x f d0 dLast t = (panelHermitePoly x f (splineDerivs x f d0 dLast) k).eval t := by
  exact piecewiseHermite_eq_eval_panelHermitePoly hx k ht

/-- Global `C^2(ℝ)` regularity of `CubicSpline.clampedSpline` for strictly increasing knots `x`. -/
theorem contDiff_two_clampedSpline {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) : ContDiff ℝ 2 (clampedSpline x f d0 dLast) := by
  rw [clampedSpline_def, contDiff_two_piecewiseHermite_iff_tridiag_eq hx]; intro r
  have hslice := splineMatrix_mulVec_interiorSlice x (splineDerivs x f d0 dLast) r
  have hsol := congr_fun (splineMatrix_mulVec_splineInteriorDerivs hx f d0 dLast) r
  simp only [splineDerivs_interior, splineDerivs_zero, splineDerivs_last] at hslice
  rw [hsol, splineRhs_def] at hslice
  change splineLambda x r * splineDerivs x f d0 dLast r.castSucc.castSucc +
      2 * splineDerivs x f d0 dLast r.succ.castSucc +
      splineMu x r * splineDerivs x f d0 dLast r.succ.succ =
    3 * (splineLambda x r * splineSecant x f r.castSucc + splineMu x r * splineSecant x f r.succ)
  rw [splineDerivs_interior]; linarith

/-- Knot value interpolation: `clampedSpline x f d0 dLast (x i) = f i` at every knot `x i`. -/
theorem clampedSpline_apply_knot {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) (i : Fin (m + 2)) :
    clampedSpline x f d0 dLast (x i) = f i := by exact piecewiseHermite_apply_knot hx i

/-- Knot derivative evaluation at every knot `x i`. -/
theorem deriv_clampedSpline_apply_knot {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) (i : Fin (m + 2)) :
    deriv (clampedSpline x f d0 dLast) (x i) = splineDerivs x f d0 dLast i := by
  exact deriv_piecewiseHermite_apply_knot hx i

/-- Left boundary derivative condition `deriv (clampedSpline x f d0 dLast) (x 0) = d0`. -/
@[simp, grind =] theorem deriv_clampedSpline_zero {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) : deriv (clampedSpline x f d0 dLast) (x 0) = d0 := by
  rw [deriv_clampedSpline_apply_knot hx, splineDerivs_zero]

/-- Right boundary derivative condition at `Fin.last (m + 1)`. -/
@[simp, grind =] theorem deriv_clampedSpline_last {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) :
    deriv (clampedSpline x f d0 dLast) (x (Fin.last (m + 1))) = dLast := by
  rw [deriv_clampedSpline_apply_knot hx, splineDerivs_last]

/-- Combined existence and interpolation package for `CubicSpline.clampedSpline`: global `C^2(ℝ)`
regularity, nodal value interpolation, and left/right endpoint derivative matching. -/
theorem clampedSpline_interpolates {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) :
    ContDiff ℝ 2 (clampedSpline x f d0 dLast) ∧
      (∀ i : Fin (m + 2), clampedSpline x f d0 dLast (x i) = f i) ∧
      deriv (clampedSpline x f d0 dLast) (x 0) = d0 ∧
      deriv (clampedSpline x f d0 dLast) (x (Fin.last (m + 1))) = dLast :=
  ⟨contDiff_two_clampedSpline hx f d0 dLast, clampedSpline_apply_knot hx f d0 dLast,
    deriv_clampedSpline_zero hx f d0 dLast, deriv_clampedSpline_last hx f d0 dLast⟩

/-- Uniqueness of the nodal derivative vector: any `dtilde : Fin (m + 2) → ℝ` matching `d0` at `0`
and `dLast` at `Fin.last (m + 1)` whose piecewise cubic Hermite curve is `C^2` on
`[x 0, x (Fin.last (m + 1))]` equals `splineDerivs x f d0 dLast`. -/
theorem eq_splineDerivs_of_contDiffOn_two {m : ℕ} {x f dtilde : Fin (m + 2) → ℝ} {d0 dLast : ℝ}
    (hx : StrictMono x) (hd0 : dtilde 0 = d0) (hdLast : dtilde (Fin.last (m + 1)) = dLast)
    (hS : ContDiffOn ℝ 2 (piecewiseHermite x f dtilde) (Set.Icc (x 0) (x (Fin.last (m + 1))))) :
    dtilde = splineDerivs x f d0 dLast := by
  have htri := (contDiff_two_piecewiseHermite_iff_tridiag_eq hx).mp
    ((contDiff_two_piecewiseHermite_iff_contDiffOn hx).mpr hS)
  have hvec : splineMatrix x *ᵥ (fun s : Fin m ↦ dtilde s.succ.castSucc) =
      splineRhs x f d0 dLast := by
    ext r
    have hr : splineLambda x r * dtilde r.castSucc.castSucc + 2 * dtilde r.succ.castSucc +
        splineMu x r * dtilde r.succ.succ =
        3 * (splineLambda x r * splineSecant x f r.castSucc +
          splineMu x r * splineSecant x f r.succ) := htri r
    have hslice := splineMatrix_mulVec_interiorSlice x dtilde r
    rw [hd0, hdLast] at hslice; rw [hslice, hr, splineRhs_def]
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_splineMatrix hx)
  have hint : (fun s : Fin m ↦ dtilde s.succ.castSucc) = splineInteriorDerivs x f d0 dLast := by
    rw [splineInteriorDerivs_def, ← hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  refine ext_fin_two_endpoints (hd0.trans (splineDerivs_zero x f d0 dLast).symm)
    (hdLast.trans (splineDerivs_last x f d0 dLast).symm) fun r ↦ ?_
  rw [splineDerivs_interior]; exact congr_fun hint r

/-- Uniqueness of the `C^2` cubic spline curve on `[x 0, x (Fin.last (m + 1))]`. -/
theorem piecewiseHermite_eq_clampedSpline_of_contDiffOn_two {m : ℕ} {x f dtilde : Fin (m + 2) → ℝ}
    {d0 dLast : ℝ} (hx : StrictMono x) (hd0 : dtilde 0 = d0)
    (hdLast : dtilde (Fin.last (m + 1)) = dLast)
    (hS : ContDiffOn ℝ 2 (piecewiseHermite x f dtilde) (Set.Icc (x 0) (x (Fin.last (m + 1))))) :
    piecewiseHermite x f dtilde = clampedSpline x f d0 dLast := by
  rw [eq_splineDerivs_of_contDiffOn_two hx hd0 hdLast hS, clampedSpline_def]

/-- Unique existence of the nodal derivative vector producing a `C^2` piecewise cubic Hermite
interpolant on `[x 0, x (Fin.last (m + 1))]` with prescribed endpoint derivatives `d0, dLast`. -/
theorem existsUnique_splineDerivs_contDiffOn_two {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (m + 2) → ℝ) (d0 dLast : ℝ) :
    ∃! d : Fin (m + 2) → ℝ, d 0 = d0 ∧ d (Fin.last (m + 1)) = dLast ∧
      ContDiffOn ℝ 2 (piecewiseHermite x f d) (Set.Icc (x 0) (x (Fin.last (m + 1)))) :=
  ⟨splineDerivs x f d0 dLast, ⟨splineDerivs_zero x f d0 dLast, splineDerivs_last x f d0 dLast,
    by rw [← clampedSpline_def]; exact (contDiff_two_clampedSpline hx f d0 dLast).contDiffOn⟩,
    fun _ ⟨h0, hL, hS⟩ ↦ eq_splineDerivs_of_contDiffOn_two hx h0 hL hS⟩

end ExistenceUniqueness

/-! ### Exponential interior decay of boundary-condition perturbations -/

section BoundaryPerturbation

private lemma two_zpow_add_one (z : ℤ) : (2 : ℝ) ^ (1 + z) = 2 * (2 : ℝ) ^ z := by
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]

private lemma two_zpow_add_two (z : ℤ) : (2 : ℝ) ^ (2 + z) = 4 * (2 : ℝ) ^ z := by
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num

private lemma abs_clampedSpline_sub_hermitePoly_le {m : ℕ} {x : Fin (m + 2) → ℝ}
    (hx : StrictMono x) (f : Fin (m + 2) → ℝ) (d0 dLast da db C : ℝ) (k : Fin (m + 1))
    (hL : |splineDerivs x f d0 dLast k.castSucc - da| ≤ C)
    (hR : |splineDerivs x f d0 dLast k.succ - db| ≤ C) {t : ℝ}
    (ht : t ∈ Set.Icc (x k.castSucc) (x k.succ)) :
    |clampedSpline x f d0 dLast t -
        (hermitePoly (x k.castSucc) (x k.succ) (f k.castSucc) (f k.succ) da db).eval t| ≤
      splineStep x k / 4 * C := by
  rw [clampedSpline_eq_eval_panelHermitePoly hx f d0 dLast k ht, panelHermitePoly_def]
  have hst := abs_eval_hermitePoly_sub_le (hx k.castSucc_lt_succ) (f k.castSucc) (f k.succ)
    (splineDerivs x f d0 dLast k.castSucc) (splineDerivs x f d0 dLast k.succ) da db ht
  rw [← splineStep_def] at hst
  exact hst.trans
    (mul_le_mul_of_nonneg_left (max_le hL hR) (div_nonneg (splineStep_nonneg hx k) (by norm_num)))

/-- Exact formula for the difference of interior nodal derivatives of two clamped cubic splines
sharing nodal values `f` with boundary slopes `(d0, dLast)` and `(d0', dLast')`. -/
theorem splineInteriorDerivs_sub {m : ℕ} (hm : 0 < m) (x f : Fin (m + 2) → ℝ)
    (d0 dLast d0' dLast' : ℝ) (r : Fin m) :
    splineInteriorDerivs x f d0 dLast r - splineInteriorDerivs x f d0' dLast' r =
      (splineMatrix x)⁻¹ r ⟨0, hm⟩ * splineLambda x ⟨0, hm⟩ * (d0' - d0) +
        (splineMatrix x)⁻¹ r ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ *
          splineMu x ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ * (dLast' - dLast) := by
  let c₀ : Fin m := ⟨0, hm⟩; let cₘ : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (hPQ : P ↔ Q) (a b u v : ℝ),
      (Q → a = b) → (if P then a * u else 0) - (if P then a * v else 0) =
        -(if Q then b * (v - u) else 0) := fun P Q _ _ hPQ a b u v hab ↦ by
    by_cases hQ : Q
    · rw [ite_eq_left (hPQ.mpr hQ), ite_eq_left (hPQ.mpr hQ), ite_eq_left hQ, hab hQ]; ring
    · rw [ite_eq_right (mt hPQ.mp hQ), ite_eq_right (mt hPQ.mp hQ), ite_eq_right hQ]; ring
  have hrhs : ∀ c : Fin m, splineRhs x f d0 dLast c - splineRhs x f d0' dLast' c =
      (if c = c₀ then splineLambda x c₀ * (d0' - d0) else 0) +
        (if c = cₘ then splineMu x cₘ * (dLast' - dLast) else 0) := fun c ↦ by
    have h0 := hite (c.val = 0) (c = c₀) ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
      (splineLambda x c) (splineLambda x c₀) d0 d0' (fun h ↦ by rw [h])
    have hm' := hite (c.val + 1 = m) (c = cₘ)
      ⟨fun h ↦ Fin.ext (by dsimp [cₘ]; omega), fun h ↦ by subst h; dsimp [cₘ]; omega⟩
      (splineMu x c) (splineMu x cₘ) dLast dLast' (fun h ↦ by rw [h])
    rw [splineRhs_def, splineRhs_def]; linarith
  have hsub : splineInteriorDerivs x f d0 dLast r - splineInteriorDerivs x f d0' dLast' r =
      ∑ c : Fin m, (splineMatrix x)⁻¹ r c *
        (splineRhs x f d0 dLast c - splineRhs x f d0' dLast' c) := by
    simp only [splineInteriorDerivs_def, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib,
      mul_sub]
  rw [hsub]
  simp only [hrhs, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]; ring

/-- Exact formula for `splineDerivs x f d0 dLast r.succ.castSucc -
splineDerivs x f d0' dLast' r.succ.castSucc` at every interior knot `r : Fin m`. -/
theorem splineDerivs_interior_sub {m : ℕ} (hm : 0 < m) (x f : Fin (m + 2) → ℝ)
    (d0 dLast d0' dLast' : ℝ) (r : Fin m) :
    splineDerivs x f d0 dLast r.succ.castSucc - splineDerivs x f d0' dLast' r.succ.castSucc =
      (splineMatrix x)⁻¹ r ⟨0, hm⟩ * splineLambda x ⟨0, hm⟩ * (d0' - d0) +
        (splineMatrix x)⁻¹ r ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ *
          splineMu x ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ * (dLast' - dLast) := by
  rw [splineDerivs_interior, splineDerivs_interior]
  exact splineInteriorDerivs_sub hm x f d0 dLast d0' dLast' r

private lemma abs_splineInteriorDerivs_sub_le_weighted {m : ℕ} {x : Fin (m + 2) → ℝ}
    (hx : StrictMono x) (hm : 0 < m) (f : Fin (m + 2) → ℝ) (d0 dLast d0' dLast' : ℝ) (r : Fin m) :
    |splineInteriorDerivs x f d0 dLast r - splineInteriorDerivs x f d0' dLast' r| ≤
      (2 / 3) * ((2 : ℝ) ^ (-(r.val : ℤ)) * splineLambda x ⟨0, hm⟩ * |d0' - d0| +
        splineMu x ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ *
          (2 : ℝ) ^ ((r.val : ℤ) - (m : ℤ) + 1) * |dLast' - dLast|) := by
  let c₀ : Fin m := ⟨0, hm⟩
  let cₘ : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hb0 := abs_inv_splineMatrix_le hx r c₀
  have hbm := abs_inv_splineMatrix_le hx r cₘ
  rw [show -(((r : ℤ) - (c₀ : ℤ)).natAbs : ℤ) = -(r.val : ℤ) by dsimp [c₀]; omega] at hb0
  rw [show -(((r : ℤ) - (cₘ : ℤ)).natAbs : ℤ) = (r.val : ℤ) - (m : ℤ) + 1 by
    have := r.isLt; dsimp [cₘ]; omega] at hbm
  have hlam0 := splineLambda_nonneg hx c₀
  have hmum := splineMu_nonneg hx cₘ
  rw [splineInteriorDerivs_sub hm x f d0 dLast d0' dLast' r]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hlam0, abs_mul, abs_mul, abs_of_nonneg hmum]
  have ht1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb0 hlam0)
    (abs_nonneg (d0' - d0))
  have ht2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbm hmum)
    (abs_nonneg (dLast' - dLast))
  linarith

/-- Exponential decay bound for the nodal derivative perturbation `|d i - d' i|` across all knots
`i : Fin (m + 2)` of a strictly increasing knot vector `x`. -/
theorem abs_splineDerivs_sub_le {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (m + 2) → ℝ) (d0 dLast d0' dLast' : ℝ) (i : Fin (m + 2)) :
    |splineDerivs x f d0 dLast i - splineDerivs x f d0' dLast' i| ≤
      (4 / 3) * ((2 : ℝ) ^ (-(i.val : ℤ)) * |d0' - d0| +
        (2 : ℝ) ^ ((i.val : ℤ) - (m : ℤ) - 1) * |dLast' - dLast|) := by
  refine Fin.cases ?_ (Fin.lastCases ?_ fun r ↦ ?_) i
  · simp only [splineDerivs_zero, Fin.val_zero, Nat.cast_zero, neg_zero, zpow_zero, one_mul,
      zero_sub]; rw [abs_sub_comm d0 d0']
    linarith [abs_nonneg (d0' - d0),
      show 0 ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) * |dLast' - dLast| by positivity]
  · rw [Fin.succ_last, splineDerivs_last, splineDerivs_last, Fin.val_last,
      show ((m + 1 : ℕ) : ℤ) - (m : ℤ) - 1 = 0 by omega, zpow_zero, one_mul,
      abs_sub_comm dLast dLast']
    linarith [abs_nonneg (dLast' - dLast),
      show 0 ≤ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * |d0' - d0| by positivity]
  · rw [Fin.succ_castSucc, splineDerivs_interior, splineDerivs_interior]
    have hm : 0 < m := r.pos
    have hw := abs_splineInteriorDerivs_sub_le_weighted hx hm f d0 dLast d0' dLast' r
    rw [show -(r.val : ℤ) = 1 + -(r.succ.castSucc.val : ℤ) by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega, two_zpow_add_one,
      show (r.val : ℤ) - (m : ℤ) + 1 = 1 + ((r.succ.castSucc.val : ℤ) - (m : ℤ) - 1) by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega, two_zpow_add_one] at hw
    have ht1 := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity : 0 ≤ 2 * (2 : ℝ) ^ (-(r.succ.castSucc.val : ℤ)))
        (splineLambda_lt_one hx ⟨0, hm⟩).le) (abs_nonneg (d0' - d0))
    have ht2 := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left
        (by positivity : 0 ≤ 2 * (2 : ℝ) ^ ((r.succ.castSucc.val : ℤ) - (m : ℤ) - 1))
        (splineMu_lt_one hx ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).le) (abs_nonneg (dLast' - dLast))
    linarith

/-- All-panel exponential distance bound between two clamped cubic splines sharing nodal values `f`
with boundary derivatives `(d0, dLast)` and `(d0', dLast')`. -/
theorem abs_clampedSpline_sub_le {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (m + 2) → ℝ) (d0 dLast d0' dLast' : ℝ) (k : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (x k.castSucc) (x k.succ)) :
    |clampedSpline x f d0 dLast t - clampedSpline x f d0' dLast' t| ≤
      (2 / 3) * splineStep x k * ((2 : ℝ) ^ (-((k.val : ℤ) + 1)) * |d0' - d0| +
        (2 : ℝ) ^ ((k.val : ℤ) - (m : ℤ) - 1) * |dLast' - dLast|) := by
  set B := (2 : ℝ) ^ (-((k.val : ℤ) + 1)) * |d0' - d0| +
    (2 : ℝ) ^ ((k.val : ℤ) - (m : ℤ) - 1) * |dLast' - dLast|
  have hbL := abs_splineDerivs_sub_le hx f d0 dLast d0' dLast' k.castSucc
  have hbR := abs_splineDerivs_sub_le hx f d0 dLast d0' dLast' k.succ
  rw [Fin.val_castSucc, show -(k.val : ℤ) = 1 + -((k.val : ℤ) + 1) by omega,
    two_zpow_add_one] at hbL
  rw [Fin.val_succ, Nat.cast_add, Nat.cast_one,
    show (k.val : ℤ) + 1 - (m : ℤ) - 1 = 1 + ((k.val : ℤ) - (m : ℤ) - 1) by omega,
    two_zpow_add_one] at hbR
  have hL : |splineDerivs x f d0 dLast k.castSucc - splineDerivs x f d0' dLast' k.castSucc| ≤
      (8 / 3) * B := by
    dsimp [B]; linarith [show 0 ≤ (2 : ℝ) ^ ((k.val : ℤ) - (m : ℤ) - 1) * |dLast' - dLast| by
      positivity]
  have hR : |splineDerivs x f d0 dLast k.succ - splineDerivs x f d0' dLast' k.succ| ≤ (8 / 3) * B :=
    by dsimp [B]; linarith [show 0 ≤ (2 : ℝ) ^ (-((k.val : ℤ) + 1)) * |d0' - d0| by positivity]
  rw [clampedSpline_eq_eval_panelHermitePoly hx f d0' dLast' k ht, panelHermitePoly_def]
  exact (abs_clampedSpline_sub_hermitePoly_le hx f d0 dLast _ _ ((8 / 3) * B) k hL hR ht).trans_eq
    (by ring)

/-- Sharp weighted interior-panel exponential distance bound (constant `2 / 3`) on any interior
panel `1 ≤ k ≤ m - 1` (for `2 ≤ m`). -/
theorem abs_clampedSpline_sub_le_interior {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (hm : 2 ≤ m) (f : Fin (m + 2) → ℝ) (d0 dLast d0' dLast' : ℝ) {k : Fin (m + 1)}
    (hk_lo : 1 ≤ k.val) (hk_hi : k.val ≤ m - 1) {t : ℝ}
    (ht : t ∈ Set.Icc (x k.castSucc) (x k.succ)) :
    |clampedSpline x f d0 dLast t - clampedSpline x f d0' dLast' t| ≤ (2 / 3) * splineStep x k *
      ((2 : ℝ) ^ (-((k.val : ℤ) + 1)) * splineLambda x ⟨0, zero_lt_two.trans_le hm⟩ * |d0' - d0| +
        splineMu x ⟨m - 1, Nat.sub_lt (zero_lt_two.trans_le hm) Nat.one_pos⟩ *
          (2 : ℝ) ^ ((k.val : ℤ) - (m : ℤ) - 1) * |dLast' - dLast|) := by
  have hm0 : 0 < m := zero_lt_two.trans_le hm
  let rL : Fin m := ⟨k.val - 1, by omega⟩; let rR : Fin m := ⟨k.val, by omega⟩
  have hkL : k.castSucc = rL.succ.castSucc := Fin.ext (by simp [rL]; omega)
  have hkR : k.succ = rR.succ.castSucc := Fin.ext (by simp [rR])
  set W := (2 : ℝ) ^ (-((k.val : ℤ) + 1)) * splineLambda x ⟨0, hm0⟩ * |d0' - d0| +
    splineMu x ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ *
      (2 : ℝ) ^ ((k.val : ℤ) - (m : ℤ) - 1) * |dLast' - dLast|
  have hwL := abs_splineInteriorDerivs_sub_le_weighted hx hm0 f d0 dLast d0' dLast' rL
  have hwR := abs_splineInteriorDerivs_sub_le_weighted hx hm0 f d0 dLast d0' dLast' rR
  rw [show -(rL.val : ℤ) = 2 + -((k.val : ℤ) + 1) by dsimp [rL]; omega, two_zpow_add_two,
    show (rL.val : ℤ) - (m : ℤ) + 1 = 1 + ((k.val : ℤ) - (m : ℤ) - 1) by dsimp [rL]; omega,
    two_zpow_add_one] at hwL
  rw [show -(rR.val : ℤ) = 1 + -((k.val : ℤ) + 1) by dsimp [rR]; omega, two_zpow_add_one,
    show (rR.val : ℤ) - (m : ℤ) + 1 = 2 + ((k.val : ℤ) - (m : ℤ) - 1) by dsimp [rR]; omega,
    two_zpow_add_two] at hwR
  have hL : |splineDerivs x f d0 dLast k.castSucc - splineDerivs x f d0' dLast' k.castSucc| ≤
      (8 / 3) * W := by
    rw [hkL, splineDerivs_interior, splineDerivs_interior]; dsimp [W]
    linarith [mul_nonneg (mul_nonneg (splineMu_nonneg hx ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩)
      (by positivity : 0 ≤ (2 : ℝ) ^ ((k.val : ℤ) - (m : ℤ) - 1))) (abs_nonneg (dLast' - dLast))]
  have hR : |splineDerivs x f d0 dLast k.succ - splineDerivs x f d0' dLast' k.succ| ≤ (8 / 3) * W :=
    by
      rw [hkR, splineDerivs_interior, splineDerivs_interior]; dsimp [W]
      linarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (-((k.val : ℤ) + 1)))
        (splineLambda_nonneg hx ⟨0, hm0⟩)) (abs_nonneg (d0' - d0))]
  rw [clampedSpline_eq_eval_panelHermitePoly hx f d0' dLast' k ht, panelHermitePoly_def]
  exact (abs_clampedSpline_sub_hermitePoly_le hx f d0 dLast _ _ ((8 / 3) * W) k hL hR ht).trans_eq
    (by ring)

/-- Relaxed weighted interior-panel exponential distance bound (constant `8`) on any interior panel
`1 ≤ k ≤ m - 1` (for `2 ≤ m`). -/
theorem abs_clampedSpline_sub_le_eight_interior {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (hm : 2 ≤ m) (f : Fin (m + 2) → ℝ) (d0 dLast d0' dLast' : ℝ) {k : Fin (m + 1)}
    (hk_lo : 1 ≤ k.val) (hk_hi : k.val ≤ m - 1) {t : ℝ}
    (ht : t ∈ Set.Icc (x k.castSucc) (x k.succ)) :
    |clampedSpline x f d0 dLast t - clampedSpline x f d0' dLast' t| ≤ 8 * splineStep x k *
      ((2 : ℝ) ^ (-((k.val : ℤ) + 1)) * splineLambda x ⟨0, zero_lt_two.trans_le hm⟩ * |d0' - d0| +
        splineMu x ⟨m - 1, Nat.sub_lt (zero_lt_two.trans_le hm) Nat.one_pos⟩ *
          (2 : ℝ) ^ ((k.val : ℤ) - (m : ℤ) - 1) * |dLast' - dLast|) := by
  have hm0 : 0 < m := zero_lt_two.trans_le hm; have hstep := splineStep_nonneg hx k
  have hW : 0 ≤ (2 : ℝ) ^ (-((k.val : ℤ) + 1)) * splineLambda x ⟨0, hm0⟩ * |d0' - d0| +
      splineMu x ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ *
        (2 : ℝ) ^ ((k.val : ℤ) - (m : ℤ) - 1) * |dLast' - dLast| :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) (splineLambda_nonneg hx _)) (abs_nonneg _))
      (mul_nonneg (mul_nonneg (splineMu_nonneg hx _) (by positivity)) (abs_nonneg _))
  refine (abs_clampedSpline_sub_le_interior hx hm f d0 dLast d0' dLast' hk_lo hk_hi ht).trans ?_
  nlinarith

end BoundaryPerturbation

/-! ### Hall--Meyer optimal fourth-order clamped cubic spline error bound -/

section HallMeyer

private lemma hasDerivAt_iteratedDerivWithin_of_mem_Ioo {a b t : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc a b)) (ht : t ∈ Set.Ioo a b) {k : ℕ} (hk : k ≤ 3) :
    HasDerivAt (iteratedDerivWithin k f (Set.Icc a b))
      (iteratedDerivWithin (k + 1) f (Set.Icc a b) t) t := by
  have hnhds : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f (Set.Icc a b)) (Set.Icc a b) :=
    hf.differentiableOn_iteratedDerivWithin (by norm_cast; omega)
      (uniqueDiffOn_Icc (ht.1.trans ht.2))
  simpa [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hnhds] using
    ((hdiff t ⟨ht.1.le, ht.2.le⟩).differentiableAt hnhds).hasDerivAt

private lemma abs_peano_cubic_sub_le {a b u v L : ℝ} (hua : a ≤ u) (huv : u < v) (hvb : v ≤ b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Set.Icc a b))
    (hL : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 4 f (Set.Icc a b) t| ≤ L) (c0 c1 c2 c3 : ℝ)
    (hq_nonneg : ∀ t ∈ Set.Icc u v, 0 ≤ c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) :
    let I := Set.Icc a b
    let Φ : ℝ → ℝ := fun t ↦
      (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) * iteratedDerivWithin 3 f I t -
        (c1 + 2 * c2 * t + 3 * c3 * t ^ 2) * iteratedDerivWithin 2 f I t +
        (2 * c2 + 6 * c3 * t) * iteratedDerivWithin 1 f I t - 6 * c3 * f t
    let Q : ℝ → ℝ := fun t ↦ c0 * t + c1 / 2 * t ^ 2 + c2 / 3 * t ^ 3 + c3 / 4 * t ^ 4
    |Φ v - Φ u| ≤ L * (Q v - Q u) := by
  intro I Φ Q
  have hud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc ((hua.trans_lt huv).trans_le hvb)
  have hsub : Set.Icc u v ⊆ I := Set.Icc_subset_Icc hua hvb
  have hcont_f : ∀ k ≤ 3, ContinuousOn (iteratedDerivWithin k f I) (Set.Icc u v) := fun k hk ↦
    (hf.continuousOn_iteratedDerivWithin (by norm_cast; omega) hud).mono hsub
  let pq : ℝ[X] := C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3
  let p1 : ℝ[X] := C c1 + C (2 * c2) * X + C (3 * c3) * X ^ 2
  let p2 : ℝ[X] := C (2 * c2) + C (6 * c3) * X
  let pQ : ℝ[X] := C c0 * X + C (c1 / 2) * X ^ 2 + C (c2 / 3) * X ^ 3 + C (c3 / 4) * X ^ 4
  have hq0 : ∀ t, HasDerivAt (fun s ↦ c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3)
      (c1 + 2 * c2 * t + 3 * c3 * t ^ 2) t := fun t ↦ by
    rw [show (fun s ↦ c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3) = pq.eval from
      funext fun s ↦ by simp [pq]]
    convert pq.hasDerivAt t using 1; simp [pq]; ring
  have hq1 : ∀ t, HasDerivAt (fun s ↦ c1 + 2 * c2 * s + 3 * c3 * s ^ 2) (2 * c2 + 6 * c3 * t) t :=
    fun t ↦ by
      rw [show (fun s ↦ c1 + 2 * c2 * s + 3 * c3 * s ^ 2) = p1.eval from
        funext fun s ↦ by simp [p1]]
      convert p1.hasDerivAt t using 1; simp [p1]; ring
  have hq2 : ∀ t, HasDerivAt (fun s ↦ 2 * c2 + 6 * c3 * s) (6 * c3) t := fun t ↦ by
    rw [show (fun s ↦ 2 * c2 + 6 * c3 * s) = p2.eval from funext fun s ↦ by simp [p2]]
    convert p2.hasDerivAt t using 1; simp [p2]
  have hQd : ∀ t, HasDerivAt Q (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) t := fun t ↦ by
    rw [show Q = pQ.eval from funext fun s ↦ by simp [Q, pQ]]
    convert pQ.hasDerivAt t using 1; simp [pQ]; ring
  have hΦ_cont : ContinuousOn Φ (Set.Icc u v) := by
    refine (((ContinuousOn.mul ?_ (hcont_f 3 le_rfl)).sub
      (ContinuousOn.mul ?_ (hcont_f 2 (by omega)))).add
      (ContinuousOn.mul ?_ (hcont_f 1 (by omega)))).sub
      (continuousOn_const.mul (by simpa [iteratedDerivWithin_zero] using hcont_f 0 (by omega))) <;>
      fun_prop
  have hΦ_deriv : ∀ t ∈ Set.Ioo u v, HasDerivAt Φ
      ((c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) * iteratedDerivWithin 4 f I t) t := fun t ht ↦ by
    have ht_ab : t ∈ Set.Ioo a b := ⟨hua.trans_lt ht.1, ht.2.trans_le hvb⟩
    have hd0 : HasDerivAt f (iteratedDerivWithin 1 f I t) t := by
      simpa [iteratedDerivWithin_zero] using
        hasDerivAt_iteratedDerivWithin_of_mem_Ioo hf ht_ab (k := 0) (by omega)
    have hcomb := (((hq0 t).mul
      (hasDerivAt_iteratedDerivWithin_of_mem_Ioo hf ht_ab (k := 3) (by omega))).sub
      ((hq1 t).mul (hasDerivAt_iteratedDerivWithin_of_mem_Ioo hf ht_ab (k := 2) (by omega)))).add
      ((hq2 t).mul (hasDerivAt_iteratedDerivWithin_of_mem_Ioo hf ht_ab (k := 1) (by omega))) |>.sub
      (hd0.const_mul (6 * c3))
    convert hcomb using 1; ring
  have hstep : ∀ σ : ℝ, |σ| ≤ 1 → σ * (Φ v - Φ u) ≤ L * (Q v - Q u) := fun σ hσ ↦ by
    have hQ_cont : ContinuousOn Q (Set.Icc u v) := by dsimp [Q]; fun_prop
    have hmono : MonotoneOn (fun s ↦ L * Q s - σ * Φ s) (Set.Icc u v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
        ((continuousOn_const.mul hQ_cont).sub (continuousOn_const.mul hΦ_cont))
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        exact (((hQd s).const_mul L).sub
          ((hΦ_deriv s hs).const_mul σ)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        have hd := ((hQd s).const_mul L).sub ((hΦ_deriv s hs).const_mul σ)
        rw [show (fun s ↦ L * Q s - σ * Φ s) =
          (fun s ↦ L * Q s) - (fun s ↦ σ * Φ s) from rfl, hd.deriv]
        have hqs := hq_nonneg s ⟨hs.1.le, hs.2.le⟩
        have hprod : σ * iteratedDerivWithin 4 f I s ≤ L :=
          (le_abs_self _).trans ((abs_mul _ _).le.trans
            ((mul_le_of_le_one_left (abs_nonneg _) hσ).trans (hL s (hsub ⟨hs.1.le, hs.2.le⟩))))
        nlinarith
    have hle := hmono (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv.le
    dsimp only at hle; linarith
  rw [abs_le]; exact ⟨by linarith [hstep (-1) (by norm_num)], by linarith [hstep 1 (by norm_num)]⟩

/-- Left-panel Peano cubic remainder bound for a `C^4` function on `[a, b]` and subinterval
`[u, v] ⊆ [a, b]` with fourth derivative bounded by `L`. -/
theorem abs_panel_peano_left_le {a b u v L : ℝ} (hua : a ≤ u) (huv : u < v) (hvb : v ≤ b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Set.Icc a b))
    (hL : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 4 f (Set.Icc a b) t| ≤ L) :
    let I := Set.Icc a b; let h := v - u
    |3 * ((f v - f u) / h) - derivWithin f I u - 2 * derivWithin f I v +
        h / 2 * iteratedDerivWithin 2 f I v| ≤ L / 24 * h ^ 3 := by
  intro I h; have hh : 0 < h := sub_pos.mpr huv
  have hpeano := abs_peano_cubic_sub_le hua huv hvb hf hL
    (u ^ 2 * v) (-(u ^ 2 + 2 * u * v)) (2 * u + v) (-1) fun t ht ↦ by
      linarith [show u ^ 2 * v + -(u ^ 2 + 2 * u * v) * t + (2 * u + v) * t ^ 2 + -1 * t ^ 3 =
        (t - u) ^ 2 * (v - t) by ring, mul_nonneg (sq_nonneg (t - u)) (sub_nonneg.mpr ht.2)]
  replace hpeano : |2 * h * (3 * ((f v - f u) / h) - derivWithin f I u -
      2 * derivWithin f I v + h / 2 * iteratedDerivWithin 2 f I v)| ≤ L * (h ^ 4 / 12) := by
    dsimp only at hpeano; rw [iteratedDerivWithin_one] at hpeano; convert hpeano using 2
    · dsimp [h]; field_simp [hh.ne']; ring
    · dsimp [h]; ring
  rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * h)] at hpeano
  linarith [(le_div_iff₀' (by linarith : 0 < 2 * h)).mpr hpeano,
    show L * (h ^ 4 / 12) / (2 * h) = L / 24 * h ^ 3 by field_simp [hh.ne']; ring]

/-- Right-panel Peano cubic remainder bound for a `C^4` function on `[a, b]` and subinterval
`[u, v] ⊆ [a, b]` with fourth derivative bounded by `L`. -/
theorem abs_panel_peano_right_le {a b u v L : ℝ} (hua : a ≤ u) (huv : u < v) (hvb : v ≤ b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Set.Icc a b))
    (hL : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 4 f (Set.Icc a b) t| ≤ L) :
    let I := Set.Icc a b; let h := v - u
    |3 * ((f v - f u) / h) - derivWithin f I v - 2 * derivWithin f I u -
        h / 2 * iteratedDerivWithin 2 f I u| ≤ L / 24 * h ^ 3 := by
  intro I h; have hh : 0 < h := sub_pos.mpr huv
  have hpeano := abs_peano_cubic_sub_le hua huv hvb hf hL
    (-u * v ^ 2) (2 * u * v + v ^ 2) (-(u + 2 * v)) 1 fun t ht ↦ by
      linarith [show -u * v ^ 2 + (2 * u * v + v ^ 2) * t + -(u + 2 * v) * t ^ 2 + 1 * t ^ 3 =
        (v - t) ^ 2 * (t - u) by ring, mul_nonneg (sq_nonneg (v - t)) (sub_nonneg.mpr ht.1)]
  replace hpeano : |-(2 * h * (3 * ((f v - f u) / h) - derivWithin f I v -
      2 * derivWithin f I u - h / 2 * iteratedDerivWithin 2 f I u))| ≤ L * (h ^ 4 / 12) := by
    dsimp only at hpeano; rw [iteratedDerivWithin_one] at hpeano; convert hpeano using 2
    · dsimp [h]; field_simp [hh.ne']; ring
    · dsimp [h]; ring
  rw [abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 2 * h)] at hpeano
  linarith [(le_div_iff₀' (by linarith : 0 < 2 * h)).mpr hpeano,
    show L * (h ^ 4 / 12) / (2 * h) = L / 24 * h ^ 3 by field_simp [hh.ne']; ring]

private lemma iteratedDerivWithin_subinterval_eq {a b u v : ℝ} (hua : a ≤ u) (huv : u < v)
    (hvb : v ≤ b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Set.Icc a b)) :
    ∀ (n : ℕ), n ≤ 4 → ∀ s ∈ Set.Icc u v,
      iteratedDerivWithin n f (Set.Icc u v) s = iteratedDerivWithin n f (Set.Icc a b) s
  | 0, _, _, _ => by simp
  | n + 1, hn, s, hs => by
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hua hvb
    have hlt4 : (n : WithTop ℕ∞) < 4 := by norm_cast
    have hdiff := hf.differentiableOn_iteratedDerivWithin hlt4
      (uniqueDiffOn_Icc ((hua.trans_lt huv).trans_le hvb))
    have heqOn : Set.EqOn (iteratedDerivWithin n f (Set.Icc u v))
        (iteratedDerivWithin n f (Set.Icc a b)) (Set.Icc u v) :=
      fun y hy ↦ iteratedDerivWithin_subinterval_eq hua huv hvb hf n (by omega) y hy
    have hd := (((hdiff s (hsub hs)).hasDerivWithinAt).mono hsub).congr heqOn (heqOn hs)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      hd.derivWithin (uniqueDiffOn_Icc huv s hs)]

/-- Hall--Meyer cubic nodal derivative superconvergence: for any `C^4` target `f` on
`I = [x 0, x (Fin.last (m + 1))]` with fourth derivative bounded by `L`, every nodal derivative of
the clamped cubic spline approximates `derivWithin f I (x i)` within
`L / 24 * (maxSplineStep x) ^ 3`. -/
theorem abs_splineDerivs_sub_derivWithin_le {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} {L : ℝ} (hf : ContDiffOn ℝ 4 f (Set.Icc (x 0) (x (Fin.last (m + 1)))))
    (hL : ∀ t ∈ Set.Icc (x 0) (x (Fin.last (m + 1))),
      |iteratedDerivWithin 4 f (Set.Icc (x 0) (x (Fin.last (m + 1)))) t| ≤ L) (i : Fin (m + 2)) :
    let I := Set.Icc (x 0) (x (Fin.last (m + 1)))
    |splineDerivs x (fun j ↦ f (x j)) (derivWithin f I (x 0))
        (derivWithin f I (x (Fin.last (m + 1)))) i - derivWithin f I (x i)| ≤
      L / 24 * maxSplineStep x ^ 3 := by
  intro I; set fVec : Fin (m + 2) → ℝ := fun j ↦ f (x j)
  set dStar : Fin (m + 2) → ℝ := fun j ↦ derivWithin f I (x j)
  set d := splineDerivs x fVec (dStar 0) (dStar (Fin.last (m + 1)))
  have hL0 : 0 ≤ L := (abs_nonneg _).trans
    (hL (x 0) (left_mem_Icc.mpr (hx.monotone (Fin.zero_le _))))
  have hbound_nn : 0 ≤ L / 24 * maxSplineStep x ^ 3 :=
    mul_nonneg (div_nonneg hL0 (by norm_num)) (pow_nonneg (maxSplineStep_nonneg hx) 3)
  refine Fin.cases (by simp [d, dStar, hbound_nn])
    (Fin.lastCases (by rw [Fin.succ_last]; simp [d, dStar, hbound_nn]) fun r ↦ ?_) i
  rw [Fin.succ_castSucc]
  let e : Fin m → ℝ := fun s ↦ d s.succ.castSucc - dStar s.succ.castSucc
  let ρ : Fin m → ℝ := splineMatrix x *ᵥ e
  have hρ_eq : ∀ s : Fin m, ρ s =
      splineLambda x s * (3 * splineSecant x fVec s.castSucc -
          dStar s.castSucc.castSucc - 2 * dStar s.succ.castSucc) +
        splineMu x s * (3 * splineSecant x fVec s.succ -
          dStar s.succ.succ - 2 * dStar s.succ.castSucc) := fun s ↦ by
    have hs2 := splineMatrix_mulVec_interiorSlice x dStar s
    have hsol := congr_fun
      (splineMatrix_mulVec_splineInteriorDerivs hx fVec (dStar 0) (dStar (Fin.last (m + 1)))) s
    have hd_int : (fun q : Fin m ↦ d q.succ.castSucc) =
        splineInteriorDerivs x fVec (dStar 0) (dStar (Fin.last (m + 1))) :=
      funext fun q ↦ splineDerivs_interior ..
    have hsub_mv :
        (splineMatrix x *ᵥ fun q : Fin m ↦ d q.succ.castSucc - dStar q.succ.castSucc) s =
          (splineMatrix x *ᵥ fun q : Fin m ↦ d q.succ.castSucc) s -
            (splineMatrix x *ᵥ fun q : Fin m ↦ dStar q.succ.castSucc) s :=
      congr_fun (Matrix.mulVec_sub (splineMatrix x) _ _) s
    dsimp only [ρ, e]; rw [hsub_mv, hd_int, hsol, splineRhs_def, hs2]
    linear_combination 2 * dStar s.succ.castSucc * (splineLambda_add_splineMu hx s)
  have hstep3 : ∀ j : Fin (m + 1), L / 24 * splineStep x j ^ 3 ≤ L / 24 * maxSplineStep x ^ 3 :=
    fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (splineStep_nonneg hx j)
      (splineStep_le_maxSplineStep x j) 3) (div_nonneg hL0 (by norm_num))
  have hρ_le : ∀ s : Fin m, |ρ s| ≤ L / 24 * maxSplineStep x ^ 3 := fun s ↦ by
    have hpL := abs_panel_peano_left_le (hx.monotone (Fin.zero_le s.castSucc.castSucc))
      (hx s.castSucc.castSucc_lt_succ) (hx.monotone (Fin.le_last s.succ.castSucc)) hf hL
    have hpR := abs_panel_peano_right_le (hx.monotone (Fin.zero_le s.succ.castSucc))
      (hx s.succ.castSucc_lt_succ) (hx.monotone (Fin.le_last s.succ.succ)) hf hL
    set A_L := 3 * splineSecant x fVec s.castSucc - dStar s.castSucc.castSucc -
      2 * dStar s.succ.castSucc +
      splineStep x s.castSucc / 2 * iteratedDerivWithin 2 f I (x s.succ.castSucc)
    set A_R := 3 * splineSecant x fVec s.succ - dStar s.succ.succ - 2 * dStar s.succ.castSucc -
      splineStep x s.succ / 2 * iteratedDerivWithin 2 f I (x s.succ.castSucc)
    change |A_L| ≤ L / 24 * splineStep x s.castSucc ^ 3 at hpL
    change |A_R| ≤ L / 24 * splineStep x s.succ ^ 3 at hpR
    have hcancel : ρ s = splineLambda x s * A_L + splineMu x s * A_R := by
      rw [hρ_eq s]; dsimp only [A_L, A_R]
      linear_combination (iteratedDerivWithin 2 f I (x s.succ.castSucc) / 2) *
        (splineLambda_mul_splineStep_eq x s).symm
    have hl_nn := splineLambda_nonneg hx s; have hm_nn := splineMu_nonneg hx s
    rw [hcancel]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hl_nn, abs_mul, abs_of_nonneg hm_nn]
    have h1 := mul_le_mul_of_nonneg_left (hpL.trans (hstep3 s.castSucc)) hl_nn
    have h2 := mul_le_mul_of_nonneg_left (hpR.trans (hstep3 s.succ)) hm_nn
    linarith [show splineLambda x s * (L / 24 * maxSplineStep x ^ 3) +
      splineMu x s * (L / 24 * maxSplineStep x ^ 3) = L / 24 * maxSplineStep x ^ 3 by
      rw [← add_mul, splineLambda_add_splineMu hx s, one_mul]]
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_splineMatrix hx)
  have he_eq : e = (splineMatrix x)⁻¹ *ᵥ ρ := by
    dsimp only [ρ]; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hρ_norm : ‖ρ‖ ≤ L / 24 * maxSplineStep x ^ 3 :=
    (pi_norm_le_iff_of_nonneg hbound_nn).mpr fun s ↦ by simpa [Real.norm_eq_abs] using hρ_le s
  have he_norm : ‖e‖ ≤ L / 24 * maxSplineStep x ^ 3 :=
    he_eq ▸ (norm_inv_splineMatrix_mulVec_le hx ρ).trans hρ_norm
  simpa [e, Real.norm_eq_abs] using (norm_le_pi_norm e r).trans he_norm

/-- Hall--Meyer optimal fourth-order uniform error bound: for any `C^4` target `f` on
`I = [x 0, x (Fin.last (m + 1))]` with fourth derivative bounded by `L`, the clamped cubic spline
satisfies `|S(t) - f(t)| ≤ 5 / 384 * L * (maxSplineStep x) ^ 4` for all `t ∈ I`. -/
theorem abs_clampedSpline_sub_le_hallMeyer {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} {L : ℝ} (hf : ContDiffOn ℝ 4 f (Set.Icc (x 0) (x (Fin.last (m + 1)))))
    (hL : ∀ t ∈ Set.Icc (x 0) (x (Fin.last (m + 1))),
      |iteratedDerivWithin 4 f (Set.Icc (x 0) (x (Fin.last (m + 1)))) t| ≤ L)
    {t : ℝ} (ht : t ∈ Set.Icc (x 0) (x (Fin.last (m + 1)))) :
    let I := Set.Icc (x 0) (x (Fin.last (m + 1)))
    |clampedSpline x (fun j ↦ f (x j)) (derivWithin f I (x 0))
        (derivWithin f I (x (Fin.last (m + 1)))) t - f t| ≤
      5 / 384 * L * maxSplineStep x ^ 4 := by
  intro I; set fVec : Fin (m + 2) → ℝ := fun j ↦ f (x j)
  set d0 := derivWithin f I (x 0); set dLast := derivWithin f I (x (Fin.last (m + 1)))
  have hL0 : 0 ≤ L := (abs_nonneg _).trans
    (hL (x 0) (left_mem_Icc.mpr (hx.monotone (Fin.zero_le _))))
  have hsubdiv : Order.IsIntervalSubdivision x (x 0) (x (Fin.last (m + 1))) :=
    Order.isIntervalSubdivision_iff.mpr ⟨hx.monotone, rfl, rfl⟩
  rw [← hsubdiv.iUnion_Icc_castSucc_succ (Nat.succ_pos m), Set.mem_iUnion] at ht
  obtain ⟨k, htk⟩ := ht; let Ik := Set.Icc (x k.castSucc) (x k.succ)
  have hsub_k : Ik ⊆ I := Set.Icc_subset_Icc (hx.monotone (Fin.zero_le k.castSucc))
    (hx.monotone (Fin.le_last k.succ))
  have hk_lt : x k.castSucc < x k.succ := hx k.castSucc_lt_succ
  have hd1_eq : ∀ y ∈ Ik, derivWithin f Ik y = derivWithin f I y := fun y hy ↦ by
    simpa [iteratedDerivWithin_one] using iteratedDerivWithin_subinterval_eq
      (hx.monotone (Fin.zero_le k.castSucc)) hk_lt (hx.monotone (Fin.le_last k.succ)) hf 1
      (by omega) y hy
  have hd4_le : ∀ y ∈ Ik, |iteratedDerivWithin 4 f Ik y| ≤ L := fun y hy ↦ by
    rw [iteratedDerivWithin_subinterval_eq (hx.monotone (Fin.zero_le k.castSucc)) hk_lt
      (hx.monotone (Fin.le_last k.succ)) hf 4 le_rfl y hy]; exact hL y (hsub_k hy)
  let Hstar := hermitePoly (x k.castSucc) (x k.succ) (f (x k.castSucc)) (f (x k.succ))
    (derivWithin f I (x k.castSucc)) (derivWithin f I (x k.succ))
  have herr : |Hstar.eval t - f t| ≤ L / 384 * maxSplineStep x ^ 4 := by
    refine (?_ : |Hstar.eval t - f t| ≤ L / 384 * splineStep x k ^ 4).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (splineStep_nonneg hx k)
        (splineStep_le_maxSplineStep x k) 4) (div_nonneg hL0 (by norm_num)))
    dsimp only [Hstar]; rw [abs_sub_comm, splineStep_def, ← hd1_eq _ (left_mem_Icc.mpr hk_lt.le),
      ← hd1_eq _ (right_mem_Icc.mpr hk_lt.le)]
    exact abs_sub_eval_hermitePoly_le_max hk_lt (hf.mono hsub_k) hd4_le htk
  have hstab : |clampedSpline x fVec d0 dLast t - Hstar.eval t| ≤
      1 / 96 * L * maxSplineStep x ^ 4 := by
    refine (abs_clampedSpline_sub_hermitePoly_le hx fVec d0 dLast _ _
      (L / 24 * maxSplineStep x ^ 3) k (abs_splineDerivs_sub_derivWithin_le hx hf hL k.castSucc)
      (abs_splineDerivs_sub_derivWithin_le hx hf hL k.succ) htk).trans ?_
    have hle := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (splineStep_le_maxSplineStep x k) (by norm_num : (0 : ℝ) ≤ 4))
      (mul_nonneg (div_nonneg hL0 (by norm_num : (0 : ℝ) ≤ 24))
        (pow_nonneg (maxSplineStep_nonneg hx) 3))
    linarith [show maxSplineStep x / 4 * (L / 24 * maxSplineStep x ^ 3) =
      1 / 96 * L * maxSplineStep x ^ 4 by ring]
  rw [show clampedSpline x fVec d0 dLast t - f t =
    (clampedSpline x fVec d0 dLast t - Hstar.eval t) + (Hstar.eval t - f t) by ring]
  linarith [abs_add_le (clampedSpline x fVec d0 dLast t - Hstar.eval t) (Hstar.eval t - f t)]

/-- Exact nodal derivative reproduction for polynomials `Q : ℝ[X]` of degree at most `3`. -/
theorem splineDerivs_eq_of_natDegree_le_three {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ 3) :
    splineDerivs x (fun i ↦ Q.eval (x i)) (Q.derivative.eval (x 0))
      (Q.derivative.eval (x (Fin.last (m + 1)))) = fun i ↦ Q.derivative.eval (x i) := by
  symm; refine eq_splineDerivs_of_contDiffOn_two hx rfl rfl ?_
  have hpanel : ∀ k : Fin (m + 1),
      panelHermitePoly x (fun i ↦ Q.eval (x i)) (fun i ↦ Q.derivative.eval (x i)) k = Q :=
    fun k ↦ (panelHermitePoly_def ..).trans
      (hermitePoly_of_natDegree_le_three (hx k.castSucc_lt_succ).ne hQ)
  exact (contDiffOn_two_piecewiseHermite_iff_second_deriv_eq hx).mpr fun r ↦ by
    rw [hpanel r.castSucc, hpanel r.succ]

/-- Exact global cubic reproduction: for any polynomial `Q : ℝ[X]` of degree at most `3`, the
clamped cubic spline interpolating `Q` and its endpoint derivatives equals `Q.eval` everywhere on
`ℝ`. -/
theorem clampedSpline_eq_eval_of_natDegree_le_three {m : ℕ} {x : Fin (m + 2) → ℝ}
    (hx : StrictMono x) {Q : ℝ[X]} (hQ : Q.natDegree ≤ 3) (t : ℝ) :
    clampedSpline x (fun i ↦ Q.eval (x i)) (Q.derivative.eval (x 0))
      (Q.derivative.eval (x (Fin.last (m + 1)))) t = Q.eval t := by
  rw [clampedSpline_apply, splineDerivs_eq_of_natDegree_le_three hx hQ]
  exact piecewiseHermite_eq_of_panelHermitePoly_eq (fun k ↦ (panelHermitePoly_def ..).trans
    (hermitePoly_of_natDegree_le_three (hx k.castSucc_lt_succ).ne hQ)) t

/-- Exact global cubic reproduction for any function `f` coinciding on
`[x 0, x (Fin.last (m + 1))]` with a polynomial `Q : ℝ[X]` of degree at most `3`. -/
theorem clampedSpline_eq_eval_of_eqOn_natDegree_le_three {m : ℕ} {x : Fin (m + 2) → ℝ}
    (hx : StrictMono x) {f : ℝ → ℝ} {Q : ℝ[X]} (hQ : Q.natDegree ≤ 3)
    (hfQ : Set.EqOn f (fun u ↦ Q.eval u) (Set.Icc (x 0) (x (Fin.last (m + 1))))) (t : ℝ) :
    let I := Set.Icc (x 0) (x (Fin.last (m + 1)))
    clampedSpline x (fun i ↦ f (x i)) (derivWithin f I (x 0))
      (derivWithin f I (x (Fin.last (m + 1)))) t = Q.eval t := by
  intro I; have hud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (hx (by rw [Fin.lt_def]; simp))
  have hmem : ∀ i : Fin (m + 2), x i ∈ I := fun i ↦
    ⟨hx.monotone (Fin.zero_le i), hx.monotone (Fin.le_last i)⟩
  have hf_vec : (fun i ↦ f (x i)) = fun i ↦ Q.eval (x i) := funext fun i ↦ hfQ (hmem i)
  have hd0 : derivWithin f I (x 0) = Q.derivative.eval (x 0) :=
    (((Q.hasDerivAt (x 0)).hasDerivWithinAt).congr hfQ (hfQ (hmem 0))).derivWithin
      (hud (x 0) (hmem 0))
  have hdL : derivWithin f I (x (Fin.last (m + 1))) = Q.derivative.eval (x (Fin.last (m + 1))) :=
    (((Q.hasDerivAt _).hasDerivWithinAt).congr hfQ (hfQ (hmem _))).derivWithin (hud _ (hmem _))
  rw [hf_vec, hd0, hdL]; exact clampedSpline_eq_eval_of_natDegree_le_three hx hQ t

end HallMeyer
end CubicSpline
