module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Polynomial

/-!
# Single-Panel Cubic Hermite Basis, Physical-Cell Interpolant, and Error Bounds

Univariate single-panel cubic Hermite interpolation on the unit interval `[0, 1]` and on an
arbitrary physical interval `[a, b]` (`a ≠ b`), proved under standard Lean axioms:

1. **Reference cubic Hermite basis (`hermiteH0`, `hermiteH1`, `hermiteK0`, `hermiteK1`)**:
   polynomial lifts in `Polynomial ℝ` of `natDegree ≤ 3`, $C^\infty$ regularity, endpoint value and
   first-derivative Kronecker deltas at `0` and `1`, explicit first and second derivatives,
   partition of unity, reflection symmetries, interior signs and ratios on `Set.Ioo 0 1`, sharp
   enclosures on `Set.Icc 0 1`, and exact expansion of real polynomials of `natDegree ≤ 3`.
2. **Physical-interval cubic Hermite cell (`hermiteCell`, `hermiteCellPoly`)**: affine
   parameterization, polynomial lift of `natDegree ≤ 3`, $C^\infty$ smoothness, endpoint values and
   first/second derivatives, linearity, constant reproduction, vanishing criterion on `Set.Icc a b`,
   cubic Hermite unisolvence (`natDegree ≤ 3`), and a quartic non-reproduction witness on `[0, 1]`.
3. **Divided-difference panel polynomial (`hermitePoly`), bridges, stability, and quartic error**:
   Newton--Hermite divided-difference form, cardinal and midpoint identities, equivalence with
   `hermiteCellPoly` and `hermiteCell` when `a ≠ b`, derivative-perturbation stability on `[a, b]`,
   Cauchy--Rolle fourth-derivative remainder formula for $C^4([a, b])$ functions, uniform quartic
   error bound with optimal constant `1 / 384`, and sharpness witness `(t - a) ^ 2 * (b - t) ^ 2`.

## Main definitions

* `PaperLib.CubicSpline.hermiteH0Poly`, `PaperLib.CubicSpline.hermiteH1Poly`,
  `PaperLib.CubicSpline.hermiteK0Poly`, `PaperLib.CubicSpline.hermiteK1Poly`
* `PaperLib.CubicSpline.hermiteH0`, `PaperLib.CubicSpline.hermiteH1`,
  `PaperLib.CubicSpline.hermiteK0`, `PaperLib.CubicSpline.hermiteK1`
* `PaperLib.CubicSpline.hermiteCellPoly`, `PaperLib.CubicSpline.hermiteCell`
* `PaperLib.CubicSpline.hermitePoly`

## Main results

* `PaperLib.CubicSpline.hermiteH0_add_hermiteH1`, `PaperLib.CubicSpline.hermiteK0_pos_of_mem_Ioo`,
  `PaperLib.CubicSpline.hermiteK1_neg_of_mem_Ioo`,
  `PaperLib.CubicSpline.hermiteK0_le_four_div_twentySeven`,
  `PaperLib.CubicSpline.neg_four_div_twentySeven_le_hermiteK1`
* `PaperLib.CubicSpline.eval_eq_hermite_unit_of_natDegree_le_three`,
  `PaperLib.CubicSpline.eq_hermitePoly_of_natDegree_le_three`
* `PaperLib.CubicSpline.eval_eq_hermiteCell_of_natDegree_le_three`,
  `PaperLib.CubicSpline.eq_hermiteCellPoly_of_natDegree_le_three`,
  `PaperLib.CubicSpline.eq_zero_of_hermiteCell_eq_zero_on_Icc`,
  `PaperLib.CubicSpline.exists_quartic_not_reproduced_on_unitInterval`
* `PaperLib.CubicSpline.hermiteCellPoly_eq_hermitePoly`,
  `PaperLib.CubicSpline.hermiteCell_eq_eval_hermitePoly`,
  `PaperLib.CubicSpline.hermitePoly_of_natDegree_le_three`
* `PaperLib.CubicSpline.abs_eval_hermitePoly_sub_le`,
  `PaperLib.CubicSpline.abs_eval_hermitePoly_sub_le_add`
* `PaperLib.CubicSpline.exists_hermitePoly_error_eq`,
  `PaperLib.CubicSpline.abs_sub_eval_hermitePoly_le`,
  `PaperLib.CubicSpline.abs_sub_eval_hermitePoly_le_max`,
  `PaperLib.CubicSpline.hermitePoly_error_sharpness`

## References

* C. de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences 27, Springer, New York,
  1978, doi:10.1007/978-1-4612-6333-3.
* J. H. Ahlberg, E. N. Nilson, and J. L. Walsh, *The Theory of Splines and Their Applications*,
  Mathematics in Science and Engineering 38, Academic Press, New York, 1967,
  doi:10.1016/s0076-5392(08)x6115-6.
* M. J. D. Powell, *Approximation Theory and Methods*, Cambridge University Press, 1981,
  doi:10.1017/cbo9781139171502.
* C. A. Hall, *On error bounds for spline interpolation*, J. Approx. Theory 1 (1968), 209--218,
  doi:10.1016/0021-9045(68)90025-7.
* Pauline Vidal, Emily Bourne, Virginie Grandgirard, Michel Mehrenberger, Eric Sonnendrücker,
  *Local cubic spline interpolation for Vlasov-type equations on a multi-patch geometry.*,
  arXiv:2505.22078 (source licensed under CC BY 4.0).

## Tags

cubic Hermite interpolation, Hermite basis polynomials, cubic splines, Peano error bound
-/

public section

open Filter Polynomial Set
open scoped Polynomial Topology

namespace PaperLib.CubicSpline

/-! ### Private Algebraic and Calculus Helpers -/

private lemma eq_cubic_of_natDegree_le_three {R : Type*} [Semiring R] {p : Polynomial R}
    (hp : p.natDegree ≤ 3) :
    p = C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 +
      C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n
  match n with
  | 0 | 1 | 2 | 3 => simp
  | k + 4 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))]
    simp

private lemma eq_of_forall_eval_eq_of_natDegree_le_three {p q : Polynomial ℝ}
    (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3) (heval : ∀ t : ℝ, p.eval t = q.eval t) :
    p = q := by
  have h0 := heval 0
  have h1 := heval 1
  have hm1 := heval (-1)
  have h2 := heval 2
  rw [eq_cubic_of_natDegree_le_three hp, eq_cubic_of_natDegree_le_three hq] at h0 h1 hm1 h2 ⊢
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at h0 h1 hm1 h2
  have hc0 : p.coeff 0 = q.coeff 0 := by linarith
  have hc2 : p.coeff 2 = q.coeff 2 := by linarith
  have hc1 : p.coeff 1 = q.coeff 1 := by linarith
  have hc3 : p.coeff 3 = q.coeff 3 := by linarith
  rw [hc0, hc1, hc2, hc3]

private lemma hasDerivAt_of_poly_eval {p : Polynomial ℝ} {f : ℝ → ℝ}
    (hf : ∀ s, p.eval s = f s) {t d : ℝ} (hd : p.derivative.eval t = d) :
    HasDerivAt f d t := by
  have hfun : f = fun s ↦ p.eval s := funext fun s ↦ (hf s).symm
  rw [hfun, ← hd]
  exact p.hasDerivAt t

/-! ### 1. Reference Cubic Hermite Basis on `[0, 1]` -/

/-- Reference cubic Hermite value basis polynomial $H_0(X) = (1 - X)^2 (1 + 2 X)$ at `0`. -/
noncomputable def hermiteH0Poly : Polynomial ℝ := (1 - X) ^ 2 * (1 + 2 * X)

/-- Reference cubic Hermite value basis polynomial $H_1(X) = X^2 (3 - 2 X)$ at `1`. -/
noncomputable def hermiteH1Poly : Polynomial ℝ := X ^ 2 * (3 - 2 * X)

/-- Reference cubic Hermite slope basis polynomial $K_0(X) = (1 - X)^2 X$ at `0`. -/
noncomputable def hermiteK0Poly : Polynomial ℝ := (1 - X) ^ 2 * X

/-- Reference cubic Hermite slope basis polynomial $K_1(X) = X^2 (X - 1)$ at `1`. -/
noncomputable def hermiteK1Poly : Polynomial ℝ := X ^ 2 * (X - 1)

/-- Definitional expansion of `PaperLib.CubicSpline.hermiteH0Poly`. -/
theorem hermiteH0Poly_def : hermiteH0Poly = (1 - X) ^ 2 * (1 + 2 * X) := by rfl

/-- Definitional expansion of `PaperLib.CubicSpline.hermiteH1Poly`. -/
theorem hermiteH1Poly_def : hermiteH1Poly = X ^ 2 * (3 - 2 * X) := by rfl

/-- Definitional expansion of `PaperLib.CubicSpline.hermiteK0Poly`. -/
theorem hermiteK0Poly_def : hermiteK0Poly = (1 - X) ^ 2 * X := by rfl

/-- Definitional expansion of `PaperLib.CubicSpline.hermiteK1Poly`. -/
theorem hermiteK1Poly_def : hermiteK1Poly = X ^ 2 * (X - 1) := by rfl

/-- Reference cubic Hermite value basis function $H_0(t) = (1 - t)^2 (1 + 2 t)$ at `0`. -/
noncomputable def hermiteH0 (t : ℝ) : ℝ := (1 - t) ^ 2 * (1 + 2 * t)

/-- Reference cubic Hermite value basis function $H_1(t) = t^2 (3 - 2 t)$ at `1`. -/
noncomputable def hermiteH1 (t : ℝ) : ℝ := t ^ 2 * (3 - 2 * t)

/-- Reference cubic Hermite slope basis function $K_0(t) = (1 - t)^2 t$ at `0`. -/
noncomputable def hermiteK0 (t : ℝ) : ℝ := (1 - t) ^ 2 * t

/-- Reference cubic Hermite slope basis function $K_1(t) = t^2 (t - 1)$ at `1`. -/
noncomputable def hermiteK1 (t : ℝ) : ℝ := t ^ 2 * (t - 1)

/-- Definitional expansion of `PaperLib.CubicSpline.hermiteH0`. -/
theorem hermiteH0_def (t : ℝ) : hermiteH0 t = (1 - t) ^ 2 * (1 + 2 * t) := by rfl

/-- Definitional expansion of `PaperLib.CubicSpline.hermiteH1`. -/
theorem hermiteH1_def (t : ℝ) : hermiteH1 t = t ^ 2 * (3 - 2 * t) := by rfl

/-- Definitional expansion of `PaperLib.CubicSpline.hermiteK0`. -/
theorem hermiteK0_def (t : ℝ) : hermiteK0 t = (1 - t) ^ 2 * t := by rfl

/-- Definitional expansion of `PaperLib.CubicSpline.hermiteK1`. -/
theorem hermiteK1_def (t : ℝ) : hermiteK1 t = t ^ 2 * (t - 1) := by rfl

/-- Evaluation of `hermiteH0Poly` at `t` equals `hermiteH0 t`. -/
@[simp, grind =] theorem eval_hermiteH0Poly (t : ℝ) : hermiteH0Poly.eval t = hermiteH0 t := by
  simp [hermiteH0Poly_def, hermiteH0_def]

/-- Evaluation of `hermiteH1Poly` at `t` equals `hermiteH1 t`. -/
@[simp, grind =] theorem eval_hermiteH1Poly (t : ℝ) : hermiteH1Poly.eval t = hermiteH1 t := by
  simp [hermiteH1Poly_def, hermiteH1_def]

/-- Evaluation of `hermiteK0Poly` at `t` equals `hermiteK0 t`. -/
@[simp, grind =] theorem eval_hermiteK0Poly (t : ℝ) : hermiteK0Poly.eval t = hermiteK0 t := by
  simp [hermiteK0Poly_def, hermiteK0_def]

/-- Evaluation of `hermiteK1Poly` at `t` equals `hermiteK1 t`. -/
@[simp, grind =] theorem eval_hermiteK1Poly (t : ℝ) : hermiteK1Poly.eval t = hermiteK1 t := by
  simp [hermiteK1Poly_def, hermiteK1_def]

/-- `hermiteH0Poly` has degree at most `3`. -/
theorem natDegree_hermiteH0Poly_le : hermiteH0Poly.natDegree ≤ 3 := by
  rw [hermiteH0Poly_def]
  compute_degree!

/-- `hermiteH1Poly` has degree at most `3`. -/
theorem natDegree_hermiteH1Poly_le : hermiteH1Poly.natDegree ≤ 3 := by
  rw [hermiteH1Poly_def]
  compute_degree!

/-- `hermiteK0Poly` has degree at most `3`. -/
theorem natDegree_hermiteK0Poly_le : hermiteK0Poly.natDegree ≤ 3 := by
  rw [hermiteK0Poly_def]
  compute_degree!

/-- `hermiteK1Poly` has degree at most `3`. -/
theorem natDegree_hermiteK1Poly_le : hermiteK1Poly.natDegree ≤ 3 := by
  rw [hermiteK1Poly_def]
  compute_degree!

/-- `hermiteH0` is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_hermiteH0 : ContDiff ℝ ⊤ hermiteH0 :=
  ((contDiff_const.sub contDiff_id).pow 2).mul
    (contDiff_const.add (contDiff_const.mul contDiff_id))

/-- `hermiteH1` is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_hermiteH1 : ContDiff ℝ ⊤ hermiteH1 :=
  (contDiff_id.pow 2).mul (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- `hermiteK0` is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_hermiteK0 : ContDiff ℝ ⊤ hermiteK0 :=
  ((contDiff_const.sub contDiff_id).pow 2).mul contDiff_id

/-- `hermiteK1` is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_hermiteK1 : ContDiff ℝ ⊤ hermiteK1 :=
  (contDiff_id.pow 2).mul (contDiff_id.sub contDiff_const)

/-- Endpoint value `hermiteH0 0 = 1`. -/
@[simp, grind =] theorem hermiteH0_zero : hermiteH0 0 = 1 := by norm_num [hermiteH0_def]

/-- Endpoint value `hermiteH0 1 = 0`. -/
@[simp, grind =] theorem hermiteH0_one : hermiteH0 1 = 0 := by norm_num [hermiteH0_def]

/-- Endpoint value `hermiteH1 0 = 0`. -/
@[simp, grind =] theorem hermiteH1_zero : hermiteH1 0 = 0 := by norm_num [hermiteH1_def]

/-- Endpoint value `hermiteH1 1 = 1`. -/
@[simp, grind =] theorem hermiteH1_one : hermiteH1 1 = 1 := by norm_num [hermiteH1_def]

/-- Endpoint value `hermiteK0 0 = 0`. -/
@[simp, grind =] theorem hermiteK0_zero : hermiteK0 0 = 0 := by norm_num [hermiteK0_def]

/-- Endpoint value `hermiteK0 1 = 0`. -/
@[simp, grind =] theorem hermiteK0_one : hermiteK0 1 = 0 := by norm_num [hermiteK0_def]

/-- Endpoint value `hermiteK1 0 = 0`. -/
@[simp, grind =] theorem hermiteK1_zero : hermiteK1 0 = 0 := by norm_num [hermiteK1_def]

/-- Endpoint value `hermiteK1 1 = 0`. -/
@[simp, grind =] theorem hermiteK1_one : hermiteK1 1 = 0 := by norm_num [hermiteK1_def]

/-- Pointwise first derivative of `hermiteH0`: $H_0'(t) = -6 t (1 - t)$. -/
theorem hasDerivAt_hermiteH0 (t : ℝ) : HasDerivAt hermiteH0 (-6 * t * (1 - t)) t :=
  hasDerivAt_of_poly_eval eval_hermiteH0Poly
    (by rw [hermiteH0Poly_def, sq]; simp; ring)

/-- Pointwise first derivative of `hermiteH1`: $H_1'(t) = 6 t (1 - t)$. -/
theorem hasDerivAt_hermiteH1 (t : ℝ) : HasDerivAt hermiteH1 (6 * t * (1 - t)) t :=
  hasDerivAt_of_poly_eval eval_hermiteH1Poly
    (by simp [hermiteH1Poly_def]; ring)

/-- Pointwise first derivative of `hermiteK0`: $K_0'(t) = (1 - t)(1 - 3 t)$. -/
theorem hasDerivAt_hermiteK0 (t : ℝ) : HasDerivAt hermiteK0 ((1 - t) * (1 - 3 * t)) t :=
  hasDerivAt_of_poly_eval eval_hermiteK0Poly
    (by rw [hermiteK0Poly_def, sq]; simp; ring)

/-- Pointwise first derivative of `hermiteK1`: $K_1'(t) = t (3 t - 2)$. -/
theorem hasDerivAt_hermiteK1 (t : ℝ) : HasDerivAt hermiteK1 (t * (3 * t - 2)) t :=
  hasDerivAt_of_poly_eval eval_hermiteK1Poly
    (by simp [hermiteK1Poly_def]; ring)

/-- Explicit formula for `deriv hermiteH0`. -/
theorem deriv_hermiteH0 (t : ℝ) : deriv hermiteH0 t = -6 * t * (1 - t) :=
  (hasDerivAt_hermiteH0 t).deriv

/-- Explicit formula for `deriv hermiteH1`. -/
theorem deriv_hermiteH1 (t : ℝ) : deriv hermiteH1 t = 6 * t * (1 - t) :=
  (hasDerivAt_hermiteH1 t).deriv

/-- Explicit formula for `deriv hermiteK0`. -/
theorem deriv_hermiteK0 (t : ℝ) : deriv hermiteK0 t = (1 - t) * (1 - 3 * t) :=
  (hasDerivAt_hermiteK0 t).deriv

/-- Explicit formula for `deriv hermiteK1`. -/
theorem deriv_hermiteK1 (t : ℝ) : deriv hermiteK1 t = t * (3 * t - 2) :=
  (hasDerivAt_hermiteK1 t).deriv

/-- Endpoint derivative `deriv hermiteH0 0 = 0`. -/
@[simp, grind =] theorem deriv_hermiteH0_zero : deriv hermiteH0 0 = 0 := by
  rw [deriv_hermiteH0]
  norm_num

/-- Endpoint derivative `deriv hermiteH0 1 = 0`. -/
@[simp, grind =] theorem deriv_hermiteH0_one : deriv hermiteH0 1 = 0 := by
  rw [deriv_hermiteH0]
  norm_num

/-- Endpoint derivative `deriv hermiteH1 0 = 0`. -/
@[simp, grind =] theorem deriv_hermiteH1_zero : deriv hermiteH1 0 = 0 := by
  rw [deriv_hermiteH1]
  norm_num

/-- Endpoint derivative `deriv hermiteH1 1 = 0`. -/
@[simp, grind =] theorem deriv_hermiteH1_one : deriv hermiteH1 1 = 0 := by
  rw [deriv_hermiteH1]
  norm_num

/-- Endpoint derivative `deriv hermiteK0 0 = 1`. -/
@[simp, grind =] theorem deriv_hermiteK0_zero : deriv hermiteK0 0 = 1 := by
  rw [deriv_hermiteK0]
  norm_num

/-- Endpoint derivative `deriv hermiteK0 1 = 0`. -/
@[simp, grind =] theorem deriv_hermiteK0_one : deriv hermiteK0 1 = 0 := by
  rw [deriv_hermiteK0]
  norm_num

/-- Endpoint derivative `deriv hermiteK1 0 = 0`. -/
@[simp, grind =] theorem deriv_hermiteK1_zero : deriv hermiteK1 0 = 0 := by
  rw [deriv_hermiteK1]
  norm_num

/-- Endpoint derivative `deriv hermiteK1 1 = 1`. -/
@[simp, grind =] theorem deriv_hermiteK1_one : deriv hermiteK1 1 = 1 := by
  rw [deriv_hermiteK1]
  norm_num

/-- Pointwise second derivative of `hermiteH0`: $H_0''(t) = 12 t - 6$. -/
theorem hasDerivAt_deriv_hermiteH0 (t : ℝ) : HasDerivAt (deriv hermiteH0) (12 * t - 6) t :=
  hasDerivAt_of_poly_eval (p := hermiteH0Poly.derivative)
    (fun s ↦ by rw [deriv_hermiteH0, hermiteH0Poly_def, sq]; simp; ring)
    (by rw [hermiteH0Poly_def, sq]; simp; ring)

/-- Pointwise second derivative of `hermiteH1`: $H_1''(t) = 6 - 12 t$. -/
theorem hasDerivAt_deriv_hermiteH1 (t : ℝ) : HasDerivAt (deriv hermiteH1) (6 - 12 * t) t :=
  hasDerivAt_of_poly_eval (p := hermiteH1Poly.derivative)
    (fun s ↦ by rw [deriv_hermiteH1]; simp [hermiteH1Poly_def]; ring)
    (by simp [hermiteH1Poly_def]; ring)

/-- Pointwise second derivative of `hermiteK0`: $K_0''(t) = 6 t - 4$. -/
theorem hasDerivAt_deriv_hermiteK0 (t : ℝ) : HasDerivAt (deriv hermiteK0) (6 * t - 4) t :=
  hasDerivAt_of_poly_eval (p := hermiteK0Poly.derivative)
    (fun s ↦ by rw [deriv_hermiteK0, hermiteK0Poly_def, sq]; simp; ring)
    (by rw [hermiteK0Poly_def, sq]; simp; ring)

/-- Pointwise second derivative of `hermiteK1`: $K_1''(t) = 6 t - 2$. -/
theorem hasDerivAt_deriv_hermiteK1 (t : ℝ) : HasDerivAt (deriv hermiteK1) (6 * t - 2) t :=
  hasDerivAt_of_poly_eval (p := hermiteK1Poly.derivative)
    (fun s ↦ by rw [deriv_hermiteK1]; simp [hermiteK1Poly_def]; ring)
    (by simp [hermiteK1Poly_def]; ring)

/-- Explicit formula for `deriv (deriv hermiteH0)`. -/
theorem deriv2_hermiteH0 (t : ℝ) : deriv (deriv hermiteH0) t = 12 * t - 6 :=
  (hasDerivAt_deriv_hermiteH0 t).deriv

/-- Explicit formula for `deriv (deriv hermiteH1)`. -/
theorem deriv2_hermiteH1 (t : ℝ) : deriv (deriv hermiteH1) t = 6 - 12 * t :=
  (hasDerivAt_deriv_hermiteH1 t).deriv

/-- Explicit formula for `deriv (deriv hermiteK0)`. -/
theorem deriv2_hermiteK0 (t : ℝ) : deriv (deriv hermiteK0) t = 6 * t - 4 :=
  (hasDerivAt_deriv_hermiteK0 t).deriv

/-- Explicit formula for `deriv (deriv hermiteK1)`. -/
theorem deriv2_hermiteK1 (t : ℝ) : deriv (deriv hermiteK1) t = 6 * t - 2 :=
  (hasDerivAt_deriv_hermiteK1 t).deriv

/-- Endpoint second derivative `deriv (deriv hermiteH0) 0 = -6`. -/
@[simp, grind =] theorem deriv2_hermiteH0_zero : deriv (deriv hermiteH0) 0 = -6 := by
  rw [deriv2_hermiteH0]
  norm_num

/-- Endpoint second derivative `deriv (deriv hermiteH1) 0 = 6`. -/
@[simp, grind =] theorem deriv2_hermiteH1_zero : deriv (deriv hermiteH1) 0 = 6 := by
  rw [deriv2_hermiteH1]
  norm_num

/-- Endpoint second derivative `deriv (deriv hermiteK0) 0 = -4`. -/
@[simp, grind =] theorem deriv2_hermiteK0_zero : deriv (deriv hermiteK0) 0 = -4 := by
  rw [deriv2_hermiteK0]
  norm_num

/-- Endpoint second derivative `deriv (deriv hermiteK1) 0 = -2`. -/
@[simp, grind =] theorem deriv2_hermiteK1_zero : deriv (deriv hermiteK1) 0 = -2 := by
  rw [deriv2_hermiteK1]
  norm_num

/-- Endpoint second derivative `deriv (deriv hermiteH0) 1 = 6`. -/
@[simp, grind =] theorem deriv2_hermiteH0_one : deriv (deriv hermiteH0) 1 = 6 := by
  rw [deriv2_hermiteH0]
  norm_num

/-- Endpoint second derivative `deriv (deriv hermiteH1) 1 = -6`. -/
@[simp, grind =] theorem deriv2_hermiteH1_one : deriv (deriv hermiteH1) 1 = -6 := by
  rw [deriv2_hermiteH1]
  norm_num

/-- Endpoint second derivative `deriv (deriv hermiteK0) 1 = 2`. -/
@[simp, grind =] theorem deriv2_hermiteK0_one : deriv (deriv hermiteK0) 1 = 2 := by
  rw [deriv2_hermiteK0]
  norm_num

/-- Endpoint second derivative `deriv (deriv hermiteK1) 1 = 4`. -/
@[simp, grind =] theorem deriv2_hermiteK1_one : deriv (deriv hermiteK1) 1 = 4 := by
  rw [deriv2_hermiteK1]
  norm_num

/-- Partition of unity $H_0(t) + H_1(t) = 1$ for the reference cubic Hermite value basis. -/
theorem hermiteH0_add_hermiteH1 (t : ℝ) : hermiteH0 t + hermiteH1 t = 1 := by
  rw [hermiteH0_def, hermiteH1_def]
  ring

/-- Reflection symmetry $H_0(1 - t) = H_1(t)$. -/
theorem hermiteH0_one_sub (t : ℝ) : hermiteH0 (1 - t) = hermiteH1 t := by
  rw [hermiteH0_def, hermiteH1_def]
  ring

/-- Reflection antisymmetry $K_0(1 - t) = -K_1(t)$. -/
theorem hermiteK0_one_sub (t : ℝ) : hermiteK0 (1 - t) = -hermiteK1 t := by
  rw [hermiteK0_def, hermiteK1_def]
  ring

/-- Strict positivity of $K_0(t) = (1 - t)^2 t$ on the open unit interval `(0, 1)`. -/
theorem hermiteK0_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < hermiteK0 t := by
  rw [hermiteK0_def]
  exact mul_pos (sq_pos_of_pos (sub_pos.mpr ht.2)) ht.1

/-- Strict negativity of $K_1(t) = t^2 (t - 1)$ on the open unit interval `(0, 1)`. -/
theorem hermiteK1_neg_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 1) : hermiteK1 t < 0 := by
  rw [hermiteK1_def]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos ht.1) (sub_neg.mpr ht.2)

/-- Exact slope-basis ratio $K_1(t) / K_0(t) = -t / (1 - t)$ on `(0, 1)`. -/
theorem hermiteK1_div_hermiteK0 {t : ℝ} (ht : t ∈ Ioo 0 1) :
    hermiteK1 t / hermiteK0 t = -t / (1 - t) := by
  rw [hermiteK1_def, hermiteK0_def]
  field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne']
  ring

/-- Exact slope-basis ratio $K_0(t) / K_1(t) = -(1 - t) / t$ on `(0, 1)`. -/
theorem hermiteK0_div_hermiteK1 {t : ℝ} (ht : t ∈ Ioo 0 1) :
    hermiteK0 t / hermiteK1 t = -(1 - t) / t := by
  rw [hermiteK0_def, hermiteK1_def]
  field_simp [ht.1.ne', (sub_neg.mpr ht.2).ne]
  ring

/-- Nonnegativity of `hermiteH0` on `[0, 1]`. -/
theorem hermiteH0_nonneg {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ hermiteH0 t := by
  rw [hermiteH0_def]
  exact mul_nonneg (sq_nonneg _) (by linarith [ht.1])

/-- Nonnegativity of `hermiteH1` on `[0, 1]`. -/
theorem hermiteH1_nonneg {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ hermiteH1 t := by
  rw [hermiteH1_def]
  exact mul_nonneg (sq_nonneg _) (by linarith [ht.2])

/-- Upper bound `hermiteH0 t ≤ 1` on `[0, 1]`. -/
theorem hermiteH0_le_one {t : ℝ} (ht : t ∈ Icc 0 1) : hermiteH0 t ≤ 1 := by
  linarith [hermiteH0_add_hermiteH1 t, hermiteH1_nonneg ht]

/-- Upper bound `hermiteH1 t ≤ 1` on `[0, 1]`. -/
theorem hermiteH1_le_one {t : ℝ} (ht : t ∈ Icc 0 1) : hermiteH1 t ≤ 1 := by
  linarith [hermiteH0_add_hermiteH1 t, hermiteH0_nonneg ht]

/-- Nonnegativity of `hermiteK0` on `[0, 1]`. -/
theorem hermiteK0_nonneg {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ hermiteK0 t := by
  rw [hermiteK0_def]
  exact mul_nonneg (sq_nonneg _) ht.1

/-- Sharp upper bound `hermiteK0 t ≤ 4 / 27` on `[0, 1]` (attained at `t = 1 / 3`). -/
theorem hermiteK0_le_four_div_twentySeven {t : ℝ} (ht : t ∈ Icc 0 1) :
    hermiteK0 t ≤ 4 / 27 := by
  rw [hermiteK0_def]
  have hfac : 4 / 27 - (1 - t) ^ 2 * t = (3 * t - 1) ^ 2 * (4 - 3 * t) / 27 := by ring
  have hnonneg : 0 ≤ (3 * t - 1) ^ 2 * (4 - 3 * t) / 27 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [ht.2])) (by norm_num)
  linarith [hfac, hnonneg]

/-- Nonpositivity of `hermiteK1` on `[0, 1]`. -/
theorem hermiteK1_nonpos {t : ℝ} (ht : t ∈ Icc 0 1) : hermiteK1 t ≤ 0 := by
  rw [hermiteK1_def]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr ht.2)

/-- Sharp lower bound `-4 / 27 ≤ hermiteK1 t` on `[0, 1]` (attained at `t = 2 / 3`). -/
theorem neg_four_div_twentySeven_le_hermiteK1 {t : ℝ} (ht : t ∈ Icc 0 1) :
    -4 / 27 ≤ hermiteK1 t := by
  have h1 : 1 - t ∈ Icc 0 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  linarith [hermiteK0_one_sub t, hermiteK0_le_four_div_twentySeven h1]

/-- Pointwise expansion of any polynomial `p : Polynomial ℝ` of `natDegree ≤ 3` in the reference
cubic Hermite basis. -/
theorem eval_eq_hermite_unit_of_natDegree_le_three {p : Polynomial ℝ} (hp : p.natDegree ≤ 3)
    (t : ℝ) :
    p.eval t = p.eval 0 * hermiteH0 t + p.eval 1 * hermiteH1 t +
      p.derivative.eval 0 * hermiteK0 t + p.derivative.eval 1 * hermiteK1 t := by
  rw [eq_cubic_of_natDegree_le_three hp]
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_C, derivative_X,
    eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero, eval_one,
    hermiteH0_def, hermiteH1_def, hermiteK0_def, hermiteK1_def]
  ring

/-- Polynomial identity expanding any `p : Polynomial ℝ` of `natDegree ≤ 3` in the reference
cubic Hermite polynomial basis. -/
theorem eq_hermitePoly_of_natDegree_le_three {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) :
    p = C (p.eval 0) * hermiteH0Poly + C (p.eval 1) * hermiteH1Poly +
      C (p.derivative.eval 0) * hermiteK0Poly + C (p.derivative.eval 1) * hermiteK1Poly := by
  have hrhs : (C (p.eval 0) * hermiteH0Poly + C (p.eval 1) * hermiteH1Poly +
      C (p.derivative.eval 0) * hermiteK0Poly +
      C (p.derivative.eval 1) * hermiteK1Poly).natDegree ≤ 3 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans natDegree_hermiteH0Poly_le)
        ((natDegree_C_mul_le _ _).trans natDegree_hermiteH1Poly_le)))
        ((natDegree_C_mul_le _ _).trans natDegree_hermiteK0Poly_le)))
      ((natDegree_C_mul_le _ _).trans natDegree_hermiteK1Poly_le))
  refine eq_of_forall_eval_eq_of_natDegree_le_three hp hrhs fun t ↦ ?_
  simp only [eval_add, eval_mul, eval_C, eval_hermiteH0Poly, eval_hermiteH1Poly,
    eval_hermiteK0Poly, eval_hermiteK1Poly]
  exact eval_eq_hermite_unit_of_natDegree_le_three hp t

/-! ### 2. Physical-Interval Cubic Hermite Cell on `[a, b]` -/

/-- Underlying polynomial in `Polynomial ℝ` of the physical-interval cubic Hermite interpolant on
`[a, b]` with endpoint values `f₀, f₁` and endpoint derivatives `d₀, d₁`. -/
noncomputable def hermiteCellPoly (a b f₀ f₁ d₀ d₁ : ℝ) : Polynomial ℝ :=
  let u := (X - C a) * C (b - a)⁻¹
  C f₀ * hermiteH0Poly.comp u + C f₁ * hermiteH1Poly.comp u +
    C (d₀ * (b - a)) * hermiteK0Poly.comp u + C (d₁ * (b - a)) * hermiteK1Poly.comp u

/-- Definitional expansion of `PaperLib.CubicSpline.hermiteCellPoly`. -/
theorem hermiteCellPoly_def (a b f₀ f₁ d₀ d₁ : ℝ) :
    hermiteCellPoly a b f₀ f₁ d₀ d₁ =
      let u := (X - C a) * C (b - a)⁻¹
      C f₀ * hermiteH0Poly.comp u + C f₁ * hermiteH1Poly.comp u +
        C (d₀ * (b - a)) * hermiteK0Poly.comp u +
        C (d₁ * (b - a)) * hermiteK1Poly.comp u := by rfl

/-- Physical-interval cubic Hermite interpolant on `[a, b]` with endpoint values `f₀, f₁` and
endpoint first derivatives `d₀, d₁`. -/
noncomputable def hermiteCell (a b f₀ f₁ d₀ d₁ x : ℝ) : ℝ :=
  let t := (x - a) / (b - a)
  f₀ * hermiteH0 t + f₁ * hermiteH1 t +
    d₀ * (b - a) * hermiteK0 t + d₁ * (b - a) * hermiteK1 t

/-- Definitional expansion of `PaperLib.CubicSpline.hermiteCell`. -/
theorem hermiteCell_def (a b f₀ f₁ d₀ d₁ x : ℝ) :
    hermiteCell a b f₀ f₁ d₀ d₁ x =
      let t := (x - a) / (b - a)
      f₀ * hermiteH0 t + f₁ * hermiteH1 t +
        d₀ * (b - a) * hermiteK0 t + d₁ * (b - a) * hermiteK1 t := by rfl

/-- Affine parameterization identity for `hermiteCell` along $x = a + t (b - a)$ when `a ≠ b`. -/
theorem hermiteCell_affine_apply {a b : ℝ} (hab : a ≠ b) (f₀ f₁ d₀ d₁ t : ℝ) :
    hermiteCell a b f₀ f₁ d₀ d₁ (a + t * (b - a)) =
      f₀ * hermiteH0 t + f₁ * hermiteH1 t +
        d₀ * (b - a) * hermiteK0 t + d₁ * (b - a) * hermiteK1 t := by
  have ht : (a + t * (b - a) - a) / (b - a) = t := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ t (sub_ne_zero.mpr hab.symm)]
  simp only [hermiteCell_def, ht]

/-- Evaluation of `hermiteCellPoly` at `x` equals `hermiteCell a b f₀ f₁ d₀ d₁ x`. -/
@[simp, grind =] theorem eval_hermiteCellPoly (a b f₀ f₁ d₀ d₁ x : ℝ) :
    (hermiteCellPoly a b f₀ f₁ d₀ d₁).eval x = hermiteCell a b f₀ f₁ d₀ d₁ x := by
  simp [hermiteCellPoly_def, hermiteCell_def, div_eq_mul_inv]

/-- `hermiteCell` agrees everywhere with evaluation of `hermiteCellPoly`. -/
theorem hermiteCell_eq_eval_hermiteCellPoly (a b f₀ f₁ d₀ d₁ x : ℝ) :
    hermiteCell a b f₀ f₁ d₀ d₁ x = (hermiteCellPoly a b f₀ f₁ d₀ d₁).eval x :=
  (eval_hermiteCellPoly a b f₀ f₁ d₀ d₁ x).symm

/-- `hermiteCellPoly` has degree at most `3`. -/
theorem natDegree_hermiteCellPoly_le (a b f₀ f₁ d₀ d₁ : ℝ) :
    (hermiteCellPoly a b f₀ f₁ d₀ d₁).natDegree ≤ 3 := by
  rw [hermiteCellPoly_def]
  have hu : ((X - C a) * C (b - a)⁻¹).natDegree ≤ 1 := by compute_degree!
  have hcomp : ∀ {q : Polynomial ℝ}, q.natDegree ≤ 3 →
      (q.comp ((X - C a) * C (b - a)⁻¹)).natDegree ≤ 3 := fun hq ↦
    natDegree_comp_le.trans (by nlinarith)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (hcomp natDegree_hermiteH0Poly_le))
      ((natDegree_C_mul_le _ _).trans (hcomp natDegree_hermiteH1Poly_le))))
      ((natDegree_C_mul_le _ _).trans (hcomp natDegree_hermiteK0Poly_le))))
    ((natDegree_C_mul_le _ _).trans (hcomp natDegree_hermiteK1Poly_le)))

/-- `hermiteCell a b f₀ f₁ d₀ d₁` is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_hermiteCell (a b f₀ f₁ d₀ d₁ : ℝ) :
    ContDiff ℝ ⊤ (hermiteCell a b f₀ f₁ d₀ d₁) := by
  have hu : ContDiff ℝ ⊤ (fun x : ℝ ↦ (x - a) / (b - a)) :=
    (contDiff_id.sub contDiff_const).div_const (b - a)
  exact (((contDiff_const.mul (contDiff_hermiteH0.comp hu)).add
      (contDiff_const.mul (contDiff_hermiteH1.comp hu))).add
      (contDiff_const.mul (contDiff_hermiteK0.comp hu))).add
      (contDiff_const.mul (contDiff_hermiteK1.comp hu))

/-- Left-endpoint value interpolation `hermiteCell a b f₀ f₁ d₀ d₁ a = f₀`. -/
@[simp, grind =] theorem hermiteCell_left (a b f₀ f₁ d₀ d₁ : ℝ) :
    hermiteCell a b f₀ f₁ d₀ d₁ a = f₀ := by simp [hermiteCell_def]

/-- Right-endpoint value interpolation `hermiteCell a b f₀ f₁ d₀ d₁ b = f₁` when `a ≠ b`. -/
theorem hermiteCell_right {a b : ℝ} (hab : a ≠ b) (f₀ f₁ d₀ d₁ : ℝ) :
    hermiteCell a b f₀ f₁ d₀ d₁ b = f₁ := by
  simp [hermiteCell_def, div_self (sub_ne_zero.mpr hab.symm)]

/-- Pointwise first derivative of `hermiteCell a b f₀ f₁ d₀ d₁` at any `x : ℝ`. -/
theorem hasDerivAt_hermiteCell (a b f₀ f₁ d₀ d₁ x : ℝ) :
    HasDerivAt (hermiteCell a b f₀ f₁ d₀ d₁)
      ((f₀ * deriv hermiteH0 ((x - a) / (b - a)) +
          f₁ * deriv hermiteH1 ((x - a) / (b - a)) +
          d₀ * (b - a) * deriv hermiteK0 ((x - a) / (b - a)) +
          d₁ * (b - a) * deriv hermiteK1 ((x - a) / (b - a))) / (b - a)) x := by
  let u : ℝ → ℝ := fun y ↦ (y - a) / (b - a)
  have hu : HasDerivAt u (b - a)⁻¹ x :=
    (((hasDerivAt_id x).sub (hasDerivAt_const x a)).div_const (b - a)).congr_deriv (by ring)
  have hH0 := ((hasDerivAt_hermiteH0 (u x)).comp x hu).const_mul f₀
  have hH1 := ((hasDerivAt_hermiteH1 (u x)).comp x hu).const_mul f₁
  have hK0 := ((hasDerivAt_hermiteK0 (u x)).comp x hu).const_mul (d₀ * (b - a))
  have hK1 := ((hasDerivAt_hermiteK1 (u x)).comp x hu).const_mul (d₁ * (b - a))
  refine (((hH0.add hH1).add hK0).add hK1).congr_deriv ?_
  rw [deriv_hermiteH0, deriv_hermiteH1, deriv_hermiteK0, deriv_hermiteK1]
  ring

/-- Explicit formula for `deriv (hermiteCell a b f₀ f₁ d₀ d₁) x`. -/
theorem deriv_hermiteCell (a b f₀ f₁ d₀ d₁ x : ℝ) :
    deriv (hermiteCell a b f₀ f₁ d₀ d₁) x =
      (f₀ * deriv hermiteH0 ((x - a) / (b - a)) +
        f₁ * deriv hermiteH1 ((x - a) / (b - a)) +
        d₀ * (b - a) * deriv hermiteK0 ((x - a) / (b - a)) +
        d₁ * (b - a) * deriv hermiteK1 ((x - a) / (b - a))) / (b - a) :=
  (hasDerivAt_hermiteCell a b f₀ f₁ d₀ d₁ x).deriv

/-- Left-endpoint first-derivative interpolation when `a ≠ b`. -/
theorem deriv_hermiteCell_left {a b : ℝ} (hab : a ≠ b) (f₀ f₁ d₀ d₁ : ℝ) :
    deriv (hermiteCell a b f₀ f₁ d₀ d₁) a = d₀ := by
  rw [deriv_hermiteCell]
  simp [sub_ne_zero.mpr hab.symm]

/-- Right-endpoint first-derivative interpolation when `a ≠ b`. -/
theorem deriv_hermiteCell_right {a b : ℝ} (hab : a ≠ b) (f₀ f₁ d₀ d₁ : ℝ) :
    deriv (hermiteCell a b f₀ f₁ d₀ d₁) b = d₁ := by
  rw [deriv_hermiteCell]
  simp [sub_ne_zero.mpr hab.symm]

/-- Pointwise second derivative of `hermiteCell a b f₀ f₁ d₀ d₁` at any `x : ℝ`. -/
theorem hasDerivAt_deriv_hermiteCell (a b f₀ f₁ d₀ d₁ x : ℝ) :
    HasDerivAt (deriv (hermiteCell a b f₀ f₁ d₀ d₁))
      ((f₀ * deriv (deriv hermiteH0) ((x - a) / (b - a)) +
          f₁ * deriv (deriv hermiteH1) ((x - a) / (b - a)) +
          d₀ * (b - a) * deriv (deriv hermiteK0) ((x - a) / (b - a)) +
          d₁ * (b - a) * deriv (deriv hermiteK1) ((x - a) / (b - a))) / (b - a) ^ 2) x := by
  let u : ℝ → ℝ := fun y ↦ (y - a) / (b - a)
  have hu : HasDerivAt u (b - a)⁻¹ x :=
    (((hasDerivAt_id x).sub (hasDerivAt_const x a)).div_const (b - a)).congr_deriv (by ring)
  have hfun : deriv (hermiteCell a b f₀ f₁ d₀ d₁) = fun y ↦
      (f₀ * deriv hermiteH0 (u y) + f₁ * deriv hermiteH1 (u y) +
        d₀ * (b - a) * deriv hermiteK0 (u y) +
        d₁ * (b - a) * deriv hermiteK1 (u y)) * (b - a)⁻¹ :=
    funext fun y ↦ by rw [deriv_hermiteCell, div_eq_mul_inv]
  rw [hfun]
  have hH0 := ((hasDerivAt_deriv_hermiteH0 (u x)).comp x hu).const_mul f₀
  have hH1 := ((hasDerivAt_deriv_hermiteH1 (u x)).comp x hu).const_mul f₁
  have hK0 := ((hasDerivAt_deriv_hermiteK0 (u x)).comp x hu).const_mul (d₀ * (b - a))
  have hK1 := ((hasDerivAt_deriv_hermiteK1 (u x)).comp x hu).const_mul (d₁ * (b - a))
  refine ((((hH0.add hH1).add hK0).add hK1).mul_const (b - a)⁻¹).congr_deriv ?_
  dsimp only [u]
  rw [deriv2_hermiteH0, deriv2_hermiteH1, deriv2_hermiteK0, deriv2_hermiteK1]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- Left-endpoint second-derivative formula for `hermiteCell`. -/
theorem deriv2_hermiteCell_left (a b f₀ f₁ d₀ d₁ : ℝ) :
    deriv (deriv (hermiteCell a b f₀ f₁ d₀ d₁)) a =
      (-6 * f₀ + 6 * f₁ - 4 * (b - a) * d₀ - 2 * (b - a) * d₁) / (b - a) ^ 2 := by
  rw [(hasDerivAt_deriv_hermiteCell a b f₀ f₁ d₀ d₁ a).deriv, sub_self, zero_div,
    deriv2_hermiteH0_zero, deriv2_hermiteH1_zero, deriv2_hermiteK0_zero, deriv2_hermiteK1_zero]
  ring

/-- Right-endpoint second-derivative formula for `hermiteCell` when `a ≠ b`. -/
theorem deriv2_hermiteCell_right {a b : ℝ} (hab : a ≠ b) (f₀ f₁ d₀ d₁ : ℝ) :
    deriv (deriv (hermiteCell a b f₀ f₁ d₀ d₁)) b =
      (6 * f₀ - 6 * f₁ + 2 * (b - a) * d₀ + 4 * (b - a) * d₁) / (b - a) ^ 2 := by
  rw [(hasDerivAt_deriv_hermiteCell a b f₀ f₁ d₀ d₁ b).deriv,
    div_self (sub_ne_zero.mpr hab.symm), deriv2_hermiteH0_one, deriv2_hermiteH1_one,
    deriv2_hermiteK0_one, deriv2_hermiteK1_one]
  ring

/-- Additivity of `hermiteCell` in the data vector `(f₀, f₁, d₀, d₁)`. -/
theorem hermiteCell_add (a b f₀ f₁ d₀ d₁ g₀ g₁ e₀ e₁ x : ℝ) :
    hermiteCell a b (f₀ + g₀) (f₁ + g₁) (d₀ + e₀) (d₁ + e₁) x =
      hermiteCell a b f₀ f₁ d₀ d₁ x + hermiteCell a b g₀ g₁ e₀ e₁ x := by
  simp only [hermiteCell_def]
  ring

/-- Scalar homogeneity of `hermiteCell` in the data vector `(f₀, f₁, d₀, d₁)`. -/
theorem hermiteCell_smul (a b c f₀ f₁ d₀ d₁ x : ℝ) :
    hermiteCell a b (c * f₀) (c * f₁) (c * d₀) (c * d₁) x =
      c * hermiteCell a b f₀ f₁ d₀ d₁ x := by
  simp only [hermiteCell_def]
  ring

/-- Exact reproduction of constant functions by `hermiteCell`. -/
@[simp] theorem hermiteCell_const (a b c x : ℝ) : hermiteCell a b c c 0 0 x = c := by
  simp only [hermiteCell_def, zero_mul, add_zero, ← mul_add, hermiteH0_add_hermiteH1, mul_one]

/-- Exact cubic polynomial reproduction on `[a, b]` (`a ≠ b`): every polynomial of `natDegree ≤ 3`
coincides pointwise on `ℝ` with `hermiteCell` of its endpoint values and derivatives. -/
theorem eval_eq_hermiteCell_of_natDegree_le_three {a b : ℝ} (hab : a ≠ b)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) (x : ℝ) :
    p.eval x =
      hermiteCell a b (p.eval a) (p.eval b) (p.derivative.eval a) (p.derivative.eval b) x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let q : Polynomial ℝ := p.comp (C a + X * C (b - a))
  have haff_deg : (C a + X * C (b - a)).natDegree ≤ 1 := by compute_degree!
  have hq : q.natDegree ≤ 3 := natDegree_comp_le.trans (by nlinarith)
  have hq0 : q.eval 0 = p.eval a := by simp [q]
  have hq1 : q.eval 1 = p.eval b := by simp [q]
  have hq' : q.derivative = p.derivative.comp (C a + X * C (b - a)) * C (b - a) := by
    rw [derivative_comp]
    simp [mul_comm]
  have hqd0 : q.derivative.eval 0 = p.derivative.eval a * (b - a) := by simp [hq']
  have hqd1 : q.derivative.eval 1 = p.derivative.eval b * (b - a) := by simp [hq']
  let t := (x - a) / (b - a)
  have hxt : a + t * (b - a) = x := by
    dsimp [t]
    rw [div_mul_cancel₀ _ hba, add_sub_cancel]
  have heval_q : q.eval t = p.eval x := by simp [q, eval_comp, hxt]
  rw [← heval_q, eval_eq_hermite_unit_of_natDegree_le_three hq t, hq0, hq1, hqd0, hqd1,
    hermiteCell_def]

/-- **Cubic Hermite unisolvence (`natDegree ≤ 3`)**: for `a ≠ b`, every `p : Polynomial ℝ` of
`natDegree ≤ 3` equals `hermiteCellPoly` of its endpoint values and derivatives. -/
theorem eq_hermiteCellPoly_of_natDegree_le_three {a b : ℝ} (hab : a ≠ b)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) :
    p = hermiteCellPoly a b (p.eval a) (p.eval b)
      (p.derivative.eval a) (p.derivative.eval b) :=
  eq_of_forall_eval_eq_of_natDegree_le_three hp (natDegree_hermiteCellPoly_le _ _ _ _ _ _)
    fun x ↦ by rw [eval_hermiteCellPoly, eval_eq_hermiteCell_of_natDegree_le_three hab hp x]

/-- Linear independence / vanishing criterion for `hermiteCell` on a nondegenerate closed
interval `[a, b]` (`a < b`). -/
theorem eq_zero_of_hermiteCell_eq_zero_on_Icc {a b f₀ f₁ d₀ d₁ : ℝ} (hab : a < b)
    (hzero : ∀ x ∈ Icc a b, hermiteCell a b f₀ f₁ d₀ d₁ x = 0) :
    f₀ = 0 ∧ f₁ = 0 ∧ d₀ = 0 ∧ d₁ = 0 := by
  have hf₀ : f₀ = 0 := by simpa using hzero a ⟨le_rfl, hab.le⟩
  have hf₁ : f₁ = 0 := by simpa [hermiteCell_right hab.ne] using hzero b ⟨hab.le, le_rfl⟩
  have hd_eq : ∀ x ∈ Icc a b, deriv (hermiteCell a b f₀ f₁ d₀ d₁) x = 0 := fun x hx ↦ by
    have h1 := (((contDiff_hermiteCell a b f₀ f₁ d₀ d₁).differentiable (by simp) x).hasDerivAt
      ).hasDerivWithinAt (s := Icc a b)
    have h2 := (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr hzero (hzero x hx)
    exact (h1.derivWithin (uniqueDiffOn_Icc hab x hx)).symm.trans
      (h2.derivWithin (uniqueDiffOn_Icc hab x hx))
  refine ⟨hf₀, hf₁, ?_, ?_⟩
  · simpa [deriv_hermiteCell_left hab.ne] using hd_eq a ⟨le_rfl, hab.le⟩
  · simpa [deriv_hermiteCell_right hab.ne] using hd_eq b ⟨hab.le, le_rfl⟩

/-- Sharpness of the degree bound `natDegree ≤ 3` in
`eval_eq_hermiteCell_of_natDegree_le_three`: the quartic monomial `X ^ 4` (`natDegree = 4`) is
not reproduced by `hermiteCell` on `[0, 1]` (specifically failing at `1 / 2`). -/
theorem exists_quartic_not_reproduced_on_unitInterval :
    let p : Polynomial ℝ := X ^ 4
    p.natDegree = 4 ∧
      ∃ t ∈ Icc (0 : ℝ) 1,
        p.eval t ≠ hermiteCell 0 1 (p.eval 0) (p.eval 1)
          (p.derivative.eval 0) (p.derivative.eval 1) t := by
  refine ⟨by simp, 1 / 2, by norm_num, ?_⟩
  simp only [hermiteCell_def, hermiteH0_def, hermiteH1_def, hermiteK0_def, hermiteK1_def,
    eval_pow, eval_X, derivative_pow, derivative_X, eval_mul, mul_one, ne_eq, Nat.cast_ofNat]
  norm_num

/-! ### 3. Divided-Difference Single-Panel Polynomial, Bridges, Stability, and Quartic Error -/

section SinglePanel

/-- The single-panel cubic Hermite polynomial associated with endpoints `a, b`, values `fa, fb`,
and endpoint first derivatives `da, db`, written in Newton--Hermite divided-difference form. -/
noncomputable def hermitePoly (a b fa fb da db : ℝ) : ℝ[X] :=
  let h := b - a
  let m := (fb - fa) / h
  C fa + C da * (X - C a) + C ((m - da) / h) * (X - C a) ^ 2 +
    C ((db + da - 2 * m) / h ^ 2) * (X - C a) ^ 2 * (X - C b)

/-- Definitional expansion of `PaperLib.CubicSpline.hermitePoly`. -/
theorem hermitePoly_def (a b fa fb da db : ℝ) :
    hermitePoly a b fa fb da db =
      C fa + C da * (X - C a) +
        C (((fb - fa) / (b - a) - da) / (b - a)) * (X - C a) ^ 2 +
        C ((db + da - 2 * ((fb - fa) / (b - a))) / (b - a) ^ 2) *
          (X - C a) ^ 2 * (X - C b) := by rfl

/-- Cardinal Hermite basis expansion of `PaperLib.CubicSpline.hermitePoly` in the normalized
local coordinate `t`, for `a ≠ b`. -/
theorem eval_hermitePoly_cardinal {a b : ℝ} (hab : a ≠ b) (fa fb da db t : ℝ) :
    (hermitePoly a b fa fb da db).eval (a + t * (b - a)) =
      fa * (1 - 3 * t ^ 2 + 2 * t ^ 3) + fb * (3 * t ^ 2 - 2 * t ^ 3) +
        (b - a) * da * (t * (1 - t) ^ 2) - (b - a) * db * (t ^ 2 * (1 - t)) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [hermitePoly_def, eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X]
  field_simp [hne]
  ring

/-- Midpoint evaluation identity for `PaperLib.CubicSpline.hermitePoly`, for `a ≠ b`. -/
theorem eval_hermitePoly_midpoint {a b : ℝ} (hab : a ≠ b) (fa fb da db : ℝ) :
    (hermitePoly a b fa fb da db).eval ((a + b) / 2) =
      (fa + fb) / 2 + (b - a) / 8 * (da - db) := by
  rw [show (a + b) / 2 = a + (1 / 2 : ℝ) * (b - a) by ring, eval_hermitePoly_cardinal hab]
  ring

/-- Negating the values and endpoint derivatives negates `PaperLib.CubicSpline.hermitePoly`. -/
theorem hermitePoly_neg (a b fa fb da db : ℝ) :
    hermitePoly a b (-fa) (-fb) (-da) (-db) = -hermitePoly a b fa fb da db := by
  simp only [hermitePoly_def,
    show (-fb - -fa) / (b - a) = -((fb - fa) / (b - a)) by ring,
    show (-((fb - fa) / (b - a)) - -da) / (b - a) =
      -(((fb - fa) / (b - a) - da) / (b - a)) by ring,
    show (-db + -da - 2 * -((fb - fa) / (b - a))) / (b - a) ^ 2 =
      -((db + da - 2 * ((fb - fa) / (b - a))) / (b - a) ^ 2) by ring, map_neg]
  ring

/-- Equal endpoint values and zero endpoint derivatives yield the constant polynomial `C c`. -/
@[simp, grind =]
theorem hermitePoly_const (a b c : ℝ) : hermitePoly a b c c 0 0 = C c := by
  simp [hermitePoly_def]

end SinglePanel

section BasicProperties

private lemma contDiff_eval_polynomial (n : ℕ) (P : ℝ[X]) : ContDiff ℝ n (fun t ↦ P.eval t) := by
  induction n generalizing P with
  | zero => exact contDiff_zero.mpr P.continuous
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨P.differentiable, by simp, ?_⟩
    rw [show deriv (fun t ↦ P.eval t) = fun t ↦ P.derivative.eval t from
      funext fun t ↦ (P.hasDerivAt t).deriv]
    exact ih P.derivative

private lemma iteratedDeriv_eval_polynomial (n : ℕ) (P : ℝ[X]) (x : ℝ) :
    iteratedDeriv n (fun t ↦ P.eval t) x = (Polynomial.derivative^[n] P).eval x := by
  induction n generalizing P x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ',
      show iteratedDeriv n (fun t ↦ P.eval t) =
        fun t ↦ (Polynomial.derivative^[n] P).eval t from funext fun t ↦ ih P t,
      Function.comp_apply]
    exact (Polynomial.hasDerivAt _ x).deriv

/-- Every cubic Hermite polynomial has degree at most `3`. -/
theorem natDegree_hermitePoly_le (a b fa fb da db : ℝ) :
    (hermitePoly a b fa fb da db).natDegree ≤ 3 := by
  rw [hermitePoly_def]
  have h0 : (C fa : ℝ[X]).natDegree ≤ 3 := by simp
  have h1 : (C da * (X - C a)).natDegree ≤ 3 := natDegree_mul_le.trans (by simp)
  have h2 : (C (((fb - fa) / (b - a) - da) / (b - a)) * (X - C a) ^ 2).natDegree ≤ 3 :=
    natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_pow_le.trans (by simp))
  have h3a : (C ((db + da - 2 * ((fb - fa) / (b - a))) / (b - a) ^ 2) *
      (X - C a) ^ 2).natDegree ≤ 2 :=
    natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_pow_le.trans (by simp))
  have h3 : (C ((db + da - 2 * ((fb - fa) / (b - a))) / (b - a) ^ 2) *
      (X - C a) ^ 2 * (X - C b)).natDegree ≤ 3 :=
    natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h0 h1)) h2)) h3)

/-- Left endpoint value of `PaperLib.CubicSpline.hermitePoly`. -/
@[simp, grind =]
theorem eval_hermitePoly_left (a b fa fb da db : ℝ) :
    (hermitePoly a b fa fb da db).eval a = fa := by simp [hermitePoly_def]

/-- Right endpoint value of `PaperLib.CubicSpline.hermitePoly`, for `a ≠ b`. -/
theorem eval_hermitePoly_right {a b : ℝ} (hab : a ≠ b) (fa fb da db : ℝ) :
    (hermitePoly a b fa fb da db).eval b = fb := by
  have h := eval_hermitePoly_cardinal hab fa fb da db 1
  rw [show a + 1 * (b - a) = b by ring] at h
  linarith

private lemma derivative_hermitePoly_eq (a b fa fb da db : ℝ) :
    (hermitePoly a b fa fb da db).derivative =
      C da + C (2 * (((fb - fa) / (b - a) - da) / (b - a))) * (X - C a) +
        C ((db + da - 2 * ((fb - fa) / (b - a))) / (b - a) ^ 2) *
          (C 2 * (X - C a) * (X - C b) + (X - C a) ^ 2) := by
  rw [hermitePoly_def]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_sub,
    derivative_X, zero_mul, zero_add, sub_zero, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]
  ring

private lemma derivative_derivative_hermitePoly_eq (a b fa fb da db : ℝ) :
    (hermitePoly a b fa fb da db).derivative.derivative =
      C (2 * (((fb - fa) / (b - a) - da) / (b - a))) +
        C ((db + da - 2 * ((fb - fa) / (b - a))) / (b - a) ^ 2) *
          (C 2 * (X - C b) + C 4 * (X - C a)) := by
  rw [derivative_hermitePoly_eq]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_sub,
    derivative_X, derivative_ofNat, zero_mul, zero_add, sub_zero, mul_one, Nat.cast_ofNat,
    map_ofNat]
  ring

/-- First derivative of `PaperLib.CubicSpline.hermitePoly` in the normalized local coordinate `t`,
for `a ≠ b`. -/
theorem eval_derivative_hermitePoly_cardinal {a b : ℝ} (hab : a ≠ b) (fa fb da db t : ℝ) :
    (hermitePoly a b fa fb da db).derivative.eval (a + t * (b - a)) =
      3 * (da + db - 2 * ((fb - fa) / (b - a))) * t ^ 2 +
        2 * (3 * ((fb - fa) / (b - a)) - 2 * da - db) * t + da := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [derivative_hermitePoly_eq]
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X]
  field_simp [hne]
  ring

/-- Left endpoint first derivative of `PaperLib.CubicSpline.hermitePoly`. -/
@[simp, grind =]
theorem eval_derivative_hermitePoly_left (a b fa fb da db : ℝ) :
    (hermitePoly a b fa fb da db).derivative.eval a = da := by
  rw [derivative_hermitePoly_eq]
  simp

/-- Right endpoint first derivative of `PaperLib.CubicSpline.hermitePoly`, for `a ≠ b`. -/
theorem eval_derivative_hermitePoly_right {a b : ℝ} (hab : a ≠ b) (fa fb da db : ℝ) :
    (hermitePoly a b fa fb da db).derivative.eval b = db := by
  have h := eval_derivative_hermitePoly_cardinal hab fa fb da db 1
  rw [show a + 1 * (b - a) = b by ring] at h
  linarith

/-- Left endpoint second derivative of `PaperLib.CubicSpline.hermitePoly`, for `a ≠ b`. -/
theorem eval_derivative_derivative_hermitePoly_left {a b : ℝ} (hab : a ≠ b) (fa fb da db : ℝ) :
    (hermitePoly a b fa fb da db).derivative.derivative.eval a =
      (6 * ((fb - fa) / (b - a)) - 4 * da - 2 * db) / (b - a) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [derivative_derivative_hermitePoly_eq]
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
  field_simp [hne]
  ring

/-- Right endpoint second derivative of `PaperLib.CubicSpline.hermitePoly`, for `a ≠ b`. -/
theorem eval_derivative_derivative_hermitePoly_right {a b : ℝ} (hab : a ≠ b) (fa fb da db : ℝ) :
    (hermitePoly a b fa fb da db).derivative.derivative.eval b =
      (4 * db + 2 * da - 6 * ((fb - fa) / (b - a))) / (b - a) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [derivative_derivative_hermitePoly_eq]
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
  field_simp [hne]
  ring

/-- Analytic first derivative of `PaperLib.CubicSpline.hermitePoly` at the left endpoint `a`. -/
theorem deriv_eval_hermitePoly_left (a b fa fb da db : ℝ) :
    deriv (fun x ↦ (hermitePoly a b fa fb da db).eval x) a = da := by
  rw [(Polynomial.hasDerivAt _ a).deriv, eval_derivative_hermitePoly_left]

/-- Analytic first derivative of `PaperLib.CubicSpline.hermitePoly` at the right endpoint `b`,
for `a ≠ b`. -/
theorem deriv_eval_hermitePoly_right {a b : ℝ} (hab : a ≠ b) (fa fb da db : ℝ) :
    deriv (fun x ↦ (hermitePoly a b fa fb da db).eval x) b = db := by
  rw [(Polynomial.hasDerivAt _ b).deriv, eval_derivative_hermitePoly_right hab]

/-- Analytic second derivative of `PaperLib.CubicSpline.hermitePoly` at the left endpoint `a`,
for `a ≠ b`. -/
theorem iteratedDeriv_two_eval_hermitePoly_left {a b : ℝ} (hab : a ≠ b) (fa fb da db : ℝ) :
    iteratedDeriv 2 (fun x ↦ (hermitePoly a b fa fb da db).eval x) a =
      (6 * ((fb - fa) / (b - a)) - 4 * da - 2 * db) / (b - a) := by
  rw [iteratedDeriv_eval_polynomial 2, Function.iterate_succ, Function.iterate_one,
    Function.comp_apply, eval_derivative_derivative_hermitePoly_left hab]

/-- Analytic second derivative of `PaperLib.CubicSpline.hermitePoly` at the right endpoint `b`,
for `a ≠ b`. -/
theorem iteratedDeriv_two_eval_hermitePoly_right {a b : ℝ} (hab : a ≠ b) (fa fb da db : ℝ) :
    iteratedDeriv 2 (fun x ↦ (hermitePoly a b fa fb da db).eval x) b =
      (4 * db + 2 * da - 6 * ((fb - fa) / (b - a))) / (b - a) := by
  rw [iteratedDeriv_eval_polynomial 2, Function.iterate_succ, Function.iterate_one,
    Function.comp_apply, eval_derivative_derivative_hermitePoly_right hab]

private lemma eq_zero_of_natDegree_le_three_of_roots {a b : ℝ} (hab : a ≠ b) {D : ℝ[X]}
    (hdeg : D.natDegree ≤ 3) (ha : D.eval a = 0) (hb : D.eval b = 0)
    (hda : D.derivative.eval a = 0) (hdb : D.derivative.eval b = 0) : D = 0 := by
  have hD : D = C (D.coeff 0) + C (D.coeff 1) * X + C (D.coeff 2) * X ^ 2 +
      C (D.coeff 3) * X ^ 3 := by
    simpa [Finset.sum_range_succ, add_assoc] using
      Polynomial.as_sum_range_C_mul_X_pow' (p := D) (n := 4) (Nat.lt_succ_of_le hdeg)
  set c0 := D.coeff 0
  set c1 := D.coeff 1
  set c2 := D.coeff 2
  set c3 := D.coeff 3
  have hderiv : D.derivative = C c1 + C (2 * c2) * X + C (3 * c3) * X ^ 2 := by
    conv_lhs => rw [hD]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_pow,
      zero_mul, zero_add, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  have e1 : c0 + c1 * a + c2 * a ^ 2 + c3 * a ^ 3 = 0 := by
    rw [hD] at ha
    simpa [eval_add, eval_mul, eval_pow, eval_C, eval_X] using ha
  have e2 : c1 + 2 * c2 * a + 3 * c3 * a ^ 2 = 0 := by
    rw [hderiv] at hda
    simpa [eval_add, eval_mul, eval_pow, eval_C, eval_X] using hda
  have e3 : c0 + c1 * b + c2 * b ^ 2 + c3 * b ^ 3 = 0 := by
    rw [hD] at hb
    simpa [eval_add, eval_mul, eval_pow, eval_C, eval_X] using hb
  have e4 : c1 + 2 * c2 * b + 3 * c3 * b ^ 2 = 0 := by
    rw [hderiv] at hdb
    simpa [eval_add, eval_mul, eval_pow, eval_C, eval_X] using hdb
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hc3 : c3 = 0 :=
    (mul_eq_zero.mp (by linear_combination 2 * e1 - 2 * e3 + (b - a) * e2 + (b - a) * e4 :
      (b - a) ^ 3 * c3 = 0)).resolve_left (pow_ne_zero 3 hne)
  have hc2 : c2 = 0 := by
    have h2 : 2 * c2 = 0 :=
      (mul_eq_zero.mp (by linear_combination e4 - e2 - 3 * (b ^ 2 - a ^ 2) * hc3 :
        (b - a) * (2 * c2) = 0)).resolve_left hne
    linarith
  have hc1 : c1 = 0 := by linear_combination e2 - 2 * a * hc2 - 3 * a ^ 2 * hc3
  have hc0 : c0 = 0 := by linear_combination e1 - a * hc1 - a ^ 2 * hc2 - a ^ 3 * hc3
  rw [hD, hc0, hc1, hc2, hc3]
  simp

/-- Exact reproduction of polynomials of degree at most `3` by `PaperLib.CubicSpline.hermitePoly`,
for `a ≠ b`. -/
theorem hermitePoly_of_natDegree_le_three {a b : ℝ} (hab : a ≠ b) {Q : ℝ[X]}
    (hQ : Q.natDegree ≤ 3) :
    hermitePoly a b (Q.eval a) (Q.eval b) (Q.derivative.eval a) (Q.derivative.eval b) = Q := by
  set H := hermitePoly a b (Q.eval a) (Q.eval b) (Q.derivative.eval a) (Q.derivative.eval b)
  exact sub_eq_zero.mp (eq_zero_of_natDegree_le_three_of_roots hab
    ((natDegree_sub_le H Q).trans (max_le (natDegree_hermitePoly_le ..) hQ))
    (by simp [H]) (by simp [H, eval_hermitePoly_right hab])
    (by simp [H]) (by simp [H, eval_derivative_hermitePoly_right hab]))

/-- For `a ≠ b`, `hermiteCellPoly a b f₀ f₁ d₀ d₁` coincides with
`PaperLib.CubicSpline.hermitePoly a b f₀ f₁ d₀ d₁` in `Polynomial ℝ`. -/
theorem hermiteCellPoly_eq_hermitePoly {a b : ℝ} (hab : a ≠ b) (f₀ f₁ d₀ d₁ : ℝ) :
    hermiteCellPoly a b f₀ f₁ d₀ d₁ = hermitePoly a b f₀ f₁ d₀ d₁ := by
  rw [eq_hermiteCellPoly_of_natDegree_le_three hab (natDegree_hermitePoly_le a b f₀ f₁ d₀ d₁),
    eval_hermitePoly_left, eval_hermitePoly_right hab, eval_derivative_hermitePoly_left,
    eval_derivative_hermitePoly_right hab]

/-- For `a ≠ b`, `hermiteCell a b f₀ f₁ d₀ d₁ t` agrees pointwise with
`(hermitePoly a b f₀ f₁ d₀ d₁).eval t`. -/
theorem hermiteCell_eq_eval_hermitePoly {a b : ℝ} (hab : a ≠ b) (f₀ f₁ d₀ d₁ t : ℝ) :
    hermiteCell a b f₀ f₁ d₀ d₁ t = (hermitePoly a b f₀ f₁ d₀ d₁).eval t := by
  rw [hermiteCell_eq_eval_hermiteCellPoly, hermiteCellPoly_eq_hermitePoly hab]

/-- Cardinal expansion of the difference of two cubic Hermite polynomials sharing endpoint values
`fa, fb`, for `a ≠ b`. -/
theorem eval_hermitePoly_sub_eval_hermitePoly_cardinal {a b : ℝ} (hab : a ≠ b)
    (fa fb da db da' db' t : ℝ) :
    (hermitePoly a b fa fb da db).eval (a + t * (b - a)) -
      (hermitePoly a b fa fb da' db').eval (a + t * (b - a)) =
      (b - a) * ((da - da') * (t * (1 - t) ^ 2) - (db - db') * (t ^ 2 * (1 - t))) := by
  rw [eval_hermitePoly_cardinal hab, eval_hermitePoly_cardinal hab]
  ring

/-- Sharp derivative-perturbation bound for `PaperLib.CubicSpline.hermitePoly` on `[a, b]` in
terms of `max |da - da'| |db - db'|`, for `a < b`. -/
theorem abs_eval_hermitePoly_sub_le {a b : ℝ} (hab : a < b) (fa fb da db da' db' : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |(hermitePoly a b fa fb da db).eval x - (hermitePoly a b fa fb da' db').eval x| ≤
      (b - a) / 4 * max |da - da'| |db - db'| := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  set t := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hx.2 a)
  rw [show x = a + t * (b - a) by dsimp only [t]; field_simp [hpos.ne']; ring,
    eval_hermitePoly_sub_eval_hermitePoly_cardinal hab.ne, abs_mul, abs_of_pos hpos]
  set w1 := t * (1 - t) ^ 2
  set w2 := t ^ 2 * (1 - t)
  set M := max |da - da'| |db - db'|
  have hw1 : 0 ≤ w1 := by positivity
  have hw2 : 0 ≤ w2 := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hsum : w1 + w2 ≤ 1 / 4 := by
    have : w1 + w2 = 1 / 4 - (t - 1 / 2) ^ 2 := by dsimp only [w1, w2]; ring
    nlinarith [sq_nonneg (t - 1 / 2)]
  calc
    (b - a) * |(da - da') * w1 - (db - db') * w2|
        ≤ (b - a) * (|(da - da') * w1| + |(db - db') * w2|) := by gcongr; exact abs_sub _ _
    _ = (b - a) * (|da - da'| * w1 + |db - db'| * w2) := by
          rw [abs_mul (da - da') w1, abs_mul (db - db') w2, abs_of_nonneg hw1, abs_of_nonneg hw2]
    _ ≤ (b - a) * (M * w1 + M * w2) := by gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = (b - a) * (M * (w1 + w2)) := by ring
    _ ≤ (b - a) * (M * (1 / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hM0) hpos.le
    _ = (b - a) / 4 * M := by ring

/-- Additive derivative-perturbation bound for `PaperLib.CubicSpline.hermitePoly` on `[a, b]`,
for `a < b`. -/
theorem abs_eval_hermitePoly_sub_le_add {a b : ℝ} (hab : a < b) (fa fb da db da' db' : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |(hermitePoly a b fa fb da db).eval x - (hermitePoly a b fa fb da' db').eval x| ≤
      (b - a) / 4 * (|da - da'| + |db - db'|) :=
  (abs_eval_hermitePoly_sub_le hab fa fb da db da' db' hx).trans
    (mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
      (by linarith))

end BasicProperties

section QuarticError

private lemma iteratedDeriv_four_eval_eq_zero {P : ℝ[X]} (hP : P.natDegree ≤ 3) (t : ℝ) :
    iteratedDeriv 4 (fun u ↦ P.eval u) t = 0 := by
  rw [iteratedDeriv_eval_polynomial 4,
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hP), eval_zero]

private lemma quartic_weight_iteratedDeriv_four (a b t : ℝ) :
    iteratedDeriv 4 (fun u ↦ (u - a) ^ 2 * (b - u) ^ 2) t = 24 := by
  let W : ℝ[X] := (X - C a) ^ 2 * (C b - X) ^ 2
  rw [show (fun u ↦ (u - a) ^ 2 * (b - u) ^ 2) = fun u ↦ W.eval u from funext fun u ↦ by
      simp [W],
    iteratedDeriv_eval_polynomial 4]
  have hW : W = X ^ 4 - C (2 * (a + b)) * X ^ 3 + C (a ^ 2 + 4 * a * b + b ^ 2) * X ^ 2 -
      C (2 * a * b * (a + b)) * X + C (a ^ 2 * b ^ 2) := by
    dsimp only [W]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hd1 : W.derivative = C 4 * X ^ 3 - C (6 * (a + b)) * X ^ 2 +
      C (2 * (a ^ 2 + 4 * a * b + b ^ 2)) * X - C (2 * a * b * (a + b)) := by
    rw [hW]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C,
      derivative_pow, derivative_X, derivative_ofNat, zero_mul, zero_add, mul_one,
      Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  have hd2 : W.derivative.derivative = C 12 * X ^ 2 - C (12 * (a + b)) * X +
      C (2 * (a ^ 2 + 4 * a * b + b ^ 2)) := by
    rw [hd1]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C,
      derivative_pow, derivative_X, derivative_ofNat, zero_mul, zero_add, mul_one,
      Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  have hd3 : W.derivative.derivative.derivative = C 24 * X - C (12 * (a + b)) := by
    rw [hd2]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C,
      derivative_pow, derivative_X, derivative_ofNat, zero_mul, zero_add, mul_one,
      Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  change W.derivative.derivative.derivative.derivative.eval t = 24
  rw [hd3]
  simp

private lemma deriv_quartic_weight (a b t : ℝ) :
    HasDerivAt (fun u ↦ (u - a) ^ 2 * (b - u) ^ 2)
      (2 * (t - a) * (b - t) ^ 2 - 2 * (t - a) ^ 2 * (b - t)) t := by
  let P : ℝ[X] := (X - C a) ^ 2 * (C b - X) ^ 2
  rw [show (fun u ↦ (u - a) ^ 2 * (b - u) ^ 2) = fun u ↦ P.eval u from funext fun u ↦ by
    simp [P]]
  convert P.hasDerivAt t using 1
  dsimp only [P]
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
    eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_one, eval_zero, Nat.cast_ofNat]
  ring

private lemma rolle_iteratedDerivWithin {a b u v : ℝ} {n : ℕ} {g : ℝ → ℝ}
    (huv : u < v) (hua : a ≤ u) (hvb : v ≤ b)
    (hcont : ContinuousOn (iteratedDerivWithin n g (Set.Icc a b)) (Set.Icc a b))
    (heq : iteratedDerivWithin n g (Set.Icc a b) u = iteratedDerivWithin n g (Set.Icc a b) v) :
    ∃ c ∈ Set.Ioo u v, iteratedDerivWithin (n + 1) g (Set.Icc a b) c = 0 := by
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero huv (hcont.mono (Set.Icc_subset_Icc hua hvb)) heq
  exact ⟨c, hc, by rw [iteratedDerivWithin_succ,
    derivWithin_of_mem_nhds (Icc_mem_nhds (hua.trans_lt hc.1) (hc.2.trans_le hvb)), hdc]⟩

/-- Quartic Lagrange remainder formula for single-panel cubic Hermite interpolation of a
`C^4([a, b])` function `f`, for `a < b` and `x ∈ (a, b)`. -/
theorem exists_hermitePoly_error_eq {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    ∃ ξ ∈ Set.Ioo a b,
      f x - (hermitePoly a b (f a) (f b) (derivWithin f (Set.Icc a b) a)
          (derivWithin f (Set.Icc a b) b)).eval x =
        iteratedDerivWithin 4 f (Set.Icc a b) ξ / 24 * (x - a) ^ 2 * (b - x) ^ 2 := by
  set da := derivWithin f (Set.Icc a b) a
  set db := derivWithin f (Set.Icc a b) b
  set H := hermitePoly a b (f a) (f b) da db
  set w : ℝ → ℝ := fun t ↦ (t - a) ^ 2 * (b - t) ^ 2
  have hwx_pos : 0 < w x :=
    mul_pos (pow_pos (sub_pos.mpr hx.1) 2) (pow_pos (sub_pos.mpr hx.2) 2)
  set c := (f x - H.eval x) / w x
  set g : ℝ → ℝ := fun t ↦ f t - H.eval t - c * w t
  have hH_cd : ContDiff ℝ 4 (fun t ↦ H.eval t) := contDiff_eval_polynomial 4 H
  have hw_cd : ContDiff ℝ 4 w :=
    ((contDiff_id.sub contDiff_const).pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)
  have hg_cd : ContDiffOn ℝ 4 g (Set.Icc a b) :=
    (hf.sub hH_cd.contDiffOn).sub (contDiffOn_const.mul hw_cd.contDiffOn)
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hcont : ∀ n ≤ 3, ContinuousOn (iteratedDerivWithin n g (Set.Icc a b)) (Set.Icc a b) :=
    fun n hn ↦ hg_cd.continuousOn_iteratedDerivWithin (by norm_cast; omega) hud
  have hgx : g x = 0 := by dsimp only [g, c]; field_simp [hwx_pos.ne']; ring
  have hf_diff : DifferentiableOn ℝ f (Set.Icc a b) := hf.differentiableOn (by decide)
  have hdg_eq : ∀ t ∈ Set.Icc a b, derivWithin g (Set.Icc a b) t =
      derivWithin f (Set.Icc a b) t - H.derivative.eval t -
        c * (2 * (t - a) * (b - t) ^ 2 - 2 * (t - a) ^ 2 * (b - t)) := fun t ht ↦
    ((((hf_diff t ht).hasDerivWithinAt.sub (H.hasDerivAt t).hasDerivWithinAt).sub
      ((deriv_quartic_weight a b t).hasDerivWithinAt.const_mul c))).derivWithin (hud t ht)
  have hg1a : iteratedDerivWithin 1 g (Set.Icc a b) a = 0 := by
    rw [iteratedDerivWithin_one, hdg_eq a (left_mem_Icc.mpr hab.le)]
    simp [H, da]
  have hg1b : iteratedDerivWithin 1 g (Set.Icc a b) b = 0 := by
    rw [iteratedDerivWithin_one, hdg_eq b (right_mem_Icc.mpr hab.le)]
    simp [H, db, eval_derivative_hermitePoly_right hab.ne]
  obtain ⟨η₁, hη₁, hdgη₁⟩ := rolle_iteratedDerivWithin hx.1 le_rfl hx.2.le (hcont 0 (by omega))
    (by simp [iteratedDerivWithin_zero, g, H, w, hgx])
  obtain ⟨η₂, hη₂, hdgη₂⟩ := rolle_iteratedDerivWithin hx.2 hx.1.le le_rfl (hcont 0 (by omega))
    (by simp [iteratedDerivWithin_zero, g, H, w, hgx, eval_hermitePoly_right hab.ne])
  obtain ⟨ζ₁, hζ₁, hdgζ₁⟩ := rolle_iteratedDerivWithin hη₁.1 le_rfl (hη₁.2.trans hx.2).le
    (hcont 1 (by omega)) (by rw [hg1a, hdgη₁])
  obtain ⟨ζ₂, hζ₂, hdgζ₂⟩ := rolle_iteratedDerivWithin (hη₁.2.trans hη₂.1) hη₁.1.le hη₂.2.le
    (hcont 1 (by omega)) (by rw [hdgη₁, hdgη₂])
  obtain ⟨ζ₃, hζ₃, hdgζ₃⟩ := rolle_iteratedDerivWithin hη₂.2 (hx.1.trans hη₂.1).le le_rfl
    (hcont 1 (by omega)) (by rw [hdgη₂, hg1b])
  obtain ⟨θ₁, hθ₁, hdgθ₁⟩ := rolle_iteratedDerivWithin (hζ₁.2.trans hζ₂.1) hζ₁.1.le
    (hζ₂.2.trans hη₂.2).le (hcont 2 (by omega)) (by rw [hdgζ₁, hdgζ₂])
  obtain ⟨θ₂, hθ₂, hdgθ₂⟩ := rolle_iteratedDerivWithin (hζ₂.2.trans hζ₃.1) (hη₁.1.trans hζ₂.1).le
    hζ₃.2.le (hcont 2 (by omega)) (by rw [hdgζ₂, hdgζ₃])
  obtain ⟨ξ, hξ, hdgξ⟩ := rolle_iteratedDerivWithin (hθ₁.2.trans hθ₂.1) (hζ₁.1.trans hθ₁.1).le
    (hθ₂.2.trans hζ₃.2).le (hcont 3 (by omega)) (by rw [hdgθ₁, hdgθ₂])
  have hξ_mem : ξ ∈ Set.Ioo a b :=
    ⟨(hζ₁.1.trans hθ₁.1).trans hξ.1, hξ.2.trans (hθ₂.2.trans hζ₃.2)⟩
  refine ⟨ξ, hξ_mem, ?_⟩
  have hnhds : Set.Icc a b ∈ 𝓝 ξ := Icc_mem_nhds hξ_mem.1 hξ_mem.2
  have hf_at : ContDiffAt ℝ 4 f ξ := hf.contDiffAt hnhds
  rw [iteratedDerivWithin_eq_iteratedDeriv hud (hg_cd.contDiffAt hnhds) ⟨hξ_mem.1.le, hξ_mem.2.le⟩,
    show g = fun t ↦ f t - H.eval t - c * w t from rfl,
    iteratedDeriv_fun_sub (hf_at.sub hH_cd.contDiffAt) (contDiffAt_const.mul hw_cd.contDiffAt),
    iteratedDeriv_fun_sub hf_at hH_cd.contDiffAt,
    iteratedDeriv_four_eval_eq_zero (natDegree_hermitePoly_le ..), sub_zero,
    iteratedDeriv_const_mul_field, quartic_weight_iteratedDeriv_four,
    ← iteratedDerivWithin_eq_iteratedDeriv hud hf_at ⟨hξ_mem.1.le, hξ_mem.2.le⟩] at hdgξ
  rw [show f x - H.eval x = c * w x by dsimp only [c]; field_simp [hwx_pos.ne'],
    show iteratedDerivWithin 4 f (Set.Icc a b) ξ = 24 * c by linarith]
  dsimp only [w]
  ring

/-- Pointwise quartic error bound for single-panel cubic Hermite interpolation on `[a, b]`,
for `a < b`. -/
theorem abs_sub_eval_hermitePoly_le {a b L : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc a b))
    (hL : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 4 f (Set.Icc a b) t| ≤ L)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |f x - (hermitePoly a b (f a) (f b) (derivWithin f (Set.Icc a b) a)
        (derivWithin f (Set.Icc a b) b)).eval x| ≤ L / 24 * (x - a) ^ 2 * (b - x) ^ 2 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · simp [eval_hermitePoly_right hab.ne]
  obtain ⟨ξ, hξ, heq⟩ := exists_hermitePoly_error_eq hab hf ⟨hax, hxb⟩
  have hξ_bound := hL ξ ⟨hξ.1.le, hξ.2.le⟩
  have hnonneg : 0 ≤ (x - a) ^ 2 * (b - x) ^ 2 := by positivity
  rw [heq, mul_assoc, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24),
    abs_of_nonneg hnonneg, ← mul_assoc]
  gcongr

/-- Uniform quartic error bound with optimal constant `1 / 384` for single-panel cubic Hermite
interpolation on `[a, b]`, for `a < b`. -/
theorem abs_sub_eval_hermitePoly_le_max {a b L : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc a b))
    (hL : ∀ t ∈ Set.Icc a b, |iteratedDerivWithin 4 f (Set.Icc a b) t| ≤ L)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |f x - (hermitePoly a b (f a) (f b) (derivWithin f (Set.Icc a b) a)
        (derivWithin f (Set.Icc a b) b)).eval x| ≤ L / 384 * (b - a) ^ 4 := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL a (left_mem_Icc.mpr hab.le))
  refine (abs_sub_eval_hermitePoly_le hab hf hL hx).trans ?_
  have hprod : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
    have : (b - a) ^ 2 / 4 - (x - a) * (b - x) = (x - (a + b) / 2) ^ 2 := by ring
    nlinarith [sq_nonneg (x - (a + b) / 2)]
  have hsq : (x - a) ^ 2 * (b - x) ^ 2 ≤ (b - a) ^ 4 / 16 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) hprod 2
    linarith [show ((x - a) * (b - x)) ^ 2 = (x - a) ^ 2 * (b - x) ^ 2 by ring,
      show ((b - a) ^ 2 / 4) ^ 2 = (b - a) ^ 4 / 16 by ring]
  calc
    L / 24 * (x - a) ^ 2 * (b - x) ^ 2 = L / 24 * ((x - a) ^ 2 * (b - x) ^ 2) := by ring
    _ ≤ L / 24 * ((b - a) ^ 4 / 16) := by gcongr
    _ = L / 384 * (b - a) ^ 4 := by ring

/-- Sharpness witness for the `1 / 384` quartic Hermite interpolation error bound: for
`f t = (t - a)^2 * (b - t)^2` on `[a, b]` with `a < b`, the fourth derivative has constant modulus
`24`, the cubic Hermite interpolant is identically `0`, and the midpoint error attains
`24 / 384 * (b - a)^4`. -/
theorem hermitePoly_error_sharpness {a b : ℝ} (hab : a < b) :
    let f : ℝ → ℝ := fun t ↦ (t - a) ^ 2 * (b - t) ^ 2
    let H := hermitePoly a b (f a) (f b) (derivWithin f (Set.Icc a b) a)
      (derivWithin f (Set.Icc a b) b)
    (∀ t ∈ Set.Icc a b, |iteratedDerivWithin 4 f (Set.Icc a b) t| = 24) ∧
      H = 0 ∧ |f ((a + b) / 2) - H.eval ((a + b) / 2)| = 24 / 384 * (b - a) ^ 4 := by
  intro f H
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hf_cd : ContDiff ℝ 4 f :=
    ((contDiff_id.sub contDiff_const).pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)
  have hda : derivWithin f (Set.Icc a b) a = 0 := by
    rw [(deriv_quartic_weight a b a).hasDerivWithinAt.derivWithin
      (hud a (left_mem_Icc.mpr hab.le))]
    ring
  have hdb : derivWithin f (Set.Icc a b) b = 0 := by
    rw [(deriv_quartic_weight a b b).hasDerivWithinAt.derivWithin
      (hud b (right_mem_Icc.mpr hab.le))]
    ring
  have hH0 : H = 0 := by
    dsimp only [H]
    rw [show f a = 0 by simp [f], show f b = 0 by simp [f], hda, hdb, hermitePoly_const, map_zero]
  refine ⟨fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hud hf_cd.contDiffAt ht,
      quartic_weight_iteratedDeriv_four]
    norm_num, hH0, ?_⟩
  rw [hH0, eval_zero, sub_zero,
    show f ((a + b) / 2) = 24 / 384 * (b - a) ^ 4 by dsimp only [f]; ring,
    abs_of_nonneg (by positivity)]

end QuarticError

end PaperLib.CubicSpline
