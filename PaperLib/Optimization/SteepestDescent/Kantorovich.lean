module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.Optimization.FirstOrder.RestartedFastGradient
public import PaperLib.Optimization.SteepestDescent.Quadratic
public import PaperLib.Optimization.SteepestDescent.RootConvergence

import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Optimization.SteepestDescent.Benchmarks
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Kantorovich Inequality, Steepest-Descent Convergence Rate, and Least-Squares Conditioning

Quantitative spectral-conditioning convergence theory for exact steepest descent (`m = 1` cyclic
steepest descent) on strictly convex Euclidean quadratics and nonsingular linear least-squares
problems:

1. **Kantorovich factor and inequality**: defines `Optimization.kantorovichFactor`
   (`(lamMin + lamMax) ^ 2 / (4 * lamMin * lamMax)`) and `Optimization.kantorovichQuotient`
   (`⟪x, A x⟫ * ⟪x, A⁻¹ x⟫ / ‖x‖ ^ 4`), proves `1 ≤ kantorovichFactor lamMin lamMax`,
   condition-number rewrites, `kantorovich_rate_lt_one`, and bridges `Optimization.euclideanLin`
   Rayleigh bounds and `Matrix.IsHermitian.{min,max}Eigenvalue` / `Matrix.l2CondNumber` to
   `Matrix.re_inner_mul_re_inner_inv_le_kantorovich`.
2. **One-step steepest-descent contraction**: relates `quadSteepestObj A c x - q(x_*)` to
   `(1 / 2) * ⟪g, A⁻¹ g⟫`, deriving the exact Kantorovich contraction
   `q(xNext) - q(x_*) ≤ (1 - 2 / (κ + 1)) ^ 2 * (q(x) - q(x_*))` both under explicit Rayleigh bounds
   and intrinsically with `A.l2CondNumber`.
3. **Multi-step `m = 1` CSD rate and R-linear convergence**: proves the `k`-step objective decay
   `quadSteepestObj_csd_le_pow`, the Euclidean error bound `norm_csdError_le_sqrt_cond_mul_pow`,
   root-factor upper bounds, `Optimization.convergesRLinearlyTo_csd_of_posDef`, and
   `Optimization.tendsto_csd_of_posDef`.
4. **Least-squares conditioning and rate**: imports `Matrix.l2CondNumber_transpose_mul_self`
   (`(Jᵀ * J).l2CondNumber = J.l2CondNumber ^ 2`) and `Optimization.leastSquaresObj`, provides
   `Optimization.hasGradientAt_leastSquaresObj`, the matrix-affine wrapper
   `Optimization.quadLeastSquaresObj` with `quadLeastSquaresObj_eq_quadSteepestObj`, and proves the
   squared-condition steepest-descent rate `(1 - 2 / (J.l2CondNumber ^ 2 + 1)) ^ 2`.
5. **Sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`**: exact attainment of the Kantorovich bound
   at `A = diag(1, 3)` and `g = (1, 1)ᵀ`, exact step-by-step objective contraction and root factor
   `1 / 2` along `m = 1` CSD, and exact least-squares rate attainment `(3 / 5) ^ 2 = 9 / 25` at
   `J = diag(1, 2)`.

## Main declarations

- `Optimization.kantorovichFactor`, `Optimization.kantorovichFactor_def`,
  `Optimization.one_le_kantorovichFactor`, `Optimization.kantorovichFactor_eq_cond_div`,
  `Optimization.kantorovich_factor_eq_cond_div`, `Optimization.kantorovich_rate_lt_one`,
  `Optimization.kantorovichQuotient`, `Optimization.kantorovichQuotient_def`,
  `Optimization.one_le_kantorovichQuotient`, `Optimization.kantorovich_ineq`,
  `Optimization.inner_mul_inner_inv_le_kantorovich`, `Optimization.kantorovich_ineq_spectral`,
  `Optimization.inner_mul_inner_inv_le_kantorovich_l2Cond`.
- `Optimization.quadSteepestObj_sub_quadMinimizer_eq_half_inner_grad_inv`,
  `Optimization.quadSteepestObj_steepestDescentStep_quadExactStepsize_le_kantorovich`,
  `Optimization.quadSteepestObj_steepestDescentStep_quadExactStepsize_le_l2CondNumber`.
- `Optimization.quadSteepestObj_csd_le_pow`,
  `Optimization.quadSteepestObj_csd_le_pow_l2CondNumber`,
  `Optimization.norm_csdError_le_sqrt_cond_mul_pow`,
  `Optimization.norm_csdError_le_sqrt_l2CondNumber_mul_pow`,
  `Optimization.rootConvergenceFactor_csd_le`,
  `Optimization.rootConvergenceFactor_csd_le_l2CondNumber`,
  `Optimization.convergesRLinearlyTo_csd_of_posDef`,
  `Optimization.tendsto_csd_of_posDef`.
- `Optimization.hasGradientAt_leastSquaresObj`,
  `Optimization.quadLeastSquaresObj`, `Optimization.quadLeastSquaresObj_def`,
  `Optimization.quadLeastSquaresObj_eq_leastSquaresObj`,
  `Optimization.quadLeastSquaresObj_eq_quadSteepestObj`,
  `Optimization.hasGradientAt_quadLeastSquaresObj`,
  `Optimization.quadLeastSquaresObj_minimizer_eq_zero`,
  `Optimization.quadLeastSquaresObj_steepestDescentStep_le`,
  `Optimization.leastSquaresObj_steepestDescentStep_le`.
- `Optimization.fin2_kantorovich_sharp_witness`, `Optimization.fin2_kantorovich_rate_witness`,
  `Optimization.fin2_leastSquares_rate_witness`.

## References

* Xi Gao, Jinxin Xiong, Akang Wang, Qihong Duan, Jiang Xue, et al., *IPM-LSTM: A Learning-Based
  Interior Point Method for Solving Nonlinear Programs*, arXiv:2410.15731 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Optimization

open PaperLib.Optimization (leastSquaresObj leastSquaresObj_apply leastSquaresObj_nonneg
  hasLipschitzGrad_leastSquaresObj)

section KantorovichAlgebra

/-! ### Kantorovich factor and algebraic contraction identities -/

/-- The **Kantorovich factor**
`((lamMin + lamMax) ^ 2) / (4 * lamMin * lamMax)` associated with extremal spectral bounds
`lamMin` and `lamMax`. -/
noncomputable def kantorovichFactor (lamMin lamMax : ℝ) : ℝ :=
  (lamMin + lamMax) ^ 2 / (4 * lamMin * lamMax)

/-- Definitional unfolding of `Optimization.kantorovichFactor`. -/
theorem kantorovichFactor_def (lamMin lamMax : ℝ) :
    kantorovichFactor lamMin lamMax = (lamMin + lamMax) ^ 2 / (4 * lamMin * lamMax) :=
  rfl

/-- Symmetry of `Optimization.kantorovichFactor` in its two arguments. -/
theorem kantorovichFactor_comm (lamMin lamMax : ℝ) :
    kantorovichFactor lamMin lamMax = kantorovichFactor lamMax lamMin := by
  rw [kantorovichFactor_def, kantorovichFactor_def, add_comm, mul_right_comm]

/-- When `lam ≠ 0`, `kantorovichFactor lam lam = 1`. -/
@[simp, grind =]
theorem kantorovichFactor_self {lam : ℝ} (hlam : lam ≠ 0) :
    kantorovichFactor lam lam = 1 := by
  rw [kantorovichFactor_def]
  field_simp [hlam]
  ring

/-- Strict positivity of `kantorovichFactor lamMin lamMax` for `0 < lamMin` and `0 < lamMax`. -/
theorem kantorovichFactor_pos {lamMin lamMax : ℝ} (hMin : 0 < lamMin) (hMax : 0 < lamMax) :
    0 < kantorovichFactor lamMin lamMax := by
  rw [kantorovichFactor_def]
  positivity

/-- Lower bound `1 ≤ kantorovichFactor lamMin lamMax` for all `0 < lamMin` and `0 < lamMax`. -/
theorem one_le_kantorovichFactor {lamMin lamMax : ℝ} (hMin : 0 < lamMin) (hMax : 0 < lamMax) :
    1 ≤ kantorovichFactor lamMin lamMax := by
  rw [kantorovichFactor_def, one_le_div (by positivity)]
  nlinarith [sq_nonneg (lamMax - lamMin)]

/-- Condition-number representation
`kantorovichFactor lamMin lamMax = (lamMax / lamMin + 1) ^ 2 / (4 * (lamMax / lamMin))`
whenever `lamMin ≠ 0`. -/
theorem kantorovichFactor_eq_cond_div {lamMin lamMax : ℝ} (hMin : lamMin ≠ 0) :
    kantorovichFactor lamMin lamMax = (lamMax / lamMin + 1) ^ 2 / (4 * (lamMax / lamMin)) := by
  rw [kantorovichFactor_def]
  by_cases hMax : lamMax = 0
  · simp [hMax]
  · field_simp [hMin, hMax]
    ring

/-- Condition-number representation with an explicit ratio parameter `κ = lamMax / lamMin`. -/
theorem kantorovich_factor_eq_cond_div {lamMin lamMax κ : ℝ} (hMin : lamMin ≠ 0)
    (hκ : κ = lamMax / lamMin) :
    kantorovichFactor lamMin lamMax = (κ + 1) ^ 2 / (4 * κ) := by
  rw [hκ]
  exact kantorovichFactor_eq_cond_div hMin

/-- Spectral-gap identity
`1 - (kantorovichFactor lamMin lamMax)⁻¹ = ((lamMax - lamMin) / (lamMax + lamMin)) ^ 2`
for `0 < lamMin` and `0 < lamMax`. -/
theorem one_sub_inv_kantorovichFactor_eq_sq {lamMin lamMax : ℝ}
    (hMin : 0 < lamMin) (hMax : 0 < lamMax) :
    1 - (kantorovichFactor lamMin lamMax)⁻¹ = ((lamMax - lamMin) / (lamMax + lamMin)) ^ 2 := by
  have hsum : lamMin + lamMax ≠ 0 := by linarith
  rw [kantorovichFactor_def, inv_div]
  field_simp [hMin.ne', hMax.ne', hsum]
  ring

/-- Equality between the symmetric spectral contraction factor and the condition-number form:
`((lamMax - lamMin) / (lamMax + lamMin)) ^ 2 = (1 - 2 / (lamMax / lamMin + 1)) ^ 2`. -/
theorem kantorovich_rate_eq_one_sub_two_div {lamMin lamMax : ℝ}
    (hMin : 0 < lamMin) (hMax : 0 ≤ lamMax) :
    ((lamMax - lamMin) / (lamMax + lamMin)) ^ 2 = (1 - 2 / (lamMax / lamMin + 1)) ^ 2 := by
  have hsum1 : lamMax + lamMin ≠ 0 := by linarith
  have hsum2 : lamMax / lamMin + 1 ≠ 0 := by positivity
  rw [show 1 - 2 / (lamMax / lamMin + 1) = (lamMax - lamMin) / (lamMax + lamMin) by
    field_simp [hMin.ne', hsum1, hsum2]
    ring]

/-- Condition-number contraction identity
`1 - (kantorovichFactor lamMin lamMax)⁻¹ = (1 - 2 / (lamMax / lamMin + 1)) ^ 2`
for `0 < lamMin` and `0 < lamMax`. -/
theorem one_sub_inv_kantorovichFactor_eq_cond_rate {lamMin lamMax : ℝ}
    (hMin : 0 < lamMin) (hMax : 0 < lamMax) :
    1 - (kantorovichFactor lamMin lamMax)⁻¹ = (1 - 2 / (lamMax / lamMin + 1)) ^ 2 := by
  rw [one_sub_inv_kantorovichFactor_eq_sq hMin hMax,
    kantorovich_rate_eq_one_sub_two_div hMin hMax.le]

/-- Nonnegativity of `1 - 2 / (κ + 1)` whenever `1 ≤ κ`. -/
theorem one_sub_two_div_add_one_nonneg {κ : ℝ} (hκ : 1 ≤ κ) :
    0 ≤ 1 - 2 / (κ + 1) := by
  have hden : 0 < κ + 1 := by linarith
  rw [sub_nonneg, div_le_one hden]
  linarith

/-- Strict contraction `1 - 2 / (κ + 1) < 1` and `(1 - 2 / (κ + 1)) ^ 2 < 1` for every `0 < κ`. -/
theorem kantorovich_rate_lt_one {κ : ℝ} (hκ : 0 < κ) :
    (1 - 2 / (κ + 1)) ^ 2 < 1 := by
  have hpos : 0 < 2 / (κ + 1) := by positivity
  have hle : 2 / (κ + 1) < 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have h1 : -1 < 1 - 2 / (κ + 1) := by linarith
  have h2 : 1 - 2 / (κ + 1) < 1 := by linarith
  nlinarith [sq_nonneg (1 - 2 / (κ + 1)), abs_lt.mpr ⟨h1, h2⟩]

/-- Strict upper bound `1 - 2 / (κ + 1) < 1` for every `0 < κ`. -/
theorem one_sub_two_div_add_one_lt_one {κ : ℝ} (hκ : 0 < κ) :
    1 - 2 / (κ + 1) < 1 := by
  have hpos : 0 < 2 / (κ + 1) := by positivity
  linarith

end KantorovichAlgebra

section KantorovichInequality

/-! ### Kantorovich quotient and Euclidean matrix Kantorovich inequalities -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Kantorovich quotient** `(⟪x, A x⟫ * ⟪x, A⁻¹ x⟫) / ‖x‖ ^ 4` of a matrix `A` at
`x : EuclideanSpace ℝ ι` (totalized to `0` at `x = 0`). -/
noncomputable def kantorovichQuotient (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (inner ℝ x (euclideanLin A x) * inner ℝ x (euclideanLin A⁻¹ x)) / ‖x‖ ^ 4

/-- Definitional unfolding of `Optimization.kantorovichQuotient`. -/
theorem kantorovichQuotient_def (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    kantorovichQuotient A x =
      (inner ℝ x (euclideanLin A x) * inner ℝ x (euclideanLin A⁻¹ x)) / ‖x‖ ^ 4 :=
  rfl

/-- At `x = 0`, `Optimization.kantorovichQuotient` evaluates to `0`. -/
@[simp, grind =]
theorem kantorovichQuotient_zero (A : Matrix ι ι ℝ) :
    kantorovichQuotient A 0 = 0 := by
  simp [kantorovichQuotient_def]

/-- Positive homogeneity / nonzero scalar invariance of `Optimization.kantorovichQuotient`:
`kantorovichQuotient A (s • x) = kantorovichQuotient A x` for every `s ≠ 0`. -/
theorem kantorovichQuotient_smul (A : Matrix ι ι ℝ) {s : ℝ} (hs : s ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    kantorovichQuotient A (s • x) = kantorovichQuotient A x := by
  have hs4 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs
  have habs4 : |s| ^ 4 = s ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [kantorovichQuotient_def, kantorovichQuotient_def, map_smul, map_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, habs4]
  rw [show (s * (s * inner ℝ x (euclideanLin A x))) *
        (s * (s * inner ℝ x (euclideanLin A⁻¹ x))) =
      s ^ 4 * (inner ℝ x (euclideanLin A x) * inner ℝ x (euclideanLin A⁻¹ x)) by ring,
    mul_div_mul_left _ _ hs4]

/-- Nonnegativity of `Optimization.kantorovichQuotient` for any positive-definite `A`. -/
theorem kantorovichQuotient_nonneg {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x : EuclideanSpace ℝ ι) :
    0 ≤ kantorovichQuotient A x := by
  rw [kantorovichQuotient_def]
  exact div_nonneg (mul_nonneg (inner_euclideanLin_nonneg_of_posDef hA x)
    (inner_euclideanLin_nonneg_of_posDef hA.inv x)) (pow_nonneg (norm_nonneg x) 4)

/-- Lower bound `1 ≤ kantorovichQuotient A x` for `A.PosDef` and `x ≠ 0`. -/
theorem one_le_kantorovichQuotient {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    1 ≤ kantorovichQuotient A x := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℝ ι := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
  have hlo := Matrix.one_le_re_inner_mul_re_inner_inv hA hu
  simp only [RCLike.re_to_real, ← euclideanLin_eq_toEuclideanLin] at hlo
  rw [← kantorovichQuotient_smul A (inv_ne_zero hnorm.ne') x]
  change 1 ≤ kantorovichQuotient A u
  rw [kantorovichQuotient_def, hu, one_pow, div_one]
  exact hlo

private lemma smul_one_le_of_forall_inner_euclideanLin {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {m : ℝ} (hm : ∀ v : EuclideanSpace ℝ ι, m * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v)) :
    m • (1 : Matrix ι ι ℝ) ≤ A := by
  rw [Matrix.le_iff]
  have hHerm : (A - m • (1 : Matrix ι ι ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hA.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hvu : u.ofLp = v := rfl
  have hnorm : dotProduct v v = ‖u‖ ^ 2 := by
    rw [← hvu, ← inner_eq_dotProduct_ofLp, real_inner_self_eq_norm_sq]
  have hquad : dotProduct v (A.mulVec v) = inner ℝ u (euclideanLin A u) := by
    rw [inner_euclideanLin_right, hvu]
  simp only [star_trivial]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hquad, hnorm, sub_nonneg]
  exact hm u

private lemma le_smul_one_of_forall_inner_euclideanLin {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {M : ℝ} (hM : ∀ v : EuclideanSpace ℝ ι, inner ℝ v (euclideanLin A v) ≤ M * ‖v‖ ^ 2) :
    A ≤ M • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  have hHerm : (M • (1 : Matrix ι ι ℝ) - A).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hA.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hvu : u.ofLp = v := rfl
  have hnorm : dotProduct v v = ‖u‖ ^ 2 := by
    rw [← hvu, ← inner_eq_dotProduct_ofLp, real_inner_self_eq_norm_sq]
  have hquad : dotProduct v (A.mulVec v) = inner ℝ u (euclideanLin A u) := by
    rw [inner_euclideanLin_right, hvu]
  simp only [star_trivial]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hquad, hnorm, sub_nonneg]
  exact hM u

/-- **Kantorovich inequality** (quotient form) under symmetric Rayleigh bounds
`lamMin * ‖v‖ ^ 2 ≤ ⟪v, A v⟫ ≤ lamMax * ‖v‖ ^ 2`. -/
theorem kantorovich_ineq {A : Matrix ι ι ℝ} (hA : A.PosDef) {lamMin lamMax : ℝ}
    (hMin : 0 < lamMin) (hmM : lamMin ≤ lamMax)
    (hRay : ∀ v : EuclideanSpace ℝ ι,
      lamMin * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v) ∧
        inner ℝ v (euclideanLin A v) ≤ lamMax * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ ι) :
    (inner ℝ x (euclideanLin A x) * inner ℝ x (euclideanLin A⁻¹ x)) / ‖x‖ ^ 4 ≤
      kantorovichFactor lamMin lamMax := by
  have hMax : 0 < lamMax := hMin.trans_le hmM
  by_cases hx : x = 0
  · subst hx
    simp only [inner_zero_left, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero]
    exact (kantorovichFactor_pos hMin hMax).le
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℝ ι := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
    have hlo := smul_one_le_of_forall_inner_euclideanLin hA.isSymm_real fun v ↦ (hRay v).1
    have hhi := le_smul_one_of_forall_inner_euclideanLin hA.isSymm_real fun v ↦ (hRay v).2
    have hkant := Matrix.re_inner_mul_re_inner_inv_le_kantorovich hMin hmM hlo hhi hu
    simp only [RCLike.re_to_real, ← euclideanLin_eq_toEuclideanLin] at hkant
    rw [← kantorovichFactor_def] at hkant
    have hq_u : kantorovichQuotient A u =
        (inner ℝ x (euclideanLin A x) * inner ℝ x (euclideanLin A⁻¹ x)) / ‖x‖ ^ 4 :=
      kantorovichQuotient_smul A (inv_ne_zero hnorm.ne') x
    have hquot : kantorovichQuotient A u ≤ kantorovichFactor lamMin lamMax := by
      simpa only [kantorovichQuotient_def, hu, one_pow, div_one] using hkant
    rwa [hq_u] at hquot

/-- `Optimization.kantorovichQuotient` is bounded above by `Optimization.kantorovichFactor`. -/
theorem kantorovichQuotient_le_kantorovichFactor {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hMin : 0 < lamMin) (hmM : lamMin ≤ lamMax)
    (hRay : ∀ v : EuclideanSpace ℝ ι,
      lamMin * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v) ∧
        inner ℝ v (euclideanLin A v) ≤ lamMax * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ ι) :
    kantorovichQuotient A x ≤ kantorovichFactor lamMin lamMax :=
  kantorovich_ineq hA hMin hmM hRay x

/-- Cleared-denominator **Kantorovich inequality**:
`⟪x, A x⟫ * ⟪x, A⁻¹ x⟫ ≤ kantorovichFactor lamMin lamMax * ‖x‖ ^ 4`. -/
theorem inner_mul_inner_inv_le_kantorovich {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hMin : 0 < lamMin) (hmM : lamMin ≤ lamMax)
    (hRay : ∀ v : EuclideanSpace ℝ ι,
      lamMin * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v) ∧
        inner ℝ v (euclideanLin A v) ≤ lamMax * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ ι) :
    inner ℝ x (euclideanLin A x) * inner ℝ x (euclideanLin A⁻¹ x) ≤
      kantorovichFactor lamMin lamMax * ‖x‖ ^ 4 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h4 : 0 < ‖x‖ ^ 4 := pow_pos (norm_pos_iff.mpr hx) 4
    exact (div_le_iff₀ h4).mp (kantorovich_ineq hA hMin hmM hRay x)

/-- Reciprocal **Kantorovich inequality** for nonzero vectors:
`(kantorovichFactor lamMin lamMax)⁻¹ ≤ ‖x‖ ^ 4 / (⟪x, A x⟫ * ⟪x, A⁻¹ x⟫)`. -/
theorem inv_kantorovichFactor_le_norm_pow_four_div {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hMin : 0 < lamMin) (hmM : lamMin ≤ lamMax)
    (hRay : ∀ v : EuclideanSpace ℝ ι,
      lamMin * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v) ∧
        inner ℝ v (euclideanLin A v) ≤ lamMax * ‖v‖ ^ 2)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    (kantorovichFactor lamMin lamMax)⁻¹ ≤
      ‖x‖ ^ 4 / (inner ℝ x (euclideanLin A x) * inner ℝ x (euclideanLin A⁻¹ x)) := by
  have hprod_pos : 0 < inner ℝ x (euclideanLin A x) * inner ℝ x (euclideanLin A⁻¹ x) :=
    mul_pos (inner_euclideanLin_pos_of_posDef hA hx)
      (inner_euclideanLin_pos_of_posDef hA.inv hx)
  have h4 : 0 < ‖x‖ ^ 4 := pow_pos (norm_pos_iff.mpr hx) 4
  have hle := kantorovich_ineq hA hMin hmM hRay x
  simpa only [inv_div] using inv_anti₀ (div_pos hprod_pos h4) hle

section SpectralBounds

open scoped Matrix.Norms.L2Operator

variable [Nonempty ι]

/-- Spectral Rayleigh sandwich for any real positive-definite matrix `A` on `[Nonempty ι]` using
`Matrix.IsHermitian.minEigenvalue` and `Matrix.IsHermitian.maxEigenvalue`. -/
theorem rayleigh_bounds_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ ι) :
    hA.isHermitian.minEigenvalue * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v) ∧
      inner ℝ v (euclideanLin A v) ≤ hA.isHermitian.maxEigenvalue * ‖v‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · simpa only [RCLike.re_to_real, ← euclideanLin_eq_toEuclideanLin] using
      hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
  · simpa only [RCLike.re_to_real, ← euclideanLin_eq_toEuclideanLin] using
      hA.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq v

/-- For real positive-definite `A` on `[Nonempty ι]`, the Euclidean condition number
`A.l2CondNumber` equals `λ_max(A) / λ_min(A)`. -/
theorem l2CondNumber_eq_maxEigenvalue_div_minEigenvalue {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.l2CondNumber = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue := by
  rw [Matrix.l2CondNumber_def, hA.l2_opNorm_mul_l2_opNorm_inv]

/-- Intrinsic spectral **Kantorovich inequality** bounded by
`kantorovichFactor hA.isHermitian.minEigenvalue hA.isHermitian.maxEigenvalue`. -/
theorem kantorovich_ineq_spectral {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x : EuclideanSpace ℝ ι) :
    (inner ℝ x (euclideanLin A x) * inner ℝ x (euclideanLin A⁻¹ x)) / ‖x‖ ^ 4 ≤
      kantorovichFactor hA.isHermitian.minEigenvalue hA.isHermitian.maxEigenvalue :=
  kantorovich_ineq hA hA.minEigenvalue_pos hA.isHermitian.minEigenvalue_le_maxEigenvalue
    (rayleigh_bounds_of_posDef hA) x

/-- Intrinsic condition-number **Kantorovich inequality**:
`⟪x, A x⟫ * ⟪x, A⁻¹ x⟫ ≤ ((A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber)) * ‖x‖ ^ 4`. -/
theorem inner_mul_inner_inv_le_kantorovich_l2Cond {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x : EuclideanSpace ℝ ι) :
    inner ℝ x (euclideanLin A x) * inner ℝ x (euclideanLin A⁻¹ x) ≤
      ((A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber)) * ‖x‖ ^ 4 := by
  have h := inner_mul_inner_inv_le_kantorovich hA hA.minEigenvalue_pos
    hA.isHermitian.minEigenvalue_le_maxEigenvalue (rayleigh_bounds_of_posDef hA) x
  rwa [kantorovichFactor_eq_cond_div hA.minEigenvalue_pos.ne',
    ← l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA] at h

end SpectralBounds

end KantorovichInequality

section OneStepSteepestDescentRate

/-! ### One-step Kantorovich contraction for exact steepest descent on `quadSteepestObj` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Energy-gap identity in terms of the gradient:
`quadSteepestObj A c x - quadSteepestObj A c (quadMinimizer A c) = (1 / 2) * ⟪g, A⁻¹ g⟫`. -/
theorem quadSteepestObj_sub_quadMinimizer_eq_half_inner_grad_inv {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (c x : EuclideanSpace ℝ ι) :
    quadSteepestObj A c x - quadSteepestObj A c (quadMinimizer A c) =
      (1 / 2 : ℝ) * inner ℝ (quadGrad A c x) (euclideanLin A⁻¹ (quadGrad A c x)) := by
  rw [quadSteepestObj_sub_quadMinimizer_of_posDef hA,
    quadError_eq_euclideanLin_inv_quadGrad_of_posDef hA,
    euclideanLin_euclideanLin_inv_of_posDef hA,
    real_inner_comm (euclideanLin A⁻¹ (quadGrad A c x)) (quadGrad A c x)]

/-- Exact one-step suboptimality factor identity when `quadGrad A c x ≠ 0`:
`q(xNext) - q(x_*) = (1 - (kantorovichQuotient A g)⁻¹) * (q(x) - q(x_*))`. -/
theorem quadSteepestObj_steepestDescentStep_quadExactStepsize_sub_eq {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {c x : EuclideanSpace ℝ ι} (hg : quadGrad A c x ≠ 0) :
    quadSteepestObj A c
        (steepestDescentStep x (quadGrad A c x) (quadExactStepsize A (quadGrad A c x))) -
      quadSteepestObj A c (quadMinimizer A c) =
      (1 - (kantorovichQuotient A (quadGrad A c x))⁻¹) *
        (quadSteepestObj A c x - quadSteepestObj A c (quadMinimizer A c)) := by
  set g := quadGrad A c x
  have hdec := quadSteepestObj_steepestDescentStep_quadExactStepsize_of_ne_zero hA hg
  have hgap := quadSteepestObj_sub_quadMinimizer_eq_half_inner_grad_inv hA c x
  have hgAg : inner ℝ g (euclideanLin A g) ≠ 0 :=
    (inner_euclideanLin_pos_of_posDef hA hg).ne'
  have hgAinvg : inner ℝ g (euclideanLin A⁻¹ g) ≠ 0 :=
    (inner_euclideanLin_pos_of_posDef hA.inv hg).ne'
  have hg4 : ‖g‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_pos_iff.mpr hg).ne'
  rw [hdec, sub_right_comm, hgap, kantorovichQuotient_def, inv_div]
  change (1 / 2 : ℝ) * inner ℝ g (euclideanLin A⁻¹ g) -
      ‖g‖ ^ 4 / (2 * inner ℝ g (euclideanLin A g)) =
    (1 - ‖g‖ ^ 4 / (inner ℝ g (euclideanLin A g) * inner ℝ g (euclideanLin A⁻¹ g))) *
      ((1 / 2 : ℝ) * inner ℝ g (euclideanLin A⁻¹ g))
  field_simp [hgAg, hgAinvg, hg4]

/-- One-step Kantorovich contraction in `1 - (kantorovichFactor lamMin lamMax)⁻¹` form. -/
theorem quadSteepestObj_steepestDescentStep_quadExactStepsize_le_one_sub_inv_kantorovichFactor
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {lamMin lamMax : ℝ}
    (hMin : 0 < lamMin) (hmM : lamMin ≤ lamMax)
    (hRay : ∀ v : EuclideanSpace ℝ ι,
      lamMin * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v) ∧
        inner ℝ v (euclideanLin A v) ≤ lamMax * ‖v‖ ^ 2)
    (c x : EuclideanSpace ℝ ι) :
    quadSteepestObj A c
        (steepestDescentStep x (quadGrad A c x) (quadExactStepsize A (quadGrad A c x))) -
      quadSteepestObj A c (quadMinimizer A c) ≤
      (1 - (kantorovichFactor lamMin lamMax)⁻¹) *
        (quadSteepestObj A c x - quadSteepestObj A c (quadMinimizer A c)) := by
  by_cases hg : quadGrad A c x = 0
  · have hx : x = quadMinimizer A c := (quadGrad_eq_zero_iff_of_posDef hA).mp hg
    simp [hx, steepestDescentStep_def, quadGrad_quadMinimizer_of_posDef hA]
  · rw [quadSteepestObj_steepestDescentStep_quadExactStepsize_sub_eq hA hg]
    have hgap_nn : 0 ≤ quadSteepestObj A c x - quadSteepestObj A c (quadMinimizer A c) := by
      rw [quadSteepestObj_sub_quadMinimizer_eq_half_inner_grad_inv hA]
      exact mul_nonneg (by norm_num) (inner_euclideanLin_nonneg_of_posDef hA.inv _)
    have hq_pos : 0 < kantorovichQuotient A (quadGrad A c x) :=
      lt_of_lt_of_le zero_lt_one (one_le_kantorovichQuotient hA hg)
    have hq_le := kantorovichQuotient_le_kantorovichFactor hA hMin hmM hRay (quadGrad A c x)
    have hinv : (kantorovichFactor lamMin lamMax)⁻¹ ≤
        (kantorovichQuotient A (quadGrad A c x))⁻¹ := inv_anti₀ hq_pos hq_le
    exact mul_le_mul_of_nonneg_right (by linarith) hgap_nn

/-- **One-step Kantorovich steepest-descent objective contraction rate** (condition-number form)
under Rayleigh bounds `lamMin * ‖v‖ ^ 2 ≤ ⟪v, A v⟫ ≤ lamMax * ‖v‖ ^ 2`:
`q(xNext) - q(x_*) ≤ (1 - 2 / (lamMax / lamMin + 1)) ^ 2 * (q(x) - q(x_*))`. -/
theorem quadSteepestObj_steepestDescentStep_quadExactStepsize_le_kantorovich
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {lamMin lamMax : ℝ}
    (hMin : 0 < lamMin) (hmM : lamMin ≤ lamMax)
    (hRay : ∀ v : EuclideanSpace ℝ ι,
      lamMin * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v) ∧
        inner ℝ v (euclideanLin A v) ≤ lamMax * ‖v‖ ^ 2)
    (c x : EuclideanSpace ℝ ι) :
    quadSteepestObj A c
        (steepestDescentStep x (quadGrad A c x) (quadExactStepsize A (quadGrad A c x))) -
      quadSteepestObj A c (quadMinimizer A c) ≤
      (1 - 2 / (lamMax / lamMin + 1)) ^ 2 *
        (quadSteepestObj A c x - quadSteepestObj A c (quadMinimizer A c)) := by
  have h := quadSteepestObj_steepestDescentStep_quadExactStepsize_le_one_sub_inv_kantorovichFactor
    hA hMin hmM hRay c x
  rwa [one_sub_inv_kantorovichFactor_eq_cond_rate hMin (hMin.trans_le hmM)] at h

/-- **One-step Kantorovich steepest-descent objective contraction rate** (eigenvalue-ratio form)
with factor `((lamMax - lamMin) / (lamMax + lamMin)) ^ 2`. -/
theorem quadSteepestObj_steepestDescentStep_quadExactStepsize_le_kantorovich_ratio
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {lamMin lamMax : ℝ}
    (hMin : 0 < lamMin) (hmM : lamMin ≤ lamMax)
    (hRay : ∀ v : EuclideanSpace ℝ ι,
      lamMin * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v) ∧
        inner ℝ v (euclideanLin A v) ≤ lamMax * ‖v‖ ^ 2)
    (c x : EuclideanSpace ℝ ι) :
    quadSteepestObj A c
        (steepestDescentStep x (quadGrad A c x) (quadExactStepsize A (quadGrad A c x))) -
      quadSteepestObj A c (quadMinimizer A c) ≤
      ((lamMax - lamMin) / (lamMax + lamMin)) ^ 2 *
        (quadSteepestObj A c x - quadSteepestObj A c (quadMinimizer A c)) := by
  have h := quadSteepestObj_steepestDescentStep_quadExactStepsize_le_kantorovich
    hA hMin hmM hRay c x
  rwa [← kantorovich_rate_eq_one_sub_two_div hMin (hMin.le.trans hmM)] at h

/-- Intrinsic spectral **one-step Kantorovich contraction** on `[Nonempty ι]` in terms of
`Matrix.l2CondNumber`:
`q(xNext) - q(x_*) ≤ (1 - 2 / (A.l2CondNumber + 1)) ^ 2 * (q(x) - q(x_*))`. -/
theorem quadSteepestObj_steepestDescentStep_quadExactStepsize_le_l2CondNumber
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) (c x : EuclideanSpace ℝ ι) :
    quadSteepestObj A c
        (steepestDescentStep x (quadGrad A c x) (quadExactStepsize A (quadGrad A c x))) -
      quadSteepestObj A c (quadMinimizer A c) ≤
      (1 - 2 / (A.l2CondNumber + 1)) ^ 2 *
        (quadSteepestObj A c x - quadSteepestObj A c (quadMinimizer A c)) := by
  have h := quadSteepestObj_steepestDescentStep_quadExactStepsize_le_kantorovich hA
    hA.minEigenvalue_pos hA.isHermitian.minEigenvalue_le_maxEigenvalue
    (rayleigh_bounds_of_posDef hA) c x
  rwa [← l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA] at h

end OneStepSteepestDescentRate

section MultiStepCSDConvergence

/-! ### Multi-step `m = 1` CSD objective decay, error contraction, and R-linear convergence -/

variable {ι : Type*} [Fintype ι]

/-- At cycle length `m = 1`, `cyclicSteepestDescent A c 1 x₀ (k + 1)` is a single exact
steepest-descent step from `cyclicSteepestDescent A c 1 x₀ k`. -/
theorem cyclicSteepestDescent_one_succ (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    cyclicSteepestDescent A c 1 x₀ (k + 1) =
      steepestDescentStep (cyclicSteepestDescent A c 1 x₀ k)
        (quadGrad A c (cyclicSteepestDescent A c 1 x₀ k))
        (quadExactStepsize A (quadGrad A c (cyclicSteepestDescent A c 1 x₀ k))) := by
  rw [cyclicSteepestDescent_succ, csdStepsize_def]
  simp only [one_mul, Nat.div_one, csdGrad_def]

variable [DecidableEq ι]

/-- **Multi-step Kantorovich objective decay** along `m = 1` CSD under Rayleigh bounds:
`q(x_k) - q(x_*) ≤ ((1 - 2 / (κ + 1)) ^ 2) ^ k * (q(x₀) - q(x_*))`. -/
theorem quadSteepestObj_csd_le_pow {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hMin : 0 < lamMin) (hmM : lamMin ≤ lamMax)
    (hRay : ∀ v : EuclideanSpace ℝ ι,
      lamMin * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v) ∧
        inner ℝ v (euclideanLin A v) ≤ lamMax * ‖v‖ ^ 2)
    (c x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    quadSteepestObj A c (cyclicSteepestDescent A c 1 x₀ k) -
        quadSteepestObj A c (quadMinimizer A c) ≤
      ((1 - 2 / (lamMax / lamMin + 1)) ^ 2) ^ k *
        (quadSteepestObj A c x₀ - quadSteepestObj A c (quadMinimizer A c)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep := quadSteepestObj_steepestDescentStep_quadExactStepsize_le_kantorovich
        hA hMin hmM hRay c (cyclicSteepestDescent A c 1 x₀ k)
      rw [← cyclicSteepestDescent_one_succ] at hstep
      have hmul := mul_le_mul_of_nonneg_left ih (sq_nonneg (1 - 2 / (lamMax / lamMin + 1)))
      refine hstep.trans (hmul.trans_eq ?_)
      rw [pow_succ']
      ring

/-- Intrinsic `A.l2CondNumber` **multi-step Kantorovich objective decay** along `m = 1` CSD on
`[Nonempty ι]`. -/
theorem quadSteepestObj_csd_le_pow_l2CondNumber [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    quadSteepestObj A c (cyclicSteepestDescent A c 1 x₀ k) -
        quadSteepestObj A c (quadMinimizer A c) ≤
      ((1 - 2 / (A.l2CondNumber + 1)) ^ 2) ^ k *
        (quadSteepestObj A c x₀ - quadSteepestObj A c (quadMinimizer A c)) := by
  have h := quadSteepestObj_csd_le_pow hA hA.minEigenvalue_pos
    hA.isHermitian.minEigenvalue_le_maxEigenvalue (rayleigh_bounds_of_posDef hA) c x₀ k
  rwa [← l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA] at h

/-- **Euclidean error contraction bound** along `m = 1` CSD under Rayleigh bounds:
`‖e_k‖ ≤ √κ * (1 - 2 / (κ + 1)) ^ k * ‖e₀‖` where `κ = lamMax / lamMin`. -/
theorem norm_csdError_le_sqrt_cond_mul_pow {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hMin : 0 < lamMin) (hmM : lamMin ≤ lamMax)
    (hRay : ∀ v : EuclideanSpace ℝ ι,
      lamMin * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v) ∧
        inner ℝ v (euclideanLin A v) ≤ lamMax * ‖v‖ ^ 2)
    (c x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    ‖csdError A c 1 x₀ k‖ ≤
      Real.sqrt (lamMax / lamMin) * (1 - 2 / (lamMax / lamMin + 1)) ^ k *
        ‖csdError A c 1 x₀ 0‖ := by
  let κ : ℝ := lamMax / lamMin
  let ρ : ℝ := 1 - 2 / (κ + 1)
  have hκ : 1 ≤ κ := (one_le_div hMin).mpr hmM
  have hρ_nn : 0 ≤ ρ := one_sub_two_div_add_one_nonneg hκ
  have hobj := quadSteepestObj_csd_le_pow hA hMin hmM hRay c x₀ k
  rw [quadSteepestObj_sub_quadMinimizer_of_posDef hA,
    quadSteepestObj_sub_quadMinimizer_of_posDef hA, ← csdError_def,
    ← csdError_zero (m := 1)] at hobj
  have hlo : lamMin * ‖csdError A c 1 x₀ k‖ ^ 2 ≤
      inner ℝ (csdError A c 1 x₀ k) (euclideanLin A (csdError A c 1 x₀ k)) :=
    (hRay (csdError A c 1 x₀ k)).1
  have hhi : inner ℝ (csdError A c 1 x₀ 0) (euclideanLin A (csdError A c 1 x₀ 0)) ≤
      lamMax * ‖csdError A c 1 x₀ 0‖ ^ 2 :=
    (hRay (csdError A c 1 x₀ 0)).2
  have h2lo : (1 / 2 : ℝ) * (lamMin * ‖csdError A c 1 x₀ k‖ ^ 2) ≤
      (1 / 2 : ℝ) * inner ℝ (csdError A c 1 x₀ k) (euclideanLin A (csdError A c 1 x₀ k)) := by
    linarith
  have h2hi : (1 / 2 : ℝ) * inner ℝ (csdError A c 1 x₀ 0) (euclideanLin A (csdError A c 1 x₀ 0)) ≤
      (1 / 2 : ℝ) * (lamMax * ‖csdError A c 1 x₀ 0‖ ^ 2) := by
    linarith
  have hsq_le : lamMin * ‖csdError A c 1 x₀ k‖ ^ 2 ≤
      (ρ ^ 2) ^ k * (lamMax * ‖csdError A c 1 x₀ 0‖ ^ 2) := by
    have hcomb :=
      h2lo.trans (hobj.trans (mul_le_mul_of_nonneg_left h2hi (pow_nonneg (sq_nonneg _) k)))
    linarith
  have hnorm_sq : ‖csdError A c 1 x₀ k‖ ^ 2 ≤
      (Real.sqrt κ * ρ ^ k * ‖csdError A c 1 x₀ 0‖) ^ 2 := by
    have hdiv : ‖csdError A c 1 x₀ k‖ ^ 2 ≤ κ * (ρ ^ k) ^ 2 * ‖csdError A c 1 x₀ 0‖ ^ 2 := by
      have hdiv' := div_le_div_of_nonneg_right hsq_le hMin.le
      rw [mul_div_cancel_left₀ _ hMin.ne'] at hdiv'
      refine hdiv'.trans_eq ?_
      change ((ρ ^ 2) ^ k * (lamMax * ‖csdError A c 1 x₀ 0‖ ^ 2)) / lamMin =
        (lamMax / lamMin) * (ρ ^ k) ^ 2 * ‖csdError A c 1 x₀ 0‖ ^ 2
      rw [← pow_mul, mul_comm 2 k, pow_mul]
      ring
    refine hdiv.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
  have hrhs_nn : 0 ≤ Real.sqrt κ * ρ ^ k * ‖csdError A c 1 x₀ 0‖ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hρ_nn k)) (norm_nonneg _)
  nlinarith [norm_nonneg (csdError A c 1 x₀ k)]

/-- Intrinsic `A.l2CondNumber` **Euclidean error contraction bound** along `m = 1` CSD on
`[Nonempty ι]`. -/
theorem norm_csdError_le_sqrt_l2CondNumber_mul_pow [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    ‖csdError A c 1 x₀ k‖ ≤
      Real.sqrt A.l2CondNumber * (1 - 2 / (A.l2CondNumber + 1)) ^ k * ‖csdError A c 1 x₀ 0‖ := by
  have h := norm_csdError_le_sqrt_cond_mul_pow hA hA.minEigenvalue_pos
    hA.isHermitian.minEigenvalue_le_maxEigenvalue (rayleigh_bounds_of_posDef hA) c x₀ k
  rwa [← l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA] at h

/-- Upper bound on the Ortega–Rheinboldt root-convergence factor of `m = 1` CSD under Rayleigh
bounds: `rootConvergenceFactor (cyclicSteepestDescent A c 1 x₀) (quadMinimizer A c) ≤
ENNReal.ofReal (1 - 2 / (lamMax / lamMin + 1))`. -/
theorem rootConvergenceFactor_csd_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {lamMin lamMax : ℝ} (hMin : 0 < lamMin) (hmM : lamMin ≤ lamMax)
    (hRay : ∀ v : EuclideanSpace ℝ ι,
      lamMin * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v) ∧
        inner ℝ v (euclideanLin A v) ≤ lamMax * ‖v‖ ^ 2)
    (c x₀ : EuclideanSpace ℝ ι) :
    rootConvergenceFactor (cyclicSteepestDescent A c 1 x₀) (quadMinimizer A c) ≤
      ENNReal.ofReal (1 - 2 / (lamMax / lamMin + 1)) := by
  have hκ : 1 ≤ lamMax / lamMin := (one_le_div hMin).mpr hmM
  have hr_nn : 0 ≤ 1 - 2 / (lamMax / lamMin + 1) := one_sub_two_div_add_one_nonneg hκ
  refine rootConvergenceFactor_le_of_eventually_le_mul_pow
    (C := Real.sqrt (lamMax / lamMin) * ‖csdError A c 1 x₀ 0‖) hr_nn
    (Eventually.of_forall fun k ↦ ?_)
  rw [dist_eq_norm, ← quadError_def, ← csdError_def]
  exact (norm_csdError_le_sqrt_cond_mul_pow hA hMin hmM hRay c x₀ k).trans_eq (by ring)

/-- Intrinsic `A.l2CondNumber` upper bound on the Ortega–Rheinboldt root-convergence factor of
`m = 1` CSD on `[Nonempty ι]`. -/
theorem rootConvergenceFactor_csd_le_l2CondNumber [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c x₀ : EuclideanSpace ℝ ι) :
    rootConvergenceFactor (cyclicSteepestDescent A c 1 x₀) (quadMinimizer A c) ≤
      ENNReal.ofReal (1 - 2 / (A.l2CondNumber + 1)) := by
  have h := rootConvergenceFactor_csd_le hA hA.minEigenvalue_pos
    hA.isHermitian.minEigenvalue_le_maxEigenvalue (rayleigh_bounds_of_posDef hA) c x₀
  rwa [← l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA] at h

/-- **Global R-linear convergence of classical steepest descent (`m = 1` CSD)** to
`quadMinimizer A c` for every positive-definite matrix `A`, right-hand side `c`, and initial
point `x₀`. -/
theorem convergesRLinearlyTo_csd_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c x₀ : EuclideanSpace ℝ ι) :
    ConvergesRLinearlyTo (cyclicSteepestDescent A c 1 x₀) (quadMinimizer A c) := by
  rw [convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one]
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have heq : cyclicSteepestDescent A c 1 x₀ = fun _ ↦ quadMinimizer A c := by
      funext k
      exact Subsingleton.elim _ _
    rw [heq, rootConvergenceFactor_const]
    exact zero_lt_one
  · have hle := rootConvergenceFactor_csd_le_l2CondNumber hA c x₀
    have hlt : ENNReal.ofReal (1 - 2 / (A.l2CondNumber + 1)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        (one_sub_two_div_add_one_lt_one
          (zero_lt_one.trans_le (Matrix.one_le_l2CondNumber hA.isUnit)))
    exact lt_of_le_of_lt hle hlt

/-- **Global convergence of classical steepest descent (`m = 1` CSD)** to `quadMinimizer A c`
for every positive-definite matrix `A`, right-hand side `c`, and initial point `x₀`. -/
theorem tendsto_csd_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c x₀ : EuclideanSpace ℝ ι) :
    Tendsto (cyclicSteepestDescent A c 1 x₀) atTop (𝓝 (quadMinimizer A c)) :=
  (convergesRLinearlyTo_csd_of_posDef hA c x₀).tendsto

end MultiStepCSDConvergence

section LeastSquaresConditioning

/-! ### Least-squares conditioning and steepest-descent convergence rate -/

open scoped Matrix.Norms.L2Operator

/-- Hilbert-space gradient `A.adjoint (A x - b)` of the general linear least-squares objective
`Optimization.leastSquaresObj A b` at `x`. -/
theorem hasGradientAt_leastSquaresObj {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (A : E →L[ℝ] F) (b : F) (x : E) :
    HasGradientAt (leastSquaresObj A b) (A.adjoint (A x - b)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((hasLipschitzGrad_leastSquaresObj A b).hasFDerivAt x).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ rfl)

variable {ι : Type*} [Fintype ι]

/-- Matrix-affine linear least-squares objective `y ↦ (1 / 2) * ‖euclideanLin J y + F‖ ^ 2`
on `EuclideanSpace ℝ ι`, bridging `Optimization.leastSquaresObj` and `Optimization.quadSteepestObj`.
-/
noncomputable def quadLeastSquaresObj (J : Matrix ι ι ℝ)
    (F y : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖euclideanLin J y + F‖ ^ 2

/-- Definitional unfolding of `Optimization.quadLeastSquaresObj`. -/
theorem quadLeastSquaresObj_def (J : Matrix ι ι ℝ) (F y : EuclideanSpace ℝ ι) :
    quadLeastSquaresObj J F y = (1 / 2 : ℝ) * ‖euclideanLin J y + F‖ ^ 2 :=
  rfl

/-- Nonnegativity of `Optimization.quadLeastSquaresObj`. -/
theorem quadLeastSquaresObj_nonneg (J : Matrix ι ι ℝ) (F y : EuclideanSpace ℝ ι) :
    0 ≤ quadLeastSquaresObj J F y := by
  rw [quadLeastSquaresObj_def]
  positivity

/-- Identification of `Optimization.quadLeastSquaresObj J F y` with the general continuous-linear
least-squares objective
`Optimization.leastSquaresObj (euclideanLin J).toContinuousLinearMap (-F) y`. -/
theorem quadLeastSquaresObj_eq_leastSquaresObj (J : Matrix ι ι ℝ)
    (F y : EuclideanSpace ℝ ι) :
    quadLeastSquaresObj J F y =
      leastSquaresObj (euclideanLin J).toContinuousLinearMap (-F) y := by
  simp [quadLeastSquaresObj_def, leastSquaresObj_apply, sub_neg_eq_add]

private lemma inner_const_euclideanLin (J : Matrix ι ι ℝ) (F y : EuclideanSpace ℝ ι) :
    inner ℝ F (euclideanLin J y) = inner ℝ (euclideanLin Jᵀ F) y := by
  rw [inner_euclideanLin_right, inner_euclideanLin_left, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec]

private lemma inner_euclideanLin_self (J : Matrix ι ι ℝ) (y z : EuclideanSpace ℝ ι) :
    inner ℝ (euclideanLin J y) (euclideanLin J z) = inner ℝ y (euclideanLin (Jᵀ * J) z) := by
  have hsym : (Jᵀ * J).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [inner_const_euclideanLin, ← euclideanLin_mul_apply, inner_euclideanLin_symm hsym]

/-- Exact algebraic equivalence between `Optimization.quadLeastSquaresObj J F y` and the normal
quadratic objective `Optimization.quadSteepestObj (Jᵀ * J) (-(euclideanLin Jᵀ F)) y` up to the
constant `(1 / 2) * ‖F‖ ^ 2`. -/
theorem quadLeastSquaresObj_eq_quadSteepestObj (J : Matrix ι ι ℝ)
    (F y : EuclideanSpace ℝ ι) :
    quadLeastSquaresObj J F y =
      quadSteepestObj (Jᵀ * J) (-(euclideanLin Jᵀ F)) y + (1 / 2 : ℝ) * ‖F‖ ^ 2 := by
  have h1 : inner ℝ (euclideanLin J y) F = inner ℝ (euclideanLin Jᵀ F) y := by
    rw [real_inner_comm, inner_const_euclideanLin]
  have h2 : inner ℝ F (euclideanLin J y) = inner ℝ (euclideanLin Jᵀ F) y :=
    inner_const_euclideanLin J F y
  rw [quadLeastSquaresObj_def, quadSteepestObj_def, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, inner_euclideanLin_self,
    real_inner_self_eq_norm_sq, inner_neg_left, h1, h2]
  ring

/-- Exact algebraic equivalence between `Optimization.leastSquaresObj` for `euclideanLin J` and
`Optimization.quadSteepestObj (Jᵀ * J) (-(euclideanLin Jᵀ F))` up to `(1 / 2) * ‖F‖ ^ 2`. -/
theorem leastSquaresObj_eq_quadSteepestObj (J : Matrix ι ι ℝ)
    (F y : EuclideanSpace ℝ ι) :
    leastSquaresObj (euclideanLin J).toContinuousLinearMap (-F) y =
      quadSteepestObj (Jᵀ * J) (-(euclideanLin Jᵀ F)) y + (1 / 2 : ℝ) * ‖F‖ ^ 2 := by
  rw [← quadLeastSquaresObj_eq_leastSquaresObj]
  exact quadLeastSquaresObj_eq_quadSteepestObj J F y

/-- Normal gradient identity `quadGrad (Jᵀ * J) (-(euclideanLin Jᵀ F)) y =
euclideanLin Jᵀ (euclideanLin J y + F)`. -/
theorem quadGrad_transpose_mul_self_eq (J : Matrix ι ι ℝ) (F y : EuclideanSpace ℝ ι) :
    quadGrad (Jᵀ * J) (-(euclideanLin Jᵀ F)) y =
      euclideanLin Jᵀ (euclideanLin J y + F) := by
  rw [quadGrad_def, euclideanLin_mul_apply, map_add, sub_neg_eq_add]

/-- Hilbert-space Fréchet gradient of `Optimization.quadLeastSquaresObj J F` at `y`:
`euclideanLin Jᵀ (euclideanLin J y + F)`. -/
theorem hasGradientAt_quadLeastSquaresObj (J : Matrix ι ι ℝ) (F y : EuclideanSpace ℝ ι) :
    HasGradientAt (quadLeastSquaresObj J F)
      (euclideanLin Jᵀ (euclideanLin J y + F)) y := by
  have hadj : (euclideanLin J).toContinuousLinearMap.adjoint =
      (euclideanLin Jᵀ).toContinuousLinearMap := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x z
    exact (inner_const_euclideanLin J x z).symm
  have h := hasGradientAt_leastSquaresObj (euclideanLin J).toContinuousLinearMap (-F) y
  rw [hadj] at h
  change HasGradientAt (leastSquaresObj (euclideanLin J).toContinuousLinearMap (-F))
    (euclideanLin Jᵀ (euclideanLin J y - -F)) y at h
  rw [sub_neg_eq_add] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
    quadLeastSquaresObj_eq_leastSquaresObj J F z)

variable [DecidableEq ι]

private lemma posDef_transpose_mul_self {J : Matrix ι ι ℝ} (hJ : IsUnit J) :
    (Jᵀ * J).PosDef := by
  have hJ_inj : Function.Injective J.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hJ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    Matrix.PosDef.one.conjTranspose_mul_mul_same (B := J) hJ_inj

/-- For invertible `J : Matrix ι ι ℝ`, the unique global minimizer of the normal quadratic
objective `quadSteepestObj (Jᵀ * J) (-(euclideanLin Jᵀ F))` is `-(euclideanLin J⁻¹ F)`. -/
theorem quadMinimizer_transpose_mul_self_of_isUnit {J : Matrix ι ι ℝ} (hJ : IsUnit J)
    (F : EuclideanSpace ℝ ι) :
    quadMinimizer (Jᵀ * J) (-(euclideanLin Jᵀ F)) = -(euclideanLin J⁻¹ F) := by
  symm
  rw [← quadGrad_eq_zero_iff_of_posDef (posDef_transpose_mul_self hJ),
    quadGrad_transpose_mul_self_eq, map_neg, ← euclideanLin_mul_apply,
    Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hJ),
    euclideanLin_one, LinearMap.id_apply, neg_add_cancel, map_zero]

/-- For invertible `J : Matrix ι ι ℝ`, `quadLeastSquaresObj J F` vanishes at
`-(euclideanLin J⁻¹ F)`. -/
theorem quadLeastSquaresObj_minimizer_eq_zero {J : Matrix ι ι ℝ} (hJ : IsUnit J)
    (F : EuclideanSpace ℝ ι) :
    quadLeastSquaresObj J F (-(euclideanLin J⁻¹ F)) = 0 := by
  rw [quadLeastSquaresObj_def, map_neg, ← euclideanLin_mul_apply,
    Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hJ),
    euclideanLin_one, LinearMap.id_apply, neg_add_cancel, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- For invertible `J : Matrix ι ι ℝ`, `Optimization.leastSquaresObj` for `euclideanLin J` and `-F`
vanishes at `-(euclideanLin J⁻¹ F)`. -/
theorem leastSquaresObj_minimizer_eq_zero {J : Matrix ι ι ℝ} (hJ : IsUnit J)
    (F : EuclideanSpace ℝ ι) :
    leastSquaresObj (euclideanLin J).toContinuousLinearMap (-F) (-(euclideanLin J⁻¹ F)) = 0 := by
  rw [← quadLeastSquaresObj_eq_leastSquaresObj]
  exact quadLeastSquaresObj_minimizer_eq_zero hJ F

/-- **Least-squares exact steepest-descent contraction rate** (`quadLeastSquaresObj` form): for
square nonsingular `J : Matrix ι ι ℝ` (`hJ : IsUnit J`, `[Nonempty ι]`), exact steepest descent on
the normal equations satisfies
`quadLeastSquaresObj J F yNext - quadLeastSquaresObj J F yStar ≤`
`(1 - 2 / (J.l2CondNumber ^ 2 + 1)) ^ 2 *`
`(quadLeastSquaresObj J F y - quadLeastSquaresObj J F yStar)`
where `yStar = -(euclideanLin J⁻¹ F)` and
`yNext = steepestDescentStep y g (quadExactStepsize (Jᵀ * J) g)`
with `g = euclideanLin Jᵀ (euclideanLin J y + F)`. -/
theorem quadLeastSquaresObj_steepestDescentStep_le [Nonempty ι] {J : Matrix ι ι ℝ}
    (hJ : IsUnit J) (F y : EuclideanSpace ℝ ι) :
    let g := euclideanLin Jᵀ (euclideanLin J y + F);
    let yNext := steepestDescentStep y g (quadExactStepsize (Jᵀ * J) g);
    let yStar := -(euclideanLin J⁻¹ F);
    quadLeastSquaresObj J F yNext - quadLeastSquaresObj J F yStar ≤
      (1 - 2 / (J.l2CondNumber ^ 2 + 1)) ^ 2 *
        (quadLeastSquaresObj J F y - quadLeastSquaresObj J F yStar) := by
  intro g yNext yStar
  have hstep := quadSteepestObj_steepestDescentStep_quadExactStepsize_le_l2CondNumber
    (posDef_transpose_mul_self hJ) (-(euclideanLin Jᵀ F)) y
  rw [quadGrad_transpose_mul_self_eq, quadMinimizer_transpose_mul_self_of_isUnit hJ F,
    Matrix.l2CondNumber_transpose_mul_self] at hstep
  have h1 : quadLeastSquaresObj J F yNext - quadLeastSquaresObj J F yStar =
      quadSteepestObj (Jᵀ * J) (-(euclideanLin Jᵀ F)) yNext -
        quadSteepestObj (Jᵀ * J) (-(euclideanLin Jᵀ F)) yStar := by
    rw [quadLeastSquaresObj_eq_quadSteepestObj, quadLeastSquaresObj_eq_quadSteepestObj]
    ring
  have h2 : quadLeastSquaresObj J F y - quadLeastSquaresObj J F yStar =
      quadSteepestObj (Jᵀ * J) (-(euclideanLin Jᵀ F)) y -
        quadSteepestObj (Jᵀ * J) (-(euclideanLin Jᵀ F)) yStar := by
    rw [quadLeastSquaresObj_eq_quadSteepestObj, quadLeastSquaresObj_eq_quadSteepestObj]
    ring
  rw [h1, h2]
  exact hstep

/-- **Least-squares exact steepest-descent contraction rate** directly on
`Optimization.leastSquaresObj`. -/
theorem leastSquaresObj_steepestDescentStep_le [Nonempty ι] {J : Matrix ι ι ℝ}
    (hJ : IsUnit J) (F y : EuclideanSpace ℝ ι) :
    let g := euclideanLin Jᵀ (euclideanLin J y + F);
    let yNext := steepestDescentStep y g (quadExactStepsize (Jᵀ * J) g);
    let yStar := -(euclideanLin J⁻¹ F);
    leastSquaresObj (euclideanLin J).toContinuousLinearMap (-F) yNext -
        leastSquaresObj (euclideanLin J).toContinuousLinearMap (-F) yStar ≤
      (1 - 2 / (J.l2CondNumber ^ 2 + 1)) ^ 2 *
        (leastSquaresObj (euclideanLin J).toContinuousLinearMap (-F) y -
          leastSquaresObj (euclideanLin J).toContinuousLinearMap (-F) yStar) := by
  simpa only [← quadLeastSquaresObj_eq_leastSquaresObj] using
    quadLeastSquaresObj_steepestDescentStep_le hJ F y

end LeastSquaresConditioning

section Fin2SharpnessWitnesses

/-! ### Sharpness and non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

open scoped Matrix.Norms.L2Operator

private lemma fin2_diag_isSymm (a b : ℝ) :
    (Matrix.diagonal ![a, b]).IsSymm :=
  (Matrix.isSymm_diagonal ![a, b])

private lemma fin2_diag_minEigenvalue {a b : ℝ} (hab : a ≤ b) :
    (Matrix.isHermitian_iff_isSymm.mpr (fin2_diag_isSymm a b)).minEigenvalue = a := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  have htr : A.trace = a + b := by
    simp [A, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hdet : A.det = a * b := by
    simp [A, Matrix.det_diagonal, Fin.prod_univ_two]
  have hdisc : A.trace ^ 2 - 4 * A.det = (b - a) ^ 2 := by
    rw [htr, hdet]
    ring
  rw [Matrix.minEigenvalue_fin_two_of_isSymm (fin2_diag_isSymm a b), hdisc, htr,
    Real.sqrt_sq (sub_nonneg.mpr hab)]
  ring

private lemma fin2_diag_maxEigenvalue {a b : ℝ} (hab : a ≤ b) :
    (Matrix.isHermitian_iff_isSymm.mpr (fin2_diag_isSymm a b)).maxEigenvalue = b := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  have htr : A.trace = a + b := by
    simp [A, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hdet : A.det = a * b := by
    simp [A, Matrix.det_diagonal, Fin.prod_univ_two]
  have hdisc : A.trace ^ 2 - 4 * A.det = (b - a) ^ 2 := by
    rw [htr, hdet]
    ring
  rw [Matrix.maxEigenvalue_fin_two_of_isSymm (fin2_diag_isSymm a b), hdisc, htr,
    Real.sqrt_sq (sub_nonneg.mpr hab)]
  ring

private lemma fin2_diag_l2CondNumber {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Matrix.diagonal ![a, b]).l2CondNumber = b / a := by
  have hpd : (Matrix.diagonal ![a, b]).PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i
    · exact ha
    · exact ha.trans_le hab
  rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hpd]
  exact congrArg₂ (· / ·) (fin2_diag_maxEigenvalue hab) (fin2_diag_minEigenvalue hab)

private lemma fin2_diag_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [ha, hb]

/-- **Sharp `Fin 2` Kantorovich attainment witness**: for `A = diag(1, 3)` and `g = (1, 1)ᵀ` on
`EuclideanSpace ℝ (Fin 2)`, `A` is positive definite with extremal eigenvalues `1` and `3`,
`A.l2CondNumber = 3`, `kantorovichFactor 1 3 = 4 / 3`, and `kantorovichQuotient A g` attains the
exact upper bound `4 / 3`. -/
theorem fin2_kantorovich_sharp_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 3]
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    ∃ hA : A.PosDef,
      hA.isHermitian.minEigenvalue = 1 ∧
      hA.isHermitian.maxEigenvalue = 3 ∧
      A.l2CondNumber = 3 ∧
      kantorovichFactor 1 3 = (4 / 3 : ℝ) ∧
      g ≠ 0 ∧
      kantorovichQuotient A g = (4 / 3 : ℝ) ∧
      kantorovichQuotient A g = kantorovichFactor 1 3 := by
  intro A g
  have hA : A.PosDef := csdBenchFin2Matrix_posDef
  have hmin : hA.isHermitian.minEigenvalue = 1 := fin2_diag_minEigenvalue (by norm_num)
  have hmax : hA.isHermitian.maxEigenvalue = 3 := fin2_diag_maxEigenvalue (by norm_num)
  have hcond : A.l2CondNumber = 3 := by
    rw [fin2_diag_l2CondNumber one_pos (by norm_num), div_one]
  have hkf : kantorovichFactor 1 3 = (4 / 3 : ℝ) := by
    rw [kantorovichFactor_def]
    norm_num
  have hg_ne : g ≠ 0 := by
    intro h0
    have h00 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    norm_num [g] at h00
  have hnorm4 : ‖g‖ ^ 4 = 4 := by
    have hsq : ‖g‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [g]
    nlinarith [sq_nonneg (‖g‖ ^ 2), show ‖g‖ ^ 4 = (‖g‖ ^ 2) ^ 2 by ring]
  have hgAg : inner ℝ g (euclideanLin A g) = 4 := by
    rw [inner_euclideanLin_diagonal, Fin.sum_univ_two]
    norm_num [g]
  have hgAinvg : inner ℝ g (euclideanLin A⁻¹ g) = (4 / 3 : ℝ) := by
    have hinv : A⁻¹ = Matrix.diagonal ![(1 : ℝ), 1 / 3] := by
      simpa only [inv_one, one_div] using fin2_diag_inv one_ne_zero (by norm_num)
    rw [hinv, inner_euclideanLin_diagonal, Fin.sum_univ_two]
    norm_num [g]
  have hkq : kantorovichQuotient A g = (4 / 3 : ℝ) := by
    rw [kantorovichQuotient_def, hgAg, hgAinvg, hnorm4]
    norm_num
  exact ⟨hA, hmin, hmax, hcond, hkf, hg_ne, hkq, hkq.trans hkf.symm⟩

/-- **Sharp `Fin 2` steepest-descent Kantorovich rate witness**: along `m = 1` CSD on
`A = diag(1, 3)`, `c = 0`, and `x₀ = (1, 1/3)ᵀ`, every iterate attains exact equality in the
Kantorovich objective contraction rate `(1 - 2 / (A.l2CondNumber + 1)) ^ 2 = 1 / 4`, with exact
objective gap `(2 / 3) * (1 / 4) ^ k` and exact Ortega–Rheinboldt root factor
`1 / 2 = 1 - 2 / (A.l2CondNumber + 1)`. -/
theorem fin2_kantorovich_rate_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 3]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1 / 3]
    let x := cyclicSteepestDescent A 0 1 x₀
    let xStar := quadMinimizer A 0
    A.PosDef ∧
      xStar = 0 ∧
      A.l2CondNumber = 3 ∧
      (1 - 2 / (A.l2CondNumber + 1)) ^ 2 = (1 / 4 : ℝ) ∧
      (∀ k : ℕ,
        quadSteepestObj A 0 (x k) - quadSteepestObj A 0 xStar = (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ k ∧
        quadSteepestObj A 0 (x (k + 1)) - quadSteepestObj A 0 xStar =
          (1 - 2 / (A.l2CondNumber + 1)) ^ 2 *
            (quadSteepestObj A 0 (x k) - quadSteepestObj A 0 xStar)) ∧
      rootConvergenceFactor x xStar = ENNReal.ofReal (1 - 2 / (A.l2CondNumber + 1)) ∧
      ConvergesRLinearlyWithFactor x xStar (1 / 2) := by
  intro A x₀ x xStar
  have hA : A.PosDef := csdBenchFin2Matrix_posDef
  have hxStar : xStar = 0 := csdBenchFin2_minimizer
  have hcond : A.l2CondNumber = 3 := by
    rw [fin2_diag_l2CondNumber one_pos (by norm_num), div_one]
  have hrate : (1 - 2 / (A.l2CondNumber + 1)) ^ 2 = (1 / 4 : ℝ) := by
    rw [hcond]
    norm_num
  have hgap : ∀ k : ℕ,
      quadSteepestObj A 0 (x k) - quadSteepestObj A 0 xStar = (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ k := by
    intro k
    have hx_err : x k = csdError A 0 1 x₀ k := csdBenchFin2_iterate_eq_csdError 1 k
    have herr : csdError A 0 1 x₀ k =
        ((2 : ℝ) ^ (-(k : ℤ))) • WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ) ^ k / 3] :=
      csdBenchFin2_csdError (m := 1) le_rfl k
    rw [quadSteepestObj_sub_quadMinimizer_of_posDef hA, ← csdError_def, herr,
      map_smul, real_inner_smul_left, real_inner_smul_right, inner_euclideanLin_diagonal,
      Fin.sum_univ_two]
    have hneg1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hpow2 : ((2 : ℝ) ^ (-(k : ℤ))) * ((2 : ℝ) ^ (-(k : ℤ))) = (1 / 4 : ℝ) ^ k := by
      rw [zpow_neg, zpow_natCast, ← mul_inv, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num,
        ← inv_pow, one_div]
    calc
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(k : ℤ)) * ((2 : ℝ) ^ (-(k : ℤ)) *
          (1 * 1 ^ 2 + 3 * ((-1 : ℝ) ^ k / 3) ^ 2)))
          = (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k * (1 + 1 / 3 * ((-1 : ℝ) ^ k) ^ 2)) := by
              rw [← hpow2]
              ring
      _ = (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ k := by
              rw [hneg1]
              ring
  refine ⟨hA, hxStar, hcond, hrate, fun k ↦ ⟨hgap k, ?_⟩, ?_, ?_⟩
  · rw [hgap (k + 1), hgap k, hrate, pow_succ]
    ring
  · have hrf : rootConvergenceFactor x xStar = ENNReal.ofReal (1 / 2) :=
      csdBenchFin2_rootConvergenceFactor (m := 1) le_rfl
    rw [hrf, hcond]
    norm_num
  · exact csdBenchFin2_convergesRLinearlyWithFactor (m := 1) le_rfl

/-- **Sharp `Fin 2` least-squares steepest-descent rate witness**: for `J = diag(1, 2)`, `F = 0`,
and `y₀ = (1, 1/4)ᵀ` on `EuclideanSpace ℝ (Fin 2)`, `J` is nonsingular with `J.l2CondNumber = 2`,
`(Jᵀ * J).l2CondNumber = 4 = J.l2CondNumber ^ 2`, and one exact normal-equation steepest-descent
step attains exact equality `(1 - 2 / (J.l2CondNumber ^ 2 + 1)) ^ 2 = 9 / 25` in the
squared-condition contraction bound. -/
theorem fin2_leastSquares_rate_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 2];
    let F : EuclideanSpace ℝ (Fin 2) := 0;
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1 / 4];
    let g := euclideanLin Jᵀ (euclideanLin J y₀ + F);
    let yNext := steepestDescentStep y₀ g (quadExactStepsize (Jᵀ * J) g);
    let yStar := -(euclideanLin J⁻¹ F);
    IsUnit J ∧
      J.l2CondNumber = 2 ∧
      (Jᵀ * J).l2CondNumber = 4 ∧
      yStar = 0 ∧
      quadLeastSquaresObj J F yStar = 0 ∧
      quadLeastSquaresObj J F y₀ = (5 / 8 : ℝ) ∧
      quadLeastSquaresObj J F yNext = (9 / 40 : ℝ) ∧
      (1 - 2 / (J.l2CondNumber ^ 2 + 1)) ^ 2 = (9 / 25 : ℝ) ∧
      quadLeastSquaresObj J F yNext - quadLeastSquaresObj J F yStar =
        (1 - 2 / (J.l2CondNumber ^ 2 + 1)) ^ 2 *
          (quadLeastSquaresObj J F y₀ - quadLeastSquaresObj J F yStar) := by
  intro J F y₀ g yNext yStar
  have hJ_unit : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).mpr (by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num [J])
  have hcondJ : J.l2CondNumber = 2 := by
    rw [fin2_diag_l2CondNumber one_pos (by norm_num), div_one]
  have hcondGram : (Jᵀ * J).l2CondNumber = 4 := by
    rw [Matrix.l2CondNumber_transpose_mul_self, hcondJ]
    norm_num
  have hyStar : yStar = 0 := by simp [yStar, F]
  have hobj_star : quadLeastSquaresObj J F yStar = 0 :=
    quadLeastSquaresObj_minimizer_eq_zero hJ_unit F
  have hobj_0 : quadLeastSquaresObj J F y₀ = (5 / 8 : ℝ) := by
    rw [quadLeastSquaresObj_def, add_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1 / 2 : ℝ) *
        (((euclideanLin J y₀).ofLp 0) ^ 2 + ((euclideanLin J y₀).ofLp 1) ^ 2) = 5 / 8
    rw [euclideanLin_diagonal, euclideanLin_diagonal]
    norm_num [y₀]
  have hg_eq : g = WithLp.toLp 2 ![(1 : ℝ), 1] := by
    apply WithLp.ofLp_injective 2
    ext i
    have hJT : Jᵀ = Matrix.diagonal ![(1 : ℝ), 2] := Matrix.diagonal_transpose _
    fin_cases i
    · change (euclideanLin Jᵀ (euclideanLin J y₀ + 0)).ofLp 0 = 1
      rw [add_zero, hJT, euclideanLin_diagonal, euclideanLin_diagonal]
      norm_num [y₀]
    · change (euclideanLin Jᵀ (euclideanLin J y₀ + 0)).ofLp 1 = 1
      rw [add_zero, hJT, euclideanLin_diagonal, euclideanLin_diagonal]
      norm_num [y₀]
  have hJJ : Jᵀ * J = Matrix.diagonal ![(1 : ℝ), 4] := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have halpha : quadExactStepsize (Jᵀ * J) g = (2 / 5 : ℝ) := by
    have hg_ne : g ≠ 0 := by
      intro h0
      have h00 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
      rw [hg_eq] at h00
      norm_num at h00
    rw [quadExactStepsize_of_ne_zero _ hg_ne, hJJ, hg_eq, real_inner_self_eq_norm_sq,
      EuclideanSpace.real_norm_sq_eq, inner_euclideanLin_diagonal, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num
  have hobj_next : quadLeastSquaresObj J F yNext = (9 / 40 : ℝ) := by
    rw [quadLeastSquaresObj_def, add_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1 / 2 : ℝ) *
        (((euclideanLin J yNext).ofLp 0) ^ 2 + ((euclideanLin J yNext).ofLp 1) ^ 2) = 9 / 40
    rw [euclideanLin_diagonal, euclideanLin_diagonal]
    dsimp only [yNext, steepestDescentStep_def]
    rw [halpha, hg_eq]
    norm_num [y₀]
  have hrate : (1 - 2 / (J.l2CondNumber ^ 2 + 1)) ^ 2 = (9 / 25 : ℝ) := by
    rw [hcondJ]
    norm_num
  refine ⟨hJ_unit, hcondJ, hcondGram, hyStar, hobj_star, hobj_0, hobj_next, hrate, ?_⟩
  rw [hobj_next, hobj_star, hobj_0, hrate]
  norm_num

end Fin2SharpnessWitnesses

end Optimization
