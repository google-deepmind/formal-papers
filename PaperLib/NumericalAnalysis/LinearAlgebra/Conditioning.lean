module

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.L2OpNorm

import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear System Conditioning, Forward Sensitivity, and Rigal–Gaches Normwise Backward Error

For linear systems $A x = b$ over `RCLike` fields (`ℝ` and `ℂ`), this module develops Euclidean
residuals, Rigal–Gaches normwise backward error, two-sided conditioning sandwiches, forward
perturbation sensitivity, rank-at-most-one backward error attainment, singular-value formulas for
$\kappa_2(A)$, and Frobenius–spectral rank bounds.

## Main declarations

- `Matrix.linearResidual`, `Matrix.normwiseBackwardError`, `Matrix.rigalGachesDeltaA`,
  `Matrix.rigalGachesDeltaB`.
- `Matrix.norm_linearResidual_mul_norm_le_l2CondNumber_mul`,
  `Matrix.norm_sub_mul_norm_le_l2CondNumber_mul_norm_linearResidual`,
  `Matrix.div_norm_sub_sandwich_l2CondNumber`, `Matrix.residual_conditioning_sharp_fin_two`.
- `Matrix.existsUnique_add_perturbation_and_norm_le`,
  `Matrix.norm_perturbation_le_of_add_toEuclideanLin_eq`,
  `Matrix.div_norm_perturbation_le_l2CondNumber`.
- `Matrix.normwiseBackwardError_le_of_add_toEuclideanLin_eq`,
  `Matrix.rigalGachesDeltaA_DeltaB_spec`,
  `Matrix.exists_rank_le_one_add_toEuclideanLin_eq_and_norm_eq`,
  `Matrix.isLeast_normwiseBackwardError`.
- `Matrix.opNorm_toEuclideanLin_le_frobenius_norm`,
  `Matrix.frobenius_norm_le_sqrt_rank_mul_opNorm_toEuclideanLin`,
  `Matrix.frobenius_norm_sandwich_opNorm_toEuclideanCLM`,
  `Matrix.l2_opNorm_and_l2CondNumber_eq_singularValues`.

## References

* Sridhar Chellappa, Lihong Feng, Valentin de la Rubia, Peter Benner, *Inf-Sup-Constant-Free
  State Error Estimator for Model Order Reduction of Parametric Systems in Electromagnetics*,
  arXiv:2104.12802 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Linear system residual and Rigal–Gaches normwise backward error -/

section LinearResidualAlgebraic
variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The Euclidean linear system residual $r(A, b, x) = b - A x \in \ell^2(m, \mathbb{K})$ of an
approximate solution `x : EuclideanSpace 𝕜 n` to $A x = b$. -/
noncomputable def linearResidual (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 m :=
  b - A.toEuclideanLin x

/-- Definitional expansion of `Matrix.linearResidual`. -/
theorem linearResidual_def (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    A.linearResidual b x = b - A.toEuclideanLin x := by rfl

/-- Underlying coordinate function of `Matrix.linearResidual`. -/
@[simp, grind =] theorem ofLp_linearResidual (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) : (A.linearResidual b x).ofLp = b.ofLp - A *ᵥ x.ofLp := by rfl

/-- Coordinatewise entry formula for `Matrix.linearResidual`. -/
@[simp, grind =] theorem linearResidual_apply (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) (i : m) :
    (A.linearResidual b x).ofLp i = b.ofLp i - (A *ᵥ x.ofLp) i := by rfl

/-- Action of `Matrix.linearResidual` on vectors constructed via `WithLp.toLp 2`. -/
@[simp, grind =] theorem linearResidual_toLp (A : Matrix m n 𝕜) (b : m → 𝕜) (x : n → 𝕜) :
    A.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 x) = WithLp.toLp 2 (b - A *ᵥ x) := by rfl

/-- The linear residual at `x = 0` equals the right-hand side `b`. -/
@[simp, grind =] theorem linearResidual_zero_right (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    A.linearResidual b 0 = b := by simp [linearResidual_def]

/-- The linear residual of the zero matrix equals the right-hand side `b`. -/
@[simp, grind =] theorem linearResidual_zero_matrix (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) : (0 : Matrix m n 𝕜).linearResidual b x = b := by
  simp [linearResidual_def]

/-- The linear residual of an exact solution `b = A.toEuclideanLin x` vanishes. -/
@[simp, grind =] theorem linearResidual_self (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    A.linearResidual (A.toEuclideanLin x) x = 0 := by rw [linearResidual_def, sub_self]

/-- The linear residual `A.linearResidual b x` vanishes if and only if `A.toEuclideanLin x = b`. -/
@[simp, grind =] theorem linearResidual_eq_zero_iff {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} : A.linearResidual b x = 0 ↔ A.toEuclideanLin x = b := by
  rw [linearResidual_def, sub_eq_zero, eq_comm]

/-- When `A.toEuclideanLin x = b`, the residual of `x_hat` equals `A.toEuclideanLin (x - x_hat)`. -/
theorem linearResidual_sub_of_toEuclideanLin_eq {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} (hx : A.toEuclideanLin x = b) (x_hat : EuclideanSpace 𝕜 n) :
    A.linearResidual b x_hat = A.toEuclideanLin (x - x_hat) := by
  rw [linearResidual_def, ← hx, map_sub]

end LinearResidualAlgebraic

section NormwiseBackwardError
variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The Rigal–Gaches normwise backward error
$\eta_{\alpha, \beta}(A, b, x) = \|b - A x\|_2 / (\alpha \|x\|_2 + \beta)$ when
$\alpha \|x\|_2 + \beta > 0$, and $0$ otherwise. -/
noncomputable def normwiseBackwardError (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) (α β : ℝ) : ℝ :=
  if 0 < α * ‖x‖ + β then ‖b - A.toEuclideanLin x‖ / (α * ‖x‖ + β) else 0

/-- Definitional expansion of `Matrix.normwiseBackwardError`. -/
theorem normwiseBackwardError_def (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) (α β : ℝ) :
    A.normwiseBackwardError b x α β =
      if 0 < α * ‖x‖ + β then ‖b - A.toEuclideanLin x‖ / (α * ‖x‖ + β) else 0 := by rfl

/-- On `0 < α * ‖x‖ + β`, `normwiseBackwardError` equals `‖b - A x‖ / (α * ‖x‖ + β)`. -/
theorem normwiseBackwardError_of_pos (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) {α β : ℝ} (hpos : 0 < α * ‖x‖ + β) :
    A.normwiseBackwardError b x α β = ‖b - A.toEuclideanLin x‖ / (α * ‖x‖ + β) := by
  rw [normwiseBackwardError_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hpos)]

/-- Outside `0 < α * ‖x‖ + β`, `Matrix.normwiseBackwardError` evaluates to `0`. -/
theorem normwiseBackwardError_of_not_pos (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) {α β : ℝ} (h : ¬ 0 < α * ‖x‖ + β) :
    A.normwiseBackwardError b x α β = 0 := by
  rw [normwiseBackwardError_def, ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)]

/-- With zero weights `α = 0` and `β = 0`, `Matrix.normwiseBackwardError` evaluates to `0`. -/
@[simp, grind =] theorem normwiseBackwardError_zero_weights (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) : A.normwiseBackwardError b x 0 0 = 0 := by
  simp [normwiseBackwardError_def]

/-- The normwise backward error of an exact solution `b = A.toEuclideanLin x` vanishes. -/
@[simp, grind =] theorem normwiseBackwardError_self (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n)
    (α β : ℝ) : A.normwiseBackwardError (A.toEuclideanLin x) x α β = 0 := by
  simp [normwiseBackwardError_def]

/-- `Matrix.normwiseBackwardError` is unconditionally nonnegative for all real weights `α, β`. -/
theorem normwiseBackwardError_nonneg (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) (α β : ℝ) : 0 ≤ A.normwiseBackwardError b x α β := by
  rw [normwiseBackwardError_def]
  split_ifs with hpos
  · exact div_nonneg (norm_nonneg _) hpos.le
  · exact le_rfl

/-- Under `0 < α * ‖x‖ + β`, the normwise backward error vanishes if and only if `A x = b`. -/
theorem normwiseBackwardError_eq_zero_iff_of_pos {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} {α β : ℝ} (hpos : 0 < α * ‖x‖ + β) :
    A.normwiseBackwardError b x α β = 0 ↔ A.toEuclideanLin x = b := by
  rw [A.normwiseBackwardError_of_pos b x hpos, div_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]
  exact ⟨fun h ↦ h.resolve_right hpos.ne', Or.inl⟩

/-- Non-vacuity and separation witness on `EuclideanSpace 𝕜 (Fin 2)` for `normwiseBackwardError`. -/
theorem exists_normwiseBackwardError_eq_zero_and_pos :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    let b : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
    (∃ x : EuclideanSpace 𝕜 (Fin 2), x ≠ 0 ∧ A.normwiseBackwardError b x 1 1 = 0) ∧
      (∃ y : EuclideanSpace 𝕜 (Fin 2), y ≠ 0 ∧ 0 < A.normwiseBackwardError b y 1 1) := by
  dsimp only
  let b : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    simpa [b] using congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    simpa [y] using congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 1
  have h1_id (v : EuclideanSpace 𝕜 (Fin 2)) :
      (1 : Matrix (Fin 2) (Fin 2) 𝕜).toEuclideanLin v = v := WithLp.ofLp_injective 2 (by simp)
  refine ⟨⟨b, hb_ne, ?_⟩, ⟨y, hy_ne, ?_⟩⟩
  · exact ((1 : Matrix (Fin 2) (Fin 2) 𝕜).normwiseBackwardError_eq_zero_iff_of_pos
      (by linarith [norm_nonneg b])).mpr (h1_id b)
  · have hpos_y : 0 < 1 * ‖y‖ + 1 := by linarith [norm_nonneg y]
    rw [(1 : Matrix (Fin 2) (Fin 2) 𝕜).normwiseBackwardError_of_pos b y hpos_y, h1_id y]
    have hby_ne : b - y ≠ 0 := fun h0 ↦ by
      simpa [b, y] using congr_fun (congr_arg (WithLp.ofLp (p := 2)) (sub_eq_zero.mp h0)) 0
    exact div_pos (norm_pos_iff.mpr hby_ne) hpos_y

end NormwiseBackwardError

/-! ### Two-sided residual–error conditioning sandwich -/

section ResidualConditioning
open scoped Matrix.Norms.L2Operator InnerProductSpace

section GeneralRCLike
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma norm_toEuclideanLin_le_l2_opNorm_mul {m' : Type*} [Fintype m']
    (M : Matrix m' n 𝕜) (v : EuclideanSpace 𝕜 n) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v.ofLp

private lemma inv_toEuclideanLin_toEuclideanLin_eq_self {A : Matrix n n 𝕜} (hA : IsUnit A)
    (v : EuclideanSpace 𝕜 n) : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change A⁻¹ *ᵥ (A *ᵥ v.ofLp) = v.ofLp
  rw [mulVec_mulVec, nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

/-- **Cleared-denominator residual upper bound**: for nonsingular `A : Matrix n n 𝕜` and all
`x, x_hat`, `‖A.linearResidual (A x) x_hat‖ * ‖x‖ ≤ A.l2CondNumber * ‖x - x_hat‖ * ‖A x‖`. -/
theorem norm_linearResidual_mul_norm_le_l2CondNumber_mul {A : Matrix n n 𝕜} (hA : IsUnit A)
    (x x_hat : EuclideanSpace 𝕜 n) :
    ‖A.linearResidual (A.toEuclideanLin x) x_hat‖ * ‖x‖ ≤
      A.l2CondNumber * ‖x - x_hat‖ * ‖A.toEuclideanLin x‖ := by
  have h1 := norm_toEuclideanLin_le_l2_opNorm_mul A (x - x_hat)
  have h2 : ‖x‖ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin x‖ := by
    conv_lhs => rw [← inv_toEuclideanLin_toEuclideanLin_eq_self hA x]
    exact norm_toEuclideanLin_le_l2_opNorm_mul A⁻¹ (A.toEuclideanLin x)
  rw [A.linearResidual_sub_of_toEuclideanLin_eq rfl x_hat, A.l2CondNumber_def]
  exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Cleared-denominator forward-error upper bound**: for nonsingular `A : Matrix n n 𝕜` and all
`x, x_hat`, `‖x - x_hat‖ * ‖A x‖ ≤ A.l2CondNumber * ‖A.linearResidual (A x) x_hat‖ * ‖x‖`. -/
theorem norm_sub_mul_norm_le_l2CondNumber_mul_norm_linearResidual {A : Matrix n n 𝕜}
    (hA : IsUnit A) (x x_hat : EuclideanSpace 𝕜 n) :
    ‖x - x_hat‖ * ‖A.toEuclideanLin x‖ ≤
      A.l2CondNumber * ‖A.linearResidual (A.toEuclideanLin x) x_hat‖ * ‖x‖ := by
  have h1 : ‖x - x_hat‖ ≤ ‖A⁻¹‖ * ‖A.linearResidual (A.toEuclideanLin x) x_hat‖ := by
    conv_lhs => rw [← inv_toEuclideanLin_toEuclideanLin_eq_self hA (x - x_hat),
      ← A.linearResidual_sub_of_toEuclideanLin_eq rfl x_hat]
    exact norm_toEuclideanLin_le_l2_opNorm_mul A⁻¹ _
  have h2 := norm_toEuclideanLin_le_l2_opNorm_mul A x
  rw [A.l2CondNumber_def]
  exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Two-sided relative residual–error conditioning sandwich**: on `[Nonempty n]`, if `IsUnit A`
and `A.toEuclideanLin x = b ≠ 0`, then `(A.l2CondNumber)⁻¹ * (‖b - A x_hat‖ / ‖b‖) ≤
‖x - x_hat‖ / ‖x‖ ≤ A.l2CondNumber * (‖b - A x_hat‖ / ‖b‖)` for every `x_hat`. -/
theorem div_norm_sub_sandwich_l2CondNumber [Nonempty n] {A : Matrix n n 𝕜} (hA : IsUnit A)
    {x b : EuclideanSpace 𝕜 n} (hAx : A.toEuclideanLin x = b) (hb : b ≠ 0)
    (x_hat : EuclideanSpace 𝕜 n) :
    (A.l2CondNumber)⁻¹ * (‖b - A.toEuclideanLin x_hat‖ / ‖b‖) ≤ ‖x - x_hat‖ / ‖x‖ ∧
      ‖x - x_hat‖ / ‖x‖ ≤ A.l2CondNumber * (‖b - A.toEuclideanLin x_hat‖ / ‖b‖) := by
  subst hAx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ hb (by rw [hx0, map_zero])
  have hb_pos : 0 < ‖A.toEuclideanLin x‖ := norm_pos_iff.mpr hb
  have hcond_pos : 0 < A.l2CondNumber := zero_lt_one.trans_le (one_le_l2CondNumber hA)
  have hlow := norm_linearResidual_mul_norm_le_l2CondNumber_mul hA x x_hat
  have hhigh := norm_sub_mul_norm_le_l2CondNumber_mul_norm_linearResidual hA x x_hat
  rw [linearResidual_def] at hlow hhigh
  refine ⟨?_, ?_⟩
  · rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (mul_pos hb_pos hcond_pos) hx_pos]; linarith
  · rw [mul_div_assoc', le_div_iff₀ hb_pos, div_mul_eq_mul_div, div_le_iff₀ hx_pos]; linarith

end GeneralRCLike

/-- **Sharpness of the two-sided conditioning sandwich on `Fin 2` over `ℝ`**: for `1 < σ`,
`A = diagonal ![σ, 1]` has `A.l2CondNumber = σ` and admits nonzero pairs `(x, x_hat₁)` and
`(x', x_hat₂)` with nonzero right-hand sides and nonzero errors attaining both bounds. -/
theorem residual_conditioning_sharp_fin_two {σ : ℝ} (hσ : 1 < σ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![σ, 1]
    IsUnit A ∧ A.l2CondNumber = σ ∧
      (∃ x x_hat₁ : EuclideanSpace ℝ (Fin 2),
        x ≠ 0 ∧ x_hat₁ ≠ 0 ∧ A.toEuclideanLin x ≠ 0 ∧ x ≠ x_hat₁ ∧
          ‖x - x_hat₁‖ / ‖x‖ = A.l2CondNumber *
            (‖A.toEuclideanLin x - A.toEuclideanLin x_hat₁‖ / ‖A.toEuclideanLin x‖)) ∧
      (∃ x' x_hat₂ : EuclideanSpace ℝ (Fin 2),
        x' ≠ 0 ∧ x_hat₂ ≠ 0 ∧ A.toEuclideanLin x' ≠ 0 ∧ x' ≠ x_hat₂ ∧
          ‖x' - x_hat₂‖ / ‖x'‖ = (A.l2CondNumber)⁻¹ *
            (‖A.toEuclideanLin x' - A.toEuclideanLin x_hat₂‖ / ‖A.toEuclideanLin x'‖)) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![σ, 1]
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hdetA : A.det = σ := by simp [A, det_diagonal, Fin.prod_univ_two]
  have hunitA : IsUnit A := A.isUnit_iff_isUnit_det.mpr (hdetA ▸ hσ_pos.ne'.isUnit)
  have hAinv : A⁻¹ = diagonal ![σ⁻¹, 1] := Matrix.inv_eq_right_inv <| by
    rw [show A = diagonal ![σ, 1] from rfl, diagonal_mul_diagonal]
    have hmul : (fun i : Fin 2 ↦ (![σ, 1] i) * (![σ⁻¹, 1] i)) = 1 := by
      funext i; fin_cases i <;> simp [mul_inv_cancel₀ hσ_pos.ne']
    rw [hmul]; rfl
  have hnormA : ‖A‖ = σ := by
    rw [show A = diagonal ![σ, 1] from rfl, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hσ_pos.le).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos hσ_pos, hσ.le]
    · simpa [Real.norm_eq_abs, abs_of_pos hσ_pos] using norm_le_pi_norm ![σ, 1] 0
  have hnormAinv : ‖A⁻¹‖ = 1 := by
    rw [hAinv, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm ![σ⁻¹, 1] 1)
    fin_cases i
    · change ‖σ⁻¹‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ_pos)]
      exact inv_le_one_of_one_le₀ hσ.le
    · simp
  have hcond : A.l2CondNumber = σ := by rw [A.l2CondNumber_def, hnormA, hnormAinv, mul_one]
  have norm_vec2 (a b : ℝ) : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hsub_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
      (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![a₂, b₂] =
        WithLp.toLp 2 ![a₁ - a₂, b₁ - b₂] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
  have hdiag_act (a b : ℝ) : A.toEuclideanLin (WithLp.toLp 2 ![a, b]) =
      WithLp.toLp 2 ![σ * a, b] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, toLpLin_apply, mulVec_diagonal]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hnorm_x : ‖x‖ = 1 := by rw [norm_vec2]; norm_num
  have hnorm_xhat : ‖x_hat‖ = Real.sqrt 2 := by rw [norm_vec2]; norm_num
  have hnorm_x' : ‖x'‖ = 1 := by rw [norm_vec2]; norm_num
  have hnorm_Ax : ‖A.toEuclideanLin x‖ = σ := by
    rw [hdiag_act, mul_one, norm_vec2]; simp [Real.sqrt_sq hσ_pos.le]
  have hnorm_Ax' : ‖A.toEuclideanLin x'‖ = 1 := by rw [hdiag_act, mul_zero, norm_vec2]; norm_num
  have hnorm_err1 : ‖x - x_hat‖ = 1 := by
    rw [show x - x_hat = WithLp.toLp 2 ![0, -1] by simpa using hsub_vec2 1 0 1 1, norm_vec2]
    norm_num
  have hnorm_res1 : ‖A.toEuclideanLin x - A.toEuclideanLin x_hat‖ = 1 := by
    rw [hdiag_act, hdiag_act, hsub_vec2, sub_self, zero_sub, norm_vec2]; norm_num
  have hnorm_err2 : ‖x' - x_hat‖ = 1 := by
    rw [show x' - x_hat = WithLp.toLp 2 ![-1, 0] by simpa using hsub_vec2 0 1 1 1, norm_vec2]
    norm_num
  have hnorm_res2 : ‖A.toEuclideanLin x' - A.toEuclideanLin x_hat‖ = σ := by
    rw [hdiag_act, hdiag_act, mul_zero, mul_one, hsub_vec2, zero_sub, sub_self, norm_vec2]
    simp [Real.sqrt_sq hσ_pos.le]
  have hxhat_ne : x_hat ≠ 0 := norm_ne_zero_iff.mp (by
    rw [hnorm_xhat]; exact (Real.sqrt_pos.mpr (by norm_num)).ne')
  refine ⟨hunitA, hcond,
    ⟨x, x_hat, norm_ne_zero_iff.mp (by rw [hnorm_x]; norm_num), hxhat_ne,
      norm_ne_zero_iff.mp (hnorm_Ax.trans_ne hσ_pos.ne'),
      sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hnorm_err1]; norm_num)), ?_⟩,
    ⟨x', x_hat, norm_ne_zero_iff.mp (by rw [hnorm_x']; norm_num), hxhat_ne,
      norm_ne_zero_iff.mp (by rw [hnorm_Ax']; norm_num),
      sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hnorm_err2]; norm_num)), ?_⟩⟩
  · rw [hnorm_err1, hnorm_x, hcond, hnorm_res1, hnorm_Ax]
    have hne : σ ≠ 0 := hσ_pos.ne'
    field_simp
  · rw [hnorm_err2, hnorm_x', hcond, hnorm_res2, hnorm_Ax', div_one, div_one,
      inv_mul_cancel₀ hσ_pos.ne']

end ResidualConditioning

/-! ### Perturbed linear system forward sensitivity bound -/

section LinearSystemPerturbation
open scoped Matrix.Norms.L2Operator InnerProductSpace
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Nonsingularity of `A + ΔA` when `IsUnit A` and `‖A⁻¹‖ * ‖ΔA‖ < 1`. -/
theorem isUnit_add_of_l2_opNorm_inv_mul_lt_one {A ΔA : Matrix n n 𝕜} (hA : IsUnit A)
    (hΔA : ‖A⁻¹‖ * ‖ΔA‖ < 1) : IsUnit (A + ΔA) :=
  (isUnit_add_and_l2_opNorm_inv_le hA hΔA).1

/-- **Absolute forward sensitivity bound for a perturbed linear system**: if `IsUnit A`,
`‖A⁻¹‖ * ‖ΔA‖ < 1`, `A.toEuclideanLin x = b`, and `(A + ΔA).toEuclideanLin (x + Δx) = b + Δb`,
then `‖Δx‖ ≤ (‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖ΔA‖)) * (‖Δb‖ + ‖ΔA‖ * ‖x‖)`. -/
theorem norm_perturbation_le_of_add_toEuclideanLin_eq {A ΔA : Matrix n n 𝕜} (hA : IsUnit A)
    (hΔA : ‖A⁻¹‖ * ‖ΔA‖ < 1) {x b Δx Δb : EuclideanSpace 𝕜 n} (hAx : A.toEuclideanLin x = b)
    (hpert : (A + ΔA).toEuclideanLin (x + Δx) = b + Δb) :
    ‖Δx‖ ≤ (‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖ΔA‖)) * (‖Δb‖ + ‖ΔA‖ * ‖x‖) := by
  obtain ⟨hunit_add, hinv_le⟩ := isUnit_add_and_l2_opNorm_inv_le hA hΔA
  have hlin : (A + ΔA).toEuclideanLin Δx = Δb - ΔA.toEuclideanLin x := by
    have hAx1 : (A + ΔA).toEuclideanLin x = b + ΔA.toEuclideanLin x := by
      rw [map_add, LinearMap.add_apply, hAx]
    have hexp : b + ΔA.toEuclideanLin x + (A + ΔA).toEuclideanLin Δx = b + Δb := by
      rw [← hAx1, ← map_add, hpert]
    exact eq_sub_of_add_eq' (by linear_combination (norm := abel) hexp)
  have h1 : ‖Δx‖ ≤ ‖(A + ΔA)⁻¹‖ * ‖Δb - ΔA.toEuclideanLin x‖ := by
    conv_lhs => rw [← inv_toEuclideanLin_toEuclideanLin_eq_self hunit_add Δx, hlin]
    exact norm_toEuclideanLin_le_l2_opNorm_mul (A + ΔA)⁻¹ _
  have h2 : ‖Δb - ΔA.toEuclideanLin x‖ ≤ ‖Δb‖ + ‖ΔA‖ * ‖x‖ :=
    (norm_sub_le _ _).trans (add_le_add (le_rfl) (norm_toEuclideanLin_le_l2_opNorm_mul ΔA x))
  exact h1.trans (mul_le_mul hinv_le h2 (norm_nonneg _)
    (div_nonneg (norm_nonneg _) (sub_pos.mpr hΔA).le))

/-- **Existence, uniqueness, and absolute sensitivity of a perturbed linear system**: if `IsUnit A`,
`‖A⁻¹‖ * ‖ΔA‖ < 1`, and `A.toEuclideanLin x = b`, then `IsUnit (A + ΔA)` and a unique `Δx` solves
`(A + ΔA) (x + Δx) = b + Δb` with the absolute forward sensitivity bound. -/
theorem existsUnique_add_perturbation_and_norm_le {A ΔA : Matrix n n 𝕜} (hA : IsUnit A)
    (hΔA : ‖A⁻¹‖ * ‖ΔA‖ < 1) {x b : EuclideanSpace 𝕜 n} (hAx : A.toEuclideanLin x = b)
    (Δb : EuclideanSpace 𝕜 n) :
    IsUnit (A + ΔA) ∧ ∃! Δx : EuclideanSpace 𝕜 n,
      (A + ΔA).toEuclideanLin (x + Δx) = b + Δb ∧
        ‖Δx‖ ≤ (‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖ΔA‖)) * (‖Δb‖ + ‖ΔA‖ * ‖x‖) := by
  have hunit : IsUnit (A + ΔA) := isUnit_add_of_l2_opNorm_inv_mul_lt_one hA hΔA
  have hdet : IsUnit (A + ΔA).det := (A + ΔA).isUnit_iff_isUnit_det.mp hunit
  let Δx₀ : EuclideanSpace 𝕜 n := (A + ΔA)⁻¹.toEuclideanLin (Δb - ΔA.toEuclideanLin x)
  have hsol₀ : (A + ΔA).toEuclideanLin (x + Δx₀) = b + Δb := by
    have hmul : (A + ΔA).toEuclideanLin Δx₀ = Δb - ΔA.toEuclideanLin x := by
      apply WithLp.ofLp_injective 2
      change (A + ΔA) *ᵥ ((A + ΔA)⁻¹ *ᵥ (Δb - ΔA.toEuclideanLin x).ofLp) = _
      rw [mulVec_mulVec, mul_nonsing_inv (A + ΔA) hdet, one_mulVec]
    rw [map_add, hmul, map_add, LinearMap.add_apply, hAx]
    abel
  refine ⟨hunit, Δx₀, ⟨hsol₀, norm_perturbation_le_of_add_toEuclideanLin_eq hA hΔA hAx hsol₀⟩, ?_⟩
  rintro Δx ⟨hsol, -⟩
  have hinj : x + Δx = x + Δx₀ := by
    rw [← inv_toEuclideanLin_toEuclideanLin_eq_self hunit (x + Δx), hsol, ← hsol₀,
      inv_toEuclideanLin_toEuclideanLin_eq_self hunit]
  exact add_left_cancel hinj

private lemma l2_opNorm_pos_and_inv_mul_lt_one [Nonempty n] {A ΔA : Matrix n n 𝕜} (hA : IsUnit A)
    (hcond_lt : A.l2CondNumber * ‖ΔA‖ < ‖A‖) :
    0 < ‖A‖ ∧ A.l2CondNumber * (‖ΔA‖ / ‖A‖) = ‖A⁻¹‖ * ‖ΔA‖ ∧ ‖A⁻¹‖ * ‖ΔA‖ < 1 := by
  have h1le : 1 ≤ ‖A‖ * ‖A⁻¹‖ := A.l2CondNumber_def ▸ one_le_l2CondNumber hA
  have hA_pos : 0 < ‖A‖ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg A), zero_mul] at h1le; linarith
  have hratio : A.l2CondNumber * (‖ΔA‖ / ‖A‖) = ‖A⁻¹‖ * ‖ΔA‖ := by
    rw [A.l2CondNumber_def]; have hne : ‖A‖ ≠ 0 := hA_pos.ne'; field_simp
  refine ⟨hA_pos, hratio, ?_⟩
  rwa [← hratio, mul_div_assoc', div_lt_one hA_pos]

/-- **Relative forward sensitivity bound in terms of `l2CondNumber`**: on `[Nonempty n]`, if
`IsUnit A`, `A x = b ≠ 0`, `A.l2CondNumber * ‖ΔA‖ < ‖A‖`, and `(A + ΔA) (x + Δx) = b + Δb`, then
`0 < 1 - A.l2CondNumber * (‖ΔA‖ / ‖A‖)` and the relative sensitivity bound holds. -/
theorem div_norm_perturbation_le_l2CondNumber [Nonempty n] {A ΔA : Matrix n n 𝕜} (hA : IsUnit A)
    {x b Δx Δb : EuclideanSpace 𝕜 n} (hAx : A.toEuclideanLin x = b) (hb : b ≠ 0)
    (hcond_lt : A.l2CondNumber * ‖ΔA‖ < ‖A‖)
    (hpert : (A + ΔA).toEuclideanLin (x + Δx) = b + Δb) :
    0 < 1 - A.l2CondNumber * (‖ΔA‖ / ‖A‖) ∧
      ‖Δx‖ / ‖x‖ ≤ (A.l2CondNumber / (1 - A.l2CondNumber * (‖ΔA‖ / ‖A‖))) *
        (‖ΔA‖ / ‖A‖ + ‖Δb‖ / ‖b‖) := by
  obtain ⟨hA_pos, hratio_eq, hprod_lt⟩ := l2_opNorm_pos_and_inv_mul_lt_one hA hcond_lt
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ hb (by rw [← hAx, hx0, map_zero])
  have hden_pos : 0 < 1 - A.l2CondNumber * (‖ΔA‖ / ‖A‖) := hratio_eq ▸ sub_pos.mpr hprod_lt
  have habs := norm_perturbation_le_of_add_toEuclideanLin_eq hA hprod_lt hAx hpert
  have hb_le : ‖b‖ ≤ ‖A‖ * ‖x‖ := hAx ▸ norm_toEuclideanLin_le_l2_opNorm_mul A x
  refine ⟨hden_pos, ?_⟩
  have hdiv_x : ‖Δx‖ / ‖x‖ ≤ (A.l2CondNumber / (1 - A.l2CondNumber * (‖ΔA‖ / ‖A‖))) *
      (‖ΔA‖ / ‖A‖ + ‖Δb‖ / (‖A‖ * ‖x‖)) := by
    refine (div_le_div_of_nonneg_right habs hx_pos.le).trans_eq ?_
    rw [hratio_eq, A.l2CondNumber_def]
    have hA_ne : ‖A‖ ≠ 0 := hA_pos.ne'
    have hx_ne' : ‖x‖ ≠ 0 := hx_pos.ne'
    have hden_ne : 1 - ‖A⁻¹‖ * ‖ΔA‖ ≠ 0 := (sub_pos.mpr hprod_lt).ne'
    field_simp; ring
  exact hdiv_x.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_rfl) (div_le_div_of_nonneg_left (norm_nonneg Δb) (norm_pos_iff.mpr hb) hb_le))
    (div_nonneg A.l2CondNumber_nonneg hden_pos.le))

/-- Combined existence, uniqueness, and relative sensitivity bound for perturbed linear systems
when `b = A x ≠ 0` and `A.l2CondNumber * ‖ΔA‖ < ‖A‖`. -/
theorem existsUnique_add_perturbation_and_div_norm_le_l2CondNumber [Nonempty n]
    {A ΔA : Matrix n n 𝕜} (hA : IsUnit A) {x b : EuclideanSpace 𝕜 n} (hAx : A.toEuclideanLin x = b)
    (hb : b ≠ 0) (hcond_lt : A.l2CondNumber * ‖ΔA‖ < ‖A‖) (Δb : EuclideanSpace 𝕜 n) :
    IsUnit (A + ΔA) ∧ 0 < 1 - A.l2CondNumber * (‖ΔA‖ / ‖A‖) ∧
      ∃! Δx : EuclideanSpace 𝕜 n,
        (A + ΔA).toEuclideanLin (x + Δx) = b + Δb ∧
          ‖Δx‖ / ‖x‖ ≤ (A.l2CondNumber / (1 - A.l2CondNumber * (‖ΔA‖ / ‖A‖))) *
            (‖ΔA‖ / ‖A‖ + ‖Δb‖ / ‖b‖) := by
  obtain ⟨-, -, hprod_lt⟩ := l2_opNorm_pos_and_inv_mul_lt_one hA hcond_lt
  obtain ⟨hunit, Δx₀, ⟨hsol₀, -⟩, huniq⟩ :=
    existsUnique_add_perturbation_and_norm_le hA hprod_lt hAx Δb
  obtain ⟨hden_pos, hrel₀⟩ := div_norm_perturbation_le_l2CondNumber hA hAx hb hcond_lt hsol₀
  refine ⟨hunit, hden_pos, Δx₀, ⟨hsol₀, hrel₀⟩, fun Δx hΔx ↦
    huniq Δx ⟨hΔx.1, norm_perturbation_le_of_add_toEuclideanLin_eq hA hprod_lt hAx hΔx.1⟩⟩

end LinearSystemPerturbation

/-! ### Rigal–Gaches exact normwise backward error theorem -/

section RigalGachesDefs
open scoped Matrix.Norms.L2Operator InnerProductSpace
variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The explicit rank-at-most-one Rigal–Gaches optimal matrix perturbation
$\Delta A_{\star} = \frac{\alpha}{(\alpha \|x\|_2 + \beta)\|x\|_2} (b - A x) x^*$ when $x \ne 0$,
and $0$ when $x = 0$. -/
noncomputable def rigalGachesDeltaA (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) (α β : ℝ) : Matrix m n 𝕜 :=
  if x = 0 then 0
  else Matrix.of fun i j ↦
    ((α / ((α * ‖x‖ + β) * ‖x‖) : ℝ) : 𝕜) *
      (b - A.toEuclideanLin x).ofLp i * star (x.ofLp j)

/-- Definitional expansion of `Matrix.rigalGachesDeltaA`. -/
theorem rigalGachesDeltaA_def (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) (α β : ℝ) :
    A.rigalGachesDeltaA b x α β =
      if x = 0 then 0
      else Matrix.of fun i j ↦
        ((α / ((α * ‖x‖ + β) * ‖x‖) : ℝ) : 𝕜) *
          (b - A.toEuclideanLin x).ofLp i * star (x.ofLp j) := by rfl

/-- At `x = 0`, the Rigal–Gaches matrix perturbation `Matrix.rigalGachesDeltaA` vanishes. -/
@[simp, grind =] theorem rigalGachesDeltaA_zero_right (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (α β : ℝ) : A.rigalGachesDeltaA b 0 α β = 0 := by simp [rigalGachesDeltaA_def]

/-- The explicit Rigal–Gaches optimal right-hand-side perturbation
$\Delta b_{\star} = -\frac{\beta}{\alpha \|x\|_2 + \beta} (b - A x)$. -/
noncomputable def rigalGachesDeltaB (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) (α β : ℝ) : EuclideanSpace 𝕜 m :=
  (-((β / (α * ‖x‖ + β) : ℝ) : 𝕜)) • (b - A.toEuclideanLin x)

/-- Definitional expansion of `Matrix.rigalGachesDeltaB`. -/
theorem rigalGachesDeltaB_def (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) (α β : ℝ) : A.rigalGachesDeltaB b x α β =
      (-((β / (α * ‖x‖ + β) : ℝ) : 𝕜)) • (b - A.toEuclideanLin x) := by rfl

/-- For an exact solution `b = A.toEuclideanLin x`, `Matrix.rigalGachesDeltaB` vanishes. -/
@[simp, grind =] theorem rigalGachesDeltaB_self (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n)
    (α β : ℝ) : A.rigalGachesDeltaB (A.toEuclideanLin x) x α β = 0 := by
  simp [rigalGachesDeltaB_def]

/-- `Matrix.rigalGachesDeltaA` always has rank at most `1`. -/
theorem rigalGachesDeltaA_rank_le_one (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) (α β : ℝ) : (A.rigalGachesDeltaA b x α β).rank ≤ 1 := by
  by_cases hx : x = 0
  · rw [rigalGachesDeltaA_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hx), rank_zero]
    exact Nat.zero_le 1
  · let L : Matrix m (Fin 1) 𝕜 := Matrix.of fun i _ ↦
      ((α / ((α * ‖x‖ + β) * ‖x‖) : ℝ) : 𝕜) * (b - A.toEuclideanLin x).ofLp i
    let R : Matrix (Fin 1) n 𝕜 := Matrix.of fun _ j ↦ star (x.ofLp j)
    refine ((A.rigalGachesDeltaA b x α β).rank_le_iff_exists_eq_mul 1).mpr ⟨L, R, ?_⟩
    rw [rigalGachesDeltaA_def, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hx h0)]
    ext i j; simp [L, R, Matrix.mul_apply]

end RigalGachesDefs

section RigalGachesTheorems
open scoped Matrix.Norms.L2Operator InnerProductSpace
variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Rigal–Gaches universal normwise backward error lower bound**: under `0 < α * ‖x‖ + β`,
every `ε : ℝ` admitting perturbations `ΔA` and `Δb` with `(A + ΔA) x = b + Δb`, `‖ΔA‖ ≤ ε * α`,
and `‖Δb‖ ≤ ε * β` satisfies `A.normwiseBackwardError b x α β ≤ ε`. -/
theorem normwiseBackwardError_le_of_add_toEuclideanLin_eq (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) {α β ε : ℝ} (hδ : 0 < α * ‖x‖ + β)
    {ΔA : Matrix m n 𝕜} {Δb : EuclideanSpace 𝕜 m}
    (hsol : (A + ΔA).toEuclideanLin x = b + Δb) (hΔA : ‖ΔA‖ ≤ ε * α) (hΔb : ‖Δb‖ ≤ ε * β) :
    A.normwiseBackwardError b x α β ≤ ε := by
  have hr : b - A.toEuclideanLin x = ΔA.toEuclideanLin x - Δb := by
    rw [map_add, LinearMap.add_apply] at hsol
    exact eq_sub_of_add_eq' (by linear_combination (norm := abel) -hsol)
  have hnorm_r : ‖b - A.toEuclideanLin x‖ ≤ ε * (α * ‖x‖ + β) :=
    calc
      ‖b - A.toEuclideanLin x‖ ≤ ‖ΔA.toEuclideanLin x‖ + ‖Δb‖ := hr ▸ norm_sub_le _ _
      _ ≤ ‖ΔA‖ * ‖x‖ + ‖Δb‖ := add_le_add (norm_toEuclideanLin_le_l2_opNorm_mul ΔA x) le_rfl
      _ ≤ (ε * α) * ‖x‖ + ε * β :=
        add_le_add (mul_le_mul_of_nonneg_right hΔA (norm_nonneg x)) hΔb
      _ = ε * (α * ‖x‖ + β) := by ring
  rw [A.normwiseBackwardError_of_pos b x hδ]
  exact (div_le_iff₀ hδ).mpr hnorm_r

/-- **Constructive Rigal–Gaches rank-at-most-one attainment**: for `0 ≤ α`, `0 ≤ β`, and
`0 < α * ‖x‖ + β`, `(rigalGachesDeltaA, rigalGachesDeltaB)` has rank `≤ 1`, solves
`(A + ΔA_*) x = b + Δb_*`, with `‖ΔA_*‖ ≤ η * α` (`= η * α` if `x ≠ 0`) and `‖Δb_*‖ = η * β`. -/
theorem rigalGachesDeltaA_DeltaB_spec (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 < α * ‖x‖ + β) :
    (A.rigalGachesDeltaA b x α β).rank ≤ 1 ∧
      (A + A.rigalGachesDeltaA b x α β).toEuclideanLin x = b + A.rigalGachesDeltaB b x α β ∧
      ‖A.rigalGachesDeltaA b x α β‖ ≤ A.normwiseBackwardError b x α β * α ∧
      (x ≠ 0 → ‖A.rigalGachesDeltaA b x α β‖ = A.normwiseBackwardError b x α β * α) ∧
      ‖A.rigalGachesDeltaB b x α β‖ = A.normwiseBackwardError b x α β * β := by
  set r : EuclideanSpace 𝕜 m := b - A.toEuclideanLin x
  set δ : ℝ := α * ‖x‖ + β
  have hη : A.normwiseBackwardError b x α β = ‖r‖ / δ := A.normwiseBackwardError_of_pos b x hδ
  have hΔb_norm : ‖A.rigalGachesDeltaB b x α β‖ = A.normwiseBackwardError b x α β * β := by
    rw [rigalGachesDeltaB_def, norm_smul, norm_neg, RCLike.norm_ofReal,
      abs_of_nonneg (div_nonneg hβ hδ.le), hη]; ring
  by_cases hx : x = 0
  · have hΔA0 : A.rigalGachesDeltaA b x α β = 0 := by
      rw [rigalGachesDeltaA_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)]
    refine ⟨A.rigalGachesDeltaA_rank_le_one b x α β, ?_, ?_,
      fun hne ↦ False.elim (hne hx), hΔb_norm⟩
    · have hβ_pos : 0 < β := by
        have hδ0 : δ = β := by simp [δ, hx]
        linarith
      have hdiv1 : β / (α * ‖x‖ + β) = 1 := by
        rw [hx, norm_zero, mul_zero, zero_add, div_self hβ_pos.ne']
      rw [hΔA0, add_zero, rigalGachesDeltaB_def, hdiv1, hx, map_zero, sub_zero,
        RCLike.ofReal_one, neg_one_smul, add_neg_cancel]
    · rw [hΔA0, norm_zero, hη]; exact mul_nonneg (div_nonneg (norm_nonneg r) hδ.le) hα
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hΔA_eq : A.rigalGachesDeltaA b x α β =
        Matrix.of fun i j ↦ ((α / (δ * ‖x‖) : ℝ) : 𝕜) * r.ofLp i * star (x.ofLp j) := by
      rw [rigalGachesDeltaA_def, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hx h0)]
    have hact (y : EuclideanSpace 𝕜 n) :
        (A.rigalGachesDeltaA b x α β).toEuclideanLin y =
          (((α / (δ * ‖x‖) : ℝ) : 𝕜) * ⟪x, y⟫_𝕜) • r := by
      apply WithLp.ofLp_injective 2; ext i; rw [hΔA_eq]
      simp only [toLpLin_apply, mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
        ← RCLike.star_def, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsol : (A + A.rigalGachesDeltaA b x α β).toEuclideanLin x =
        b + A.rigalGachesDeltaB b x α β := by
      rw [map_add, LinearMap.add_apply, hact x, rigalGachesDeltaB_def]
      have hcoef : ((α / (δ * ‖x‖) : ℝ) : 𝕜) * ⟪x, x⟫_𝕜 + ((β / δ : ℝ) : 𝕜) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
          ← RCLike.ofReal_add]
        have hreal : α / (δ * ‖x‖) * ‖x‖ ^ 2 + β / δ = 1 := by
          have hδ_ne : δ ≠ 0 := hδ.ne'; have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
          calc α / (δ * ‖x‖) * ‖x‖ ^ 2 + β / δ = (α * ‖x‖) / δ + β / δ := by field_simp
            _ = (α * ‖x‖ + β) / δ := (add_div _ _ _).symm
            _ = 1 := div_self hδ_ne
        rw [hreal, RCLike.ofReal_one]
      apply WithLp.ofLp_injective 2; ext i
      change (A.toEuclideanLin x).ofLp i +
        (((α / (δ * ‖x‖) : ℝ) : 𝕜) * ⟪x, x⟫_𝕜) * (b.ofLp i - (A.toEuclideanLin x).ofLp i) =
        b.ofLp i + (-((β / δ : ℝ) : 𝕜)) * (b.ofLp i - (A.toEuclideanLin x).ofLp i)
      linear_combination (b.ofLp i - (A.toEuclideanLin x).ofLp i) * hcoef
    have hΔA_le : ‖A.rigalGachesDeltaA b x α β‖ ≤ (‖r‖ / δ) * α := by
      let T := (toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap
        (A.rigalGachesDeltaA b x α β)
      refine T.opNorm_le_bound (mul_nonneg (div_nonneg (norm_nonneg r) hδ.le) hα) fun y ↦ ?_
      have hTy : T y = (A.rigalGachesDeltaA b x α β).toEuclideanLin y := rfl
      rw [hTy, hact y, norm_smul, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (div_nonneg hα (mul_pos hδ hx_pos).le)]
      have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'; have hδ_ne : δ ≠ 0 := hδ.ne'
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_inner_le_norm x y)
        (div_nonneg hα (mul_pos hδ hx_pos).le)) (norm_nonneg r)).trans_eq (by field_simp)
    have hΔA_ge : (‖r‖ / δ) * α ≤ ‖A.rigalGachesDeltaA b x α β‖ := by
      let u : EuclideanSpace 𝕜 n := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ hx_pos.ne']
      have hΔAu : ‖(A.rigalGachesDeltaA b x α β).toEuclideanLin u‖ = (‖r‖ / δ) * α := by
        rw [hact u, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
          ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, norm_smul, RCLike.norm_ofReal]
        have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'; have hδ_ne : δ ≠ 0 := hδ.ne'
        rw [show α / (δ * ‖x‖) * (‖x‖⁻¹ * ‖x‖ ^ 2) = α / δ by field_simp,
          abs_of_nonneg (div_nonneg hα hδ.le)]; ring
      have hbound := norm_toEuclideanLin_le_l2_opNorm_mul (A.rigalGachesDeltaA b x α β) u
      rwa [hΔAu, hu_norm, mul_one] at hbound
    have hΔA_norm : ‖A.rigalGachesDeltaA b x α β‖ = A.normwiseBackwardError b x α β * α :=
      hη ▸ le_antisymm hΔA_le hΔA_ge
    exact ⟨A.rigalGachesDeltaA_rank_le_one b x α β, hsol, hΔA_norm.le, fun _ ↦ hΔA_norm,
      hΔb_norm⟩

/-- **Rigal–Gaches existential rank-at-most-one backward error theorem**: for `0 ≤ α`, `0 ≤ β`,
and `0 < α * ‖x‖ + β`, some rank-`≤ 1` `ΔA` and `Δb` attain `normwiseBackwardError`. -/
theorem exists_rank_le_one_add_toEuclideanLin_eq_and_norm_eq (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hδ : 0 < α * ‖x‖ + β) :
    ∃ (ΔA : Matrix m n 𝕜) (Δb : EuclideanSpace 𝕜 m),
      ΔA.rank ≤ 1 ∧ (A + ΔA).toEuclideanLin x = b + Δb ∧
        ‖ΔA‖ ≤ A.normwiseBackwardError b x α β * α ∧
        ‖Δb‖ ≤ A.normwiseBackwardError b x α β * β ∧
        (x ≠ 0 → ‖ΔA‖ = A.normwiseBackwardError b x α β * α) ∧
        ‖Δb‖ = A.normwiseBackwardError b x α β * β := by
  obtain ⟨hrank, hsol, hΔA_le, hΔA_eq, hΔb_eq⟩ := A.rigalGachesDeltaA_DeltaB_spec b x hα hβ hδ
  exact ⟨A.rigalGachesDeltaA b x α β, A.rigalGachesDeltaB b x α β,
    hrank, hsol, hΔA_le, hΔb_eq.le, hΔA_eq, hΔb_eq⟩

/-- **Rigal–Gaches variational characterization (`IsLeast` form)**: for `0 ≤ α`, `0 ≤ β`, and
`0 < α * ‖x‖ + β`, `normwiseBackwardError` is the least feasible backward error `ε ≥ 0`. -/
theorem isLeast_normwiseBackwardError (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 < α * ‖x‖ + β) :
    IsLeast
      {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : Matrix m n 𝕜) (Δb : EuclideanSpace 𝕜 m),
        (A + ΔA).toEuclideanLin x = b + Δb ∧ ‖ΔA‖ ≤ ε * α ∧ ‖Δb‖ ≤ ε * β}
      (A.normwiseBackwardError b x α β) := by
  obtain ⟨-, hsol, hΔA_le, -, hΔb_eq⟩ := A.rigalGachesDeltaA_DeltaB_spec b x hα hβ hδ
  refine ⟨⟨A.normwiseBackwardError_nonneg b x α β, A.rigalGachesDeltaA b x α β,
    A.rigalGachesDeltaB b x α β, hsol, hΔA_le, hΔb_eq.le⟩, ?_⟩
  rintro ε ⟨-, ΔA, Δb, hsol', hΔA', hΔb'⟩
  exact A.normwiseBackwardError_le_of_add_toEuclideanLin_eq b x hδ hsol' hΔA' hΔb'

end RigalGachesTheorems

/-! ### Frobenius–spectral rank bounds and singular-value formula for `l2CondNumber` -/

section FrobeniusSpectralRankBounds
open scoped Matrix.Norms.Frobenius
variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private lemma frobenius_norm_sq_eq_sum_range_rank_singularValues_sq (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i ∈ Finset.range A.rank, (toEuclideanLin A).singularValues i ^ 2 := by
  classical
  have hA_toMat : (toEuclideanLin A).toMatrix (EuclideanSpace.basisFun n 𝕜).toBasis
      (EuclideanSpace.basisFun m 𝕜).toBasis = A := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hfrob : ‖A‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
      (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) (toEuclideanLin A) := by
    conv_lhs => rw [← hA_toMat]
    exact LinearMap.frobenius_norm_toMatrix (toEuclideanLin A)
      (EuclideanSpace.basisFun n 𝕜) (EuclideanSpace.basisFun m 𝕜)
  have hsum_nonneg : 0 ≤ (toEuclideanLin A).singularValues.sum fun _ s ↦ s ^ 2 :=
    Finsupp.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hfrob, TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_sqrt_sum_sq_singularValues,
    Real.sq_sqrt hsum_nonneg, Finsupp.sum, (toEuclideanLin A).support_singularValues,
    ← A.rank_eq_finrank_range_toEuclideanLin]

/-- **Spectral-below-Frobenius bound (`Matrix.Norms.Frobenius` scope)**: for every rectangular
`A : Matrix m n 𝕜`, the Euclidean operator norm is at most the Frobenius norm `‖A‖`. -/
theorem opNorm_toEuclideanLin_le_frobenius_norm (A : Matrix m n 𝕜) :
    ‖(toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A‖ ≤
      ‖A‖ := by
  have hT_norm : ‖(toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A‖ = (toEuclideanLin A).singularValues 0 :=
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (toEuclideanLin A)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hT_norm, frobenius_norm_sq_eq_sum_range_rank_singularValues_sq]
  rcases Nat.eq_zero_or_pos A.rank with hr0 | hr_pos
  · have h0 : (toEuclideanLin A).singularValues 0 = 0 := by
      rw [(toEuclideanLin A).singularValues_eq_zero_iff_le_finrank_range,
        ← A.rank_eq_finrank_range_toEuclideanLin, hr0]
    simp [hr0, h0]
  · exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hr_pos)

/-- **Frobenius-below-rank-times-spectral bound (`Matrix.Norms.Frobenius` scope)**: for every
rectangular `A : Matrix m n 𝕜`, `‖A‖ ≤ Real.sqrt A.rank * ‖A‖_{2 → 2}`. -/
theorem frobenius_norm_le_sqrt_rank_mul_opNorm_toEuclideanLin (A : Matrix m n 𝕜) :
    ‖A‖ ≤ Real.sqrt A.rank *
      ‖(toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A‖ := by
  have hT_norm : ‖(toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A‖ = (toEuclideanLin A).singularValues 0 :=
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (toEuclideanLin A)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hT_norm,
    frobenius_norm_sq_eq_sum_range_rank_singularValues_sq]
  calc
    ∑ i ∈ Finset.range A.rank, (toEuclideanLin A).singularValues i ^ 2
      ≤ ∑ _i ∈ Finset.range A.rank, (toEuclideanLin A).singularValues 0 ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ ((toEuclideanLin A).singularValues_nonneg i)
          ((toEuclideanLin A).singularValues_antitone (Nat.zero_le i)) 2
    _ = (A.rank : ℝ) * (toEuclideanLin A).singularValues 0 ^ 2 := by simp

/-- **Rectangular Frobenius–spectral rank sandwich (`Matrix.Norms.Frobenius` scope)**:
`‖A‖_{2 → 2} ≤ ‖A‖_F ≤ √(rank A) * ‖A‖_{2 → 2}` for all `A : Matrix m n 𝕜`. -/
theorem frobenius_norm_sandwich_opNorm_toEuclideanLin (A : Matrix m n 𝕜) :
    ‖(toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A‖ ≤ ‖A‖ ∧
      ‖A‖ ≤ Real.sqrt A.rank *
        ‖(toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A‖ :=
  ⟨opNorm_toEuclideanLin_le_frobenius_norm A,
    frobenius_norm_le_sqrt_rank_mul_opNorm_toEuclideanLin A⟩

/-- **Square Frobenius–spectral rank sandwich (`Matrix.Norms.Frobenius` scope)**: for
`A : Matrix n n 𝕜`, `‖toEuclideanCLM A‖ ≤ ‖A‖ ∧ ‖A‖ ≤ Real.sqrt A.rank * ‖toEuclideanCLM A‖`. -/
theorem frobenius_norm_sandwich_opNorm_toEuclideanCLM (A : Matrix n n 𝕜) :
    ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) A‖ ≤ ‖A‖ ∧
      ‖A‖ ≤ Real.sqrt A.rank * ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) A‖ :=
  frobenius_norm_sandwich_opNorm_toEuclideanLin A

end FrobeniusSpectralRankBounds

section SingularValuesConditionNumber
open scoped Matrix.Norms.L2Operator

private lemma frobenius_norm_eq_sqrt_sum_norm_sq {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) :
    @norm (Matrix m n 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A =
      Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  change ‖A‖ = Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2)
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]

/-- **Rectangular Frobenius–spectral rank sandwich (`Matrix.Norms.L2Operator` scope)**: for every
`A : Matrix m n 𝕜`, `‖A‖ ≤ √(∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ √(rank A) * ‖A‖`. -/
theorem l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A‖ ≤ Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) ∧
      Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) ≤ Real.sqrt A.rank * ‖A‖ := by
  rw [← frobenius_norm_eq_sqrt_sum_norm_sq A]
  exact frobenius_norm_sandwich_opNorm_toEuclideanLin A

/-- For nonsingular `A : Matrix (Fin n) (Fin n) 𝕜` with `[NeZero n]`, the smallest singular value
`(toEuclideanLin A).singularValues (n - 1)` is strictly positive. -/
theorem singularValues_pred_pos_of_isUnit {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) :
    0 < (toEuclideanLin A).singularValues (n - 1) := by
  rw [(toEuclideanLin A).singularValues_pos_iff_lt_finrank_range,
    ← A.rank_eq_finrank_range_toEuclideanLin, A.rank_of_isUnit hA, Fintype.card_fin]
  exact Nat.sub_lt (NeZero.pos n) Nat.one_pos

/-- For nonsingular `A : Matrix (Fin n) (Fin n) 𝕜` with `[NeZero n]`, the Euclidean spectral norm
of `A⁻¹` equals `((toEuclideanLin A).singularValues (n - 1))⁻¹`. -/
theorem l2_opNorm_inv_eq_inv_singularValues_pred {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) :
    ‖A⁻¹‖ = ((toEuclideanLin A).singularValues (n - 1))⁻¹ := by
  have hpos_all (i : Fin n) : 0 < (toEuclideanLin A).singularValues i := by
    rw [(toEuclideanLin A).singularValues_pos_iff_lt_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin, A.rank_of_isUnit hA, Fintype.card_fin]
    exact i.isLt
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  obtain ⟨U, V, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary A
  set σ : Fin n → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
  let D : Matrix (Fin n) (Fin n) 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  let Dinv : Matrix (Fin n) (Fin n) 𝕜 := diagonal fun i ↦ (((σ i)⁻¹ : ℝ) : 𝕜)
  have hDDinv : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    have h1 : (fun i : Fin n ↦ (σ i : 𝕜) * (((σ i)⁻¹ : ℝ) : 𝕜)) = 1 := funext fun i ↦ by
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ (hpos_all i).ne', RCLike.ofReal_one, Pi.one_apply]
    rw [h1]; rfl
  have hAinv_eq : A⁻¹ = (star V : unitaryGroup (Fin n) 𝕜) * Dinv *
      (star U : unitaryGroup (Fin n) 𝕜) := Matrix.inv_eq_right_inv <| by
    have hD_def : (diagonal fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : 𝕜)) = D := rfl
    calc
      A * ((star V : unitaryGroup (Fin n) 𝕜) * Dinv * (star U : unitaryGroup (Fin n) 𝕜))
        = (U : Matrix (Fin n) (Fin n) 𝕜) * D * ((V : Matrix (Fin n) (Fin n) 𝕜) *
            (star V : Matrix (Fin n) (Fin n) 𝕜)) * Dinv * (star U : Matrix (Fin n) (Fin n) 𝕜) := by
          rw [hSVD, hD_def]; simp only [Matrix.mul_assoc, Unitary.coe_star]
      _ = 1 := by
          rw [Unitary.mul_star_self_of_mem V.property, Matrix.mul_one, Matrix.mul_assoc _ D Dinv,
            hDDinv,
            Matrix.mul_one, Unitary.mul_star_self_of_mem U.property]
  rw [hAinv_eq, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  change ‖fun i : Fin n ↦ (((σ i)⁻¹ : ℝ) : 𝕜)‖ = (σ i_last)⁻¹
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (hpos_all i_last).le)).mpr fun i ↦ ?_
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hpos_all i))]
    exact inv_anti₀ (hpos_all i_last)
      ((toEuclideanLin A).singularValues_antitone (Nat.le_sub_one_of_lt i.isLt))
  · have hle := norm_le_pi_norm (fun i : Fin n ↦ (((σ i)⁻¹ : ℝ) : 𝕜)) i_last
    rwa [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hpos_all i_last))] at hle

/-- **Singular-value ratio formula for `l2CondNumber`**: for nonsingular
`A : Matrix (Fin n) (Fin n) 𝕜` with `[NeZero n]`,
`A.l2CondNumber = σ_0(A) / σ_{n-1}(A)`. -/
theorem l2CondNumber_eq_div_singularValues {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) :
    A.l2CondNumber =
      (toEuclideanLin A).singularValues 0 / (toEuclideanLin A).singularValues (n - 1) := by
  rw [A.l2CondNumber_def, l2_opNorm_eq_singularValues_zero,
    l2_opNorm_inv_eq_inv_singularValues_pred hA, div_eq_mul_inv]

/-- **Singular-value characterization of spectral norms and `l2CondNumber`**: for nonsingular
`A : Matrix (Fin n) (Fin n) 𝕜` (`[NeZero n]`), `0 < σ_{n-1}(A)`, `‖A‖ = σ_0(A)`,
`‖A⁻¹‖ = σ_{n-1}(A)⁻¹`, and `A.l2CondNumber = σ_0(A) / σ_{n-1}(A)`. -/
theorem l2_opNorm_and_l2CondNumber_eq_singularValues {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) :
    0 < (toEuclideanLin A).singularValues (n - 1) ∧
      ‖A‖ = (toEuclideanLin A).singularValues 0 ∧
      ‖A⁻¹‖ = ((toEuclideanLin A).singularValues (n - 1))⁻¹ ∧
      A.l2CondNumber =
        (toEuclideanLin A).singularValues 0 / (toEuclideanLin A).singularValues (n - 1) :=
  ⟨singularValues_pred_pos_of_isUnit hA, l2_opNorm_eq_singularValues_zero A,
    l2_opNorm_inv_eq_inv_singularValues_pred hA, l2CondNumber_eq_div_singularValues hA⟩

end SingularValuesConditionNumber

end Matrix
