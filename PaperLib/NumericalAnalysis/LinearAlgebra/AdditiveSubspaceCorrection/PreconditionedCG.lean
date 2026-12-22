module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Dual-Riesz Residual Stopping Criteria and Preconditioned Conjugate Gradient Convergence

Computable dual-Riesz preconditioned residual stopping criteria, inexact-solver quasi-optimality,
and split-preconditioned Conjugate Gradient (PCG) Chebyshev convergence:

1. **Dual Riesz norm & preconditioned residual stopping criterion**: $r(K r) = (A e)(K A e)$, dual
   supremum $\sup_{v \ne 0} g(v)^2 / (K^{-1} v)(v) = g(K g)$, two-sided error-residual equivalence
   $L^{-1} r(K r) \le (A e)(e) \le \mu^{-1} r(K r)$, and inexact-solver quasi-optimality.
2. **Preconditioned Conjugate Gradient and sharp Chebyshev convergence**:
   $\|e_k\|_A \le \frac{2 q^k}{1 + q^{2k}} \|e_0\|_A \le 2 q^k \|e_0\|_A$ via $K^{1/2} A K^{1/2}$,
   plus explicit $2 \times 2$ counterexamples refuting $(2 \kappa^k)/(1 + \kappa^{2k})$ and proving
   exact sharpness at $k = 1$.

## Main declarations

- `InnerProductSpace.precondResidual_eq_apply_error`, `InnerProductSpace.dualRieszNorm_sq_eq_sSup`,
  `InnerProductSpace.precondResidual_energy_equiv`,
  `InnerProductSpace.stoppingCriterion_residual_error_equiv`,
  `InnerProductSpace.quasiOptimality_of_algebraicError_le_half`.
- `Matrix.pcgPrecondMatrix`, `Matrix.pcgIterate`,
  `Matrix.energyNorm_cgIterate_sub_le_chebyshev_sharp`,
  `Matrix.eigenvalues_pcgPrecondMatrix_mem_Icc`,
  `Matrix.energyNorm_pcgIterate_sub_le_chebyshev_sharp`,
  `Matrix.energyNorm_pcgIterate_sub_le_chebyshev`,
  `Matrix.exists_pcg_erratum_counterexample_fin_two`,
  `Matrix.exists_pcg_erratum_counterexample_two_one`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace InnerProductSpace

section DualRieszHelpers

private lemma symm_quad_cs' {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : X → X → ℝ) (h_add_l : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (h_smul_l : ∀ (r : ℝ) x y, B (r • x) y = r * B x y) (h_symm : ∀ x y, B x y = B y x)
    (h_nonneg : ∀ x, 0 ≤ B x x) (x y : X) : (B x y) ^ 2 ≤ B x x * B y y := by
  have hquad : ∀ t : ℝ, 0 ≤ B y y * t ^ 2 + 2 * B x y * t + B x x := fun t ↦ by
    have h0 := h_nonneg (x + t • y)
    have hexp : B (x + t • y) (x + t • y) = B y y * t ^ 2 + 2 * B x y * t + B x x := by
      rw [h_add_l, h_smul_l, h_symm x (x + t • y), h_symm y (x + t • y),
        h_add_l, h_add_l, h_smul_l, h_smul_l, h_symm y x]
      ring
    linarith
  by_cases hy : B y y = 0
  · have hxy : B x y = 0 := by
      by_contra hne
      have hbad := hquad (-(B x x + 1) / (2 * B x y))
      rw [hy, zero_mul, zero_add, show 2 * B x y * (-(B x x + 1) / (2 * B x y)) + B x x = -1 by
        field_simp [mul_ne_zero two_ne_zero hne]; ring] at hbad
      linarith
    simp [hy, hxy]
  · have hy_pos : 0 < B y y := lt_of_le_of_ne (h_nonneg y) (Ne.symm hy)
    have hmin := hquad (-(B x y) / B y y)
    rw [show B y y * (-(B x y) / B y y) ^ 2 + 2 * B x y * (-(B x y) / B y y) + B x x =
        (B x x * B y y - (B x y) ^ 2) / B y y by field_simp [hy_pos.ne']; ring,
      div_nonneg_iff] at hmin
    rcases hmin with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma dualToPrimal_symm_symm' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : StrongDual ℝ X ≃L[ℝ] X) (h_symm : ∀ φ ψ : StrongDual ℝ X, φ (R ψ) = ψ (R φ))
    (u v : X) : (R.symm u) v = (R.symm v) u := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h_symm (R.symm u) (R.symm v)

private lemma dualToPrimal_symm_nonneg' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : StrongDual ℝ X ≃L[ℝ] X) (h_nonneg : ∀ φ : StrongDual ℝ X, 0 ≤ φ (R φ))
    (u : X) : 0 ≤ (R.symm u) u := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h_nonneg (R.symm u)

private lemma primalToDual_cs' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] StrongDual ℝ X) (h_symm : ∀ x y, (T x) y = (T y) x)
    (h_nonneg : ∀ x, 0 ≤ (T x) x) (x y : X) : ((T x) y) ^ 2 ≤ (T x) x * (T y) y :=
  symm_quad_cs' (fun u v ↦ (T u) v) (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by simp [map_smul]) h_symm h_nonneg x y

end DualRieszHelpers

/-! ### Section 4: Dual Riesz Norm Identity & Preconditioned Residual Stopping Criterion -/

section DualRieszStoppingCriterion

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Exact algebraic residual-error identity for $A x_* = F$ preconditioned by $K$:
with $e = A^{-1} F - x$ and $r = F - A x$, $r = A e$ and
$r(K r) = (K^{-1} (K r))(K r) = (A e)(K (A e))$. -/
theorem precondResidual_eq_apply_error
    (A : W ≃L[ℝ] StrongDual ℝ W) (K : StrongDual ℝ W ≃L[ℝ] W) (F : StrongDual ℝ W) (x : W) :
    let e : W := A.symm F - x
    let r : StrongDual ℝ W := F - A x
    r = A e ∧ r (K r) = (K.symm (K r)) (K r) ∧ r (K r) = (A e) (K (A e)) := by
  intro e r
  have hr : r = A e := by simp only [r, e, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨hr, by simp only [ContinuousLinearEquiv.symm_apply_apply], by rw [hr]⟩

/-- **Dual Riesz norm supremum identity**: for symmetric strictly positive-definite
$K : W' \xrightarrow{\sim} W$ on a nontrivial space $W$,
$\sup_{v \ne 0} \frac{g(v)^2}{(K^{-1} v)(v)} = g(K g)$. -/
theorem dualRieszNorm_sq_eq_sSup [Nontrivial W] (K : StrongDual ℝ W ≃L[ℝ] W)
    (hK_symm : ∀ φ ψ : StrongDual ℝ W, φ (K ψ) = ψ (K φ))
    (hK_pos : ∀ φ : StrongDual ℝ W, φ ≠ 0 → 0 < φ (K φ)) (g : StrongDual ℝ W) :
    sSup { t : ℝ | ∃ v : W, v ≠ 0 ∧ t = (g v) ^ 2 / ((K.symm v) v) } = g (K g) := by
  have hK_nonneg : ∀ φ : StrongDual ℝ W, 0 ≤ φ (K φ) := fun φ ↦ by
    by_cases hφ : φ = 0
    · simp [hφ]
    · exact (hK_pos φ hφ).le
  have hKinv_pos : ∀ v : W, v ≠ 0 → 0 < (K.symm v) v := fun v hv ↦ by
    have hKv : K.symm v ≠ 0 := fun h0 ↦ hv <| by
      calc v = K (K.symm v) := (K.apply_symm_apply v).symm
        _ = 0 := by rw [h0, map_zero]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hK_pos (K.symm v) hKv
  have hS_upper : ∀ t ∈ { t : ℝ | ∃ v : W, v ≠ 0 ∧ t = (g v) ^ 2 / ((K.symm v) v) },
      t ≤ g (K g) := by
    rintro _ ⟨v, hv, rfl⟩
    have hcs := primalToDual_cs' K.symm.toContinuousLinearMap
      (dualToPrimal_symm_symm' K hK_symm) (dualToPrimal_symm_nonneg' K hK_nonneg) (K g) v
    change ((K.symm (K g)) v) ^ 2 ≤ (K.symm (K g)) (K g) * (K.symm v) v at hcs
    rw [K.symm_apply_apply] at hcs
    exact (div_le_iff₀ (hKinv_pos v hv)).mpr hcs
  by_cases hg : g = 0
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W)
    exact IsGreatest.csSup_eq ⟨⟨v₀, hv₀, by simp [hg]⟩, hS_upper⟩
  · have hKg_ne : K g ≠ 0 := fun h0 ↦ hg <| by
      calc g = K.symm (K g) := (K.symm_apply_apply g).symm
        _ = 0 := by rw [h0, map_zero]
    exact IsGreatest.csSup_eq ⟨⟨K g, hKg_ne, by
      rw [K.symm_apply_apply, sq, mul_div_cancel_right₀ _ (hK_pos g hg).ne']⟩, hS_upper⟩

/-- **Exact preconditioned-residual vs. energy-error equivalence**: for symmetric positive
semidefinite $A : W \xrightarrow{\sim} W'$ and $K : W' \xrightarrow{\sim} W$ satisfying
$\mu (K^{-1} w)(w) \le (A w)(w) \le L (K^{-1} w)(w)$ ($\mu, L > 0$),
$L^{-1} (A e)(K A e) \le (A e)(e) \le \mu^{-1} (A e)(K A e)$. -/
theorem precondResidual_energy_equiv (A : W ≃L[ℝ] StrongDual ℝ W) (K : StrongDual ℝ W ≃L[ℝ] W)
    (hA_symm : ∀ u v : W, (A u) v = (A v) u)
    (hK_symm : ∀ φ ψ : StrongDual ℝ W, φ (K ψ) = ψ (K φ))
    (hK_nonneg : ∀ φ : StrongDual ℝ W, 0 ≤ φ (K φ)) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (h_spec : ∀ w : W, μ * (K.symm w) w ≤ (A w) w ∧ (A w) w ≤ L * (K.symm w) w) (e : W) :
    L⁻¹ * (A e) (K (A e)) ≤ (A e) e ∧ (A e) e ≤ μ⁻¹ * (A e) (K (A e)) := by
  have hKinv_nonneg := dualToPrimal_symm_nonneg' K hK_nonneg
  have hA_nonneg : ∀ w : W, 0 ≤ (A w) w := fun w ↦
    le_trans (mul_nonneg hμ.le (hKinv_nonneg w)) (h_spec w).1
  constructor
  · have hcs := primalToDual_cs' A.toContinuousLinearMap hA_symm hA_nonneg e (K (A e))
    change ((A e) (K (A e))) ^ 2 ≤ (A e) e * (A (K (A e))) (K (A e)) at hcs
    have hupper : (A (K (A e))) (K (A e)) ≤ L * (A e) (K (A e)) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using (h_spec (K (A e))).2
    have hprod := hcs.trans (mul_le_mul_of_nonneg_left hupper (hA_nonneg e))
    rw [inv_mul_le_iff₀ hL]
    by_cases hr0 : (A e) (K (A e)) = 0
    · rw [hr0]; exact mul_nonneg hL.le (hA_nonneg e)
    · have := lt_of_le_of_ne (hK_nonneg (A e)) (Ne.symm hr0); nlinarith
  · have hcs := primalToDual_cs' K.symm.toContinuousLinearMap
      (dualToPrimal_symm_symm' K hK_symm) hKinv_nonneg (K (A e)) e
    change ((K.symm (K (A e))) e) ^ 2 ≤ (K.symm (K (A e))) (K (A e)) * (K.symm e) e at hcs
    rw [K.symm_apply_apply] at hcs
    have hlow : μ * ((A e) e) ^ 2 ≤ (A e) (K (A e)) * (A e) e :=
      (mul_le_mul_of_nonneg_left hcs hμ.le).trans <| by
        nlinarith [mul_le_mul_of_nonneg_left (h_spec e).1 (hK_nonneg (A e))]
    rw [le_inv_mul_iff₀ hμ]
    by_cases he0 : (A e) e = 0
    · rw [he0, mul_zero]; exact hK_nonneg (A e)
    · have := lt_of_le_of_ne (hA_nonneg e) (Ne.symm he0); nlinarith

/-- **Stopping-criterion residual-error equivalence**: for $r = F - A x$ and $e = A^{-1} F - x$,
$L^{-1} r(K r) \le (A e)(e) \le \mu^{-1} r(K r)$. -/
theorem stoppingCriterion_residual_error_equiv
    (A : W ≃L[ℝ] StrongDual ℝ W) (K : StrongDual ℝ W ≃L[ℝ] W)
    (hA_symm : ∀ u v : W, (A u) v = (A v) u)
    (hK_symm : ∀ φ ψ : StrongDual ℝ W, φ (K ψ) = ψ (K φ))
    (hK_nonneg : ∀ φ : StrongDual ℝ W, 0 ≤ φ (K φ)) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (h_spec : ∀ w : W, μ * (K.symm w) w ≤ (A w) w ∧ (A w) w ≤ L * (K.symm w) w)
    (F : StrongDual ℝ W) (x : W) :
    let e : W := A.symm F - x
    let r : StrongDual ℝ W := F - A x
    L⁻¹ * r (K r) ≤ (A e) e ∧ (A e) e ≤ μ⁻¹ * r (K r) := by
  intro e r; rw [(precondResidual_eq_apply_error A K F x).2.2]
  exact precondResidual_energy_equiv A K hA_symm hK_symm hK_nonneg hμ hL h_spec e

end DualRieszStoppingCriterion

/-- **Inexact-solver quasi-optimality criterion**: if $\|u_h - u_n\| \le \frac{1}{2} \|u - u_n\|$,
then $\|u - u_n\| \le 2 \|u - u_h\|$. -/
theorem quasiOptimality_of_algebraicError_le_half {W : Type*} [SeminormedAddCommGroup W]
    {u u_h u_n : W} (h : ‖u_h - u_n‖ ≤ (1 / 2 : ℝ) * ‖u - u_n‖) : ‖u - u_n‖ ≤ 2 * ‖u - u_h‖ := by
  have htri : ‖u - u_n‖ ≤ ‖u - u_h‖ + ‖u_h - u_n‖ := by
    rw [show u - u_n = (u - u_h) + (u_h - u_n) by abel]; exact norm_add_le _ _
  linarith

end InnerProductSpace

/-! ### Section 5: Preconditioned Conjugate Gradient (PCG) Chebyshev Convergence & Erratum 1 -/

namespace Matrix

open Polynomial

section PCGChebyshev

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma isUnit_sqrt_of_posDef' {A : Matrix I I 𝕜} (hA : A.PosDef) : IsUnit (CFC.sqrt A) := by
  have hdet : (CFC.sqrt A).det ≠ 0 := by
    rw [hA.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hA.posSemidef.det_nonneg]
    exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (RCLike.pos_iff.mp hA.det_pos).1).ne'
  exact (CFC.sqrt A).isUnit_iff_isUnit_det.mpr hdet.isUnit

private lemma toEuclideanLin_mul_apply' (M N : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma toEuclideanLin_inv_mul_apply {M : Matrix I I 𝕜} (hM : IsUnit M)
    (v : EuclideanSpace 𝕜 I) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v ∧ M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  exact ⟨by rw [← toEuclideanLin_mul_apply', nonsing_inv_mul M hdet]; simp [toEuclideanLin],
    by rw [← toEuclideanLin_mul_apply', mul_nonsing_inv M hdet]; simp [toEuclideanLin]⟩

private lemma chebyshev_T_eval_half_add_inv' {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ k := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ k
    rw [hrec]; simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [chebyshev_T_eval_half_add_inv' hz (k + 1), chebyshev_T_eval_half_add_inv' hz k]
    have h1 : z ^ (k + 2) = z * z ^ (k + 1) := by ring
    have h2 : (z⁻¹) ^ (k + 2) = z⁻¹ * (z⁻¹) ^ (k + 1) := by ring
    have h3 : z * (z⁻¹) ^ (k + 1) = (z⁻¹) ^ k := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have h4 : z⁻¹ * z ^ (k + 1) = z ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    linear_combination -h1 / 2 - h2 / 2 + h3 / 2 + h4 / 2

private lemma exists_residualPoly_abs_eval_le_chebyshev_sharp {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (k : ℕ) : ∃ p ∈ Polynomial.residualPolySet ℝ k, ∀ t ∈ Set.Icc μ L,
      |p.eval t| ≤ 2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ k /
        (1 + ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ (2 * k)) := by
  let κ : ℝ := L / μ
  have hκ_gt : 1 < κ := (one_lt_div hμ).mpr hμL
  have hsqrt_gt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  let q : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  have hq_pos : 0 < q := div_pos (sub_pos.mpr hsqrt_gt) (by positivity)
  have hsub_pos : 0 < L - μ := sub_pos.mpr hμL
  let ψ : ℝ[X] := C ((L + μ) / (L - μ)) - C (2 / (L - μ)) * X
  have hψ_natDeg : ψ.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hψ0 : ψ.eval 0 = (q⁻¹ + (q⁻¹)⁻¹) / 2 := by
    simp only [ψ, eval_sub, eval_C, eval_mul, eval_X, mul_zero, sub_zero, inv_inv, q]
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by positivity)
    have hκ_sub : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ_gt.ne'
    have hs_add : Real.sqrt κ + 1 ≠ 0 := by positivity
    have hs_sub : Real.sqrt κ - 1 ≠ 0 := sub_ne_zero.mpr hsqrt_gt.ne'
    have hdiff_sq : (Real.sqrt κ + 1) * (Real.sqrt κ - 1) = κ - 1 := by linear_combination hsq
    have hL : L = κ * μ := (div_mul_cancel₀ L hμ.ne').symm
    rw [show (L + μ) / (L - μ) = (κ + 1) / (κ - 1) by rw [hL]; field_simp [hμ.ne', hκ_sub],
      inv_div]
    field_simp [hs_add, hs_sub, hκ_sub]
    linear_combination 2 * (κ + 1) * hdiff_sq - 2 * (κ - 1) * hsq
  let Q : ℝ[X] := (Polynomial.Chebyshev.T ℝ k).comp ψ
  have hQ0_eq : Q.eval 0 = ((q⁻¹) ^ k + q ^ k) / 2 := by
    rw [eval_comp, hψ0, chebyshev_T_eval_half_add_inv' (inv_ne_zero hq_pos.ne') k, inv_inv]
  have hQ0_pos : 0 < Q.eval 0 := by rw [hQ0_eq]; positivity
  have hQ0_inv : (Q.eval 0)⁻¹ = 2 * q ^ k / (1 + q ^ (2 * k)) := by
    rw [hQ0_eq, inv_div, inv_pow, show q ^ (2 * k) = q ^ k * q ^ k by rw [two_mul, pow_add]]
    field_simp [pow_ne_zero k hq_pos.ne']
  let p : ℝ[X] := C (Q.eval 0)⁻¹ * Q
  refine ⟨p, Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
      (by rw [natDegree_comp, Polynomial.Chebyshev.natDegree_T ℝ k, Int.natAbs_natCast]
          exact (Nat.mul_le_mul_left k hψ_natDeg).trans (Nat.mul_one k).le))),
      by simp [p, inv_mul_cancel₀ hQ0_pos.ne']⟩, fun t ⟨ht1, ht2⟩ ↦ ?_⟩
  rw [show p.eval t = (Q.eval 0)⁻¹ * (Polynomial.Chebyshev.T ℝ k).eval (ψ.eval t) by simp [p, Q],
    abs_mul, abs_of_pos (inv_pos.mpr hQ0_pos)]
  have hψt : |ψ.eval t| ≤ 1 := by
    rw [show ψ.eval t = (L + μ - 2 * t) / (L - μ) by
      simp only [ψ, eval_sub, eval_C, eval_mul, eval_X]; ring,
      abs_div, abs_of_pos hsub_pos, div_le_one hsub_pos, abs_le]
    exact ⟨by linarith, by linarith⟩
  exact (mul_le_mul_of_nonneg_left (Polynomial.Chebyshev.abs_eval_T_real_le_one k hψt)
    (inv_nonneg.mpr hQ0_pos.le)).trans_eq (by rw [mul_one, hQ0_inv])

private lemma energyNorm_aeval_le' {A : Matrix I I 𝕜} (hA : A.PosSemidef) (p : 𝕜[X]) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ i : I, ‖p.eval (IsHermitian.eigenvalues hA.isHermitian i : 𝕜)‖ ≤ M)
    (v : EuclideanSpace 𝕜 I) :
    A.energyNorm ((aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v) ≤
      M * A.energyNorm v := by
  have hS_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hinner_sqrt : ∀ x : EuclideanSpace 𝕜 I,
      A.energyNorm x = ‖(CFC.sqrt A).toEuclideanLin x‖ := fun x ↦ by
    have h1 : ⟪(CFC.sqrt A).toEuclideanLin x, (CFC.sqrt A).toEuclideanLin x⟫_𝕜 =
        ⟪x, A.toEuclideanLin x⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hS_herm.eq,
        ← toEuclideanLin_mul_apply', CFC.sqrt_mul_sqrt_self A hA.nonneg]
    rw [inner_self_eq_norm_sq_to_K] at h1
    rw [energyNorm_def, ← show ‖(CFC.sqrt A).toEuclideanLin x‖ ^ 2 =
      RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 by simpa using congrArg RCLike.re h1,
      Real.sqrt_sq (norm_nonneg _)]
  have hcommA : Commute (CFC.sqrt A) A := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A]
    simpa only [cfc_id' ℝ A hA.isHermitian.isSelfAdjoint] using
      cfc_commute_cfc (fun x : ℝ ↦ ↑(NNReal.sqrt x.toNNReal)) (fun x : ℝ ↦ x) A
  have hcomm_p : ∀ q : 𝕜[X], CFC.sqrt A * aeval A q = aeval A q * CFC.sqrt A := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.mul_smul, Matrix.smul_mul, (hcommA.pow_right n).eq]
  rw [aeval_toEuclideanLin_eq, hinner_sqrt, hinner_sqrt, ← toEuclideanLin_mul_apply', hcomm_p p,
    toEuclideanLin_mul_apply']
  have hop : ‖aeval A p‖ ≤ M := by
    let U := hA.isHermitian.eigenvectorUnitary
    let k : (Matrix I I 𝕜)ˣ := Unitary.toUnits U
    have hspec : A = (k : Matrix I I 𝕜) *
        diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : 𝕜)) * (↑(k⁻¹) : Matrix I I 𝕜) :=
      hA.isHermitian.spectral_theorem.trans rfl
    rw [hspec, aeval_conj_diagonal k p]
    change ‖((U : Matrix I I 𝕜) * diagonal (fun i ↦ p.eval (hA.isHermitian.eigenvalues i : 𝕜))) *
        ((star U : unitaryGroup I 𝕜) : Matrix I I 𝕜)‖ ≤ M
    rw [CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
      l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hM0).mpr hM
  exact ((aeval A p).l2_opNorm_mulVec ((CFC.sqrt A).toEuclideanLin v)).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _))

/-- **Sharp Chebyshev Conjugate Gradient convergence bound** on $[\mu, L]$ with
$\kappa = L / \mu$ and $q = (\sqrt{\kappa} - 1) / (\sqrt{\kappa} + 1)$:
$\|x_k - x_*\|_A \le \frac{2 q^k}{1 + q^{2k}} \|x_0 - x_*\|_A$. -/
theorem energyNorm_cgIterate_sub_le_chebyshev_sharp {A : Matrix I I 𝕜} (hA : A.PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (heig : ∀ i : I, IsHermitian.eigenvalues hA.isHermitian i ∈ Set.Icc μ L)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let κ := L / μ
    let q := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    A.energyNorm (A.cgIterate b x₀ k - x_star) ≤
      (2 * q ^ k / (1 + q ^ (2 * k))) * A.energyNorm (x₀ - x_star) := by
  intro x_star κ q
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [cgIterate_zero, pow_zero, mul_zero, mul_one]; norm_num
  rcases eq_or_lt_of_le hμL with rfl | hlt
  · rw [show q = 0 by simp [q, κ, div_self hμ.ne'], zero_pow hk0,
      zero_pow (mul_ne_zero two_ne_zero hk0), mul_zero, add_zero, zero_div, zero_mul]
    have hweak := energyNorm_cgIterate_sub_le_chebyshev hA hμ le_rfl heig b x₀ k
    dsimp only at hweak
    rwa [div_self hμ.ne', Real.sqrt_one, sub_self, zero_div, zero_pow hk0, mul_zero, zero_mul]
      at hweak
  · obtain ⟨pR, hpR_mem, hpR_bound⟩ := exists_residualPoly_abs_eval_le_chebyshev_sharp hμ hlt k
    have ⟨hpR_deg, hpR0⟩ := Polynomial.mem_residualPolySet_iff.mp hpR_mem
    let p : 𝕜[X] := pR.map (algebraMap ℝ 𝕜)
    have heval_map : ∀ t : ℝ, p.eval (t : 𝕜) = ((pR.eval t : ℝ) : 𝕜) := fun t ↦ by
      rw [show p = pR.map (algebraMap ℝ 𝕜) from rfl, eval_map, ← aeval_def,
        aeval_algebraMap_apply]; rfl
    have hp_mem : p ∈ Polynomial.residualPolySet 𝕜 k := Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr (degree_map_le.trans (Polynomial.mem_degreeLE.mp hpR_deg)),
        by simpa only [RCLike.ofReal_zero, hpR0, RCLike.ofReal_one] using heval_map 0⟩
    have hq_pos : 0 < q := div_pos (sub_pos.mpr
      (by rw [Real.lt_sqrt zero_le_one, one_pow]; exact (one_lt_div hμ).mpr hlt)) (by positivity)
    exact ((isLeast_energyNorm_cgIterate_sub hA b x₀ k).2 ⟨p, hp_mem, rfl⟩).trans
      (energyNorm_aeval_le' hA.posSemidef p (by positivity)
        (fun i ↦ by rw [heval_map _, RCLike.norm_ofReal]; exact hpR_bound _ (heig i)) (x₀ - x_star))

/-- The **split-preconditioned operator** $K^{1/2} A K^{1/2}$ associated with $A$ and $K$. -/
noncomputable def pcgPrecondMatrix (A K : Matrix I I 𝕜) : Matrix I I 𝕜 :=
  CFC.sqrt K * A * CFC.sqrt K

/-- Definitional expansion of `Matrix.pcgPrecondMatrix`. -/
theorem pcgPrecondMatrix_def (A K : Matrix I I 𝕜) :
    A.pcgPrecondMatrix K = CFC.sqrt K * A * CFC.sqrt K := by
  rfl

@[simp, grind =] theorem pcgPrecondMatrix_one (A : Matrix I I 𝕜) : A.pcgPrecondMatrix 1 = A := by
  simp [pcgPrecondMatrix_def, CFC.sqrt_one]

/-- Positive definiteness of the split-preconditioned matrix $K^{1/2} A K^{1/2}$. -/
theorem posDef_pcgPrecondMatrix {A K : Matrix I I 𝕜} (hA : A.PosDef) (hK : K.PosDef) :
    (A.pcgPrecondMatrix K).PosDef := by
  rw [pcgPrecondMatrix_def]
  have hS_herm : (CFC.sqrt K).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
  simpa only [hS_herm.eq] using hA.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff_isUnit.mpr (isUnit_sqrt_of_posDef' hK))

/-- The **$k$-th Preconditioned Conjugate Gradient (PCG) iterate** for $A x = b$ with SPD
preconditioner $K$, defined via $K^{1/2} A K^{1/2} (K^{-1/2} x) = K^{1/2} b$. -/
noncomputable def pcgIterate (A K : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    EuclideanSpace 𝕜 I :=
  let S := CFC.sqrt K
  S.toEuclideanLin ((A.pcgPrecondMatrix K).cgIterate (S.toEuclideanLin b)
    (S⁻¹.toEuclideanLin x₀) k)

/-- Definitional expansion of `Matrix.pcgIterate`. -/
theorem pcgIterate_def (A K : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.pcgIterate K b x₀ k = (CFC.sqrt K).toEuclideanLin ((A.pcgPrecondMatrix K).cgIterate
      ((CFC.sqrt K).toEuclideanLin b) ((CFC.sqrt K)⁻¹.toEuclideanLin x₀) k) := by
  rfl

@[simp, grind =] theorem pcgIterate_one (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.pcgIterate 1 b x₀ k = A.cgIterate b x₀ k := by
  simp [pcgIterate_def, CFC.sqrt_one]

@[simp, grind =] theorem pcgIterate_zero {A K : Matrix I I 𝕜} (hK : K.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) : A.pcgIterate K b x₀ 0 = x₀ := by
  rw [pcgIterate_def, cgIterate_zero]
  exact (toEuclideanLin_inv_mul_apply (isUnit_sqrt_of_posDef' hK) x₀).2

/-- Energy-norm invariance under split preconditioning:
$\|y\|_{K^{1/2} A K^{1/2}} = \|K^{1/2} y\|_A$. -/
theorem energyNorm_pcgPrecondMatrix_eq (A K : Matrix I I 𝕜) (y : EuclideanSpace 𝕜 I) :
    (A.pcgPrecondMatrix K).energyNorm y = A.energyNorm ((CFC.sqrt K).toEuclideanLin y) := by
  have hS_herm : (CFC.sqrt K).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
  rw [energyNorm_def, energyNorm_def, pcgPrecondMatrix_def, Matrix.mul_assoc,
    toEuclideanLin_mul_apply', ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, hS_herm.eq, toEuclideanLin_mul_apply']

/-- **Spectral containment of $K^{1/2} A K^{1/2}$ from Rayleigh equivalence**: if
$\mu \mathrm{Re}\langle w, K^{-1} w \rangle \le \mathrm{Re}\langle w, A w \rangle \le
L \mathrm{Re}\langle w, K^{-1} w \rangle$ for all $w$, then every eigenvalue of
$K^{1/2} A K^{1/2}$ lies in $[\mu, L]$. -/
theorem eigenvalues_pcgPrecondMatrix_mem_Icc {A K : Matrix I I 𝕜} (hA : A.PosDef) (hK : K.PosDef)
    {μ L : ℝ} (h_rayleigh : ∀ w : EuclideanSpace 𝕜 I,
      μ * RCLike.re ⟪w, K⁻¹.toEuclideanLin w⟫_𝕜 ≤ RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜 ∧
      RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜 ≤ L * RCLike.re ⟪w, K⁻¹.toEuclideanLin w⟫_𝕜)
    (i : I) :
    IsHermitian.eigenvalues (posDef_pcgPrecondMatrix hA hK).isHermitian i ∈ Set.Icc μ L := by
  let Ahat := A.pcgPrecondMatrix K
  have hAhat : Ahat.PosDef := posDef_pcgPrecondMatrix hA hK
  let S := CFC.sqrt K
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
  have hS_unit : IsUnit S := isUnit_sqrt_of_posDef' hK
  have hKinv : K⁻¹ = S⁻¹ * S⁻¹ := Matrix.inv_eq_right_inv <| by
    have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
    rw [← CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg,
      show (S * S) * (S⁻¹ * S⁻¹) = S * ((S * S⁻¹) * S⁻¹) by simp only [Matrix.mul_assoc],
      mul_nonsing_inv S hdet, Matrix.one_mul, mul_nonsing_inv S hdet]
  let v : EuclideanSpace 𝕜 I := hAhat.isHermitian.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hAhat.isHermitian.eigenvectorBasis.orthonormal.1 i
  have hv_eig : Ahat.toEuclideanLin v = (hAhat.isHermitian.eigenvalues i : 𝕜) • v := by
    apply WithLp.ofLp_injective 2
    simpa [v, toEuclideanLin] using hAhat.isHermitian.mulVec_eigenvectorBasis i
  let w : EuclideanSpace 𝕜 I := S.toEuclideanLin v
  have hw_A : RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜 = hAhat.isHermitian.eigenvalues i := by
    have h1 : ⟪w, A.toEuclideanLin w⟫_𝕜 = ⟪v, Ahat.toEuclideanLin v⟫_𝕜 := by
      change ⟪S.toEuclideanLin v, A.toEuclideanLin (S.toEuclideanLin v)⟫_𝕜 =
        ⟪v, (S * A * S).toEuclideanLin v⟫_𝕜
      rw [Matrix.mul_assoc, toEuclideanLin_mul_apply', ← LinearMap.adjoint_inner_right,
        ← toEuclideanLin_conjTranspose_eq_adjoint, hS_herm.eq, toEuclideanLin_mul_apply']
    rw [h1, hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]; simp
  have hw_Kinv : RCLike.re ⟪w, K⁻¹.toEuclideanLin w⟫_𝕜 = 1 := by
    have h1 : ⟪w, K⁻¹.toEuclideanLin w⟫_𝕜 = ⟪v, v⟫_𝕜 := by
      change ⟪S.toEuclideanLin v, K⁻¹.toEuclideanLin (S.toEuclideanLin v)⟫_𝕜 = ⟪v, v⟫_𝕜
      rw [hKinv, toEuclideanLin_mul_apply', (toEuclideanLin_inv_mul_apply hS_unit v).1,
        ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
        hS_herm.inv.eq, (toEuclideanLin_inv_mul_apply hS_unit v).1]
    rw [h1, inner_self_eq_norm_sq_to_K, hv_norm]; simp
  have h := h_rayleigh w
  rw [hw_A, hw_Kinv, mul_one, mul_one] at h
  exact h

/-- **Sharp Chebyshev convergence bound for Preconditioned Conjugate Gradients (PCG)**:
$\|x_k - x_*\|_A \le \frac{2 q^k}{1 + q^{2k}} \|x_0 - x_*\|_A$. -/
theorem energyNorm_pcgIterate_sub_le_chebyshev_sharp {A K : Matrix I I 𝕜}
    (hA : A.PosDef) (hK : K.PosDef) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (h_rayleigh : ∀ w : EuclideanSpace 𝕜 I,
      μ * RCLike.re ⟪w, K⁻¹.toEuclideanLin w⟫_𝕜 ≤ RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜 ∧
      RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜 ≤ L * RCLike.re ⟪w, K⁻¹.toEuclideanLin w⟫_𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let κ := L / μ
    let q := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    A.energyNorm (A.pcgIterate K b x₀ k - x_star) ≤
      (2 * q ^ k / (1 + q ^ (2 * k))) * A.energyNorm (x₀ - x_star) := by
  intro x_star κ q
  let Ahat := A.pcgPrecondMatrix K
  let S := CFC.sqrt K
  have hS_unit : IsUnit S := isUnit_sqrt_of_posDef' hK
  have hAhat_inv : Ahat⁻¹ = S⁻¹ * A⁻¹ * S⁻¹ := Matrix.inv_eq_right_inv <| by
    have hSdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
    have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
    change S * A * S * (S⁻¹ * A⁻¹ * S⁻¹) = 1
    rw [show S * A * S * (S⁻¹ * A⁻¹ * S⁻¹) = S * (A * ((S * S⁻¹) * A⁻¹)) * S⁻¹ by
          simp only [Matrix.mul_assoc],
      mul_nonsing_inv S hSdet, Matrix.one_mul, mul_nonsing_inv A hAdet, Matrix.mul_one,
      mul_nonsing_inv S hSdet]
  have hy_star : Ahat⁻¹.toEuclideanLin (S.toEuclideanLin b) = S⁻¹.toEuclideanLin x_star := by
    dsimp only [x_star]
    rw [hAhat_inv, toEuclideanLin_mul_apply', toEuclideanLin_mul_apply',
      (toEuclideanLin_inv_mul_apply hS_unit b).1]
  have hlhs : A.energyNorm (A.pcgIterate K b x₀ k - x_star) =
      Ahat.energyNorm (Ahat.cgIterate (S.toEuclideanLin b) (S⁻¹.toEuclideanLin x₀) k -
        Ahat⁻¹.toEuclideanLin (S.toEuclideanLin b)) := by
    rw [pcgIterate_def, energyNorm_pcgPrecondMatrix_eq, map_sub, hy_star,
      (toEuclideanLin_inv_mul_apply hS_unit x_star).2]
  have hrhs : A.energyNorm (x₀ - x_star) =
      Ahat.energyNorm (S⁻¹.toEuclideanLin x₀ - Ahat⁻¹.toEuclideanLin (S.toEuclideanLin b)) := by
    rw [energyNorm_pcgPrecondMatrix_eq, map_sub, hy_star,
      (toEuclideanLin_inv_mul_apply hS_unit x₀).2, (toEuclideanLin_inv_mul_apply hS_unit x_star).2]
  rw [hlhs, hrhs]
  exact energyNorm_cgIterate_sub_le_chebyshev_sharp (posDef_pcgPrecondMatrix hA hK) hμ hμL
    (eigenvalues_pcgPrecondMatrix_mem_Icc hA hK h_rayleigh)
    (S.toEuclideanLin b) (S⁻¹.toEuclideanLin x₀) k

/-- **Standard $2 q^k$ Chebyshev convergence bound for PCG**. -/
theorem energyNorm_pcgIterate_sub_le_chebyshev {A K : Matrix I I 𝕜}
    (hA : A.PosDef) (hK : K.PosDef) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (h_rayleigh : ∀ w : EuclideanSpace 𝕜 I,
      μ * RCLike.re ⟪w, K⁻¹.toEuclideanLin w⟫_𝕜 ≤ RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜 ∧
      RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜 ≤ L * RCLike.re ⟪w, K⁻¹.toEuclideanLin w⟫_𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let κ := L / μ
    let q := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    A.energyNorm (A.pcgIterate K b x₀ k - x_star) ≤ 2 * q ^ k * A.energyNorm (x₀ - x_star) := by
  intro x_star κ q
  have hsharp := energyNorm_pcgIterate_sub_le_chebyshev_sharp hA hK hμ hμL h_rayleigh b x₀ k
  dsimp only at hsharp
  have hκ_pos : 0 < κ := div_pos (lt_of_lt_of_le hμ hμL) hμ
  have hq_nonneg : 0 ≤ q := div_nonneg (sub_nonneg.mpr
    (by rw [Real.le_sqrt zero_le_one hκ_pos.le, one_pow]; exact (one_le_div hμ).mpr hμL))
    (by positivity)
  exact hsharp.trans (mul_le_mul_of_nonneg_right
    (div_le_self (by positivity) (le_add_of_nonneg_right (pow_nonneg hq_nonneg _)))
    (A.energyNorm_nonneg _))

end PCGChebyshev

/-! ### Erratum 1 Counterexamples (`Quasi_Opt_Parabolic.tex`, Section 7.1, line 1412) -/

section PCGErratumCounterexample

private lemma cgIterate_one_diag_one_four (a₀ a₁ α : ℝ)
    (horth : (a₀ - α * a₀) * a₀ + 4 * ((a₁ - 4 * α * a₁) * (4 * a₁)) = 0) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a₀, a₁]
    A.pcgIterate 1 0 x₀ 1 = WithLp.toLp 2 ![a₀ - α * a₀, a₁ - 4 * α * a₁] := by
  intro A x₀
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a₀ - α * a₀, a₁ - 4 * α * a₁]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hA_mul : ∀ v : EuclideanSpace ℝ (Fin 2),
      A.toEuclideanLin v = WithLp.toLp 2 ![v.ofLp 0, 4 * v.ofLp 1] := fun v ↦ by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [A, toEuclideanLin, Matrix.mulVec, dotProduct]
  have hA_inner : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + 4 * (u.ofLp 1 * v.ofLp 1) := fun u v ↦ by
    rw [hA_mul v, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, star_trivial]; norm_num; ring
  let r₀ : EuclideanSpace ℝ (Fin 2) := 0 - A.toEuclideanLin x₀
  have hr₀ : r₀ = WithLp.toLp 2 ![-a₀, -4 * a₁] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [r₀, hA_mul, x₀]
  have hx₁_sub : x₁ - x₀ = α • r₀ := by
    apply WithLp.ofLp_injective 2; ext i; (fin_cases i <;> simp [x₁, x₀, hr₀]); ring
  have hx₁_mem : x₁ - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ 1 :=
    Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr
      ⟨C α, Polynomial.mem_degreeLT.mpr (degree_C_le.trans_lt (by decide)), by simp [hx₁_sub]⟩
  have hx₁_orth : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ 1,
      ⟪(0 : EuclideanSpace ℝ (Fin 2)) - A.toEuclideanLin x₁, w⟫_ℝ = 0 := by
    intro w hw
    rcases Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hw with ⟨p, hp, rfl⟩
    have hp_deg : p.natDegree = 0 := by
      have hlt := Polynomial.mem_degreeLT.mp hp
      by_cases hp0 : p = 0
      · simp [hp0]
      · rw [Polynomial.degree_eq_natDegree hp0] at hlt
        exact Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hlt)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg, aeval_C, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, inner_smul_right, zero_sub, inner_neg_left,
      real_inner_comm, hA_inner]
    have horth0 : r₀.ofLp 0 * x₁.ofLp 0 + 4 * (r₀.ofLp 1 * x₁.ofLp 1) = 0 := by
      simp only [hr₀, x₁, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    rw [horth0, neg_zero, mul_zero]
  simpa only [pcgIterate_one] using
    (((existsUnique_cgIterate_orthog hA 0 x₀ 1).2 x₁ hx₁_mem).2.mp hx₁_orth).symm

/-- **Sharp $2 \times 2$ counterexample to $(2 \kappa^k)/(1 + \kappa^{2k})$**: for
$A = \mathrm{diag}(1, 4)$, $K = I$, $b = 0$, $x_0 = (4, 1)$, $\kappa = 4$, $q = 1/3$, the $1$-step
PCG iterate is $x_1 = (12/5, -3/5)$ with $\|e_1\|_A / \|e_0\|_A = 3/5 = 2 q / (1 + q^2) > 8/17$. -/
theorem exists_pcg_erratum_counterexample_fin_two :
    ∃ (A K : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ K.PosDef ∧
      (∀ w : EuclideanSpace ℝ (Fin 2),
        1 * RCLike.re ⟪w, K⁻¹.toEuclideanLin w⟫_ℝ ≤ RCLike.re ⟪w, A.toEuclideanLin w⟫_ℝ ∧
        RCLike.re ⟪w, A.toEuclideanLin w⟫_ℝ ≤ 4 * RCLike.re ⟪w, K⁻¹.toEuclideanLin w⟫_ℝ) ∧
      let κ : ℝ := 4
      let q : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
      let x_star := A⁻¹.toEuclideanLin b
      let x₁ := A.pcgIterate K b x₀ 1
      x₁ = WithLp.toLp 2 ![12 / 5, -3 / 5] ∧
      A.energyNorm (x₁ - x_star) / A.energyNorm (x₀ - x_star) = 3 / 5 ∧
      2 * q ^ 1 / (1 + q ^ (2 * 1)) = 3 / 5 ∧
      2 * κ ^ 1 / (1 + κ ^ (2 * 1)) = 8 / 17 ∧
      2 * κ ^ 1 / (1 + κ ^ (2 * 1)) <
        A.energyNorm (x₁ - x_star) / A.energyNorm (x₀ - x_star) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let K : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
  let x₁_cand : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![12 / 5, -3 / 5]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hA_inner : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v, A.toEuclideanLin v⟫_ℝ = v.ofLp 0 * v.ofLp 0 + 4 * (v.ofLp 1 * v.ofLp 1) := fun v ↦ by
    have hAv : A.toEuclideanLin v = WithLp.toLp 2 ![v.ofLp 0, 4 * v.ofLp 1] := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [A, toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [hAv, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, star_trivial]; norm_num; ring
  have hrayleigh : ∀ w : EuclideanSpace ℝ (Fin 2),
      1 * RCLike.re ⟪w, K⁻¹.toEuclideanLin w⟫_ℝ ≤ RCLike.re ⟪w, A.toEuclideanLin w⟫_ℝ ∧
      RCLike.re ⟪w, A.toEuclideanLin w⟫_ℝ ≤ 4 * RCLike.re ⟪w, K⁻¹.toEuclideanLin w⟫_ℝ := fun w ↦ by
    have hKw : ⟪w, K⁻¹.toEuclideanLin w⟫_ℝ = w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1 := by
      rw [show K⁻¹.toEuclideanLin w = w by simp [K, toEuclideanLin],
        EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two]
    simp only [RCLike.re_to_real, hKw, hA_inner]
    constructor <;> nlinarith [mul_self_nonneg (w.ofLp 0), mul_self_nonneg (w.ofLp 1)]
  have hpcg1 : A.pcgIterate K b x₀ 1 = x₁_cand := by
    have h := cgIterate_one_diag_one_four 4 1 (2 / 5) (by norm_num)
    dsimp only at h; convert h using 2; ext i; fin_cases i <;> norm_num
  have he₀_norm : A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) = Real.sqrt 20 := by
    rw [show A⁻¹.toEuclideanLin b = 0 by simp [b], sub_zero, energyNorm_def, RCLike.re_to_real,
      hA_inner]; simp only [x₀]; norm_num
  have he₁_norm : A.energyNorm (x₁_cand - A⁻¹.toEuclideanLin b) = Real.sqrt (36 / 5) := by
    rw [show A⁻¹.toEuclideanLin b = 0 by simp [b], sub_zero, energyNorm_def, RCLike.re_to_real,
      hA_inner]; simp only [x₁_cand]; norm_num
  have hratio : A.energyNorm (x₁_cand - A⁻¹.toEuclideanLin b) /
      A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) = 3 / 5 := by
    rw [he₁_norm, he₀_norm, ← Real.sqrt_div (by norm_num),
      show (36 / 5 : ℝ) / 20 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq_val : (Real.sqrt (4 : ℝ) - 1) / (Real.sqrt (4 : ℝ) + 1) = 1 / 3 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨A, K, b, x₀, hA, Matrix.PosDef.one, hrayleigh, hpcg1, by rw [hpcg1]; exact hratio,
    by rw [hq_val]; norm_num, by norm_num, by rw [hpcg1, hratio]; norm_num⟩

/-- Companion counterexample at $x_0 = (2, 1)$ for $A = \mathrm{diag}(1, 4)$, $K = I$, $b = 0$:
$x_1 = (24/17, -3/17)$ and $\|e_1\|_A / \|e_0\|_A = 3 / \sqrt{34} > 8 / 17$. -/
theorem exists_pcg_erratum_counterexample_two_one :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let x₁ := A.pcgIterate 1 0 x₀ 1
    x₁ = WithLp.toLp 2 ![24 / 17, -3 / 17] ∧ (8 / 17 : ℝ) < A.energyNorm x₁ / A.energyNorm x₀ := by
  intro A x₀ x₁
  let x₁_cand : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![24 / 17, -3 / 17]
  have hx₁ : x₁ = x₁_cand := by
    have h := cgIterate_one_diag_one_four 2 1 (5 / 17) (by norm_num)
    dsimp only at h; convert h using 2; ext i; fin_cases i <;> norm_num
  have hA_inner : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v, A.toEuclideanLin v⟫_ℝ = v.ofLp 0 * v.ofLp 0 + 4 * (v.ofLp 1 * v.ofLp 1) := fun v ↦ by
    have hAv : A.toEuclideanLin v = WithLp.toLp 2 ![v.ofLp 0, 4 * v.ofLp 1] := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [A, toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [hAv, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, star_trivial]; norm_num; ring
  have he₀ : A.energyNorm x₀ = Real.sqrt 8 := by
    rw [energyNorm_def, RCLike.re_to_real, hA_inner]; simp only [x₀]; norm_num
  have he₁ : A.energyNorm x₁_cand = Real.sqrt (36 / 17) := by
    rw [energyNorm_def, RCLike.re_to_real, hA_inner]; simp only [x₁_cand]; norm_num
  refine ⟨hx₁, ?_⟩
  rw [hx₁, he₁, he₀, ← Real.sqrt_div (by norm_num),
    ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 17)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end PCGErratumCounterexample

end Matrix
