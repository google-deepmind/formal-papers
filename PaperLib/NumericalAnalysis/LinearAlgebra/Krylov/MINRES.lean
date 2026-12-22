module

public import PaperLib.NumericalAnalysis.FiniteElement.MinimalResidual
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Minimal Residual Method (MINRES) for Symmetric Indefinite Operators
Operator condition numbers on normed spaces, MINRES iterates and variational/residual-polynomial
optimality on finite-dimensional real inner-product spaces, two-interval symmetric Chebyshev
approximation, self-adjoint spectral MINRES convergence (Mardal--Winther 2011, Theorem 2.2;
Greenbaum 1997, Theorem 3.1.1; Elman--Silvester--Wathen 2014), $B^{-1}$-inner-product
preconditioned MINRES for SPD Riesz preconditioners $B : X^* \to X$ and symmetric isomorphisms
$A : X \xrightarrow{\sim} X^*$, and dimension-$2$ sharpness and non-vacuity witnesses.

## Main declarations
- `Polynomial.exists_residualPoly_abs_eval_le_symm_chebyshev`; `ContinuousLinearEquiv.condNumber`.
- `ContinuousLinearEquiv.minresIterate`, `isLeast_norm_sub_minresIterate`,
  `isLeast_residualPolySet_norm_sub_minresIterate`, `norm_aeval_le_of_isSymmetric`,
  `norm_sub_minresIterate_le_chebyshev`, `norm_sub_minresIterate_le_condNumber`,
  `norm_sub_minresIterate_le_of_bounds`, `exists_indefinite_minresIterate_one_eq`.
- `ContinuousLinearMap.WithRieszInner`, `IsRieszPreconditioner.precondMinresIterate`,
  `isLeast_rieszDualNorm_sub_precondMinres`, `sqrt_sub_precondMinres_le_condNumber`,
  `sqrt_sub_precondMinres_le_of_condNumber_le`, `exists_precondMinres_fin_two`.

## References

* Xue-Cheng Tai, Ragnar Winther, Xiaodi Zhang, Weiying Zheng, *A Uniform Preconditioner for a
  Newton Algorithm for Total Variation Minimization and Minimum-Surface Problems*,
  arXiv:2208.01390 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial
private lemma sub_one_div_add_one_pow_le {κ₁ κ₂ : ℝ} (h1 : 1 ≤ κ₁) (h12 : κ₁ ≤ κ₂) (k : ℕ) :
    ((κ₁ - 1) / (κ₁ + 1)) ^ k ≤ ((κ₂ - 1) / (κ₂ + 1)) ^ k :=
  pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr h1) (by linarith))
    (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith) k

/-! ### 1. Two-Interval Symmetric Chebyshev Residual Polynomials -/

namespace Polynomial

private lemma chebyshev_T_eval_half_add_inv {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ k := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ k
    rw [hrec]; simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [chebyshev_T_eval_half_add_inv hz (k + 1), chebyshev_T_eval_half_add_inv hz k]
    have h1 : z ^ (k + 2) = z * z ^ (k + 1) := by ring
    have h2 : (z⁻¹) ^ (k + 2) = z⁻¹ * (z⁻¹) ^ (k + 1) := by ring
    have h3 : z * (z⁻¹) ^ (k + 1) = (z⁻¹) ^ k := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have h4 : z⁻¹ * z ^ (k + 1) = z ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    linear_combination -h1 / 2 - h2 / 2 + h3 / 2 + h4 / 2

/-- **Two-interval symmetric Chebyshev residual polynomial bound**: for $0 < a \le b$ and
$m \in \mathbb{N}$, there exists $p \in \mathcal{P}_m^{(1)}(\mathbb{R})$ with
$|p(t)| \le 2 ((b / a - 1) / (b / a + 1))^{\lfloor m / 2 \rfloor}$ whenever $a \le |t| \le b$. -/
theorem exists_residualPoly_abs_eval_le_symm_chebyshev {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (m : ℕ) :
    ∃ p ∈ Polynomial.residualPolySet ℝ m, ∀ t : ℝ, a ≤ |t| → |t| ≤ b →
      |p.eval t| ≤ 2 * (((b / a) - 1) / ((b / a) + 1)) ^ (m / 2) := by
  let k := m / 2
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [div_self ha.ne', sub_self, zero_div]
    rcases eq_or_ne k 0 with hk0 | hk
    · refine ⟨1, Polynomial.one_mem_residualPolySet m, fun t _ _ ↦ ?_⟩
      change |eval t 1| ≤ 2 * (0 : ℝ) ^ k; rw [hk0, pow_zero, mul_one, eval_one, abs_one]; norm_num
    · have hm2 : 2 ≤ m := by omega
      let p : ℝ[X] := 1 - C ((a ^ 2)⁻¹) * X ^ 2
      have hp_deg : p.natDegree ≤ m := ((natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))).trans hm2
      refine ⟨p, Polynomial.mem_residualPolySet_iff.mpr
        ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le hp_deg), by simp [p]⟩,
        fun t ht1 ht2 ↦ ?_⟩
      have htsq : t ^ 2 = a ^ 2 := by rw [← sq_abs, le_antisymm ht2 ht1]
      change |p.eval t| ≤ 2 * (0 : ℝ) ^ k
      rw [zero_pow hk, mul_zero, show p.eval t = 0 by
        simp only [p, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, htsq,
          inv_mul_cancel₀ (sq_pos_of_pos ha).ne', sub_self], abs_zero]
  · let κ : ℝ := b / a; have hκ : 1 < κ := (one_lt_div ha).mpr hlt
    let γ : ℝ := (κ - 1) / (κ + 1)
    have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hκ) (by linarith)
    have hsub_pos : 0 < b ^ 2 - a ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hlt ha.le two_ne_zero)
    let ψ : ℝ[X] := C ((b ^ 2 + a ^ 2) / (b ^ 2 - a ^ 2)) - C (2 / (b ^ 2 - a ^ 2)) * X
    have hψ_natDeg : ψ.natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    have hψ0 : ψ.eval 0 = (γ⁻¹ + (γ⁻¹)⁻¹) / 2 := by
      simp only [ψ, eval_sub, eval_C, eval_mul, eval_X, mul_zero, sub_zero, inv_inv, γ]
      have hb : b = κ * a := (div_mul_cancel₀ b ha.ne').symm
      have hκ_sub : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ.ne'
      have hκ_add : κ + 1 ≠ 0 := by linarith
      have hκ2 : κ ^ 2 - 1 ≠ 0 := by nlinarith
      rw [hb, inv_div]; field_simp [ha.ne', hκ_sub, hκ_add, hκ2]; ring
    let Q : ℝ[X] := (Polynomial.Chebyshev.T ℝ k).comp ψ
    have hQ0_ge : (γ⁻¹) ^ k / 2 ≤ Q.eval 0 := by
      rw [show Q.eval 0 = ((γ⁻¹) ^ k + γ ^ k) / 2 by
        rw [eval_comp, hψ0, chebyshev_T_eval_half_add_inv (inv_ne_zero hγ_pos.ne') k, inv_inv]]
      linarith [pow_nonneg hγ_pos.le k]
    have hQ0_pos : 0 < Q.eval 0 := lt_of_lt_of_le (by positivity) hQ0_ge
    let q : ℝ[X] := C (Q.eval 0)⁻¹ * Q; let p : ℝ[X] := q.comp (X ^ 2)
    have hq_deg : q.natDegree ≤ k := (natDegree_C_mul_le _ _).trans (by
      rw [natDegree_comp, Polynomial.Chebyshev.natDegree_T ℝ k, Int.natAbs_natCast]
      exact (Nat.mul_le_mul_left k hψ_natDeg).trans (Nat.mul_one k).le)
    have hp_deg : p.natDegree ≤ m := by
      have h1 : p.natDegree ≤ q.natDegree * (X ^ 2 : ℝ[X]).natDegree := natDegree_comp_le
      rw [natDegree_X_pow 2] at h1; omega
    refine ⟨p, Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le hp_deg), by
        simp [p, q, eval_comp, inv_mul_cancel₀ hQ0_pos.ne']⟩, fun t ht1 ht2 ↦ ?_⟩
    have hψt : |ψ.eval (t ^ 2)| ≤ 1 := by
      rw [show ψ.eval (t ^ 2) = (b ^ 2 + a ^ 2 - 2 * t ^ 2) / (b ^ 2 - a ^ 2) by
        simp only [ψ, eval_sub, eval_C, eval_mul, eval_X]; ring,
        abs_div, abs_of_pos hsub_pos, div_le_one hsub_pos, abs_le]
      have ha2 : a ^ 2 ≤ t ^ 2 := (pow_le_pow_left₀ ha.le ht1 2).trans_eq (sq_abs t)
      have hb2 : t ^ 2 ≤ b ^ 2 := (sq_abs t).symm.trans_le (pow_le_pow_left₀ (abs_nonneg t) ht2 2)
      exact ⟨by linarith, by linarith⟩
    change |p.eval t| ≤ 2 * γ ^ k
    rw [show p.eval t = (Q.eval 0)⁻¹ * (Polynomial.Chebyshev.T ℝ k).eval (ψ.eval (t ^ 2)) by
      simp [p, q, Q, eval_comp], abs_mul, abs_of_pos (inv_pos.mpr hQ0_pos)]
    calc (Q.eval 0)⁻¹ * |(Polynomial.Chebyshev.T ℝ k).eval (ψ.eval (t ^ 2))|
        ≤ (Q.eval 0)⁻¹ * 1 := mul_le_mul_of_nonneg_left
            (Polynomial.Chebyshev.abs_eval_T_real_le_one k hψt) (inv_nonneg.mpr hQ0_pos.le)
      _ ≤ ((γ⁻¹) ^ k / 2)⁻¹ := by rw [mul_one]; exact inv_anti₀ (by positivity) hQ0_ge
      _ = 2 * γ ^ k := by rw [inv_div, div_eq_mul_inv, inv_pow, inv_inv]

end Polynomial

/-! ### 2. Operator Condition Numbers and Spectral Enclosure -/

namespace ContinuousLinearEquiv

section CondNumber
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
/-- The operator condition number $\kappa(T) = \|T\| \|T^{-1}\|$ of $T : X \xrightarrow{\sim} Y$. -/
noncomputable def condNumber (T : X ≃L[𝕜] Y) : ℝ :=
  ‖(T : X →L[𝕜] Y)‖ * ‖(T.symm : Y →L[𝕜] X)‖

/-- Definitional formula $\kappa(T) = \|T\| \|T^{-1}\|$ for `ContinuousLinearEquiv.condNumber`. -/
theorem condNumber_def (T : X ≃L[𝕜] Y) :
    T.condNumber = ‖(T : X →L[𝕜] Y)‖ * ‖(T.symm : Y →L[𝕜] X)‖ := by rfl

/-- The operator condition number $\kappa(T)$ is nonnegative. -/
theorem condNumber_nonneg (T : X ≃L[𝕜] Y) : 0 ≤ T.condNumber :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Taking the inverse equivalence preserves the operator condition number:
$\kappa(T^{-1}) = \kappa(T)$. -/
@[simp, grind =]
theorem condNumber_symm (T : X ≃L[𝕜] Y) : T.symm.condNumber = T.condNumber := mul_comm _ _

/-- On any nontrivial normed space, every isomorphism satisfies $1 \le \kappa(T)$. -/
theorem one_le_condNumber [Nontrivial X] (T : X ≃L[𝕜] Y) : 1 ≤ T.condNumber := by
  have hid : (T.symm : Y →L[𝕜] X).comp (T : X →L[𝕜] Y) = ContinuousLinearMap.id 𝕜 X := by
    ext x; simp
  calc (1 : ℝ) = ‖ContinuousLinearMap.id 𝕜 X‖ := ContinuousLinearMap.norm_id.symm
    _ = ‖(T.symm : Y →L[𝕜] X).comp (T : X →L[𝕜] Y)‖ := by rw [hid]
    _ ≤ ‖(T.symm : Y →L[𝕜] X)‖ * ‖(T : X →L[𝕜] Y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = T.condNumber := mul_comm _ _

/-- On a nontrivial normed space, the identity equivalence has condition number $1$. -/
@[simp, grind =]
theorem condNumber_refl [Nontrivial X] : (ContinuousLinearEquiv.refl 𝕜 X).condNumber = 1 := by
  rw [condNumber_def]; change ‖ContinuousLinearMap.id 𝕜 X‖ * ‖ContinuousLinearMap.id 𝕜 X‖ = 1
  rw [ContinuousLinearMap.norm_id, mul_one]

/-- On a nontrivial normed space, a topological linear isomorphism has positive operator norm. -/
theorem opNorm_pos [Nontrivial X] (T : X ≃L[𝕜] Y) : 0 < ‖(T : X →L[𝕜] Y)‖ :=
  lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    have h1 := T.one_le_condNumber; rw [condNumber_def, ← h0, zero_mul] at h1; linarith

/-- On a nontrivial normed space, the inverse isomorphism has positive operator norm. -/
theorem opNorm_symm_pos [Nontrivial X] (T : X ≃L[𝕜] Y) : 0 < ‖(T.symm : Y →L[𝕜] X)‖ :=
  lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    have h1 := T.one_le_condNumber; rw [condNumber_def, ← h0, mul_zero] at h1; linarith

/-- Submultiplicativity: $\kappa(T_2 \circ T_1) \le \kappa(T_1) \kappa(T_2)$. -/
theorem condNumber_comp_le (T₁ : X ≃L[𝕜] Y) (T₂ : Y ≃L[𝕜] Z) :
    (T₁.trans T₂).condNumber ≤ T₁.condNumber * T₂.condNumber :=
  (mul_le_mul (ContinuousLinearMap.opNorm_comp_le (T₂ : Y →L[𝕜] Z) (T₁ : X →L[𝕜] Y))
    (ContinuousLinearMap.opNorm_comp_le (T₁.symm : Y →L[𝕜] X) (T₂.symm : Z →L[𝕜] Y))
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
    (by rw [condNumber_def, condNumber_def]; ring)

/-- Lower norm coercivity $c \|v\| \le \|T v\|$ ($c > 0$) yields $\|T^{-1}\| \le c^{-1}$. -/
theorem opNorm_symm_le_of_le_norm (T : X ≃L[𝕜] Y) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ v : X, c * ‖v‖ ≤ ‖T v‖) : ‖(T.symm : Y →L[𝕜] X)‖ ≤ c⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y ↦ by
    have h := hlow (T.symm y); rw [T.apply_symm_apply] at h; rwa [inv_mul_eq_div, le_div_iff₀' hc]

/-- Upper bound $\kappa(T) \le C / c$ from $\|T\| \le C$ ($C \ge 0$) and $\|T^{-1}\| \le c^{-1}$. -/
theorem condNumber_le_of_bounds (T : X ≃L[𝕜] Y) {c C : ℝ} (hC : 0 ≤ C)
    (hT : ‖(T : X →L[𝕜] Y)‖ ≤ C) (hTinv : ‖(T.symm : Y →L[𝕜] X)‖ ≤ c⁻¹) : T.condNumber ≤ C / c := by
  rw [condNumber_def, div_eq_mul_inv]; exact mul_le_mul hT hTinv (norm_nonneg _) hC

/-- Every isometric isomorphism on a nontrivial normed space has $\kappa(T) = 1$. -/
theorem condNumber_eq_one_of_isometry [Nontrivial X] (T : X ≃L[𝕜] Y) (hT : Isometry T) :
    T.condNumber = 1 := by
  have hnorm : ∀ x : X, ‖T x‖ = ‖x‖ := fun x ↦ by
    simpa only [dist_zero_right, map_zero] using hT.dist_eq x 0
  have hle1 : ‖(T : X →L[𝕜] Y)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    change ‖T x‖ ≤ 1 * ‖x‖; rw [hnorm, one_mul]
  have hle2 : ‖(T.symm : Y →L[𝕜] X)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun y ↦ by change ‖T.symm y‖ ≤ 1 * ‖y‖; rw [← hnorm (T.symm y), T.apply_symm_apply, one_mul]
  exact le_antisymm ((mul_le_mul hle1 hle2 (norm_nonneg _) zero_le_one).trans (by norm_num))
    T.one_le_condNumber

/-- Every eigenvalue of a topological linear automorphism is nonzero. -/
theorem eigenvalue_ne_zero (T : X ≃L[𝕜] X) {μ : 𝕜} {v : X} (hv : v ≠ 0) (hTv : T v = μ • v) :
    μ ≠ 0 := by
  rintro rfl; rw [zero_smul] at hTv; exact hv (T.injective (hTv.trans (map_zero T).symm))
end CondNumber

section RealEigenvalue
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- Upper spectral enclosure: every real eigenvalue $\mu$ of $T$ satisfies $|\mu| \le \|T\|$. -/
theorem abs_eigenvalue_le_opNorm (T : X ≃L[ℝ] X) {μ : ℝ} {v : X} (hv : v ≠ 0)
    (hTv : T v = μ • v) : |μ| ≤ ‖(T : X →L[ℝ] X)‖ :=
  le_of_mul_le_mul_right (by
    calc |μ| * ‖v‖ = ‖T v‖ := by rw [hTv, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖(T : X →L[ℝ] X)‖ * ‖v‖ := (T : X →L[ℝ] X).le_opNorm v) (norm_pos_iff.mpr hv)

/-- Lower spectral enclosure: every real eigenvalue $\mu$ satisfies $\|T^{-1}\|^{-1} \le |\mu|$. -/
theorem inv_opNorm_symm_le_abs_eigenvalue (T : X ≃L[ℝ] X) {μ : ℝ} {v : X} (hv : v ≠ 0)
    (hTv : T v = μ • v) : ‖(T.symm : X →L[ℝ] X)‖⁻¹ ≤ |μ| := by
  have hmul : 1 ≤ ‖(T.symm : X →L[ℝ] X)‖ * |μ| := le_of_mul_le_mul_right (by
    calc 1 * ‖v‖ = ‖T.symm (T v)‖ := by rw [one_mul, T.symm_apply_apply]
      _ ≤ ‖(T.symm : X →L[ℝ] X)‖ * ‖T v‖ := (T.symm : X →L[ℝ] X).le_opNorm (T v)
      _ = (‖(T.symm : X →L[ℝ] X)‖ * |μ|) * ‖v‖ := by
        rw [hTv, norm_smul, Real.norm_eq_abs, mul_assoc]) (norm_pos_iff.mpr hv)
  have hpos : 0 < ‖(T.symm : X →L[ℝ] X)‖ :=
    lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by rw [← h0, zero_mul] at hmul; linarith
  rwa [inv_le_iff_one_le_mul₀' hpos]

private lemma minresResidual_affineKrylov_eq_image_residualPolySet
    (T : X ≃L[ℝ] X) (b x₀ : X) (m : ℕ) :
    let r₀ := b - T x₀
    {r : X | ∃ y : X, y - x₀ ∈ Module.End.krylovSubspace (T : X →ₗ[ℝ] X) r₀ m ∧ r = b - T y} =
      (fun p : ℝ[X] ↦ (aeval (T : X →ₗ[ℝ] X) p) r₀) '' Polynomial.residualPolySet ℝ m := by
  intro r₀; let fT : Module.End ℝ X := (T : X →ₗ[ℝ] X)
  have hexp : ∀ q : ℝ[X], ∀ v : X, (aeval fT (1 - Polynomial.X * q)) v = v - T ((aeval fT q) v) :=
    fun q v ↦ by
      rw [show aeval fT (1 - Polynomial.X * q) = 1 - fT * aeval fT q by
          simp only [aeval_sub, map_one, map_mul, aeval_X],
        LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp]; rfl
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, Polynomial.mem_residualPolySet_iff_exists_degreeLT]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨q, hq, hqy⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hy
    refine ⟨1 - Polynomial.X * q, ⟨q, hq, rfl⟩, ?_⟩
    change (aeval fT (1 - Polynomial.X * q)) r₀ = b - T y
    rw [hexp q r₀, show (aeval fT q) r₀ = y - x₀ from hqy, map_sub]; simp only [r₀]; abel
  · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨x₀ + (aeval fT q) r₀, by rw [add_sub_cancel_left]; exact
      Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨q, hq, rfl⟩,
      by change (aeval fT (1 - Polynomial.X * q)) r₀ = b - T (x₀ + (aeval fT q) r₀)
         rw [hexp q r₀, map_add]; simp only [r₀]; abel⟩
end RealEigenvalue

/-! ### 3. MINRES Iterate, Variational Optimality, and Chebyshev Convergence -/

section MINRES
open scoped InnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
/-- The $m$-th MINRES iterate $x_m \in x_0 + \mathcal{K}_m(T, b - T x_0)$ for $T x = b$. -/
noncomputable def minresIterate (T : X ≃L[ℝ] X) (b x₀ : X) (m : ℕ) : X :=
  x₀ + T.symm (((Module.End.krylovSubspace (T : X →ₗ[ℝ] X) (b - T x₀) m).map
    (T : X →ₗ[ℝ] X)).starProjection (b - T x₀))

/-- Definitional formula for the $m$-th MINRES iterate
`ContinuousLinearEquiv.minresIterate`. -/
theorem minresIterate_def (T : X ≃L[ℝ] X) (b x₀ : X) (m : ℕ) :
    T.minresIterate b x₀ m = x₀ + T.symm (((Module.End.krylovSubspace (T : X →ₗ[ℝ] X)
      (b - T x₀) m).map (T : X →ₗ[ℝ] X)).starProjection (b - T x₀)) := by rfl

/-- At $m = 0$, the MINRES iterate equals the initial vector $x_0$. -/
@[simp, grind =]
theorem minresIterate_zero (T : X ≃L[ℝ] X) (b x₀ : X) : T.minresIterate b x₀ 0 = x₀ := by
  simp [minresIterate_def]

/-- Every MINRES iterate $x_m$ satisfies $x_m - x_0 \in \mathcal{K}_m(T, b - T x_0)$. -/
theorem minresIterate_sub_mem_krylovSubspace (T : X ≃L[ℝ] X) (b x₀ : X) (m : ℕ) :
    T.minresIterate b x₀ m - x₀ ∈ Module.End.krylovSubspace (T : X →ₗ[ℝ] X) (b - T x₀) m := by
  let W := (Module.End.krylovSubspace (T : X →ₗ[ℝ] X) (b - T x₀) m).map (T : X →ₗ[ℝ] X)
  rcases Submodule.mem_map.mp (Submodule.starProjection_apply_mem W (b - T x₀)) with ⟨u, hu, hu_eq⟩
  have heq : T.minresIterate b x₀ m - x₀ = u := by
    rw [minresIterate_def, add_sub_cancel_left]
    change T.symm (W.starProjection (b - T x₀)) = u; rw [← hu_eq]; exact T.symm_apply_apply u
  exact heq ▸ hu

/-- Petrov--Galerkin residual orthogonality: $\langle b - T x_m, T w \rangle = 0$ on
$\mathcal{K}_m(T, b - T x_0)$. -/
theorem minresIterate_orthog (T : X ≃L[ℝ] X) (b x₀ : X) (m : ℕ) {w : X}
    (hw : w ∈ Module.End.krylovSubspace (T : X →ₗ[ℝ] X) (b - T x₀) m) :
    ⟪b - T (T.minresIterate b x₀ m), T w⟫_ℝ = 0 := by
  let r₀ := b - T x₀; let W := (Module.End.krylovSubspace (T : X →ₗ[ℝ] X) r₀ m).map (T : X →ₗ[ℝ] X)
  rw [show b - T (T.minresIterate b x₀ m) = r₀ - W.starProjection r₀ by
    rw [minresIterate_def, map_add, T.apply_symm_apply]; simp only [r₀]; abel]
  exact Submodule.starProjection_inner_eq_zero r₀ (T w) (Submodule.mem_map_of_mem hw)

/-- **Variational optimality of MINRES**: minimizes `‖b - T y‖` over `x₀ + K_m(T, b - T x₀)`. -/
theorem isLeast_norm_sub_minresIterate (T : X ≃L[ℝ] X) (b x₀ : X) (m : ℕ) :
    IsLeast {t : ℝ | ∃ y : X,
        y - x₀ ∈ Module.End.krylovSubspace (T : X →ₗ[ℝ] X) (b - T x₀) m ∧ t = ‖b - T y‖}
      ‖b - T (T.minresIterate b x₀ m)‖ := by
  refine ⟨⟨T.minresIterate b x₀ m, T.minresIterate_sub_mem_krylovSubspace b x₀ m, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hdiff : T.minresIterate b x₀ m - y ∈
      Module.End.krylovSubspace (T : X →ₗ[ℝ] X) (b - T x₀) m := by
    rw [show T.minresIterate b x₀ m - y = (T.minresIterate b x₀ m - x₀) - (y - x₀) by abel]
    exact Submodule.sub_mem _ (T.minresIterate_sub_mem_krylovSubspace b x₀ m) hy
  have hpyth : ‖b - T y‖ ^ 2 =
      ‖b - T (T.minresIterate b x₀ m)‖ ^ 2 + ‖T (T.minresIterate b x₀ m - y)‖ ^ 2 := by
    rw [show b - T y = (b - T (T.minresIterate b x₀ m)) + T (T.minresIterate b x₀ m - y) by
        rw [map_sub]; abel, sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (T.minresIterate_orthog b x₀ m hdiff)]
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖T (T.minresIterate b x₀ m - y)‖]) (norm_nonneg _)

/-- **Residual-polynomial optimality of MINRES**: `‖b - T x_m‖` attains the minimum of
`‖p(T)(b - T x₀)‖` over `p ∈ Polynomial.residualPolySet ℝ m`. -/
theorem isLeast_residualPolySet_norm_sub_minresIterate (T : X ≃L[ℝ] X) (b x₀ : X) (m : ℕ) :
    IsLeast ((fun p : ℝ[X] ↦ ‖(aeval (T : X →ₗ[ℝ] X) p) (b - T x₀)‖) ''
        Polynomial.residualPolySet ℝ m) ‖b - T (T.minresIterate b x₀ m)‖ := by
  have hres := minresResidual_affineKrylov_eq_image_residualPolySet T b x₀ m
  have hset : {t : ℝ | ∃ y : X,
      y - x₀ ∈ Module.End.krylovSubspace (T : X →ₗ[ℝ] X) (b - T x₀) m ∧ t = ‖b - T y‖} =
      (fun p : ℝ[X] ↦ ‖(aeval (T : X →ₗ[ℝ] X) p) (b - T x₀)‖) ''
        Polynomial.residualPolySet ℝ m := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
    · rintro ⟨y, hy, rfl⟩
      have hmem : b - T y ∈ (fun p : ℝ[X] ↦ (aeval (T : X →ₗ[ℝ] X) p) (b - T x₀)) ''
          Polynomial.residualPolySet ℝ m := by rw [← hres]; exact ⟨y, hy, rfl⟩
      rcases hmem with ⟨p, hp, hp_eq⟩; exact ⟨p, hp, congr_arg norm hp_eq⟩
    · rintro ⟨p, hp, rfl⟩
      have hmem : (aeval (T : X →ₗ[ℝ] X) p) (b - T x₀) ∈ {r | ∃ y : X,
          y - x₀ ∈ Module.End.krylovSubspace (T : X →ₗ[ℝ] X) (b - T x₀) m ∧ r = b - T y} := by
        rw [hres]; exact ⟨p, hp, rfl⟩
      rcases hmem with ⟨y, hy, hy_eq⟩; exact ⟨y, hy, congr_arg norm hy_eq⟩
  rw [← hset]; exact T.isLeast_norm_sub_minresIterate b x₀ m

/-- Upper bound by any residual polynomial: $\|b - T x_m\| \le \|p(T)(b - T x_0)\|$. -/
theorem norm_sub_minresIterate_le_of_mem_residualPolySet (T : X ≃L[ℝ] X) (b x₀ : X) (m : ℕ)
    {p : ℝ[X]} (hp : p ∈ Polynomial.residualPolySet ℝ m) :
    ‖b - T (T.minresIterate b x₀ m)‖ ≤ ‖(aeval (T : X →ₗ[ℝ] X) p) (b - T x₀)‖ :=
  (T.isLeast_residualPolySet_norm_sub_minresIterate b x₀ m).2 ⟨p, hp, rfl⟩

/-- Monotonicity of MINRES residual norms in the iteration count $m$. -/
theorem norm_sub_minresIterate_antitone (T : X ≃L[ℝ] X) (b x₀ : X) :
    Antitone (fun m : ℕ ↦ ‖b - T (T.minresIterate b x₀ m)‖) := fun m₁ m₂ hle ↦
  (T.isLeast_norm_sub_minresIterate b x₀ m₂).2 ⟨T.minresIterate b x₀ m₁,
    Module.End.krylovSubspace_mono _ _ hle (T.minresIterate_sub_mem_krylovSubspace b x₀ m₁), rfl⟩

/-- Finite termination of MINRES: $b - T x_m = 0$ for every $m \ge \dim_{\mathbb{R}} X$. -/
theorem sub_minresIterate_eq_zero_of_finrank_le (T : X ≃L[ℝ] X) (b x₀ : X) {m : ℕ}
    (hm : Module.finrank ℝ X ≤ m) : b - T (T.minresIterate b x₀ m) = 0 := by
  let r₀ := b - T x₀
  have hmem_m : T.symm r₀ ∈ Module.End.krylovSubspace (T : X →ₗ[ℝ] X) r₀ m :=
    Module.End.krylovSubspace_mono (T : X →ₗ[ℝ] X) r₀ ((Submodule.finrank_le _).trans hm)
      (Module.End.symm_apply_mem_krylovSubspace_finrank T.toLinearEquiv r₀)
  have hle := (T.isLeast_norm_sub_minresIterate b x₀ m).2
    ⟨x₀ + T.symm r₀, by simpa only [add_sub_cancel_left] using hmem_m, rfl⟩
  rw [show b - T (x₀ + T.symm r₀) = 0 by rw [map_add, T.apply_symm_apply]; simp only [r₀]; abel,
    norm_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Finite termination of MINRES: $x_m = T^{-1} b$ for every $m \ge \dim_{\mathbb{R}} X$. -/
theorem minresIterate_eq_symm_of_finrank_le (T : X ≃L[ℝ] X) (b x₀ : X) {m : ℕ}
    (hm : Module.finrank ℝ X ≤ m) : T.minresIterate b x₀ m = T.symm b :=
  T.injective (by rw [T.apply_symm_apply]
                  exact (sub_eq_zero.mp (T.sub_minresIterate_eq_zero_of_finrank_le b x₀ hm)).symm)

/-- **Self-adjoint spectral polynomial bound**: if $T$ is self-adjoint and $|p(\mu)| \le M$
($M \ge 0$) on all eigenvalues $\mu$ of $T$, then $\|p(T) r\| \le M \|r\|$ for all $r \in X$. -/
theorem norm_aeval_le_of_isSymmetric (T : X ≃L[ℝ] X) (hTsym : (T : X →ₗ[ℝ] X).IsSymmetric)
    (p : ℝ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (μ : ℝ) (v : X), v ≠ 0 → T v = μ • v → |p.eval μ| ≤ M) (r : X) :
    ‖(aeval (T : X →ₗ[ℝ] X) p) r‖ ≤ M * ‖r‖ := by
  let f : Module.End ℝ X := (T : X →ₗ[ℝ] X)
  let b := hTsym.eigenvectorBasis rfl; let lam := hTsym.eigenvalues rfl
  have hpow : ∀ n : ℕ, ∀ v : X, ∀ i : Fin (Module.finrank ℝ X),
      b.repr ((f ^ n) v) i = lam i ^ n * b.repr v i := fun n ↦ by
    induction n with
    | zero => intro v i; simp
    | succ n ih =>
      intro v i; rw [pow_succ', mul_apply_eq_comp,
        hTsym.eigenvectorBasis_apply_self_apply rfl ((f ^ n) v) i, ih v i, pow_succ', mul_assoc]
      rfl
  have hcoord : ∀ q : ℝ[X], ∀ v : X, ∀ i : Fin (Module.finrank ℝ X),
      b.repr ((aeval f q) v) i = q.eval (lam i) * b.repr v i := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      intro v i; rw [aeval_add, LinearMap.add_apply, LinearIsometryEquiv.map_add, PiLp.add_apply,
        hq₁ v i, hq₂ v i, eval_add, add_mul]
    | monomial n c =>
      intro v i; rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.smul_apply, LinearIsometryEquiv.map_smul, PiLp.smul_apply, smul_eq_mul,
        hpow n v i, eval_monomial, mul_assoc]
  have hsq : ‖(aeval f p) r‖ ^ 2 ≤ (M * ‖r‖) ^ 2 := by
    rw [← b.repr.norm_map ((aeval f p) r), ← b.repr.norm_map r, mul_pow,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hcoord p r i, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
      rw [abs_of_nonneg hM0]
      exact hM (lam i) (b i) (hTsym.hasEigenvector_eigenvectorBasis rfl i).2
        (hTsym.apply_eigenvectorBasis rfl i))) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hM0 (norm_nonneg r))

/-- **Eigenvalue-interval MINRES convergence**: if $T$ is self-adjoint and every eigenvalue $\mu$
satisfies $a \le |\mu| \le b$ ($0 < a \le b$), then
$\|b_{\mathrm{rhs}} - T x_m\| \le 2 ((b / a - 1) / (b / a + 1))^{\lfloor m / 2 \rfloor}
\|b_{\mathrm{rhs}} - T x_0\|$. -/
theorem norm_sub_minresIterate_le_of_eigenvalue_bounds (T : X ≃L[ℝ] X)
    (hTsym : (T : X →ₗ[ℝ] X).IsSymmetric) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (heig : ∀ (μ : ℝ) (v : X), v ≠ 0 → T v = μ • v → a ≤ |μ| ∧ |μ| ≤ b)
    (b_rhs x₀ : X) (m : ℕ) :
    ‖b_rhs - T (T.minresIterate b_rhs x₀ m)‖ ≤
      2 * (((b / a) - 1) / ((b / a) + 1)) ^ (m / 2) * ‖b_rhs - T x₀‖ := by
  obtain ⟨p, hp_mem, hp_bound⟩ := Polynomial.exists_residualPoly_abs_eval_le_symm_chebyshev ha hab m
  have hM0 : 0 ≤ 2 * (((b / a) - 1) / ((b / a) + 1)) ^ (m / 2) :=
    mul_nonneg zero_le_two (pow_nonneg (div_nonneg (sub_nonneg.mpr ((one_le_div ha).mpr hab))
      (by linarith [(one_le_div ha).mpr hab])) _)
  exact (T.norm_sub_minresIterate_le_of_mem_residualPolySet b_rhs x₀ m hp_mem).trans
    (T.norm_aeval_le_of_isSymmetric hTsym p hM0
      (fun μ v hv hTv ↦ hp_bound μ (heig μ v hv hTv).1 (heig μ v hv hTv).2) (b_rhs - T x₀))

/-- **Two-sided norm-bound MINRES Chebyshev convergence** (Mardal--Winther 2011, Theorem 2.2;
Greenbaum 1997, Theorem 3.1.1). -/
theorem norm_sub_minresIterate_le_chebyshev (T : X ≃L[ℝ] X)
    (hTsym : (T : X →ₗ[ℝ] X).IsSymmetric) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlow : ∀ v : X, a * ‖v‖ ≤ ‖T v‖) (hhigh : ∀ v : X, ‖T v‖ ≤ b * ‖v‖)
    (x x₀ : X) (m : ℕ) :
    ‖T (x - T.minresIterate (T x) x₀ m)‖ ≤
      2 * (((b / a) - 1) / ((b / a) + 1)) ^ (m / 2) * ‖T (x - x₀)‖ := by
  have heig : ∀ (μ : ℝ) (v : X), v ≠ 0 → T v = μ • v → a ≤ |μ| ∧ |μ| ≤ b := fun μ v hv hTv ↦ by
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1 := hlow v; have h2 := hhigh v; rw [hTv, norm_smul, Real.norm_eq_abs] at h1 h2
    exact ⟨le_of_mul_le_mul_right h1 hv_pos, le_of_mul_le_mul_right h2 hv_pos⟩
  simpa only [map_sub] using
    T.norm_sub_minresIterate_le_of_eigenvalue_bounds hTsym ha hab heig (T x) x₀ m

/-- **Condition-number MINRES convergence rate** on a nontrivial finite-dimensional real
inner-product space. -/
theorem norm_sub_minresIterate_le_condNumber [Nontrivial X] (T : X ≃L[ℝ] X)
    (hTsym : (T : X →ₗ[ℝ] X).IsSymmetric) (x x₀ : X) (m : ℕ) :
    ‖T (x - T.minresIterate (T x) x₀ m)‖ ≤
      2 * ((T.condNumber - 1) / (T.condNumber + 1)) ^ (m / 2) * ‖T (x - x₀)‖ := by
  have hab : ‖(T.symm : X →L[ℝ] X)‖⁻¹ ≤ ‖(T : X →L[ℝ] X)‖ := by
    rw [inv_le_iff_one_le_mul₀' T.opNorm_symm_pos, mul_comm]; exact T.one_le_condNumber
  simpa only [map_sub, div_inv_eq_mul, ← condNumber_def] using
    T.norm_sub_minresIterate_le_of_eigenvalue_bounds hTsym (inv_pos.mpr T.opNorm_symm_pos) hab
      (fun μ v hv hTv ↦ ⟨T.inv_opNorm_symm_le_abs_eigenvalue hv hTv,
        T.abs_eigenvalue_le_opNorm hv hTv⟩) (T x) x₀ m

/-- **Monotone condition-number upper-bound MINRES rate**: for $\kappa(T) \le K$,
$\|T(x - x_m)\| \le 2 ((K - 1) / (K + 1))^{\lfloor m / 2 \rfloor} \|T(x - x_0)\|$. -/
theorem norm_sub_minresIterate_le_of_condNumber_le (T : X ≃L[ℝ] X)
    (hTsym : (T : X →ₗ[ℝ] X).IsSymmetric) {K : ℝ} (hκ : T.condNumber ≤ K)
    (x x₀ : X) (m : ℕ) :
    ‖T (x - T.minresIterate (T x) x₀ m)‖ ≤
      2 * ((K - 1) / (K + 1)) ^ (m / 2) * ‖T (x - x₀)‖ := by
  by_cases hX : Nontrivial X
  · exact (T.norm_sub_minresIterate_le_condNumber hTsym x x₀ m).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_one_div_add_one_pow_le T.one_le_condNumber hκ (m / 2)) zero_le_two) (norm_nonneg _))
  · have hSub : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
    rw [Subsingleton.elim (x - T.minresIterate (T x) x₀ m) 0, Subsingleton.elim (x - x₀) 0,
      map_zero, norm_zero, mul_zero]

/-- **Monotone ratio-bound MINRES rate**: if $0 < c \le C$ and $\kappa(T) \le C / c$, then
$\|T(x - x_m)\| \le 2 ((C - c) / (C + c))^{\lfloor m / 2 \rfloor} \|T(x - x_0)\|$. -/
theorem norm_sub_minresIterate_le_of_bounds (T : X ≃L[ℝ] X)
    (hTsym : (T : X →ₗ[ℝ] X).IsSymmetric) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hκ : T.condNumber ≤ C / c) (x x₀ : X) (m : ℕ) :
    ‖T (x - T.minresIterate (T x) x₀ m)‖ ≤
      2 * ((C - c) / (C + c)) ^ (m / 2) * ‖T (x - x₀)‖ := by
  have hratio : ((C / c) - 1) / ((C / c) + 1) = (C - c) / (C + c) := by
    have hCc : C + c ≠ 0 := by linarith
    field_simp [hc.ne', hCc]
  simpa only [hratio] using T.norm_sub_minresIterate_le_of_condNumber_le hTsym hκ x x₀ m
end MINRES
end ContinuousLinearEquiv

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def diagEquiv2 (d₀ d₁ : ℝ) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) : E2 ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ WithLp.toLp 2 ![d₀ * v.ofLp 0, d₁ * v.ofLp 1]
      map_add' := fun _ _ ↦ by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [mul_left_comm]
      invFun := fun v ↦ WithLp.toLp 2 ![d₀⁻¹ * v.ofLp 0, d₁⁻¹ * v.ofLp 1]
      left_inv := fun _ ↦ by
        apply WithLp.ofLp_injective 2; ext i
        fin_cases i <;> simp [← mul_assoc, inv_mul_cancel₀ hd₀, inv_mul_cancel₀ hd₁]
      right_inv := fun _ ↦ by
        apply WithLp.ofLp_injective 2; ext i
        fin_cases i <;> simp [← mul_assoc, mul_inv_cancel₀ hd₀, mul_inv_cancel₀ hd₁] }

private lemma opNorm_diag2_eq (F : E2 →L[ℝ] E2) {a b C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ v : E2, (F v).ofLp 0 = a * v.ofLp 0 ∧ (F v).ofLp 1 = b * v.ofLp 1)
    (ha : a ^ 2 ≤ C ^ 2) (hb : b ^ 2 ≤ C ^ 2) (i₀ : Fin 2)
    (hi₀ : (if i₀ = 0 then a ^ 2 else b ^ 2) = C ^ 2) : ‖F‖ = C := by
  refine le_antisymm (F.opNorm_le_bound hC fun v ↦ le_of_sq_le_sq ?_ (by positivity)) ?_
  · rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖(F v).ofLp 0‖ ^ 2 + ‖(F v).ofLp 1‖ ^ 2 ≤ C ^ 2 * (‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2)
    rw [(hF v).1, (hF v).2]; simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  · have h := F.le_opNorm (EuclideanSpace.single i₀ 1)
    have hFi : ‖F (EuclideanSpace.single i₀ 1)‖ = C := by
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      change Real.sqrt (‖(F (EuclideanSpace.single i₀ 1)).ofLp 0‖ ^ 2 +
        ‖(F (EuclideanSpace.single i₀ 1)).ofLp 1‖ ^ 2) = C
      rw [(hF _).1, (hF _).2]
      fin_cases i₀ <;>
        · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] at hi₀
          simp [EuclideanSpace.single, hi₀, Real.sqrt_sq hC]
    simpa [hFi] using h

private lemma condNumber_eq_two_of_diag (T : E2 ≃L[ℝ] E2)
    (hT : ∀ v : E2, (T v).ofLp 0 = -v.ofLp 0 ∧ (T v).ofLp 1 = 2 * v.ofLp 1) :
    T.condNumber = 2 := by
  have hTinv : ∀ v : E2, ((T.symm : E2 →L[ℝ] E2) v).ofLp 0 = (-1 : ℝ) * v.ofLp 0 ∧
      ((T.symm : E2 →L[ℝ] E2) v).ofLp 1 = (1 / 2 : ℝ) * v.ofLp 1 := fun v ↦ by
    have h := hT (T.symm v); rw [T.apply_symm_apply] at h
    exact ⟨by change (T.symm v).ofLp 0 = _; linarith [h.1],
      by change (T.symm v).ofLp 1 = _; linarith [h.2]⟩
  have h1 : ‖(T : E2 →L[ℝ] E2)‖ = 2 := opNorm_diag2_eq (T : E2 →L[ℝ] E2) (a := -1) (b := 2)
    (by norm_num) (fun v ↦ ⟨by change (T v).ofLp 0 = _; linarith [(hT v).1], (hT v).2⟩)
    (by norm_num) (by norm_num) 1 (by norm_num)
  have h2 : ‖(T.symm : E2 →L[ℝ] E2)‖ = 1 := opNorm_diag2_eq (T.symm : E2 →L[ℝ] E2) (a := -1)
    (b := 1 / 2) zero_le_one hTinv (by norm_num) (by norm_num) 0 (by norm_num)
  rw [ContinuousLinearEquiv.condNumber_def, h1, h2, mul_one]

/-! ### 4. Dimension-2 Sharpness Counterexample for the `⌊m / 2⌋` Exponent -/

namespace ContinuousLinearEquiv
open scoped InnerProductSpace
/-- **Sharpness of the $\lfloor m / 2 \rfloor$ exponent for symmetric indefinite MINRES**:
on $\mathbb{R}^2$, $T = \mathrm{diag}(-1, 2)$ is self-adjoint indefinite with $\kappa(T) = 2$,
and for $x = (-\sqrt{2}, 1/2)^T$, $x_1 = 0$,
$\|T(x - x_1)\| = \|T x\| = \sqrt{3} > 2 ((\kappa(T) - 1) / (\kappa(T) + 1))^1 \|T x\|$,
and $x_2 = x$. -/
theorem exists_indefinite_minresIterate_one_eq :
    ∃ (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), T (EuclideanSpace.single 0 1)⟫_ℝ < 0 ∧
      0 < ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), T (EuclideanSpace.single 1 1)⟫_ℝ ∧
      T.condNumber = 2 ∧ T.minresIterate (T x) 0 1 = 0 ∧
      ‖T (x - T.minresIterate (T x) 0 1)‖ = ‖T (x - 0)‖ ∧ ‖T (x - 0)‖ = Real.sqrt 3 ∧
      2 * ((T.condNumber - 1) / (T.condNumber + 1)) ^ 1 * ‖T (x - 0)‖ <
        ‖T (x - T.minresIterate (T x) 0 1)‖ ∧ T.minresIterate (T x) 0 2 = x := by
  let T : E2 ≃L[ℝ] E2 := diagEquiv2 (-1) 2 (by norm_num) (by norm_num)
  let x : E2 := WithLp.toLp 2 ![-Real.sqrt 2, (1 / 2 : ℝ)]
  have hT : ∀ v : E2, (T v).ofLp 0 = -v.ofLp 0 ∧ (T v).ofLp 1 = 2 * v.ofLp 1 := fun v ↦
    ⟨by simp [T, diagEquiv2], by simp [T, diagEquiv2]⟩
  have hTsym : (T : E2 →ₗ[ℝ] E2).IsSymmetric := fun u v ↦ by
    change ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      (hT u).1, (hT u).2, (hT v).1, (hT v).2]; ring
  have hcond : T.condNumber = 2 := condNumber_eq_two_of_diag T hT
  have hr₀ : (T x).ofLp 0 = Real.sqrt 2 ∧ (T x).ofLp 1 = 1 :=
    ⟨by rw [(hT x).1]; simp [x], by rw [(hT x).2]; simp [x]⟩
  have hr₀_norm : ‖T (x - 0)‖ = Real.sqrt 3 := by
    rw [sub_zero, ← Real.sqrt_sq (norm_nonneg (T x))]; congr 1
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖(T x).ofLp 0‖ ^ 2 + ‖(T x).ofLp 1‖ ^ 2 = 3
    rw [hr₀.1, hr₀.2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.sq_sqrt (by norm_num)]; norm_num
  have horth : ⟪T (T x), T x⟫_ℝ = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      (hT (T x)).1, (hT (T x)).2, hr₀.1, hr₀.2]
    linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hx1 : T.minresIterate (T x) 0 1 = 0 := by
    rw [minresIterate_def, map_zero, sub_zero, zero_add]
    let W := (Module.End.krylovSubspace (T : E2 →ₗ[ℝ] E2) (T x) 1).map (T : E2 →ₗ[ℝ] E2)
    have hW_orth : ∀ w ∈ W, ⟪w, T x⟫_ℝ = 0 := fun w hw ↦ by
      rw [show W = (ℝ ∙ T x).map (T : E2 →ₗ[ℝ] E2) by simp [W]] at hw
      rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rw [LinearMap.map_smul, inner_smul_left, conj_trivial]
      change c * ⟪T (T x), T x⟫_ℝ = 0; rw [horth, mul_zero]
    have hproj : W.starProjection (T x) = 0 := inner_self_eq_zero.mp (by
      have h1 := Submodule.starProjection_inner_eq_zero (T x) (W.starProjection (T x))
        (Submodule.starProjection_apply_mem W (T x))
      rw [inner_sub_left] at h1
      have h2 := hW_orth _ (Submodule.starProjection_apply_mem W (T x))
      rw [real_inner_comm] at h2; rw [h2, zero_sub, neg_eq_zero] at h1; exact h1)
    change T.symm (W.starProjection (T x)) = 0; rw [hproj, map_zero]
  have hx2 : T.minresIterate (T x) 0 2 = x := by
    simpa only [T.symm_apply_apply] using
      T.minresIterate_eq_symm_of_finrank_le (T x) 0 (m := 2) (by rw [finrank_euclideanSpace_fin])
  refine ⟨T, x, hTsym,
    by simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        (hT _).1, (hT _).2]; simp [EuclideanSpace.single],
    by simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        (hT _).1, (hT _).2]; simp [EuclideanSpace.single],
    hcond, hx1, by rw [hx1], hr₀_norm, ?_, hx2⟩
  rw [hx1, hcond, hr₀_norm]; nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
end ContinuousLinearEquiv

/-! ### 5. Preconditioned `B⁻¹`-Inner Product and Preconditioned MINRES -/

namespace ContinuousLinearMap
open scoped InnerProductSpace

section WithRieszInnerAlg
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {B : StrongDual ℝ X →L[ℝ] X} {c₁ c₂ : ℝ}
/-- Copy of a real inner-product space `X` equipped with the $B^{-1}$-inner product
$\langle u, v \rangle_{B^{-1}} = (B^{-1} u)(v)$ induced by `hB : B.IsRieszPreconditioner c₁ c₂`. -/
@[ext]
structure WithRieszInner (hB : B.IsRieszPreconditioner c₁ c₂) where
  /-- The underlying vector in `X`. -/
  of : X

namespace WithRieszInner
variable {hB : B.IsRieszPreconditioner c₁ c₂}
/-- Additive group structure on `WithRieszInner hB` inherited componentwise from `X`. -/
instance instAddCommGroup : AddCommGroup (WithRieszInner hB) where
  add u v := ⟨u.of + v.of⟩; zero := ⟨0⟩; neg u := ⟨-u.of⟩; sub u v := ⟨u.of - v.of⟩
  nsmul n u := ⟨n • u.of⟩; zsmul n u := ⟨n • u.of⟩
  add_assoc _ _ _ := WithRieszInner.ext (add_assoc _ _ _)
  zero_add _ := WithRieszInner.ext (zero_add _); add_zero _ := WithRieszInner.ext (add_zero _)
  neg_add_cancel _ := WithRieszInner.ext (neg_add_cancel _)
  add_comm _ _ := WithRieszInner.ext (add_comm _ _)
  sub_eq_add_neg _ _ := WithRieszInner.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := WithRieszInner.ext (zero_smul _ _)
  nsmul_succ _ _ := WithRieszInner.ext (succ_nsmul _ _)
  zsmul_zero' _ := WithRieszInner.ext (zero_zsmul _)
  zsmul_succ' n u := WithRieszInner.ext (by
    change ((n + 1 : ℕ) : ℤ) • u.of = (n : ℤ) • u.of + u.of
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n u := WithRieszInner.ext (by
    change Int.negSucc n • u.of = -(((n + 1 : ℕ) : ℤ) • u.of)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])

/-- Real vector space structure on `WithRieszInner hB` inherited componentwise from `X`. -/
instance instModule : Module ℝ (WithRieszInner hB) where
  smul c u := ⟨c • u.of⟩
  one_smul _ := WithRieszInner.ext (one_smul _ _)
  mul_smul _ _ _ := WithRieszInner.ext (mul_smul _ _ _)
  smul_zero _ := WithRieszInner.ext (smul_zero _)
  smul_add _ _ _ := WithRieszInner.ext (smul_add _ _ _)
  add_smul _ _ _ := WithRieszInner.ext (add_smul _ _ _)
  zero_smul _ := WithRieszInner.ext (zero_smul _ _)

@[simp, grind =] theorem of_zero : (0 : WithRieszInner hB).of = 0 := by rfl

@[simp, grind =] theorem of_add (u v : WithRieszInner hB) : (u + v).of = u.of + v.of := by rfl

@[simp, grind =] theorem of_sub (u v : WithRieszInner hB) : (u - v).of = u.of - v.of := by rfl

@[simp, grind =] theorem of_neg (u : WithRieszInner hB) : (-u).of = -u.of := by rfl

@[simp, grind =] theorem of_smul (c : ℝ) (u : WithRieszInner hB) : (c • u).of = c • u.of := by rfl

section Complete
variable [CompleteSpace X]
/-- The `InnerProductSpace.Core` induced by $B^{-1}$ on `WithRieszInner hB`. -/
@[instance_reducible]
noncomputable def rieszCore (hB : B.IsRieszPreconditioner c₁ c₂) :
    InnerProductSpace.Core ℝ (WithRieszInner hB) where
  inner u v := hB.toEquiv.symm u.of v.of
  conj_inner_symm u v := by simpa only [conj_trivial] using hB.toEquiv_symm_symm v.of u.of
  re_inner_nonneg u :=
    (mul_nonneg (inv_nonneg.mpr hB.pos_right.le) (sq_nonneg ‖u.of‖)).trans
      (hB.toEquiv_symm_apply_self_bounds u.of).1
  add_left u v w := by rw [of_add, map_add, add_apply]
  smul_left u v c := by rw [of_smul, map_smul, smul_apply, smul_eq_mul, conj_trivial]
  definite u hu := by
    have h0 : c₂⁻¹ * ‖u.of‖ ^ 2 ≤ 0 := hu ▸ (hB.toEquiv_symm_apply_self_bounds u.of).1
    exact WithRieszInner.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right h0 (inv_pos.mpr hB.pos_right)) (sq_nonneg _))))

/-- Normed additive group structure on `WithRieszInner hB` induced by `‖u‖_{B⁻¹} = √(B⁻¹ u u)`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WithRieszInner hB) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (rieszCore hB)

/-- Real inner-product space structure on `WithRieszInner hB`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (WithRieszInner hB) :=
  @InnerProductSpace.ofCore ℝ _ _ _ _ (rieszCore hB).toCore

@[simp, grind =]
theorem inner_eq (u v : WithRieszInner hB) : ⟪u, v⟫_ℝ = hB.toEquiv.symm u.of v.of := by rfl

/-- Squared $B^{-1}$-norm formula $\|u\|_{B^{-1}}^2 = (B^{-1} u)(u)$ in `WithRieszInner hB`. -/
theorem norm_sq_eq (u : WithRieszInner hB) : ‖u‖ ^ 2 = hB.toEquiv.symm u.of u.of := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

/-- Explicit $B^{-1}$-norm formula $\|u\|_{B^{-1}} = \sqrt{(B^{-1} u)(u)}$ in
`WithRieszInner hB`. -/
theorem norm_eq (u : WithRieszInner hB) : ‖u‖ = Real.sqrt (hB.toEquiv.symm u.of u.of) := by
  rw [← norm_sq_eq, Real.sqrt_sq (norm_nonneg u)]

@[simp, grind =]
theorem norm_mk_apply (φ : StrongDual ℝ X) : ‖(⟨B φ⟩ : WithRieszInner hB)‖ = B.rieszDualNorm φ := by
  rw [norm_eq, hB.toEquiv_symm_apply_self, rieszDualNorm_def]

/-- Two-sided norm equivalence `√(c₂⁻¹) * ‖u.of‖ ≤ ‖u‖ ≤ √(c₁⁻¹) * ‖u.of‖`. -/
theorem norm_bounds (u : WithRieszInner hB) :
    Real.sqrt c₂⁻¹ * ‖u.of‖ ≤ ‖u‖ ∧ ‖u‖ ≤ Real.sqrt c₁⁻¹ * ‖u.of‖ := by
  have hb := hB.toEquiv_symm_apply_self_bounds u.of
  rw [norm_eq, ← Real.sqrt_sq (norm_nonneg u.of)]
  exact ⟨by rw [← Real.sqrt_mul (inv_nonneg.mpr hB.pos_right.le)]; exact Real.sqrt_le_sqrt hb.1,
    by rw [← Real.sqrt_mul (inv_nonneg.mpr hB.pos_left.le)]; exact Real.sqrt_le_sqrt hb.2⟩

/-- Canonical topological linear isomorphism `WithRieszInner hB ≃L[ℝ] X` given by `u ↦ u.of`. -/
noncomputable def ofEquiv (hB : B.IsRieszPreconditioner c₁ c₂) : WithRieszInner hB ≃L[ℝ] X :=
  let e : WithRieszInner hB ≃ₗ[ℝ] X :=
    { toFun := fun u ↦ u.of, invFun := fun x ↦ ⟨x⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ContinuousLinearEquiv.mk e
    (e.toLinearMap.mkContinuous (Real.sqrt c₂) fun u ↦ by
      have h1 := (norm_bounds u).1
      rw [Real.sqrt_inv, inv_mul_eq_div, div_le_iff₀' (Real.sqrt_pos.mpr hB.pos_right)] at h1
      exact h1).continuous
    (e.symm.toLinearMap.mkContinuous (Real.sqrt c₁⁻¹) fun x ↦
      (norm_bounds (⟨x⟩ : WithRieszInner hB)).2).continuous

@[simp, grind =]
theorem ofEquiv_apply (hB : B.IsRieszPreconditioner c₁ c₂) (u : WithRieszInner hB) :
    ofEquiv hB u = u.of := by rfl

@[simp, grind =]
theorem ofEquiv_symm_apply (hB : B.IsRieszPreconditioner c₁ c₂) (x : X) :
    (ofEquiv hB).symm x = ⟨x⟩ := by rfl

/-- Nontriviality transfers from `X` to `WithRieszInner hB`. -/
instance instNontrivial [Nontrivial X] : Nontrivial (WithRieszInner hB) :=
  (ofEquiv hB).symm.injective.nontrivial

/-- The preconditioned operator $B A$ lifted to `WithRieszInner hB`. -/
noncomputable def liftPrecond (hB : B.IsRieszPreconditioner c₁ c₂) (A : X ≃L[ℝ] StrongDual ℝ X) :
    WithRieszInner hB ≃L[ℝ] WithRieszInner hB :=
  (ofEquiv hB).trans ((A.trans hB.toEquiv).trans (ofEquiv hB).symm)

@[simp, grind =]
theorem liftPrecond_apply (hB : B.IsRieszPreconditioner c₁ c₂) (A : X ≃L[ℝ] StrongDual ℝ X)
    (u : WithRieszInner hB) : liftPrecond hB A u = ⟨B (A u.of)⟩ :=
  WithRieszInner.ext (hB.toEquiv_apply (A u.of))

@[simp, grind =]
theorem liftPrecond_symm_apply (hB : B.IsRieszPreconditioner c₁ c₂) (A : X ≃L[ℝ] StrongDual ℝ X)
    (u : WithRieszInner hB) : (liftPrecond hB A).symm u = ⟨A.symm (hB.toEquiv.symm u.of)⟩ := by
  rfl

/-- If $A : X \xrightarrow{\sim} X^*$ is symmetric, `liftPrecond hB A` is self-adjoint. -/
theorem isSymmetric_liftPrecond (hB : B.IsRieszPreconditioner c₁ c₂) (A : X ≃L[ℝ] StrongDual ℝ X)
    (hAsym : ∀ u v : X, A u v = A v u) :
    ((liftPrecond hB A : WithRieszInner hB ≃L[ℝ] WithRieszInner hB) :
      WithRieszInner hB →ₗ[ℝ] WithRieszInner hB).IsSymmetric := fun u v ↦ by
  change ⟪liftPrecond hB A u, v⟫_ℝ = ⟪u, liftPrecond hB A v⟫_ℝ
  rw [liftPrecond_apply, liftPrecond_apply, inner_eq, inner_eq, hB.toEquiv_symm_apply_self,
    hB.toEquiv_symm_symm, hB.toEquiv_symm_apply_self, hAsym]

/-- Every eigenvalue $\mu$ of `liftPrecond hB A` satisfies
$\|(B A)^{-1}\|_X^{-1} \le |\mu| \le \|B A\|_X$. -/
theorem liftPrecond_eigenvalue_bounds (hB : B.IsRieszPreconditioner c₁ c₂)
    (A : X ≃L[ℝ] StrongDual ℝ X) {μ : ℝ} {e : WithRieszInner hB} (he : e ≠ 0)
    (hTe : liftPrecond hB A e = μ • e) :
    ‖((A.trans hB.toEquiv).symm : X →L[ℝ] X)‖⁻¹ ≤ |μ| ∧
      |μ| ≤ ‖((A.trans hB.toEquiv) : X →L[ℝ] X)‖ := by
  have he_of : e.of ≠ 0 := fun h0 ↦ he (WithRieszInner.ext h0)
  have hT_of : (A.trans hB.toEquiv) e.of = μ • e.of := by
    have h := congr_arg WithRieszInner.of hTe
    rw [liftPrecond_apply, of_smul] at h
    simpa only [ContinuousLinearEquiv.trans_apply, hB.toEquiv_apply] using h
  exact ⟨(A.trans hB.toEquiv).inv_opNorm_symm_le_abs_eigenvalue he_of hT_of,
    (A.trans hB.toEquiv).abs_eigenvalue_le_opNorm he_of hT_of⟩
end Complete
end WithRieszInner
end WithRieszInnerAlg

section PrecondMINRES
open WithRieszInner
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable {B : StrongDual ℝ X →L[ℝ] X} {c₁ c₂ : ℝ}
/-- Finite-dimensionality transfers from `X` to `WithRieszInner hB`. -/
instance WithRieszInner.instFiniteDimensional (hB : B.IsRieszPreconditioner c₁ c₂) :
    FiniteDimensional ℝ (WithRieszInner hB) := (ofEquiv hB).symm.toLinearEquiv.finiteDimensional

/-- The $m$-th preconditioned MINRES iterate for $A x = f$ with SPD Riesz preconditioner $B$,
computed as the MINRES iterate of $B A$ in `WithRieszInner hB`. -/
noncomputable def IsRieszPreconditioner.precondMinresIterate
    (hB : B.IsRieszPreconditioner c₁ c₂) (A : X ≃L[ℝ] StrongDual ℝ X)
    (f : StrongDual ℝ X) (x₀ : X) (m : ℕ) : X :=
  ((liftPrecond hB A).minresIterate ((ofEquiv hB).symm (B f)) ((ofEquiv hB).symm x₀) m).of

/-- Definitional formula for the $m$-th preconditioned MINRES iterate
`IsRieszPreconditioner.precondMinresIterate`. -/
theorem IsRieszPreconditioner.precondMinresIterate_def
    (hB : B.IsRieszPreconditioner c₁ c₂) (A : X ≃L[ℝ] StrongDual ℝ X)
    (f : StrongDual ℝ X) (x₀ : X) (m : ℕ) :
    hB.precondMinresIterate A f x₀ m =
      ((liftPrecond hB A).minresIterate ((ofEquiv hB).symm (B f)) ((ofEquiv hB).symm x₀) m).of :=
  by rfl

/-- At $m = 0$, the preconditioned MINRES iterate equals the initial vector $x_0$. -/
@[simp, grind =]
theorem IsRieszPreconditioner.precondMinresIterate_zero
    (hB : B.IsRieszPreconditioner c₁ c₂) (A : X ≃L[ℝ] StrongDual ℝ X)
    (f : StrongDual ℝ X) (x₀ : X) : hB.precondMinresIterate A f x₀ 0 = x₀ := by
  simp [precondMinresIterate_def]

private lemma mem_krylovSubspace_liftPrecond_iff (hB : B.IsRieszPreconditioner c₁ c₂)
    (A : X ≃L[ℝ] StrongDual ℝ X) (f : StrongDual ℝ X) (x₀ : X) (m : ℕ) (y : X) :
    (ofEquiv hB).symm y - (ofEquiv hB).symm x₀ ∈
        Module.End.krylovSubspace (liftPrecond hB A : WithRieszInner hB →ₗ[ℝ] WithRieszInner hB)
          ((ofEquiv hB).symm (B f) - liftPrecond hB A ((ofEquiv hB).symm x₀)) m ↔
      y - x₀ ∈ Module.End.krylovSubspace ((A.trans hB.toEquiv : X ≃L[ℝ] X) : X →ₗ[ℝ] X)
        (B (f - A x₀)) m := by
  let T : Module.End ℝ X := ((A.trans hB.toEquiv : X ≃L[ℝ] X) : X →ₗ[ℝ] X)
  let T_B : Module.End ℝ (WithRieszInner hB) :=
    (liftPrecond hB A : WithRieszInner hB →ₗ[ℝ] WithRieszInner hB)
  have hr₀ : (ofEquiv hB).symm (B f) - liftPrecond hB A ((ofEquiv hB).symm x₀) = ⟨B (f - A x₀)⟩ :=
    WithRieszInner.ext (by
      rw [of_sub, ofEquiv_symm_apply, liftPrecond_apply, ofEquiv_symm_apply, map_sub])
  have hpow : ∀ j : ℕ, ∀ v : X, ((T_B ^ j) (⟨v⟩ : WithRieszInner hB)).of = (T ^ j) v := fun j ↦ by
    induction j with
    | zero => intro v; rfl
    | succ j ih =>
      intro v; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change (liftPrecond hB A ((T_B ^ j) ⟨v⟩)).of = (A.trans hB.toEquiv) ((T ^ j) v)
      rw [liftPrecond_apply, ih v, ContinuousLinearEquiv.trans_apply, hB.toEquiv_apply]
  have haeval : ∀ p : ℝ[X], ∀ v : X,
      ((aeval T_B p) (⟨v⟩ : WithRieszInner hB)).of = (aeval T p) v := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro v; simp only [map_add, LinearMap.add_apply, of_add, hp, hq]
    | monomial n c =>
      intro v; simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.smul_apply, of_smul, hpow]
  rw [hr₀, Module.End.mem_krylovSubspace_iff_exists_degreeLT,
    Module.End.mem_krylovSubspace_iff_exists_degreeLT]
  constructor
  · rintro ⟨p, hp, hp_eq⟩
    exact ⟨p, hp, (haeval p (B (f - A x₀))).symm.trans (by
      simpa only [of_sub, ofEquiv_symm_apply] using congr_arg WithRieszInner.of hp_eq)⟩
  · rintro ⟨p, hp, hp_eq⟩
    refine ⟨p, hp, WithRieszInner.ext ?_⟩
    rw [of_sub, ofEquiv_symm_apply, ofEquiv_symm_apply]
    exact (haeval p (B (f - A x₀))).trans hp_eq

private lemma norm_sub_liftPrecond_eq_rieszDualNorm (hB : B.IsRieszPreconditioner c₁ c₂)
    (A : X ≃L[ℝ] StrongDual ℝ X) (f : StrongDual ℝ X) (z : WithRieszInner hB) :
    ‖(ofEquiv hB).symm (B f) - liftPrecond hB A z‖ = B.rieszDualNorm (f - A z.of) := by
  rw [show (ofEquiv hB).symm (B f) - liftPrecond hB A z = (⟨B (f - A z.of)⟩ : WithRieszInner hB)
      from WithRieszInner.ext (by rw [of_sub, ofEquiv_symm_apply, liftPrecond_apply, map_sub]),
    norm_mk_apply]

/-- Every preconditioned MINRES iterate satisfies
$x_m^{\mathrm{pre}} - x_0 \in \mathcal{K}_m(B A, B(f - A x_0))$. -/
theorem precondMinresIterate_sub_mem_krylovSubspace (hB : B.IsRieszPreconditioner c₁ c₂)
    (A : X ≃L[ℝ] StrongDual ℝ X) (f : StrongDual ℝ X) (x₀ : X) (m : ℕ) :
    hB.precondMinresIterate A f x₀ m - x₀ ∈
      Module.End.krylovSubspace ((A.trans hB.toEquiv : X ≃L[ℝ] X) : X →ₗ[ℝ] X)
        (B (f - A x₀)) m := by
  rw [← mem_krylovSubspace_liftPrecond_iff hB A f x₀ m,
    IsRieszPreconditioner.precondMinresIterate_def,
    show (ofEquiv hB).symm ((liftPrecond hB A).minresIterate ((ofEquiv hB).symm (B f))
      ((ofEquiv hB).symm x₀) m).of = (liftPrecond hB A).minresIterate ((ofEquiv hB).symm (B f))
      ((ofEquiv hB).symm x₀) m from WithRieszInner.ext (by rw [ofEquiv_symm_apply])]
  exact (liftPrecond hB A).minresIterate_sub_mem_krylovSubspace _ _ m

/-- **Variational optimality of preconditioned MINRES**: minimizes `B.rieszDualNorm (f - A y)`
over `x₀ + K_m(B A, B (f - A x₀))`. -/
theorem isLeast_rieszDualNorm_sub_precondMinres (hB : B.IsRieszPreconditioner c₁ c₂)
    (A : X ≃L[ℝ] StrongDual ℝ X) (f : StrongDual ℝ X) (x₀ : X) (m : ℕ) :
    IsLeast {t : ℝ | ∃ y : X,
        y - x₀ ∈ Module.End.krylovSubspace ((A.trans hB.toEquiv : X ≃L[ℝ] X) : X →ₗ[ℝ] X)
          (B (f - A x₀)) m ∧ t = B.rieszDualNorm (f - A y)}
      (B.rieszDualNorm (f - A (hB.precondMinresIterate A f x₀ m))) := by
  have hleast := (liftPrecond hB A).isLeast_norm_sub_minresIterate
    ((ofEquiv hB).symm (B f)) ((ofEquiv hB).symm x₀) m
  rw [norm_sub_liftPrecond_eq_rieszDualNorm hB A f,
    ← IsRieszPreconditioner.precondMinresIterate_def] at hleast
  have hset : {t : ℝ | ∃ z : WithRieszInner hB,
      z - (ofEquiv hB).symm x₀ ∈ Module.End.krylovSubspace
        (liftPrecond hB A : WithRieszInner hB →ₗ[ℝ] WithRieszInner hB)
        ((ofEquiv hB).symm (B f) - liftPrecond hB A ((ofEquiv hB).symm x₀)) m ∧
      t = ‖(ofEquiv hB).symm (B f) - liftPrecond hB A z‖} =
      {t : ℝ | ∃ y : X, y - x₀ ∈ Module.End.krylovSubspace
        ((A.trans hB.toEquiv : X ≃L[ℝ] X) : X →ₗ[ℝ] X) (B (f - A x₀)) m ∧
        t = B.rieszDualNorm (f - A y)} := by
    ext t; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : (ofEquiv hB).symm z.of = z := WithRieszInner.ext (by rw [ofEquiv_symm_apply])
      exact ⟨z.of, (mem_krylovSubspace_liftPrecond_iff hB A f x₀ m z.of).mp (hz'.symm ▸ hz),
        norm_sub_liftPrecond_eq_rieszDualNorm hB A f z⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(ofEquiv hB).symm y, (mem_krylovSubspace_liftPrecond_iff hB A f x₀ m y).mpr hy,
        by rw [norm_sub_liftPrecond_eq_rieszDualNorm, ofEquiv_symm_apply]⟩
  rwa [hset] at hleast

/-- Monotonicity of preconditioned MINRES $B$-dual residual norms in $m$. -/
theorem rieszDualNorm_sub_precondMinres_antitone (hB : B.IsRieszPreconditioner c₁ c₂)
    (A : X ≃L[ℝ] StrongDual ℝ X) (f : StrongDual ℝ X) (x₀ : X) :
    Antitone (fun m : ℕ ↦ B.rieszDualNorm (f - A (hB.precondMinresIterate A f x₀ m))) :=
  fun m₁ m₂ hle ↦ (isLeast_rieszDualNorm_sub_precondMinres hB A f x₀ m₂).2
    ⟨hB.precondMinresIterate A f x₀ m₁, Module.End.krylovSubspace_mono _ _ hle
      (precondMinresIterate_sub_mem_krylovSubspace hB A f x₀ m₁), rfl⟩

/-- Finite termination of preconditioned MINRES: $f - A x_m^{\mathrm{pre}} = 0$ for
$m \ge \dim_{\mathbb{R}} X$. -/
theorem sub_precondMinresIterate_eq_zero_of_finrank_le (hB : B.IsRieszPreconditioner c₁ c₂)
    (A : X ≃L[ℝ] StrongDual ℝ X) (f : StrongDual ℝ X) (x₀ : X) {m : ℕ}
    (hm : Module.finrank ℝ X ≤ m) : f - A (hB.precondMinresIterate A f x₀ m) = 0 := by
  have hfin : Module.finrank ℝ (WithRieszInner hB) ≤ m := by
    rwa [(ofEquiv hB).toLinearEquiv.finrank_eq]
  have h0 := (liftPrecond hB A).sub_minresIterate_eq_zero_of_finrank_le
    ((ofEquiv hB).symm (B f)) ((ofEquiv hB).symm x₀) hfin
  have hB0 : B (f - A (hB.precondMinresIterate A f x₀ m)) = 0 := by
    have h := congr_arg WithRieszInner.of h0
    rw [of_sub, liftPrecond_apply, ← IsRieszPreconditioner.precondMinresIterate_def,
      ofEquiv_symm_apply, of_zero, ← map_sub] at h; exact h
  exact hB.toEquiv.injective (by
    simpa only [IsRieszPreconditioner.toEquiv_apply, map_zero] using hB0)

/-- Finite termination of preconditioned MINRES: $x_m^{\mathrm{pre}} = A^{-1} f$ for
$m \ge \dim_{\mathbb{R}} X$. -/
theorem precondMinresIterate_eq_symm_of_finrank_le (hB : B.IsRieszPreconditioner c₁ c₂)
    (A : X ≃L[ℝ] StrongDual ℝ X) (f : StrongDual ℝ X) (x₀ : X) {m : ℕ}
    (hm : Module.finrank ℝ X ≤ m) : hB.precondMinresIterate A f x₀ m = A.symm f :=
  A.injective (by
    rw [A.apply_symm_apply]
    exact (sub_eq_zero.mp (sub_precondMinresIterate_eq_zero_of_finrank_le hB A f x₀ hm)).symm)

/-- **Preconditioned MINRES convergence in the $B$-dual norm** governed by $\kappa_X(B A)$
on a nontrivial finite-dimensional real inner-product space. -/
theorem sqrt_sub_precondMinres_le_condNumber [Nontrivial X]
    (hB : B.IsRieszPreconditioner c₁ c₂) (A : X ≃L[ℝ] StrongDual ℝ X)
    (hAsym : ∀ u v : X, A u v = A v u) (x x₀ : X) (m : ℕ) :
    let T := A.trans hB.toEquiv
    let x_m := hB.precondMinresIterate A (A x) x₀ m
    Real.sqrt (A (x - x_m) (B (A (x - x_m)))) ≤
      2 * ((T.condNumber - 1) / (T.condNumber + 1)) ^ (m / 2) *
        Real.sqrt (A (x - x₀) (B (A (x - x₀)))) := by
  intro T x_m
  have hab : ‖(T.symm : X →L[ℝ] X)‖⁻¹ ≤ ‖(T : X →L[ℝ] X)‖ := by
    rw [inv_le_iff_one_le_mul₀' T.opNorm_symm_pos, mul_comm]; exact T.one_le_condNumber
  have hconv := (liftPrecond hB A).norm_sub_minresIterate_le_of_eigenvalue_bounds
    (isSymmetric_liftPrecond hB A hAsym) (inv_pos.mpr T.opNorm_symm_pos) hab
    (fun μ e he hTe ↦ liftPrecond_eigenvalue_bounds hB A he hTe)
    ((ofEquiv hB).symm (B (A x))) ((ofEquiv hB).symm x₀) m
  rw [norm_sub_liftPrecond_eq_rieszDualNorm hB A (A x),
    norm_sub_liftPrecond_eq_rieszDualNorm hB A (A x),
    ← IsRieszPreconditioner.precondMinresIterate_def, ofEquiv_symm_apply, rieszDualNorm_def,
    rieszDualNorm_def, div_inv_eq_mul, ← ContinuousLinearEquiv.condNumber_def, ← map_sub,
    ← map_sub] at hconv
  exact hconv

/-- **Monotone upper-bound preconditioned MINRES convergence**: for $\kappa_X(B A) \le K$,
the $B$-dual residual contracts at rate $2 ((K - 1) / (K + 1))^{\lfloor m / 2 \rfloor}$. -/
theorem sqrt_sub_precondMinres_le_of_condNumber_le
    (hB : B.IsRieszPreconditioner c₁ c₂) (A : X ≃L[ℝ] StrongDual ℝ X)
    (hAsym : ∀ u v : X, A u v = A v u) {K : ℝ}
    (hκ : (A.trans hB.toEquiv).condNumber ≤ K) (x x₀ : X) (m : ℕ) :
    let x_m := hB.precondMinresIterate A (A x) x₀ m
    Real.sqrt (A (x - x_m) (B (A (x - x_m)))) ≤
      2 * ((K - 1) / (K + 1)) ^ (m / 2) *
        Real.sqrt (A (x - x₀) (B (A (x - x₀)))) := by
  intro x_m
  by_cases hX : Nontrivial X
  · have h1 := sqrt_sub_precondMinres_le_condNumber hB A hAsym x x₀ m; dsimp only at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_one_div_add_one_pow_le (A.trans hB.toEquiv).one_le_condNumber hκ (m / 2)) zero_le_two)
      (Real.sqrt_nonneg _))
  · have hSub : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
    rw [Subsingleton.elim (x - x_m) 0, Subsingleton.elim (x - x₀) 0, map_zero, zero_apply,
      Real.sqrt_zero, mul_zero]
end PrecondMINRES

/-! ### 6. Dimension-2 Non-Vacuity Witness for Preconditioned MINRES -/

section PrecondWitness
/-- Concrete `[Nontrivial]` non-vacuity witness for preconditioned MINRES on
`EuclideanSpace ℝ (Fin 2)` with non-identity SPD Riesz preconditioner `B = diag(1, 4)`
(`c₁ = 1, c₂ = 4`) and symmetric indefinite `A = diag(-1, 1 / 2)` (`κ(B A) = 2`). -/
theorem exists_precondMinres_fin_two :
    ∃ (B : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hB : B.IsRieszPreconditioner 1 4)
      (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (x : EuclideanSpace ℝ (Fin 2)),
      (∀ u v, A u v = A v u) ∧
      A (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) < 0 ∧
      0 < A (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) ∧
      (A.trans hB.toEquiv).condNumber = 2 ∧
      Real.sqrt (A (x - hB.precondMinresIterate A (A x) 0 0)
        (B (A (x - hB.precondMinresIterate A (A x) 0 0)))) = Real.sqrt 2 ∧
      hB.precondMinresIterate A (A x) 0 2 = x := by
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  let B : StrongDual ℝ E2 →L[ℝ] E2 := diagRieszPrecond
  have hB : B.IsRieszPreconditioner 1 4 := diagRieszPrecond_isRieszPreconditioner
  let dA : E2 ≃L[ℝ] E2 := diagEquiv2 (-1) (1 / 2) (by norm_num) (by norm_num)
  let A : E2 ≃L[ℝ] StrongDual ℝ E2 :=
    dA.trans (InnerProductSpace.toDual ℝ E2).toContinuousLinearEquiv
  have hA_apply : ∀ u v : E2,
      A u v = -(u.ofLp 0 * v.ofLp 0) + (1 / 2 : ℝ) * (u.ofLp 1 * v.ofLp 1) := fun u v ↦ by
    change ⟪dA u, v⟫_ℝ = _
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, dA,
      diagEquiv2, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have he0 : ∀ w : E2, ⟪w, e₀⟫_ℝ = w.ofLp 0 := fun w ↦ by
    simp [PiLp.inner_apply, e₀, EuclideanSpace.single]
  have he1 : ∀ w : E2, ⟪w, e₁⟫_ℝ = w.ofLp 1 := fun w ↦ by
    simp [PiLp.inner_apply, e₁, EuclideanSpace.single]
  have hBA : ∀ v : E2, ((A.trans hB.toEquiv) v).ofLp 0 = -v.ofLp 0 ∧
      ((A.trans hB.toEquiv) v).ofLp 1 = 2 * v.ofLp 1 := fun v ↦ by
    rw [ContinuousLinearEquiv.trans_apply, hB.toEquiv_apply]
    have h0 := apply_diagRieszPrecond ((InnerProductSpace.toDual ℝ E2) e₀) (A v)
    have h1 := apply_diagRieszPrecond ((InnerProductSpace.toDual ℝ E2) e₁) (A v)
    change ⟪e₀, B (A v)⟫_ℝ = _ at h0; change ⟪e₁, B (A v)⟫_ℝ = _ at h1
    rw [real_inner_comm, he0, hA_apply, hA_apply] at h0
    rw [real_inner_comm, he1, hA_apply, hA_apply] at h1
    change (B (A v)).ofLp 0 = ⟪e₀, e₀⟫_ℝ * _ + 4 * (⟪e₀, e₁⟫_ℝ * _) at h0
    change (B (A v)).ofLp 1 = ⟪e₁, e₀⟫_ℝ * _ + 4 * (⟪e₁, e₁⟫_ℝ * _) at h1
    rw [he0 e₀, he1 e₀] at h0; rw [he0 e₁, he1 e₁] at h1
    exact ⟨by simp [e₀, EuclideanSpace.single] at h0; linarith,
      by simp [e₁, EuclideanSpace.single] at h1; linarith⟩
  let x : E2 := WithLp.toLp 2 ![(1 : ℝ), 1]
  have hres0 : Real.sqrt (A (x - hB.precondMinresIterate A (A x) 0 0)
      (B (A (x - hB.precondMinresIterate A (A x) 0 0)))) = Real.sqrt 2 := by
    rw [IsRieszPreconditioner.precondMinresIterate_zero, sub_zero]; congr 1; rw [hA_apply]
    have hxBA := hBA x; rw [ContinuousLinearEquiv.trans_apply, hB.toEquiv_apply] at hxBA
    rw [hxBA.1, hxBA.2]; simp [x]; norm_num
  have hx2 : hB.precondMinresIterate A (A x) 0 2 = x := by
    simpa only [A.symm_apply_apply] using precondMinresIterate_eq_symm_of_finrank_le hB A (A x) 0
      (m := 2) (by rw [finrank_euclideanSpace_fin])
  exact ⟨B, hB, A, x, fun u v ↦ by rw [hA_apply, hA_apply]; ring,
    by rw [hA_apply]; simp [EuclideanSpace.single], by rw [hA_apply]; simp [EuclideanSpace.single],
    condNumber_eq_two_of_diag (A.trans hB.toEquiv) hBA, hres0, hx2⟩
end PrecondWitness
end ContinuousLinearMap
