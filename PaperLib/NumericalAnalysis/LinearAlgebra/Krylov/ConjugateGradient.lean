module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Conjugate Gradient Energy Optimality and Chebyshev Convergence

For Hermitian positive definite matrices $A > 0$, this module defines the $A$-energy norm
$\|v\|_A = \sqrt{\mathrm{Re}\langle v, A v \rangle}$ and the $k$-th Conjugate Gradient iterate
$x_k \in x_0 + \mathcal{K}_k(A, b - A x_0)$, establishes its residual-polynomial parameterization,
Petrov--Galerkin orthogonality, uniqueness, finite termination, and proves the Chebyshev
$\frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1}$ and $\kappa_2(A)$ convergence rates.

## Main declarations

- `Matrix.energyNorm`, `Matrix.energyNorm_nonneg`, `Matrix.energyNorm_smul`,
  `Matrix.energyNorm_add_le`, `Matrix.energyNorm_eq_zero_iff`.
- `Matrix.cgError_affineKrylov_eq_image_residualPolySet`, `Matrix.cgIterate`,
  `Matrix.cgIterate_sub_mem_krylovSubspace`, `Matrix.cgIterate_orthog`,
  `Matrix.existsUnique_cgIterate_orthog`, `Matrix.isLeast_energyNorm_cgIterate_sub`,
  `Matrix.energyNorm_cgIterate_sub_eq_sInf_residualPolySet`,
  `Matrix.cgIterate_eq_of_finrank_le`, `Matrix.cgIterate_eq_of_card_le`,
  `Matrix.energyNorm_cgIterate_sub_le_chebyshev`,
  `Matrix.energyNorm_cgIterate_sub_le_l2CondNumber`,
  `Matrix.exists_energyNorm_cgIterate_fin_two`.

## References

* Wenqiang Yang, Wenyuan Wu, Robert M. Corless, *Optimal Solution of Linear Ordinary
  Differential Equations by Conjugate Gradient Method*, arXiv:1805.01085 (2018) (source licensed
  under CC BY 4.0).
-/

public section

open Polynomial

namespace Matrix

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

section ConjugateGradient
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma isUnit_toEuclideanLin {A : Matrix I I 𝕜} (hA : IsUnit A) :
    IsUnit (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  refine ⟨⟨A.toEuclideanLin, A⁻¹.toEuclideanLin, ?_, ?_⟩, rfl⟩ <;>
    · simp only [Module.End.mul_eq_comp, toEuclideanLin, ← toLpLin_mul_same,
        mul_nonsing_inv A hdet, nonsing_inv_mul A hdet, toLpLin_one]; rfl

private lemma inv_toEuclideanLin_apply {A : Matrix I I 𝕜} (hA : IsUnit A)
    (v : EuclideanSpace 𝕜 I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧ A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul A hdet, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]⟩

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

private lemma exists_residualPoly_abs_eval_le_chebyshev {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (k : ℕ) : ∃ p ∈ Polynomial.residualPolySet ℝ k, ∀ t ∈ Set.Icc μ L,
      |p.eval t| ≤ 2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ k := by
  let κ : ℝ := L / μ
  have hκ_gt : 1 < κ := (one_lt_div hμ).mpr hμL
  have hsqrt_gt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  let γ : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hsqrt_gt) (by positivity)
  have hsub_pos : 0 < L - μ := sub_pos.mpr hμL
  let ψ : ℝ[X] := C ((L + μ) / (L - μ)) - C (2 / (L - μ)) * X
  have hψ_natDeg : ψ.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hψ0 : ψ.eval 0 = (γ⁻¹ + (γ⁻¹)⁻¹) / 2 := by
    simp only [ψ, eval_sub, eval_C, eval_mul, eval_X, mul_zero, sub_zero, inv_inv, γ]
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
  have hQ0_ge : (γ⁻¹) ^ k / 2 ≤ Q.eval 0 := by
    rw [show Q.eval 0 = ((γ⁻¹) ^ k + γ ^ k) / 2 by
      rw [eval_comp, hψ0, chebyshev_T_eval_half_add_inv (inv_ne_zero hγ_pos.ne') k, inv_inv]]
    linarith [pow_nonneg hγ_pos.le k]
  have hQ0_pos : 0 < Q.eval 0 := lt_of_lt_of_le (by positivity) hQ0_ge
  let p : ℝ[X] := C (Q.eval 0)⁻¹ * Q
  refine ⟨p, Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
      (by rw [natDegree_comp, Polynomial.Chebyshev.natDegree_T ℝ k, Int.natAbs_natCast]
          exact (Nat.mul_le_mul_left k hψ_natDeg).trans (Nat.mul_one k).le))),
      by simp [p, inv_mul_cancel₀ hQ0_pos.ne']⟩, fun t ht ↦ ?_⟩
  rw [show p.eval t = (Q.eval 0)⁻¹ * (Polynomial.Chebyshev.T ℝ k).eval (ψ.eval t) by simp [p, Q],
    abs_mul, abs_of_pos (inv_pos.mpr hQ0_pos)]
  have hψt : |ψ.eval t| ≤ 1 := by
    rw [show ψ.eval t = (L + μ - 2 * t) / (L - μ) by
      simp only [ψ, eval_sub, eval_C, eval_mul, eval_X]; ring,
      abs_div, abs_of_pos hsub_pos, div_le_one hsub_pos, abs_le]
    rcases ht with ⟨ht1, ht2⟩; constructor <;> linarith
  calc
    (Q.eval 0)⁻¹ * |(Polynomial.Chebyshev.T ℝ k).eval (ψ.eval t)|
        ≤ (Q.eval 0)⁻¹ * 1 := mul_le_mul_of_nonneg_left
            (Polynomial.Chebyshev.abs_eval_T_real_le_one k hψt) (inv_nonneg.mpr hQ0_pos.le)
    _ ≤ ((γ⁻¹) ^ k / 2)⁻¹ := by rw [mul_one]; exact inv_anti₀ (by positivity) hQ0_ge
    _ = 2 * γ ^ k := by rw [inv_div, div_eq_mul_inv, inv_pow, inv_inv]

/-- The $A$-energy seminorm/norm $\|v\|_A = \sqrt{\mathrm{Re}\langle v, A v \rangle}$. -/
noncomputable def energyNorm (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) : ℝ :=
  Real.sqrt (RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜)

/-- Definitional expansion of `Matrix.energyNorm`. -/
theorem energyNorm_def (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    A.energyNorm v = Real.sqrt (RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜) := by rfl

/-- The $A$-energy norm of the zero vector is `0`. -/
@[simp, grind =] theorem energyNorm_zero_right (A : Matrix I I 𝕜) : A.energyNorm 0 = 0 := by
  simp [energyNorm_def]

/-- The energy norm induced by the zero matrix vanishes identically. -/
@[simp, grind =] theorem energyNorm_zero_left (v : EuclideanSpace 𝕜 I) :
    (0 : Matrix I I 𝕜).energyNorm v = 0 := by simp [energyNorm_def]

/-- The $A$-energy norm is invariant under negation. -/
@[simp, grind =] theorem energyNorm_neg (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    A.energyNorm (-v) = A.energyNorm v := by simp [energyNorm_def]

/-- The $A$-energy norm is always nonnegative. -/
theorem energyNorm_nonneg (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) : 0 ≤ A.energyNorm v :=
  Real.sqrt_nonneg _

private lemma inner_sqrt_sqrt_eq {A : Matrix I I 𝕜} (hA : A.PosSemidef)
    (u v : EuclideanSpace 𝕜 I) :
    ⟪(CFC.sqrt A).toEuclideanLin u, (CFC.sqrt A).toEuclideanLin v⟫_𝕜 =
      ⟪u, A.toEuclideanLin v⟫_𝕜 := by
  have hnonneg : 0 ≤ A := hA.nonneg
  have h0 : 0 ≤ CFC.sqrt A := CFC.sqrt_nonneg A
  have hS_herm : (CFC.sqrt A).IsHermitian := by simpa using h0.1
  have hS_sq : CFC.sqrt A * CFC.sqrt A = A := by rw [← sq, CFC.sq_sqrt A]
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hS_herm.eq]
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hS_sq]

private lemma energyNorm_eq_norm_sqrt {A : Matrix I I 𝕜} (hA : A.PosSemidef)
    (v : EuclideanSpace 𝕜 I) : A.energyNorm v = ‖(CFC.sqrt A).toEuclideanLin v‖ := by
  have hinner := inner_sqrt_sqrt_eq hA v v; rw [inner_self_eq_norm_sq_to_K] at hinner
  have hre : ‖(CFC.sqrt A).toEuclideanLin v‖ ^ 2 = RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 := by
    simpa using congr_arg RCLike.re hinner
  rw [energyNorm_def, ← hre, Real.sqrt_sq (norm_nonneg _)]

/-- Scalar homogeneity $\|c \cdot v\|_A = \|c\| \|v\|_A$ for positive definite $A$. -/
theorem energyNorm_smul {A : Matrix I I 𝕜} (hA : A.PosDef) (c : 𝕜) (v : EuclideanSpace 𝕜 I) :
    A.energyNorm (c • v) = ‖c‖ * A.energyNorm v := by
  rw [energyNorm_eq_norm_sqrt hA.posSemidef, energyNorm_eq_norm_sqrt hA.posSemidef, map_smul,
    norm_smul]

/-- Triangle inequality $\|u + v\|_A \le \|u\|_A + \|v\|_A$ for positive definite $A$. -/
theorem energyNorm_add_le {A : Matrix I I 𝕜} (hA : A.PosDef) (u v : EuclideanSpace 𝕜 I) :
    A.energyNorm (u + v) ≤ A.energyNorm u + A.energyNorm v := by
  rw [energyNorm_eq_norm_sqrt hA.posSemidef, energyNorm_eq_norm_sqrt hA.posSemidef,
    energyNorm_eq_norm_sqrt hA.posSemidef, map_add]
  exact norm_add_le _ _

private lemma isUnit_sqrt_of_posDef {A : Matrix I I 𝕜} (hA : A.PosDef) : IsUnit (CFC.sqrt A) := by
  have hdet : (CFC.sqrt A).det ≠ 0 := by
    rw [hA.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hA.posSemidef.det_nonneg]
    exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (RCLike.pos_iff.mp hA.det_pos).1).ne'
  exact (CFC.sqrt A).isUnit_iff_isUnit_det.mpr hdet.isUnit

/-- For a positive definite matrix $A$, $\|v\|_A = 0$ if and only if $v = 0$. -/
theorem energyNorm_eq_zero_iff {A : Matrix I I 𝕜} (hA : A.PosDef) {v : EuclideanSpace 𝕜 I} :
    A.energyNorm v = 0 ↔ v = 0 := by
  rw [energyNorm_eq_norm_sqrt hA.posSemidef, norm_eq_zero]
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, map_zero]⟩
  have hdet : (CFC.sqrt A).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((CFC.sqrt A).isUnit_iff_isUnit_det.mp (isUnit_sqrt_of_posDef hA))
  exact ((CFC.sqrt A).toEuclideanCLE hdet).injective (by simpa using hv)

private lemma l2_opNorm_aeval_le_of_isHermitian {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (p : 𝕜[X]) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i : I, ‖p.eval (hA.eigenvalues i : 𝕜)‖ ≤ M) :
    ‖aeval A p‖ ≤ M := by
  let U := hA.eigenvectorUnitary
  let k : (Matrix I I 𝕜)ˣ := Unitary.toUnits U
  have hspec : A = (k : Matrix I I 𝕜) * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
      (↑k⁻¹ : Matrix I I 𝕜) := hA.spectral_theorem.trans rfl
  rw [hspec, aeval_conj_diagonal k p]
  change ‖(U : Matrix I I 𝕜) * diagonal (fun i ↦ p.eval (hA.eigenvalues i : 𝕜)) *
      ((star U : unitaryGroup I 𝕜) : Matrix I I 𝕜)‖ ≤ M
  rw [CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
    l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hM0).mpr hM

private lemma energyNorm_aeval_le {A : Matrix I I 𝕜} (hA : A.PosSemidef) (p : 𝕜[X]) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ i : I, ‖p.eval (IsHermitian.eigenvalues hA.isHermitian i : 𝕜)‖ ≤ M)
    (v : EuclideanSpace 𝕜 I) :
    A.energyNorm ((aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v) ≤
      M * A.energyNorm v := by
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
  rw [aeval_toEuclideanLin_eq, energyNorm_eq_norm_sqrt hA, energyNorm_eq_norm_sqrt hA]
  have hmul : (CFC.sqrt A).toEuclideanLin ((aeval A p).toEuclideanLin v) =
      (aeval A p).toEuclideanLin ((CFC.sqrt A).toEuclideanLin v) := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hcomm_p p]
  rw [hmul]
  exact ((aeval A p).l2_opNorm_mulVec ((CFC.sqrt A).toEuclideanLin v)).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_aeval_le_of_isHermitian hA.isHermitian p hM0 hM)
      (norm_nonneg _))

/-- Residual-polynomial parameterization of the affine Krylov error space. -/
theorem cgError_affineKrylov_eq_image_residualPolySet {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let e₀ := x₀ - x_star
    let r₀ := b - A.toEuclideanLin x₀
    {y : EuclideanSpace 𝕜 I |
        ∃ x, x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k ∧ y = x - x_star} =
      (fun p : 𝕜[X] ↦ (aeval A.toEuclideanLin p) e₀) '' Polynomial.residualPolySet 𝕜 k := by
  intro x_star e₀ r₀
  let fA : Module.End 𝕜 (EuclideanSpace 𝕜 I) := A.toEuclideanLin
  have hAx_star : fA x_star = b := (inv_toEuclideanLin_apply hA b).2
  have hr₀ : r₀ = -(fA e₀) := by simp only [r₀, e₀, fA, map_sub, hAx_star, neg_sub]
  have hexp : ∀ q : 𝕜[X], ∀ v : EuclideanSpace 𝕜 I,
      (aeval fA (1 - X * q)) v = v - (aeval fA q) (fA v) := fun q v ↦ by
    have hcomm : (fA * aeval fA q) v = (aeval fA q) (fA v) := by
      simpa only [map_mul, aeval_X, mul_apply_eq_comp] using
        LinearMap.congr_fun (congr_arg (aeval fA) (mul_comm X q)) v
    rw [show aeval fA (1 - X * q) = 1 - fA * aeval fA q by rw [map_sub, map_one, map_mul, aeval_X],
      LinearMap.sub_apply, one_apply_eq_self, hcomm]
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, Polynomial.mem_residualPolySet_iff_exists_degreeLT]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨q, hq, hqx⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hx
    refine ⟨1 - X * q, ⟨q, hq, rfl⟩, ?_⟩; change (aeval fA (1 - X * q)) e₀ = x - x_star
    rw [hexp q e₀, show (aeval fA q) (fA e₀) = -(x - x₀) by
      change (aeval A.toEuclideanLin q) (fA e₀) = -(x - x₀); rw [← hqx, hr₀, map_neg, neg_neg]]
    simp only [e₀]; abel
  · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
    let w := (aeval fA q) r₀
    exact ⟨x₀ + w, by rw [add_sub_cancel_left]; exact
      Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨q, hq, rfl⟩,
      by change (aeval fA (1 - X * q)) e₀ = x₀ + w - x_star
         rw [hexp q e₀]; simp only [e₀, w, hr₀, map_neg]; abel⟩

/-- The $k$-th Conjugate Gradient iterate $x_k \in x_0 + \mathcal{K}_k(A, r_0)$ for $A x = b$. -/
noncomputable def cgIterate (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    EuclideanSpace 𝕜 I :=
  let r₀ := b - A.toEuclideanLin x₀
  let S := CFC.sqrt A
  x₀ + S⁻¹.toEuclideanLin (((Module.End.krylovSubspace A.toEuclideanLin r₀ k).map
    S.toEuclideanLin).starProjection (S.toEuclideanLin (A⁻¹.toEuclideanLin b - x₀)))

/-- Definitional expansion of `Matrix.cgIterate`. -/
theorem cgIterate_def (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.cgIterate b x₀ k = x₀ + (CFC.sqrt A)⁻¹.toEuclideanLin
      (((Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k).map
        (CFC.sqrt A).toEuclideanLin).starProjection
          ((CFC.sqrt A).toEuclideanLin (A⁻¹.toEuclideanLin b - x₀))) := by rfl

/-- The `0`-th Conjugate Gradient iterate equals the initial guess `x₀`. -/
@[simp, grind =] theorem cgIterate_zero (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) :
    A.cgIterate b x₀ 0 = x₀ := by simp [cgIterate_def]

/-- When $A > 0$, `A.cgIterate b x₀ k` lies in $x_0 + \mathcal{K}_k(A, b - A x_0)$. -/
theorem cgIterate_sub_mem_krylovSubspace {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.cgIterate b x₀ k - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k := by
  let S := CFC.sqrt A
  let W := (Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k).map
    S.toEuclideanLin
  rcases Submodule.mem_map.mp
    (Submodule.starProjection_apply_mem W (S.toEuclideanLin (A⁻¹.toEuclideanLin b - x₀))) with
    ⟨u, hu, hu_eq⟩
  have heq : A.cgIterate b x₀ k - x₀ = u := by
    rw [cgIterate_def, add_sub_cancel_left]
    change S⁻¹.toEuclideanLin (W.starProjection (S.toEuclideanLin (A⁻¹.toEuclideanLin b - x₀))) = u
    rw [← hu_eq, (inv_toEuclideanLin_apply (isUnit_sqrt_of_posDef hA) u).1]
  exact heq ▸ hu

/-- Petrov--Galerkin residual orthogonality $\langle b - A x_k, w \rangle = 0$ on
$\mathcal{K}_k(A, b - A x_0)$. -/
theorem cgIterate_orthog {A : Matrix I I 𝕜} (hA : A.PosDef) (b x₀ : EuclideanSpace 𝕜 I)
    (k : ℕ) {w : EuclideanSpace 𝕜 I}
    (hw : w ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k) :
    ⟪b - A.toEuclideanLin (A.cgIterate b x₀ k), w⟫_𝕜 = 0 := by
  let S := CFC.sqrt A
  let x_star := A⁻¹.toEuclideanLin b
  let W := (Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k).map
    S.toEuclideanLin
  have hproj : S.toEuclideanLin (A.cgIterate b x₀ k - x₀) =
      W.starProjection (S.toEuclideanLin (x_star - x₀)) := by
    rw [cgIterate_def, add_sub_cancel_left]
    exact (inv_toEuclideanLin_apply (isUnit_sqrt_of_posDef hA) _).2
  have horth := Submodule.starProjection_inner_eq_zero (S.toEuclideanLin (x_star - x₀))
    (S.toEuclideanLin w) (Submodule.mem_map_of_mem hw : S.toEuclideanLin w ∈ W)
  rwa [← hproj, ← map_sub, show x_star - x₀ - (A.cgIterate b x₀ k - x₀) =
      x_star - A.cgIterate b x₀ k by abel, inner_sqrt_sqrt_eq hA.posSemidef,
    ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hA.isHermitian.eq,
    map_sub, (inv_toEuclideanLin_apply hA.isUnit b).2] at horth

private lemma sq_energyNorm_sub_eq_add_sq_cgIterate {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) {x : EuclideanSpace 𝕜 I}
    (hx : x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k) :
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (x - x_star) ^ 2 =
      A.energyNorm (A.cgIterate b x₀ k - x_star) ^ 2 +
        A.energyNorm (x - A.cgIterate b x₀ k) ^ 2 := by
  intro x_star; let S := CFC.sqrt A
  have hdiff_mem : x - A.cgIterate b x₀ k ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k := by
    rw [show x - A.cgIterate b x₀ k = (x - x₀) - (A.cgIterate b x₀ k - x₀) by abel]
    exact Submodule.sub_mem _ hx (cgIterate_sub_mem_krylovSubspace hA b x₀ k)
  have horth_S : ⟪S.toEuclideanLin (A.cgIterate b x₀ k - x_star),
      S.toEuclideanLin (x - A.cgIterate b x₀ k)⟫_𝕜 = 0 := by
    rw [inner_sqrt_sqrt_eq hA.posSemidef, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_conjTranspose_eq_adjoint, hA.isHermitian.eq, map_sub,
      (inv_toEuclideanLin_apply hA.isUnit b).2,
      show A.toEuclideanLin (A.cgIterate b x₀ k) - b =
        -(b - A.toEuclideanLin (A.cgIterate b x₀ k)) by abel,
      inner_neg_left, cgIterate_orthog hA b x₀ k hdiff_mem, neg_zero]
  rw [energyNorm_eq_norm_sqrt hA.posSemidef, energyNorm_eq_norm_sqrt hA.posSemidef,
    energyNorm_eq_norm_sqrt hA.posSemidef,
    show S.toEuclideanLin (x - x_star) = S.toEuclideanLin (A.cgIterate b x₀ k - x_star) +
      S.toEuclideanLin (x - A.cgIterate b x₀ k) by rw [← map_add]; congr 1; abel,
    sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_S]

/-- Existence, uniqueness, and Petrov--Galerkin characterization of `Matrix.cgIterate`. -/
theorem existsUnique_cgIterate_orthog {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    let x_star := A⁻¹.toEuclideanLin b
    (∃! x : EuclideanSpace 𝕜 I, x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k ∧
      ∀ y : EuclideanSpace 𝕜 I, y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k →
        A.energyNorm (x - x_star) ≤ A.energyNorm (y - x_star)) ∧
    ∀ x : EuclideanSpace 𝕜 I, x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k →
      ((∀ y : EuclideanSpace 𝕜 I, y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k →
          A.energyNorm (x - x_star) ≤ A.energyNorm (y - x_star)) ↔
        (∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k,
          ⟪b - A.toEuclideanLin x, w⟫_𝕜 = 0)) ∧
      ((∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k,
          ⟪b - A.toEuclideanLin x, w⟫_𝕜 = 0) ↔ x = A.cgIterate b x₀ k) := by
  intro r₀ x_star
  have hmin_cg : ∀ y : EuclideanSpace 𝕜 I,
      y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k →
      A.energyNorm (A.cgIterate b x₀ k - x_star) ≤ A.energyNorm (y - x_star) := fun y hy ↦ by
    have hpyth := sq_energyNorm_sub_eq_add_sq_cgIterate hA b x₀ k hy
    rw [← Real.sqrt_sq (A.energyNorm_nonneg _), ← Real.sqrt_sq (A.energyNorm_nonneg (y - x_star))]
    exact Real.sqrt_le_sqrt (by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _))
  have huniq_min : ∀ x : EuclideanSpace 𝕜 I,
      x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k →
      (∀ y : EuclideanSpace 𝕜 I, y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k →
        A.energyNorm (x - x_star) ≤ A.energyNorm (y - x_star)) →
      x = A.cgIterate b x₀ k := fun x hx hxmin ↦ by
    have hsq_le : A.energyNorm (x - x_star) ^ 2 ≤ A.energyNorm (A.cgIterate b x₀ k - x_star) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (A.energyNorm_nonneg _), abs_of_nonneg (A.energyNorm_nonneg _)]
        exact hxmin _ (cgIterate_sub_mem_krylovSubspace hA b x₀ k))
    rw [sq_energyNorm_sub_eq_add_sq_cgIterate hA b x₀ k hx] at hsq_le
    exact sub_eq_zero.mp ((energyNorm_eq_zero_iff hA).mp
      (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
  have horth_eq : ∀ x : EuclideanSpace 𝕜 I,
      x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k →
      (∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k, ⟪b - A.toEuclideanLin x, w⟫_𝕜 = 0) →
      x = A.cgIterate b x₀ k := fun x hx horth ↦ by
    let d := x - A.cgIterate b x₀ k
    have hd_mem : d ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k := by
      rw [show d = (x - x₀) - (A.cgIterate b x₀ k - x₀) by simp [d]]
      exact Submodule.sub_mem _ hx (cgIterate_sub_mem_krylovSubspace hA b x₀ k)
    have hsub := sub_eq_zero.mpr ((cgIterate_orthog hA b x₀ k hd_mem).trans (horth d hd_mem).symm)
    rw [← inner_sub_left, show b - A.toEuclideanLin (A.cgIterate b x₀ k) -
        (b - A.toEuclideanLin x) = A.toEuclideanLin d by simp only [d, map_sub]; abel] at hsub
    have hself : ⟪d, A.toEuclideanLin d⟫_𝕜 = 0 := by
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
        hA.isHermitian.eq]
      exact hsub
    exact sub_eq_zero.mp ((energyNorm_eq_zero_iff hA).mp
      (by rw [energyNorm_def, hself, RCLike.zero_re, Real.sqrt_zero]))
  refine ⟨⟨A.cgIterate b x₀ k, ⟨cgIterate_sub_mem_krylovSubspace hA b x₀ k, hmin_cg⟩,
    fun x ⟨hx, hmin⟩ ↦ huniq_min x hx hmin⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
  · exact ⟨fun hmin ↦ huniq_min x hx hmin ▸ fun _ hw ↦ cgIterate_orthog hA b x₀ k hw,
      fun horth ↦ horth_eq x hx horth ▸ hmin_cg⟩
  · exact ⟨horth_eq x hx, fun h ↦ h ▸ fun _ hw ↦ cgIterate_orthog hA b x₀ k hw⟩

/-- Exact residual-polynomial attainment of the Conjugate Gradient $A$-energy error. -/
theorem isLeast_energyNorm_cgIterate_sub {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let e₀ := x₀ - x_star
    IsLeast ((fun p : 𝕜[X] ↦ A.energyNorm ((aeval A.toEuclideanLin p) e₀)) ''
      Polynomial.residualPolySet 𝕜 k) (A.energyNorm (A.cgIterate b x₀ k - x_star)) := by
  intro x_star e₀
  have hset := cgError_affineKrylov_eq_image_residualPolySet hA.isUnit b x₀ k
  have hmem_err : A.cgIterate b x₀ k - x_star ∈
      (fun p : 𝕜[X] ↦ (aeval A.toEuclideanLin p) e₀) '' Polynomial.residualPolySet 𝕜 k := by
    rw [← hset]; exact ⟨A.cgIterate b x₀ k, cgIterate_sub_mem_krylovSubspace hA b x₀ k, rfl⟩
  refine ⟨by rcases hmem_err with ⟨p, hp, hp_eq⟩; exact ⟨p, hp, congr_arg A.energyNorm hp_eq⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hp_err : (aeval A.toEuclideanLin p) e₀ ∈ {y | ∃ x, x - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k ∧ y = x - x_star} := by
    rw [hset]; exact ⟨p, hp, rfl⟩
  rcases hp_err with ⟨y, hy, hy_eq⟩
  change A.energyNorm (A.cgIterate b x₀ k - x_star) ≤ A.energyNorm ((aeval A.toEuclideanLin p) e₀)
  rw [hy_eq]
  exact ((existsUnique_cgIterate_orthog hA b x₀ k).2 (A.cgIterate b x₀ k)
    (cgIterate_sub_mem_krylovSubspace hA b x₀ k)).1.mpr
      (fun _ hw ↦ cgIterate_orthog hA b x₀ k hw) y hy

/-- Infimum formulation of the Conjugate Gradient residual-polynomial error identity. -/
theorem energyNorm_cgIterate_sub_eq_sInf_residualPolySet {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let e₀ := x₀ - x_star
    A.energyNorm (A.cgIterate b x₀ k - x_star) =
      sInf ((fun p : 𝕜[X] ↦ A.energyNorm ((aeval A.toEuclideanLin p) e₀)) ''
        Polynomial.residualPolySet 𝕜 k) :=
  (isLeast_energyNorm_cgIterate_sub hA b x₀ k).csInf_eq.symm

/-- Finite termination of Conjugate Gradients for $k \ge \dim_{\mathbb{K}} K_A(b - A x_0)$. -/
theorem cgIterate_eq_of_finrank_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : Module.finrank 𝕜
      (Module.End.krylovSubmodule A.toEuclideanLin (b - A.toEuclideanLin x₀)) ≤ k) :
    A.cgIterate b x₀ k = A⁻¹.toEuclideanLin b := by
  let r₀ := b - A.toEuclideanLin x₀
  let x_star := A⁻¹.toEuclideanLin b
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    Module.End.exists_apply_eq_self_mem_krylovSubspace_finrank (isUnit_toEuclideanLin hA.isUnit) r₀
  have hu_val : u = x_star - x₀ := by
    simpa only [r₀, x_star, map_sub, (inv_toEuclideanLin_apply hA.isUnit _).1] using
      congr_arg A⁻¹.toEuclideanLin hu_eq
  have hpyth := sq_energyNorm_sub_eq_add_sq_cgIterate hA b x₀ k
    (Module.End.krylovSubspace_mono A.toEuclideanLin r₀ hk (hu_val ▸ hu_mem))
  dsimp only at hpyth; rw [sub_self, energyNorm_zero_right, zero_pow two_ne_zero] at hpyth
  exact sub_eq_zero.mp ((energyNorm_eq_zero_iff hA).mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg (A.energyNorm (x_star - A.cgIterate b x₀ k))]) (sq_nonneg _))))

/-- Finite termination of Conjugate Gradients in at most $|I|$ steps ($k \ge |I|$). -/
theorem cgIterate_eq_of_card_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    A.cgIterate b x₀ k = A⁻¹.toEuclideanLin b :=
  cgIterate_eq_of_finrank_le hA b x₀
    ((Submodule.finrank_le _).trans ((finrank_euclideanSpace (𝕜 := 𝕜) (ι := I)).le.trans hk))

/-- **Chebyshev Conjugate Gradient convergence bound** on $[\mu, L]$ ($\kappa = L / \mu$). -/
theorem energyNorm_cgIterate_sub_le_chebyshev {A : Matrix I I 𝕜} (hA : A.PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (heig : ∀ i : I, IsHermitian.eigenvalues hA.isHermitian i ∈ Set.Icc μ L)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let κ := L / μ
    A.energyNorm (A.cgIterate b x₀ k - x_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * A.energyNorm (x₀ - x_star) := by
  intro x_star κ; let e₀ := x₀ - x_star
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [cgIterate_zero, pow_zero, mul_one]; linarith [A.energyNorm_nonneg (x₀ - x_star)]
  rcases eq_or_lt_of_le hμL with rfl | hlt
  · rw [show κ = 1 from div_self hμ.ne', Real.sqrt_one, sub_self, zero_div, zero_pow hk0,
      mul_zero, zero_mul]
    let p : 𝕜[X] := 1 - C ((μ : 𝕜)⁻¹) * X
    have hp_mem : p ∈ Polynomial.residualPolySet 𝕜 k :=
      Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨C ((μ : 𝕜)⁻¹),
        Polynomial.mem_degreeLT.mpr (degree_C_le.trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hk0))), by simp only [p, mul_comm X]⟩
    have hp_eval : ∀ i : I, ‖p.eval (IsHermitian.eigenvalues hA.isHermitian i : 𝕜)‖ ≤ 0 :=
      fun i ↦ by
        have hμK : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hμ.ne'
        rw [le_antisymm (heig i).2 (heig i).1]
        have hev : p.eval (μ : 𝕜) = 0 := by
          simp only [p, eval_sub, eval_one, eval_mul, eval_C, eval_X, inv_mul_cancel₀ hμK, sub_self]
        rw [hev, norm_zero]
    have hpe := energyNorm_aeval_le hA.posSemidef p le_rfl hp_eval e₀
    rw [zero_mul] at hpe
    exact ((isLeast_energyNorm_cgIterate_sub hA b x₀ k).2 ⟨p, hp_mem, rfl⟩).trans hpe
  · obtain ⟨pR, hpR_mem, hpR_bound⟩ := exists_residualPoly_abs_eval_le_chebyshev hμ hlt k
    have ⟨hpR_deg, hpR0⟩ := Polynomial.mem_residualPolySet_iff.mp hpR_mem
    let p : 𝕜[X] := pR.map (algebraMap ℝ 𝕜)
    have heval_map : ∀ t : ℝ, p.eval (t : 𝕜) = ((pR.eval t : ℝ) : 𝕜) := fun t ↦ by
      rw [show p = pR.map (algebraMap ℝ 𝕜) from rfl, eval_map, ← aeval_def, aeval_algebraMap_apply]
      rfl
    have hp_mem : p ∈ Polynomial.residualPolySet 𝕜 k :=
      Polynomial.mem_residualPolySet_iff.mpr
        ⟨Polynomial.mem_degreeLE.mpr (degree_map_le.trans (Polynomial.mem_degreeLE.mp hpR_deg)),
          by simpa only [RCLike.ofReal_zero, hpR0, RCLike.ofReal_one] using heval_map 0⟩
    have hsqrt_gt : 1 < Real.sqrt κ := by
      rw [Real.lt_sqrt zero_le_one, one_pow]; exact (one_lt_div hμ).mpr hlt
    have hC0 : 0 ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k :=
      mul_nonneg zero_le_two (pow_nonneg (div_pos (sub_pos.mpr hsqrt_gt) (by positivity)).le k)
    have hp_eval : ∀ i : I, ‖p.eval (IsHermitian.eigenvalues hA.isHermitian i : 𝕜)‖ ≤
        2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k :=
      fun i ↦ by rw [heval_map _, RCLike.norm_ofReal]; exact hpR_bound _ (heig i)
    exact ((isLeast_energyNorm_cgIterate_sub hA b x₀ k).2 ⟨p, hp_mem, rfl⟩).trans
      (energyNorm_aeval_le hA.posSemidef p hC0 hp_eval e₀)

/-- **Spectral condition-number Conjugate Gradient rate** with $\kappa = \kappa_2(A)$. -/
theorem energyNorm_cgIterate_sub_le_l2CondNumber [Nonempty I] {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (A.cgIterate b x₀ k - x_star) ≤
      2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ k *
        A.energyNorm (x₀ - x_star) := by
  let lam := IsHermitian.eigenvalues hA.isHermitian
  let eigs := Set.range lam
  let U := hA.isHermitian.eigenvectorUnitary
  have hfin : eigs.Finite := Set.finite_range _
  have hmem_L : sSup eigs ∈ eigs := IsCompact.sSup_mem hfin.isCompact (Set.range_nonempty _)
  have hmem_μ : sInf eigs ∈ eigs := IsCompact.sInf_mem hfin.isCompact (Set.range_nonempty _)
  have hμ_pos : 0 < sInf eigs := by rcases hmem_μ with ⟨i, hi⟩; exact hi ▸ hA.eigenvalues_pos i
  have hIcc : ∀ i : I, lam i ∈ Set.Icc (sInf eigs) (sSup eigs) := fun i ↦
    ⟨csInf_le hfin.bddBelow ⟨i, rfl⟩, le_csSup hfin.bddAbove ⟨i, rfl⟩⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hμL : sInf eigs ≤ sSup eigs := (hIcc i₀).1.trans (hIcc i₀).2
  have hnormA : ‖A‖ = sSup eigs := by
    rw [hA.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (hμ_pos.le.trans hμL)).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hA.posSemidef.eigenvalues_nonneg i)]; exact (hIcc i).2
    · rcases hmem_L with ⟨j, hj⟩
      have hj_val : sSup eigs = ‖IsHermitian.eigenvalues hA.isHermitian j‖ := by
        rw [← hj, Real.norm_of_nonneg (hA.posSemidef.eigenvalues_nonneg j)]
      rw [hj_val]; exact norm_le_pi_norm _ j
  have hU_star_mul : ((star U : unitaryGroup I 𝕜) : Matrix I I 𝕜) * (U : Matrix I I 𝕜) = 1 :=
    Unitary.coe_star_mul_self U
  have hspec : A = (U : Matrix I I 𝕜) * diagonal (fun i ↦ (lam i : 𝕜)) *
      ((star U : unitaryGroup I 𝕜) : Matrix I I 𝕜) := hA.isHermitian.spectral_theorem.trans rfl
  have hA_inv : A⁻¹ = (U : Matrix I I 𝕜) * diagonal (fun i ↦ ((lam i)⁻¹ : 𝕜)) *
      ((star U : unitaryGroup I 𝕜) : Matrix I I 𝕜) := by
    apply Matrix.inv_eq_right_inv
    have hmul : A * ((U : Matrix I I 𝕜) * diagonal (fun i ↦ ((lam i)⁻¹ : 𝕜)) *
        ((star U : unitaryGroup I 𝕜) : Matrix I I 𝕜)) =
        (U : Matrix I I 𝕜) * (diagonal (fun i ↦ (lam i : 𝕜)) *
          (((star U : unitaryGroup I 𝕜) : Matrix I I 𝕜) * (U : Matrix I I 𝕜)) *
          diagonal (fun i ↦ ((lam i)⁻¹ : 𝕜))) * ((star U : unitaryGroup I 𝕜) : Matrix I I 𝕜) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc]
    have hdiag_inv : (diagonal fun i ↦ (lam i : 𝕜) * ((lam i)⁻¹ : 𝕜)) = 1 := by
      rw [← diagonal_one]; congr 1; ext i; exact_mod_cast mul_inv_cancel₀ (hA.eigenvalues_pos i).ne'
    rw [hmul, hU_star_mul, Matrix.mul_one, diagonal_mul_diagonal, hdiag_inv, Matrix.mul_one,
      Unitary.coe_mul_star_self]
  have hnormAinv : ‖A⁻¹‖ = (sInf eigs)⁻¹ := by
    rw [hA_inv, CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
      l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hμ_pos.le)).mpr fun i ↦ ?_) ?_
    · rw [norm_inv, RCLike.norm_ofReal, abs_of_nonneg (hA.posSemidef.eigenvalues_nonneg i)]
      exact inv_anti₀ hμ_pos (hIcc i).1
    · rcases hmem_μ with ⟨j, hj⟩
      rw [← hj, ← (show ‖((lam j)⁻¹ : 𝕜)‖ = (lam j)⁻¹ by
        rw [norm_inv, RCLike.norm_ofReal, abs_of_nonneg (hA.posSemidef.eigenvalues_nonneg j)])]
      exact norm_le_pi_norm (fun i : I ↦ ((lam i)⁻¹ : 𝕜)) j
  have hcond : sSup eigs / sInf eigs = A.l2CondNumber := by
    rw [l2CondNumber_def, hnormA, hnormAinv, div_eq_mul_inv]
  have hbound := energyNorm_cgIterate_sub_le_chebyshev hA hμ_pos hμL hIcc b x₀ k
  dsimp only at hbound ⊢; rwa [hcond] at hbound
end ConjugateGradient

section FinTwoWitness

/-- Concrete `[Nontrivial]` non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: for
`A = diagonal ![4, 1]` and `b = (4, 1)`, `A` is positive definite with `A ≠ 1`, the energy norm
satisfies `‖e₀‖_A = 2 ≠ ‖e₀‖₂`, the `0`-th CG iterate is not exact, and the `2`-nd CG iterate
equals `A⁻¹ b`. -/
theorem exists_energyNorm_cgIterate_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b v : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ A ≠ 1 ∧ A.energyNorm v = 2 ∧ ‖v‖ = 1 ∧
        A.cgIterate b 0 0 ≠ A⁻¹.toEuclideanLin b ∧
        A.cgIterate b 0 2 = A⁻¹.toEuclideanLin b := by
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 d
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> simp [d]
  have hA_ne : A ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A, d] at h00
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hv_enorm : A.energyNorm v = 2 := by
    have hAv : A.toEuclideanLin v = (4 : ℝ) • v := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [A, d, v, toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [energyNorm_def, hAv, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow,
      mul_one, RCLike.re_to_real, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hx0_ne : A.cgIterate b 0 0 ≠ A⁻¹.toEuclideanLin b := by
    rw [cgIterate_zero]
    intro h0
    have hb0 : b = 0 := by
      calc b = A.toEuclideanLin (A⁻¹.toEuclideanLin b) :=
            (inv_toEuclideanLin_apply hA.isUnit b).2.symm
        _ = A.toEuclideanLin 0 := by rw [← h0]
        _ = 0 := map_zero _
    have h0' := congr_fun (congr_arg WithLp.ofLp hb0) 0
    simp [b, d] at h0'
  have hx2 : A.cgIterate b 0 2 = A⁻¹.toEuclideanLin b :=
    cgIterate_eq_of_card_le hA b 0 (by simp)
  exact ⟨A, b, v, hA, hA_ne, hv_enorm, hv_norm, hx0_ne, hx2⟩

end FinTwoWitness

end Matrix
