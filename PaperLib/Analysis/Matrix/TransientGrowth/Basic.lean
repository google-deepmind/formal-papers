/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.Matrix.SpectralSet
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Matrix.Exponential.EuclideanCLM

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential.Spectrum
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Matrix Reactivity, Spectral Abscissa, and Semigroup Amplification Envelopes

For square matrices $A \in M_{n \times n}(\mathbb{K})$ (`[RCLike 𝕜]`), this module develops the
asymptotic and initial transient growth rates of the matrix exponential semigroup
$\rho_A(t) = \|e^{t A}\|_{2 \to 2}$:

- Canonical complexification `Matrix.toComplex` for matrices over `[RCLike 𝕜]`, preserving
  Euclidean operator norms, exponentials, and numerical abscissas.
- Spectral abscissa `Matrix.spectralAbscissa`
  ($\alpha(A) = \max_{\lambda \in \sigma(A)} \Re\lambda$)
  and its Hurwitz equivalence `Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero`.
- Reactivity / numerical abscissa `Matrix.reactivity`
  ($r(A) = \sup_{\|x\|_2 = 1} \Re\langle x, A x\rangle$), its identification with the
  Hermitian-part top eigenvalue (`Matrix.reactivity_complex_eq_sSup_eigenvalues_hermitianPart`) and
  the real $\ell^2$ logarithmic norm (`Matrix.reactivity_real_eq_logNorm`), and the predicate
  `Matrix.IsReactive`.
- Fundamental semigroup bounds (`Real.exp (t * A.spectralAbscissa) ≤ ‖exp ((t : 𝕜) • A)‖ ≤
  Real.exp (t * A.reactivity)` for $t \ge 0$), small-time limits
  `t⁻¹ * (‖exp ((t : 𝕜) • A)‖ - 1) → A.reactivity` and `t⁻¹ * log ‖exp ((t : 𝕜) • A)‖ →
  A.reactivity` as $t \to 0^+$, the asymptotic Lyapunov exponent
  `t⁻¹ * log ‖exp ((t : 𝕜) • A)‖ → A.spectralAbscissa` as $t \to +\infty$, and the transient-growth
  equivalence `Matrix.isReactive_iff_exists_one_lt_l2_opNorm_exp`.

## Main declarations

- `Matrix.toComplex`, `Matrix.toComplex_real`, `Matrix.toComplex_complex`,
  `Matrix.l2_opNorm_toComplex`, `Matrix.toComplex_exp`.
- `Matrix.spectralAbscissa`, `Matrix.spectralAbscissa_real_eq_sSup_charpoly`,
  `Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero`.
- `Matrix.reactivity`, `Matrix.IsReactive`, `Matrix.reactivity_le_l2_opNorm`,
  `Matrix.spectralAbscissa_le_reactivity`, `Matrix.reactivity_toComplex`,
  `Matrix.reactivity_real_eq_logNorm`, `Matrix.isDissipative_iff_reactivity_nonpos`.
- `Matrix.exp_smul_spectralAbscissa_le_l2_opNorm_exp`,
  `Matrix.l2_opNorm_exp_le_exp_smul_reactivity`,
  `Matrix.tendsto_l2_opNorm_exp_sub_one_div_nhdsGT`,
  `Matrix.tendsto_inv_mul_log_l2_opNorm_exp_nhdsGT`,
  `Matrix.tendsto_inv_mul_log_l2_opNorm_exp_atTop`,
  `Matrix.isReactive_iff_exists_one_lt_l2_opNorm_exp`.

## References

* Fasma Diele, Andrew L. Krause, Deborah Lacitignola, Carmela Marangi, Angela Monti, et al.,
  *Transient Instability and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon
  Dynamics*, arXiv:2501.08757 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter NormedSpace Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Matrix

/-! ### Complexification over `[RCLike 𝕜]` -/

section Complexification

private def rclikeToComplexHom (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun x := (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  map_one' := by simp
  map_mul' x y := by
    apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im]
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Complex.ofReal_add]; ring

private lemma continuous_rclikeToComplexHom (𝕜 : Type*) [RCLike 𝕜] :
    Continuous (rclikeToComplexHom 𝕜) :=
  (Complex.continuous_ofReal.comp RCLike.continuous_re).add
    ((Complex.continuous_ofReal.comp RCLike.continuous_im).mul continuous_const)

private lemma norm_rclikeToComplexHom {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    ‖rclikeToComplexHom 𝕜 x‖ = ‖x‖ := RCLike.norm_to_complex x

private lemma rclikeToComplexHom_ofReal {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    rclikeToComplexHom 𝕜 (r : 𝕜) = (r : ℂ) := by
  simp [rclikeToComplexHom]

private lemma rclikeToComplexHom_star {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    rclikeToComplexHom 𝕜 (star x) = star (rclikeToComplexHom 𝕜 x) := by
  apply Complex.ext <;> simp [rclikeToComplexHom, RCLike.star_def]

private lemma rclikeToComplexHom_real (r : ℝ) : rclikeToComplexHom ℝ r = (r : ℂ) :=
  rclikeToComplexHom_ofReal r

private lemma rclikeToComplexHom_complex (z : ℂ) : rclikeToComplexHom ℂ z = z := by
  apply Complex.ext <;> simp [rclikeToComplexHom]

private def rectToCLM {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m :=
  (toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A

private lemma l2_opNorm_rectToCLM {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : ‖rectToCLM A‖ = ‖A‖ :=
  (Matrix.l2_opNorm_def A).symm

private lemma rectToCLM_apply {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    rectToCLM A x = A.toEuclideanLin x := rfl

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- Canonical entrywise complexification of a matrix over `𝕜` (`[RCLike 𝕜]`), agreeing with
`M.map Complex.ofReal` when `𝕜 = ℝ` and with the identity when `𝕜 = ℂ`. -/
def toComplex {m n : Type*} (A : Matrix m n 𝕜) : Matrix m n ℂ :=
  A.map (rclikeToComplexHom 𝕜)

/-- Definitional expansion of `Matrix.toComplex` at an entry. -/
theorem toComplex_def {m n : Type*} (A : Matrix m n 𝕜) (i : m) (j : n) :
    A.toComplex i j = (RCLike.re (A i j) : ℂ) + (RCLike.im (A i j) : ℂ) * Complex.I := by rfl

@[simp, grind =]
theorem toComplex_apply {m n : Type*} (A : Matrix m n 𝕜) (i : m) (j : n) :
    A.toComplex i j = (RCLike.re (A i j) : ℂ) + (RCLike.im (A i j) : ℂ) * Complex.I := by rfl

@[simp]
theorem toComplex_real {m n : Type*} (M : Matrix m n ℝ) :
    M.toComplex = M.map Complex.ofReal := by
  ext i j; simp [toComplex_apply]

@[simp]
theorem toComplex_complex {m n : Type*} (A : Matrix m n ℂ) : A.toComplex = A := by
  ext i j; exact rclikeToComplexHom_complex (A i j)

@[simp]
theorem toComplex_zero {m n : Type*} : (0 : Matrix m n 𝕜).toComplex = 0 := by
  ext i j; simp

@[simp]
theorem toComplex_one [DecidableEq ι] :
    (1 : Matrix ι ι 𝕜).toComplex = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

@[simp]
theorem toComplex_add {m n : Type*} (A B : Matrix m n 𝕜) :
    (A + B).toComplex = A.toComplex + B.toComplex := by
  ext i j; simp [toComplex, map_add]

@[simp]
theorem toComplex_sub {m n : Type*} (A B : Matrix m n 𝕜) :
    (A - B).toComplex = A.toComplex - B.toComplex := by
  ext i j; simp [toComplex, map_sub]

@[simp]
theorem toComplex_neg {m n : Type*} (A : Matrix m n 𝕜) : (-A).toComplex = -A.toComplex := by
  ext i j; simp [toComplex, map_neg]

theorem toComplex_smul_real {m n : Type*} (r : ℝ) (A : Matrix m n 𝕜) :
    ((r : 𝕜) • A).toComplex = (r : ℂ) • A.toComplex := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, toComplex, Matrix.map_apply]
  exact (map_mul (rclikeToComplexHom 𝕜) (r : 𝕜) (A i j)).trans
    (by rw [rclikeToComplexHom_ofReal])

@[simp]
theorem toComplex_mul {l m n : Type*} [Fintype m] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    (A * B).toComplex = A.toComplex * B.toComplex := by
  change (A * B).map (rclikeToComplexHom 𝕜) = _
  rw [Matrix.map_mul]
  rfl

@[simp]
theorem toComplex_conjTranspose {m n : Type*} (A : Matrix m n 𝕜) :
    Aᴴ.toComplex = A.toComplexᴴ := by
  ext i j; exact rclikeToComplexHom_star (A j i)

/-- `Matrix.toComplex` preserves matrix exponentials of square matrices. -/
@[simp]
theorem toComplex_exp [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) :
    (exp A).toComplex = exp A.toComplex := by
  have hf : Continuous fun M : Matrix ι ι 𝕜 ↦ M.toComplex :=
    continuous_matrix fun i j ↦ (continuous_rclikeToComplexHom 𝕜).comp (continuous_apply_apply i j)
  let hAdd : Matrix ι ι 𝕜 →+ Matrix ι ι ℂ :=
    { toFun := toComplex, map_zero' := toComplex_zero, map_add' := toComplex_add }
  have hpow : ∀ k : ℕ, (A ^ k).toComplex = A.toComplex ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, toComplex_mul, ih, pow_succ]
  have h1 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A ^ k)) (exp A) := by
    open scoped Matrix.Norms.Operator in exact exp_series_hasSum_exp' (𝕂 := ℚ) A
  have h2 := h1.map hAdd hf
  have h3 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A.toComplex ^ k)) (exp A.toComplex) := by
    open scoped Matrix.Norms.Operator in exact exp_series_hasSum_exp' (𝕂 := ℚ) A.toComplex
  refine (h2.congr_fun fun k ↦ ?_).unique h3
  ext i j
  rw [Function.comp_apply, ← hpow k]
  change (k.factorial⁻¹ : ℚ) • (rclikeToComplexHom 𝕜 ((A ^ k) i j)) =
    rclikeToComplexHom 𝕜 ((k.factorial⁻¹ : ℚ) • ((A ^ k) i j))
  rw [Rat.smul_def, Rat.smul_def, RingHom.map_mul, map_ratCast]

/-- `Matrix.toComplex` preserves the Euclidean `ℓ²` operator norm for all rectangular matrices over
any `[RCLike 𝕜]`. -/
@[simp]
theorem l2_opNorm_toComplex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : ‖A.toComplex‖ = ‖A‖ := by
  obtain hI | hI := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · let M : Matrix m n ℝ := A.map RCLike.re
    have hre_coe : ∀ z : 𝕜, (RCLike.re z : 𝕜) = z := fun z ↦ by
      calc (RCLike.re z : 𝕜)
        _ = (RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I := by
            rw [RCLike.im_eq_zero hI z, RCLike.ofReal_zero, zero_mul, add_zero]
        _ = z := RCLike.re_add_im z
    have hA : A = M.map (algebraMap ℝ 𝕜) := by
      ext i j
      simp [M, RCLike.algebraMap_eq_ofReal, hre_coe]
    have hAc : A.toComplex = M.map Complex.ofReal := by
      ext i j
      simp [toComplex_apply, M, RCLike.im_eq_zero hI (A i j)]
    rw [hAc, l2_opNorm_map_ofReal]
    conv_rhs => rw [hA]
    refine le_antisymm ?_ ?_
    · rw [← l2_opNorm_rectToCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (M.map (algebraMap ℝ 𝕜)))
        fun x ↦ ?_
      let xr : EuclideanSpace 𝕜 n := WithLp.toLp 2 (fun j ↦ (x.ofLp j : 𝕜))
      have hxr : ‖xr‖ = ‖x‖ := by
        have hsq : ‖xr‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp [xr]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hmul : ‖rectToCLM M x‖ = ‖rectToCLM (M.map (algebraMap ℝ 𝕜)) xr‖ := by
        have hsq : ‖rectToCLM M x‖ ^ 2 = ‖rectToCLM (M.map (algebraMap ℝ 𝕜)) xr‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [rectToCLM_apply, toLpLin_apply, mulVec, dotProduct, Matrix.map_apply, xr]
          have hs : (∑ j, algebraMap ℝ 𝕜 (M i j) * (x.ofLp j : 𝕜)) =
              ((∑ j, M i j * x.ofLp j : ℝ) : 𝕜) := by
            rw [← RCLike.algebraMap_eq_ofReal, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by simp
          change ‖∑ j, M i j * x.ofLp j‖ ^ 2 =
            ‖∑ j, algebraMap ℝ 𝕜 (M i j) * (x.ofLp j : 𝕜)‖ ^ 2
          rw [hs, RCLike.norm_ofReal, Real.norm_eq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hmul, ← hxr]
      simpa [l2_opNorm_rectToCLM] using (rectToCLM (M.map (algebraMap ℝ 𝕜))).le_opNorm xr
    · rw [← l2_opNorm_rectToCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
      let xr : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ RCLike.re (x.ofLp j))
      have hxr : ‖xr‖ = ‖x‖ := by
        have hsq : ‖xr‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change ‖RCLike.re (x.ofLp j)‖ ^ 2 = ‖x.ofLp j‖ ^ 2
          conv_rhs => rw [← hre_coe (x.ofLp j)]
          rw [RCLike.norm_ofReal, Real.norm_eq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hmul : ‖rectToCLM (M.map (algebraMap ℝ 𝕜)) x‖ = ‖rectToCLM M xr‖ := by
        have hsq : ‖rectToCLM (M.map (algebraMap ℝ 𝕜)) x‖ ^ 2 = ‖rectToCLM M xr‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [rectToCLM_apply, toLpLin_apply, mulVec, dotProduct, Matrix.map_apply, xr]
          have hs : (∑ j, algebraMap ℝ 𝕜 (M i j) * x.ofLp j) =
              ((∑ j, M i j * RCLike.re (x.ofLp j) : ℝ) : 𝕜) := by
            rw [← RCLike.algebraMap_eq_ofReal, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            conv_lhs => rw [← hre_coe (x.ofLp j)]
            rw [RCLike.algebraMap_eq_ofReal, ← RCLike.ofReal_mul]
          change ‖∑ j, algebraMap ℝ 𝕜 (M i j) * x.ofLp j‖ ^ 2 =
            ‖∑ j, M i j * RCLike.re (x.ofLp j)‖ ^ 2
          rw [hs, RCLike.norm_ofReal, Real.norm_eq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hmul, ← hxr]
      simpa [l2_opNorm_rectToCLM] using (rectToCLM M).le_opNorm xr
  · let e := RCLike.complexLinearIsometryEquiv hI
    let er := RCLike.complexRingEquiv hI
    have he : ∀ a : 𝕜, rclikeToComplexHom 𝕜 a = er a := fun _ ↦ rfl
    refine le_antisymm ?_ ?_
    · rw [← l2_opNorm_rectToCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
      let xk : EuclideanSpace 𝕜 n := WithLp.toLp 2 (fun j ↦ e.symm (x.ofLp j))
      have hxk : ‖xk‖ = ‖x‖ := by
        have hsq : ‖xk‖ ^ 2 = ‖x‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, xk, e.symm.norm_map]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hmul : ‖rectToCLM A.toComplex x‖ = ‖rectToCLM A xk‖ := by
        have hsq : ‖rectToCLM A.toComplex x‖ ^ 2 = ‖rectToCLM A xk‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, rectToCLM_apply, toLpLin_apply, mulVec,
            dotProduct, toComplex_apply, xk]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hs : (∑ j, ((RCLike.re (A i j) : ℂ) +
                (RCLike.im (A i j) : ℂ) * Complex.I) * x.ofLp j) =
              e (∑ j, A i j * e.symm (x.ofLp j)) := by
            change (∑ j, er (A i j) * x.ofLp j) = er (∑ j, A i j * e.symm (x.ofLp j))
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, show er (e.symm (x.ofLp j)) = x.ofLp j from e.apply_symm_apply _]
          rw [hs, e.norm_map]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hmul, ← hxk]
      simpa [l2_opNorm_rectToCLM] using (rectToCLM A).le_opNorm xk
    · rw [← l2_opNorm_rectToCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A.toComplex) fun x ↦ ?_
      let xc : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j ↦ e (x.ofLp j))
      have hxc : ‖xc‖ = ‖x‖ := by
        have hsq : ‖xc‖ ^ 2 = ‖x‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, xc, e.norm_map]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hmul : ‖rectToCLM A x‖ = ‖rectToCLM A.toComplex xc‖ := by
        have hsq : ‖rectToCLM A x‖ ^ 2 = ‖rectToCLM A.toComplex xc‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, rectToCLM_apply, toLpLin_apply, mulVec,
            dotProduct, toComplex_apply, xc]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hs : (∑ j, ((RCLike.re (A i j) : ℂ) +
                (RCLike.im (A i j) : ℂ) * Complex.I) * e (x.ofLp j)) =
              e (∑ j, A i j * x.ofLp j) := by
            change (∑ j, er (A i j) * er (x.ofLp j)) = er (∑ j, A i j * x.ofLp j)
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ (map_mul _ _ _).symm
          rw [hs, e.norm_map]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hmul, ← hxc]
      simpa [l2_opNorm_rectToCLM] using (rectToCLM A.toComplex).le_opNorm xc

end Complexification

/-! ### Spectral Abscissa and Reactivity (Numerical Abscissa) -/

section Definitions

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The **spectral abscissa** $\alpha(A) = \sup_{\lambda \in \sigma(A)} \Re\lambda$ of a square
matrix `A : Matrix ι ι 𝕜` (evaluating to `0` on an empty index type). -/
def spectralAbscissa (A : Matrix ι ι 𝕜) : ℝ :=
  sSup (Complex.re '' spectrum ℂ A.toComplex)

/-- Definitional expansion of `Matrix.spectralAbscissa` for complex matrices. -/
theorem spectralAbscissa_complex_eq (A : Matrix ι ι ℂ) :
    A.spectralAbscissa = sSup (Complex.re '' spectrum ℂ A) := by
  rw [spectralAbscissa, toComplex_complex]

@[simp]
theorem spectralAbscissa_toComplex (A : Matrix ι ι 𝕜) :
    A.toComplex.spectralAbscissa = A.spectralAbscissa := by
  rw [spectralAbscissa_complex_eq, spectralAbscissa]

@[simp]
theorem spectralAbscissa_of_isEmpty [IsEmpty ι] (A : Matrix ι ι 𝕜) :
    A.spectralAbscissa = 0 := by
  simp [spectralAbscissa, spectrum.of_subsingleton]

/-- Characterization of `spectrum ℂ A` via roots of the complex characteristic polynomial. -/
theorem mem_spectrum_iff_charpoly_eval_eq_zero (A : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ A.charpoly.eval z = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Matrix.eval_charpoly, Matrix.scalar_apply, smul_one_eq_diagonal]

/-- Spectrum of `A.toComplex` via evaluation of `A.charpoly` at `z : ℂ`. -/
theorem mem_spectrum_toComplex_iff_aeval_eq_zero (M : Matrix ι ι ℝ) (z : ℂ) :
    z ∈ spectrum ℂ M.toComplex ↔ Polynomial.aeval z M.charpoly = 0 := by
  have hmap : (M.map Complex.ofReal).charpoly = M.charpoly.map (algebraMap ℝ ℂ) := by
    convert Matrix.charpoly_map M (algebraMap ℝ ℂ)
  rw [toComplex_real, mem_spectrum_iff_charpoly_eval_eq_zero, hmap, Polynomial.eval_map_algebraMap]

theorem spectralAbscissa_complex_eq_sSup_charpoly (A : Matrix ι ι ℂ) :
    A.spectralAbscissa = sSup (Complex.re '' {z : ℂ | A.charpoly.eval z = 0}) := by
  simp only [spectralAbscissa_complex_eq]
  congr 2; ext z; exact mem_spectrum_iff_charpoly_eval_eq_zero A z

theorem spectralAbscissa_real_eq_sSup_charpoly (M : Matrix ι ι ℝ) :
    M.spectralAbscissa = sSup (Complex.re '' {z : ℂ | Polynomial.aeval z M.charpoly = 0}) := by
  rw [spectralAbscissa]
  congr 2; ext z; exact mem_spectrum_toComplex_iff_aeval_eq_zero M z

theorem nonempty_spectrum_toComplex [Nonempty ι] (A : Matrix ι ι 𝕜) :
    (spectrum ℂ A.toComplex).Nonempty := by
  classical
  have : Nontrivial (Matrix ι ι ℂ) := inferInstance
  exact spectrum.nonempty A.toComplex

theorem bddAbove_re_image_spectrum (A : Matrix ι ι 𝕜) :
    BddAbove (Complex.re '' spectrum ℂ A.toComplex) :=
  ⟨‖A‖, by
    rintro _ ⟨z, hz, rfl⟩
    have hmem := (spectrum_subset_numericalRange A.toComplex) hz
    rcases mem_numericalRange_iff.mp hmem with ⟨x, hx, rfl⟩
    refine (RCLike.re_le_norm (K := ℂ) _).trans ?_
    calc ‖⟪x, A.toComplex.toEuclideanLin x⟫_ℂ‖
      _ ≤ ‖x‖ * ‖A.toComplex.toEuclideanLin x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A.toComplex‖ * ‖x‖) := by
          gcongr
          simpa [l2_opNorm_toEuclideanCLM] using
            (toEuclideanCLM (𝕜 := ℂ) A.toComplex).le_opNorm x
      _ = ‖A‖ := by simp [hx, l2_opNorm_toComplex]⟩

theorem re_le_spectralAbscissa {A : Matrix ι ι 𝕜} {z : ℂ} (hz : z ∈ spectrum ℂ A.toComplex) :
    z.re ≤ A.spectralAbscissa :=
  le_csSup (bddAbove_re_image_spectrum A) (mem_image_of_mem Complex.re hz)

/-- The spectral abscissa of `A : Matrix ι ι 𝕜` is attained at some eigenvalue
`z ∈ spectrum ℂ A.toComplex` when `ι` is nonempty. -/
theorem exists_mem_spectrum_re_eq_spectralAbscissa [Nonempty ι] (A : Matrix ι ι 𝕜) :
    ∃ z ∈ spectrum ℂ A.toComplex, z.re = A.spectralAbscissa := by
  have hcomp : IsCompact (spectrum ℂ A.toComplex) :=
    spectrum.isCompact ℂ A.toComplex
  have him : IsCompact (Complex.re '' spectrum ℂ A.toComplex) :=
    hcomp.image Complex.continuous_re
  have hne : (Complex.re '' spectrum ℂ A.toComplex).Nonempty :=
    (nonempty_spectrum_toComplex A).image Complex.re
  obtain ⟨z, hz, hre⟩ := him.sSup_mem hne
  exact ⟨z, hz, hre⟩

theorem spectralAbscissa_lt_iff_forall_re_lt [Nonempty ι] (A : Matrix ι ι 𝕜) (r : ℝ) :
    A.spectralAbscissa < r ↔ ∀ z ∈ spectrum ℂ A.toComplex, z.re < r := by
  refine ⟨fun h z hz ↦ (re_le_spectralAbscissa hz).trans_lt h, fun h ↦ ?_⟩
  obtain ⟨z, hz, hre⟩ := exists_mem_spectrum_re_eq_spectralAbscissa A
  exact hre ▸ h z hz

theorem spectralAbscissa_le_iff_forall_re_le [Nonempty ι] (A : Matrix ι ι 𝕜) (r : ℝ) :
    A.spectralAbscissa ≤ r ↔ ∀ z ∈ spectrum ℂ A.toComplex, z.re ≤ r := by
  refine ⟨fun h z hz ↦ (re_le_spectralAbscissa hz).trans h, fun h ↦ ?_⟩
  exact csSup_le ((nonempty_spectrum_toComplex A).image _) fun _ ⟨z, hz, hzre⟩ ↦ hzre ▸ h z hz

/-- A real square matrix on a nonempty index type is Hurwitz-stable iff its spectral abscissa is
strictly negative. -/
theorem isHurwitzStable_iff_spectralAbscissa_lt_zero [Nonempty ι] (M : Matrix ι ι ℝ) :
    M.IsHurwitzStable ↔ M.spectralAbscissa < 0 := by
  rw [Matrix.isHurwitzStable_iff, spectralAbscissa_lt_iff_forall_re_lt]
  refine ⟨fun h z hz ↦ h z ((mem_spectrum_toComplex_iff_aeval_eq_zero M z).mp hz), fun h z hz ↦
    h z ((mem_spectrum_toComplex_iff_aeval_eq_zero M z).mpr hz)⟩

@[simp]
theorem spectralAbscissa_zero [Nonempty ι] : (0 : Matrix ι ι 𝕜).spectralAbscissa = 0 := by
  have : Nontrivial (Matrix ι ι ℂ) := inferInstance
  refine le_antisymm ((spectralAbscissa_le_iff_forall_re_le _ _).mpr fun z hz ↦ ?_) ?_
  · rw [toComplex_zero, spectrum.zero_eq] at hz
    simp only [Set.mem_singleton_iff] at hz
    simp [hz]
  · simpa using re_le_spectralAbscissa (A := (0 : Matrix ι ι 𝕜)) (z := 0) <| by
      rw [toComplex_zero, spectrum.zero_eq]
      exact Set.mem_singleton (0 : ℂ)

@[simp]
theorem spectralAbscissa_one [Nonempty ι] : (1 : Matrix ι ι 𝕜).spectralAbscissa = 1 := by
  have h1 : spectrum ℂ (1 : Matrix ι ι ℂ) = {1} := by
    have : Nontrivial (Matrix ι ι ℂ) := inferInstance
    exact spectrum.one_eq
  rw [spectralAbscissa, toComplex_one, h1]
  simp

theorem spectralAbscissa_add_ofReal_smul_one [Nonempty ι] (A : Matrix ι ι 𝕜) (r : ℝ) :
    (A + (r : 𝕜) • (1 : Matrix ι ι 𝕜)).spectralAbscissa = A.spectralAbscissa + r := by
  have hspec : spectrum ℂ (A + (r : 𝕜) • (1 : Matrix ι ι 𝕜)).toComplex =
      (fun z : ℂ ↦ z + (r : ℂ)) '' spectrum ℂ A.toComplex := by
    ext z
    simp only [toComplex_add, toComplex_smul_real, toComplex_one, mem_image]
    constructor
    · intro hz
      refine ⟨z - r, ?_, by ring⟩
      have heq : (z - (r : ℂ)) • (1 : Matrix ι ι ℂ) - A.toComplex =
          z • 1 - (A.toComplex + (r : ℂ) • 1) := by
        rw [sub_smul]; abel
      rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, heq,
        ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff]
    · rintro ⟨w, hw, rfl⟩
      have heq : (w + (r : ℂ)) • (1 : Matrix ι ι ℂ) - (A.toComplex + (r : ℂ) • 1) =
          w • 1 - A.toComplex := by
        rw [add_smul]; abel
      rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, heq,
        ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff]
  rw [spectralAbscissa, hspec]
  have him : Complex.re '' ((fun z : ℂ ↦ z + (r : ℂ)) '' spectrum ℂ A.toComplex) =
      (fun x : ℝ ↦ x + r) '' (Complex.re '' spectrum ℂ A.toComplex) := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w.re, ⟨w, hw, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w + r, ⟨w, hw, rfl⟩, by simp⟩
  rw [him]
  obtain ⟨z₀, hz₀, hmax⟩ := exists_mem_spectrum_re_eq_spectralAbscissa A
  have hbdd : BddAbove ((fun x : ℝ ↦ x + r) '' (Complex.re '' spectrum ℂ A.toComplex)) :=
    ⟨A.spectralAbscissa + r, by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ≤ A.spectralAbscissa := le_csSup (bddAbove_re_image_spectrum A) hx
      dsimp only
      linarith⟩
  refine le_antisymm (csSup_le ((nonempty_spectrum_toComplex A).image _ |>.image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ≤ A.spectralAbscissa := le_csSup (bddAbove_re_image_spectrum A) hx
    dsimp only
    linarith
  · rw [← hmax]
    exact le_csSup hbdd ⟨z₀.re, ⟨z₀, hz₀, rfl⟩, rfl⟩

/-- The **reactivity** (numerical abscissa) $r(A) = \sup_{\|x\|_2 = 1} \Re \langle x, A x\rangle$
of a square matrix `A : Matrix ι ι 𝕜`. -/
def reactivity (A : Matrix ι ι 𝕜) : ℝ :=
  sSup (RCLike.re '' A.numericalRange)

/-- Definitional expansion of `Matrix.reactivity`. -/
theorem reactivity_def (A : Matrix ι ι 𝕜) :
    A.reactivity = sSup (RCLike.re '' A.numericalRange) := by rfl

@[simp]
theorem reactivity_of_isEmpty [IsEmpty ι] (A : Matrix ι ι 𝕜) : A.reactivity = 0 := by
  simp [reactivity_def]

/-- Predicate asserting that a square matrix `A` is **reactive**, i.e., `0 < A.reactivity`. -/
def IsReactive (A : Matrix ι ι 𝕜) : Prop :=
  0 < A.reactivity

theorem isReactive_def (A : Matrix ι ι 𝕜) : A.IsReactive = (0 < A.reactivity) := by rfl

@[simp, grind =]
theorem isReactive_iff {A : Matrix ι ι 𝕜} : A.IsReactive ↔ 0 < A.reactivity := by rfl

theorem bddAbove_re_image_numericalRange (A : Matrix ι ι 𝕜) :
    BddAbove (RCLike.re '' A.numericalRange) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · exact ((isCompact_numericalRange A).image RCLike.continuous_re).isBounded.bddAbove

theorem re_inner_le_reactivity (A : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ A.reactivity * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace 𝕜 ι := (‖x‖ : 𝕜)⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnorm_pos,
        inv_mul_cancel₀ hnorm_pos.ne']
    have hx_eq : x = (‖x‖ : 𝕜) • u :=
      (smul_inv_smul₀ (RCLike.ofReal_ne_zero.mpr hnorm_pos.ne') x).symm
    have hmem : RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ∈ RCLike.re '' A.numericalRange :=
      ⟨⟪u, A.toEuclideanLin u⟫_𝕜, mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩, rfl⟩
    have hle : RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ≤ A.reactivity :=
      le_csSup (bddAbove_re_image_numericalRange A) hmem
    have hquad : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 =
        RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 * ‖x‖ ^ 2 := by
      conv_lhs => rw [hx_eq]
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
        ← RCLike.ofReal_mul, ← sq, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re, mul_comm]
    rw [hquad]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)

theorem exists_norm_one_re_inner_eq_reactivity [Nonempty ι] (A : Matrix ι ι 𝕜) :
    ∃ x : EuclideanSpace 𝕜 ι, ‖x‖ = 1 ∧ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = A.reactivity := by
  have him : IsCompact (RCLike.re '' A.numericalRange) :=
    (isCompact_numericalRange A).image RCLike.continuous_re
  have hne : (RCLike.re '' A.numericalRange).Nonempty :=
    ((numericalRange_nonempty_iff (A := A).mpr ‹Nonempty ι›)).image RCLike.re
  obtain ⟨z, hz, hsup⟩ := him.sSup_mem hne
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  exact ⟨x, hx, hsup⟩

theorem reactivity_le_l2_opNorm (A : Matrix ι ι 𝕜) : A.reactivity ≤ ‖A‖ := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · simp [norm_nonneg]
  · obtain ⟨x, hx1, hxeq⟩ := exists_norm_one_re_inner_eq_reactivity A
    rw [← hxeq]
    refine (RCLike.re_le_norm _).trans ?_
    calc ‖⟪x, A.toEuclideanLin x⟫_𝕜‖
      _ ≤ ‖x‖ * ‖A.toEuclideanLin x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := by
          gcongr
          simpa only [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
            (toEuclideanCLM (𝕜 := 𝕜) A).le_opNorm x
      _ = ‖A‖ := by simp [hx1]

/-- For a complex matrix `A`, `A.reactivity` equals the supremum of `A.hermitianPart`'s real
eigenvalues (largest eigenvalue of `(A + Aᴴ)/2`). -/
theorem reactivity_complex_eq_sSup_eigenvalues_hermitianPart (A : Matrix ι ι ℂ) :
    A.reactivity = sSup (Set.range (isHermitian_hermitianPart A).eigenvalues) := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · simp only [reactivity_of_isEmpty, Set.range_eq_empty, Real.sSup_empty]
  · rw [reactivity_def, show (RCLike.re : ℂ → ℝ) = Complex.re from rfl,
      image_re_numericalRange_eq_hermitianPart_re A]
    set S := Set.range (isHermitian_hermitianPart A).eigenvalues
    have hS : S.Nonempty := ⟨_, Set.mem_range_self (Classical.arbitrary ι)⟩
    have hSbdd : BddAbove S := (Set.Finite.bddAbove (Set.finite_range _))
    refine le_antisymm (csSup_le ?_ ?_) (csSup_le hS ?_)
    · obtain ⟨_, ⟨z, hz, rfl⟩⟩ :=
        ((numericalRange_nonempty_iff (A := A.hermitianPart).mpr hne).image RCLike.re)
      exact ⟨z.re, _, hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hmin := (isHermitian_hermitianPart A).re_mem_Icc_of_eigenvalues_mem_Icc
        (a := sInf S) (b := sSup S) (fun i ↦ ⟨csInf_le (Set.finite_range _).bddBelow
          (Set.mem_range_self i), le_csSup hSbdd (Set.mem_range_self i)⟩) hz
      exact hmin.2
    · rintro _ ⟨i, rfl⟩
      have hspec : ((isHermitian_hermitianPart A).eigenvalues i : ℂ) ∈
          spectrum ℂ A.hermitianPart := by
        rw [(isHermitian_hermitianPart A).spectrum_eq_image_range]
        exact ⟨_, Set.mem_range_self i, rfl⟩
      have hnum := (spectrum_subset_numericalRange A.hermitianPart) hspec
      exact le_csSup (bddAbove_re_image_numericalRange A.hermitianPart)
        ⟨_, hnum, by simp⟩

/-- Complexification preserves matrix reactivity: `A.toComplex.reactivity = A.reactivity`. -/
@[simp]
theorem reactivity_toComplex (A : Matrix ι ι 𝕜) : A.toComplex.reactivity = A.reactivity := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · simp
  obtain hI | hI := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · let M : Matrix ι ι ℝ := A.map RCLike.re
    have hre_coe : ∀ z : 𝕜, (RCLike.re z : 𝕜) = z := fun z ↦ by
      calc (RCLike.re z : 𝕜)
        _ = (RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I := by
            rw [RCLike.im_eq_zero hI z, RCLike.ofReal_zero, zero_mul, add_zero]
        _ = z := RCLike.re_add_im z
    have hAc : A.toComplex = M.map Complex.ofReal := by
      ext i j
      simp [toComplex_apply, M, RCLike.im_eq_zero hI]
    have hA : A = M.map (algebraMap ℝ 𝕜) := by
      ext i j
      simp [M, RCLike.algebraMap_eq_ofReal, hre_coe]
    refine le_antisymm ?_ ?_
    · obtain ⟨xc, hxc1, hxc_eq⟩ := exists_norm_one_re_inner_eq_reactivity A.toComplex
      rw [← hxc_eq]
      let u : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun j ↦ ((xc.ofLp j).re : 𝕜))
      let v : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun j ↦ ((xc.ofLp j).im : 𝕜))
      have hnorm : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
        have h1 : ∑ j : ι, ‖xc.ofLp j‖ ^ 2 = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, hxc1, one_pow]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib, ← h1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [u, v, sq]
      have hinner : RCLike.re ⟪xc, A.toComplex.toEuclideanLin xc⟫_ℂ =
          RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 + RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 := by
        simp only [RCLike.re_to_complex, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply,
          mulVec, dotProduct, u, v]
        conv_lhs => rw [hAc]
        conv_rhs => rw [hA]
        simp only [Matrix.map_apply, map_sum, Complex.re_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        set sRe : ℝ := ∑ k, M j k * (xc.ofLp k).re
        set sIm : ℝ := ∑ k, M j k * (xc.ofLp k).im
        have hsum_c : (∑ k, (M j k : ℂ) * xc.ofLp k) = (sRe : ℂ) + (sIm : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [sRe, sIm, Complex.re_sum, Complex.im_sum]
        have hlhs_j : ((∑ k, (M j k : ℂ) * xc.ofLp k) * (starRingEnd ℂ) (xc.ofLp j)).re =
            sRe * (xc.ofLp j).re + sIm * (xc.ofLp j).im := by
          rw [hsum_c]
          simp [add_mul, mul_assoc]
        have hju : (RCLike.re : 𝕜 → ℝ) ((∑ k, algebraMap ℝ 𝕜 (M j k) * ((xc.ofLp k).re : 𝕜)) *
            (starRingEnd 𝕜) ((xc.ofLp j).re : 𝕜)) = sRe * (xc.ofLp j).re := by
          have hs : (∑ k, algebraMap ℝ 𝕜 (M j k) * ((xc.ofLp k).re : 𝕜)) = (sRe : 𝕜) := by
            rw [← RCLike.algebraMap_eq_ofReal, map_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [RCLike.algebraMap_eq_ofReal, ← RCLike.ofReal_mul]
          rw [hs, RCLike.conj_ofReal, ← RCLike.ofReal_mul, RCLike.ofReal_re]
        have hjv : (RCLike.re : 𝕜 → ℝ) ((∑ k, algebraMap ℝ 𝕜 (M j k) * ((xc.ofLp k).im : 𝕜)) *
            (starRingEnd 𝕜) ((xc.ofLp j).im : 𝕜)) = sIm * (xc.ofLp j).im := by
          have hs : (∑ k, algebraMap ℝ 𝕜 (M j k) * ((xc.ofLp k).im : 𝕜)) = (sIm : 𝕜) := by
            rw [← RCLike.algebraMap_eq_ofReal, map_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [RCLike.algebraMap_eq_ofReal, ← RCLike.ofReal_mul]
          rw [hs, RCLike.conj_ofReal, ← RCLike.ofReal_mul, RCLike.ofReal_re]
        rw [hlhs_j, hju, hjv]
      rw [hinner]
      calc RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 + RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜
        _ ≤ A.reactivity * ‖u‖ ^ 2 + A.reactivity * ‖v‖ ^ 2 :=
            add_le_add (re_inner_le_reactivity A u) (re_inner_le_reactivity A v)
        _ = A.reactivity := by rw [← mul_add, hnorm, mul_one]
    · obtain ⟨x, hx1, hxeq⟩ := exists_norm_one_re_inner_eq_reactivity A
      rw [← hxeq]
      let xc : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun j ↦ (RCLike.re (x.ofLp j) : ℂ))
      have hxnorm : ‖xc‖ = 1 := by
        have hsq : ‖xc‖ ^ 2 = 1 := by
          have h1 : ‖x‖ ^ 2 = 1 := by rw [hx1, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at h1 ⊢
          rw [← h1]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_rhs => rw [← hre_coe (x.ofLp j)]
          simp [xc]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
      have hinner : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 =
          RCLike.re ⟪xc, A.toComplex.toEuclideanLin xc⟫_ℂ := by
        simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mulVec, dotProduct, xc,
          RCLike.re_to_complex, map_sum]
        conv_lhs => rw [hA]
        conv_rhs => rw [hAc]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.map_apply]
        have hsum : (∑ k, algebraMap ℝ 𝕜 (M j k) * x.ofLp k) =
            ((∑ k, M j k * RCLike.re (x.ofLp k) : ℝ) : 𝕜) := by
          rw [← RCLike.algebraMap_eq_ofReal, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          conv_lhs => rw [← hre_coe (x.ofLp k)]
          rw [RCLike.algebraMap_eq_ofReal, ← RCLike.ofReal_mul]
        rw [hsum]
        conv_lhs => rw [← hre_coe (x.ofLp j)]
        rw [RCLike.conj_ofReal, ← RCLike.ofReal_mul, RCLike.ofReal_re]
        have hsumc : (∑ k, (M j k : ℂ) * (RCLike.re (x.ofLp k) : ℂ)) =
            ((∑ k, M j k * RCLike.re (x.ofLp k) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by simp
        rw [hsumc, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hinner]
      exact (re_inner_le_reactivity A.toComplex xc).trans (by simp [hxnorm])
  · let e := RCLike.complexLinearIsometryEquiv hI
    let er := RCLike.complexRingEquiv hI
    have he_re : ∀ a : 𝕜, (er a).re = RCLike.re a := fun a ↦ by simp [er]
    have he_to : ∀ a : 𝕜, (RCLike.re a : ℂ) + (RCLike.im a : ℂ) * Complex.I = er a := fun _ ↦ rfl
    have hset : RCLike.re '' A.toComplex.numericalRange = RCLike.re '' A.numericalRange := by
      ext r
      simp only [mem_image, mem_numericalRange_iff, RCLike.re_to_complex]
      constructor
      · rintro ⟨_, ⟨xc, hxc, rfl⟩, rfl⟩
        let x : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun j ↦ e.symm (xc.ofLp j))
        have hx : ‖x‖ = 1 := by
          have hsq : ‖x‖ ^ 2 = 1 := by
            simp only [EuclideanSpace.norm_sq_eq, x, e.symm.norm_map]
            simpa [EuclideanSpace.norm_sq_eq] using show ‖xc‖ ^ 2 = 1 by rw [hxc, one_pow]
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
        refine ⟨⟪x, A.toEuclideanLin x⟫_𝕜, ⟨x, hx, rfl⟩, ?_⟩
        rw [← he_re ⟪x, A.toEuclideanLin x⟫_𝕜]
        congr 1
        simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mulVec, dotProduct, x,
          toComplex_apply, he_to]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hconj : er ((starRingEnd 𝕜) (e.symm (xc.ofLp j))) =
            (starRingEnd ℂ) (xc.ofLp j) := by
          change rclikeToComplexHom 𝕜 (star (e.symm (xc.ofLp j))) = star (xc.ofLp j)
          rw [rclikeToComplexHom_star]
          exact congrArg star (e.apply_symm_apply _)
        rw [map_mul, map_mul, hconj]
        change er (A j k) * (er (e.symm (xc.ofLp k))) * (starRingEnd ℂ) (xc.ofLp j) = _
        have hke : er (e.symm (xc.ofLp k)) = xc.ofLp k := e.apply_symm_apply _
        rw [hke]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        let xc : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun j ↦ e (x.ofLp j))
        have hxc : ‖xc‖ = 1 := by
          have hsq : ‖xc‖ ^ 2 = 1 := by
            simp only [EuclideanSpace.norm_sq_eq, xc, e.norm_map]
            simpa [EuclideanSpace.norm_sq_eq] using show ‖x‖ ^ 2 = 1 by rw [hx, one_pow]
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
        refine ⟨⟪xc, A.toComplex.toEuclideanLin xc⟫_ℂ, ⟨xc, hxc, rfl⟩, ?_⟩
        rw [← he_re ⟪x, A.toEuclideanLin x⟫_𝕜]
        congr 1
        simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mulVec, dotProduct, xc,
          toComplex_apply, he_to]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hconj : er ((starRingEnd 𝕜) (x.ofLp j)) = (starRingEnd ℂ) (e (x.ofLp j)) := by
          change rclikeToComplexHom 𝕜 (star (x.ofLp j)) = star (rclikeToComplexHom 𝕜 (x.ofLp j))
          exact rclikeToComplexHom_star _
        rw [map_mul, map_mul, hconj]
        rfl
    rw [reactivity_def, hset, reactivity_def]

theorem spectralAbscissa_le_reactivity [Nonempty ι] (A : Matrix ι ι 𝕜) :
    A.spectralAbscissa ≤ A.reactivity := by
  rw [spectralAbscissa, ← reactivity_toComplex]
  refine csSup_le ((nonempty_spectrum_toComplex A).image Complex.re) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hmem := (spectrum_subset_numericalRange A.toComplex) hz
  exact le_csSup (bddAbove_re_image_numericalRange A.toComplex) ⟨z, hmem, by simp⟩

@[simp]
theorem reactivity_zero : (0 : Matrix ι ι 𝕜).reactivity = 0 := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · simp
  · obtain ⟨x, _, hxeq⟩ := exists_norm_one_re_inner_eq_reactivity (0 : Matrix ι ι 𝕜)
    simpa using hxeq.symm

@[simp]
theorem reactivity_one [Nonempty ι] : (1 : Matrix ι ι 𝕜).reactivity = 1 := by
  refine le_antisymm ((reactivity_le_l2_opNorm 1).trans Matrix.l2_opNorm_one_le) ?_
  simpa using spectralAbscissa_le_reactivity (1 : Matrix ι ι 𝕜)

theorem reactivity_add_ofReal_smul_one [Nonempty ι] (A : Matrix ι ι 𝕜) (r : ℝ) :
    (A + (r : 𝕜) • (1 : Matrix ι ι 𝕜)).reactivity = A.reactivity + r := by
  have hset : RCLike.re '' (A + (r : 𝕜) • (1 : Matrix ι ι 𝕜)).numericalRange =
      (fun x : ℝ ↦ x + r) '' (RCLike.re '' A.numericalRange) := by
    ext x
    simp only [mem_image, mem_numericalRange_iff]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
      have hone : (1 : Matrix ι ι 𝕜).toEuclideanLin v = v := by
        rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
      have hvv : ⟪v, v⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hone, inner_add_right,
        inner_smul_right, hvv, mul_one, map_add, RCLike.ofReal_re]
    · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      refine ⟨⟪v, (A + (r : 𝕜) • (1 : Matrix ι ι 𝕜)).toEuclideanLin v⟫_𝕜, ⟨v, hv, rfl⟩, ?_⟩
      have hone : (1 : Matrix ι ι 𝕜).toEuclideanLin v = v := by
        rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
      have hvv : ⟪v, v⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hone, inner_add_right,
        inner_smul_right, hvv, mul_one, map_add, RCLike.ofReal_re]
  rw [reactivity_def, hset]
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := exists_norm_one_re_inner_eq_reactivity A
  have hne : ((fun x : ℝ ↦ x + r) '' (RCLike.re '' A.numericalRange)).Nonempty :=
    ((numericalRange_nonempty_iff (A := A).mpr ‹Nonempty ι›).image _).image _
  have hbdd : BddAbove ((fun x : ℝ ↦ x + r) '' (RCLike.re '' A.numericalRange)) :=
    ⟨A.reactivity + r, by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ≤ A.reactivity := le_csSup (bddAbove_re_image_numericalRange A) hx
      dsimp only
      linarith⟩
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ≤ A.reactivity := le_csSup (bddAbove_re_image_numericalRange A) hx
    dsimp only
    linarith
  · rw [← hv₀_eq]
    exact le_csSup hbdd ⟨_, ⟨_, mem_numericalRange_iff.mpr ⟨v₀, hv₀, rfl⟩, rfl⟩, rfl⟩

/-- For a real square matrix on a nonempty index type, `M.reactivity` coincides with the `ℓ²`
logarithmic norm of `Matrix.toEuclideanCLM M`. -/
theorem reactivity_real_eq_logNorm [Nonempty ι] (M : Matrix ι ι ℝ) :
    M.reactivity = (toEuclideanCLM (𝕜 := ℝ) M).logNorm := by
  have him : RCLike.re '' M.numericalRange =
      (fun x : EuclideanSpace ℝ ι ↦ ⟪x, toEuclideanCLM (𝕜 := ℝ) M x⟫_ℝ) ''
        Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
    ext r
    simp only [mem_image, mem_numericalRange_iff, RCLike.re_to_real, Metric.mem_sphere,
      dist_zero_right]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have : Nontrivial (EuclideanSpace ℝ ι) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨⟨0, EuclideanSpace.single i₀ 1, fun h ↦
      (zero_ne_one : (0 : ℝ) ≠ 1) <| by
        simpa using congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i₀) h⟩⟩
  rw [ContinuousLinearMap.logNorm_eq_sSup_inner_sphere, reactivity_def, him]

/-- A real square matrix is dissipative iff its reactivity is nonpositive. -/
theorem isDissipative_iff_reactivity_nonpos (M : Matrix ι ι ℝ) :
    M.IsDissipative ↔ M.reactivity ≤ 0 := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · rw [isDissipative_iff]
    simp only [reactivity_of_isEmpty, le_refl, iff_true]
    intro x
    rw [Subsingleton.elim x 0]
    simp
  · rw [isDissipative_iff]
    refine ⟨fun h ↦ csSup_le ((numericalRange_nonempty_iff (A := M).mpr hne).image _) ?_,
      fun h x ↦ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, _, rfl⟩ := mem_numericalRange_iff.mp hw
      simpa using h x
    · exact (re_inner_le_reactivity M x).trans
        (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg ‖x‖))

end Definitions

/-! ### Semigroup Amplification Bounds and Asymptotic / Initial Growth Rates -/

section SemigroupEnvelope

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma l2_opNorm_one_of_nonempty [Nonempty ι] : ‖(1 : Matrix ι ι 𝕜)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ norm_one.le) ?_
  obtain ⟨i⟩ := ‹Nonempty ι›
  simpa only [norm_one] using norm_le_pi_norm (fun _ : ι ↦ (1 : 𝕜)) i

private lemma exp_add_smul_matrix (A : Matrix ι ι 𝕜) (s t : ℝ) :
    exp (((s + t : ℝ) : 𝕜) • A) = exp ((s : 𝕜) • A) * exp ((t : 𝕜) • A) := by
  have hcomm : Commute ((s : 𝕜) • A) ((t : 𝕜) • A) :=
    ((Commute.refl A).smul_left _).smul_right _
  rw [RCLike.ofReal_add, add_smul, Matrix.exp_add_of_commute _ _ hcomm]

private lemma exp_real_smul_one_matrix (c : ℝ) :
    exp ((c : 𝕜) • (1 : Matrix ι ι 𝕜)) = ((Real.exp c : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) :=
  (toEuclideanCLM (n := ι) (𝕜 := 𝕜)).injective <|
    show toEuclideanCLM (n := ι) (𝕜 := 𝕜) _ = toEuclideanCLM (n := ι) (𝕜 := 𝕜) _ by
      rw [Matrix.toEuclideanCLM_exp, map_smul, map_one,
        ← Algebra.algebraMap_eq_smul_one (R := 𝕜),
        ← NormedSpace.algebraMap_exp_comm (𝕂 := 𝕜), RCLike.exp_ofReal,
        Algebra.algebraMap_eq_smul_one, map_smul, map_one]

private lemma norm_exp_smul_sub_add_smul_one (A : Matrix ι ι 𝕜) (c t : ℝ) :
    ‖exp ((t : 𝕜) • A)‖ = Real.exp (t * c) * ‖exp ((t : 𝕜) • (A - (c : 𝕜) • 1))‖ := by
  have hsplit : (t : 𝕜) • A = ((t * c : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) +
      (t : 𝕜) • (A - (c : 𝕜) • 1) := by
    rw [smul_sub, smul_smul, ← RCLike.ofReal_mul, add_sub_cancel]
  have hcomm : Commute (((t * c : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜))
      ((t : 𝕜) • (A - (c : 𝕜) • 1)) :=
    ((Commute.one_left _).smul_left _).smul_right _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_real_smul_one_matrix, smul_mul_assoc,
    one_mul, ← l2_opNorm_toEuclideanCLM, map_smul, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.exp_pos _).le, l2_opNorm_toEuclideanCLM]

private lemma hasDerivAt_norm_sq_exp_smul_rclike (A : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖(exp ((s : 𝕜) • A)).toEuclideanLin v‖ ^ 2)
      (2 * RCLike.re ⟪(exp ((t : 𝕜) • A)).toEuclideanLin v,
        A.toEuclideanLin ((exp ((t : 𝕜) • A)).toEuclideanLin v)⟫_𝕜) t := by
  let T : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι := toEuclideanCLM (𝕜 := 𝕜) A
  have heq_vec : ∀ s : ℝ, (exp ((s : 𝕜) • A)).toEuclideanLin v = exp ((s : 𝕜) • T) v :=
    fun s ↦ by rw [← toEuclideanCLM_apply, Matrix.toEuclideanCLM_exp, map_smul]
  have hv_deriv :
      HasDerivAt (fun s : ℝ ↦ exp ((s : 𝕜) • T) v) (T (exp ((t : 𝕜) • T) v)) t := by
    have hd_op :
        HasDerivAt (fun s : ℝ ↦ exp ((s : 𝕜) • T)) (T * exp ((t : 𝕜) • T)) t := by
      have hdf :=
        ((hasDerivAt_exp_smul_const' (𝕂 := 𝕜) T (t : 𝕜)).hasFDerivAt).restrictScalars ℝ
      have hreal : HasDerivAt (fun s : ℝ ↦ (s : 𝕜)) (1 : 𝕜) t := by
        simpa [RCLike.ofRealCLM_apply] using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt
      have hc := hdf.comp_hasDerivAt t hreal
      change HasDerivAt (fun s : ℝ ↦ exp ((s : 𝕜) • T)) _ t at hc
      exact hc.congr_deriv (by
        change ContinuousLinearMap.toSpanSingleton 𝕜 (T * exp ((t : 𝕜) • T)) 1 = _
        rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul])
    let Φ : (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) →L[ℝ] EuclideanSpace 𝕜 ι :=
      (ContinuousLinearMap.apply 𝕜 (EuclideanSpace 𝕜 ι) v).restrictScalars ℝ
    have hd : HasDerivAt (fun s : ℝ ↦ exp ((s : 𝕜) • T) v) ((T * exp ((t : 𝕜) • T)) v) t :=
      Φ.hasFDerivAt.comp_hasDerivAt t hd_op
    exact hd.congr_deriv (ContinuousLinearMap.comp_apply T (exp ((t : 𝕜) • T)) v)
  have hnorm_fun : (fun s : ℝ ↦ ‖(exp ((s : 𝕜) • A)).toEuclideanLin v‖ ^ 2) =
      fun s : ℝ ↦ RCLike.re ⟪exp ((s : 𝕜) • T) v, exp ((s : 𝕜) • T) v⟫_𝕜 := by
    funext s
    rw [heq_vec s, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hnorm_fun]
  have hinner := hv_deriv.inner 𝕜 hv_deriv
  have hre := RCLike.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  refine hre.congr_deriv ?_
  have hconj : RCLike.re ⟪T (exp ((t : 𝕜) • T) v), exp ((t : 𝕜) • T) v⟫_𝕜 =
      RCLike.re ⟪exp ((t : 𝕜) • T) v, T (exp ((t : 𝕜) • T) v)⟫_𝕜 := by
    rw [← inner_conj_symm, RCLike.conj_re]
  change RCLike.re (⟪exp ((t : 𝕜) • T) v, T (exp ((t : 𝕜) • T) v)⟫_𝕜 +
      ⟪T (exp ((t : 𝕜) • T) v), exp ((t : 𝕜) • T) v⟫_𝕜) = _
  rw [map_add, hconj, ← two_mul, ← heq_vec t, toEuclideanCLM_apply]

/-- **Upper reactivity envelope bound**: for all `t ≥ 0`,
`‖exp ((t : 𝕜) • A)‖ ≤ Real.exp (t * A.reactivity)`. -/
theorem l2_opNorm_exp_le_exp_smul_reactivity (A : Matrix ι ι 𝕜) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : 𝕜) • A)‖ ≤ Real.exp (t * A.reactivity) := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · have h0 : exp ((t : 𝕜) • A) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact (Real.exp_pos _).le
  let B : Matrix ι ι 𝕜 := A - (A.reactivity : 𝕜) • 1
  have hB_diss : ∀ y : EuclideanSpace 𝕜 ι, RCLike.re ⟪y, B.toEuclideanLin y⟫_𝕜 ≤ 0 := fun y ↦ by
    have hone : (1 : Matrix ι ι 𝕜).toEuclideanLin y = y := by
      rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hone, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, map_sub, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, RCLike.ofReal_re]
    exact sub_nonpos.mpr (re_inner_le_reactivity A y)
  have hB_exp : ‖exp ((t : 𝕜) • B)‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, toEuclideanCLM_apply]
    have hle := antitone_of_deriv_nonpos
      (fun s ↦ (hasDerivAt_norm_sq_exp_smul_rclike B v s).differentiableAt)
      (fun s ↦ by
        rw [(hasDerivAt_norm_sq_exp_smul_rclike B v s).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (hB_diss _)) ht
    have h0 : ‖(exp (((0 : ℝ) : 𝕜) • B)).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp [toEuclideanLin, toLpLin_one]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h0 ▸ hle)
  rw [norm_exp_smul_sub_add_smul_one A A.reactivity t]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hB_exp

/-- **Lower spectral-abscissa envelope bound**: for `[Nonempty ι]` and `t ≥ 0`,
`Real.exp (t * A.spectralAbscissa) ≤ ‖exp ((t : 𝕜) • A)‖`. -/
theorem exp_smul_spectralAbscissa_le_l2_opNorm_exp [Nonempty ι] (A : Matrix ι ι 𝕜)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * A.spectralAbscissa) ≤ ‖exp ((t : 𝕜) • A)‖ := by
  obtain ⟨μ, hμ, hre⟩ := exists_mem_spectrum_re_eq_spectralAbscissa A
  let T := toEuclideanCLM (𝕜 := ℂ) A.toComplex
  have hμT : μ ∈ spectrum ℂ T := by
    change μ ∈ spectrum ℂ ((toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv A.toComplex)
    rwa [AlgEquiv.spectrum_eq]
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    .restrictScalars ℚ ℂ _
  have hexp_mem : NormedSpace.exp ((t : ℂ) * μ) ∈ spectrum ℂ (exp ((t : ℂ) • T)) := by
    have hsmul : (t : ℂ) * μ ∈ spectrum ℂ ((t : ℂ) • T) := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp only [Complex.ofReal_zero, zero_mul]
        rw [zero_smul ℂ T, spectrum.zero_eq]
        rfl
      · let u : ℂˣ := Units.mk0 (t : ℂ) (Complex.ofReal_ne_zero.mpr ht0)
        have hm := (spectrum.smul_mem_smul_iff (a := T) (s := μ) (r := u)).mpr hμT
        rw [Units.smul_def] at hm
        exact hm
    exact exp_mem_spectrum_exp ((t : ℂ) • T) hsmul
  have hnorm_le : ‖NormedSpace.exp ((t : ℂ) * μ)‖ ≤ ‖exp ((t : ℂ) • T)‖ :=
    spectrum.norm_le_norm_of_mem hexp_mem
  have hleft : ‖NormedSpace.exp ((t : ℂ) * μ)‖ = Real.exp (t * A.spectralAbscissa) := by
    rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hre]
  have hright : ‖exp ((t : ℂ) • T)‖ = ‖exp ((t : 𝕜) • A)‖ := by
    rw [← map_smul, ← Matrix.toEuclideanCLM_exp, l2_opNorm_toEuclideanCLM,
      ← toComplex_smul_real, ← toComplex_exp, l2_opNorm_toComplex]
  rwa [hleft, hright] at hnorm_le

/-- Two-sided transient envelope bracket for `0 ≤ t`:
`e^{t \alpha(A)} \le \|e^{t A}\| \le e^{t r(A)}`. -/
theorem exp_smul_spectralAbscissa_le_exp_smul_reactivity [Nonempty ι] (A : Matrix ι ι 𝕜)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * A.spectralAbscissa) ≤ ‖exp ((t : 𝕜) • A)‖ ∧
      ‖exp ((t : 𝕜) • A)‖ ≤ Real.exp (t * A.reactivity) :=
  ⟨exp_smul_spectralAbscissa_le_l2_opNorm_exp A ht, l2_opNorm_exp_le_exp_smul_reactivity A ht⟩

/-- **Initial norm growth rate equals reactivity**: `(‖exp ((t : 𝕜) • A)‖ - 1) / t → A.reactivity`
as `t → 0⁺`. -/
theorem tendsto_l2_opNorm_exp_sub_one_div_nhdsGT [Nonempty ι] (A : Matrix ι ι 𝕜) :
    Tendsto (fun t : ℝ ↦ (‖exp ((t : 𝕜) • A)‖ - 1) / t) (𝓝[>] 0) (𝓝 A.reactivity) := by
  obtain ⟨v, hv1, hv_eq⟩ := exists_norm_one_re_inner_eq_reactivity A
  have hderiv0 : HasDerivAt (fun s : ℝ ↦ ‖(exp ((s : 𝕜) • A)).toEuclideanLin v‖ ^ 2)
      (2 * A.reactivity) 0 := by
    simpa [hv_eq] using hasDerivAt_norm_sq_exp_smul_rclike A v 0
  have hlower_sq : Tendsto (fun t : ℝ ↦ (‖(exp ((t : 𝕜) • A)).toEuclideanLin v‖ ^ 2 - 1) / t)
      (𝓝[>] 0) (𝓝 (2 * A.reactivity)) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv0).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ hy ↦ ne_of_gt hy)
    refine hs.congr fun t ↦ ?_
    simp [slope_def_field, toEuclideanLin, toLpLin_one, hv1]
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖(exp ((t : 𝕜) • A)).toEuclideanLin v‖ + 1)
      (𝓝[>] 0) (𝓝 2) := by
    have hc : Continuous fun s : ℝ ↦ ‖(exp ((s : 𝕜) • A)).toEuclideanLin v‖ + 1 := by
      have hexpc : Continuous fun s : ℝ ↦ (exp ((s : 𝕜) • A)).toEuclideanLin v := by
        have h1 : Continuous fun s : ℝ ↦ exp ((s : 𝕜) • A) :=
          (differentiable_exp_smul_const 𝕜 A).continuous.comp RCLike.continuous_ofReal
        have h2 : Continuous fun s : ℝ ↦ toEuclideanCLM (𝕜 := 𝕜) (exp ((s : 𝕜) • A)) :=
          (Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := 𝕜)).comp h1
        simpa only [toEuclideanCLM_apply] using h2.clm_apply continuous_const
      exact hexpc.norm.add continuous_const
    simpa [hv1, one_add_one_eq_two, toEuclideanLin, toLpLin_one] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlower_v : Tendsto (fun t : ℝ ↦ (‖(exp ((t : 𝕜) • A)).toEuclideanLin v‖ - 1) / t)
      (𝓝[>] 0) (𝓝 A.reactivity) := by
    have hev : (fun t : ℝ ↦ (‖(exp ((t : 𝕜) • A)).toEuclideanLin v‖ - 1) / t) =
        fun t : ℝ ↦ ((‖(exp ((t : 𝕜) • A)).toEuclideanLin v‖ ^ 2 - 1) / t) /
          (‖(exp ((t : 𝕜) • A)).toEuclideanLin v‖ + 1) := by
      ext t
      have hpos : 0 < ‖(exp ((t : 𝕜) • A)).toEuclideanLin v‖ + 1 := by positivity
      field_simp [hpos.ne']
      ring
    rw [hev, show A.reactivity = (2 * A.reactivity) / 2 by ring]
    exact hlower_sq.div hnorm_lim two_ne_zero
  have hupper : Tendsto (fun t : ℝ ↦ (Real.exp (t * A.reactivity) - 1) / t)
      (𝓝[>] 0) (𝓝 A.reactivity) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * A.reactivity)) A.reactivity 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const A.reactivity).exp
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ hy ↦ ne_of_gt hy)
    refine hs.congr fun t ↦ ?_
    simp [slope_def_field]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_v hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    gcongr
    simpa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM, hv1] using
      (toEuclideanCLM (𝕜 := 𝕜) (exp ((t : 𝕜) • A))).le_opNorm v
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    gcongr
    exact l2_opNorm_exp_le_exp_smul_reactivity A ht.le

/-- **Initial logarithmic growth rate equals reactivity**:
`t⁻¹ * Real.log ‖exp ((t : 𝕜) • A)‖ → A.reactivity` as `t → 0⁺`. -/
theorem tendsto_inv_mul_log_l2_opNorm_exp_nhdsGT [Nonempty ι] (A : Matrix ι ι 𝕜) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log ‖exp ((t : 𝕜) • A)‖) (𝓝[>] 0) (𝓝 A.reactivity) := by
  have hexp_lim : Tendsto (fun t : ℝ ↦ ‖exp ((t : 𝕜) • A)‖) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun s : ℝ ↦ ‖exp ((s : 𝕜) • A)‖ :=
      ((differentiable_exp_smul_const 𝕜 A).continuous.comp RCLike.continuous_ofReal).norm
    simpa [l2_opNorm_one_of_nonempty] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ‖exp ((t : 𝕜) • A)‖ :=
    hexp_lim.eventually (Ioi_mem_nhds (by norm_num))
  have hlower : Tendsto (fun t : ℝ ↦
      ‖exp ((t : 𝕜) • A)‖⁻¹ * ((‖exp ((t : 𝕜) • A)‖ - 1) / t)) (𝓝[>] 0) (𝓝 A.reactivity) := by
    simpa only [inv_one, one_mul] using (hexp_lim.inv₀ one_ne_zero).mul
      (tendsto_l2_opNorm_exp_sub_one_div_nhdsGT A)
  have hupper : Tendsto (fun t : ℝ ↦ (‖exp ((t : 𝕜) • A)‖ - 1) / t) (𝓝[>] 0) (𝓝 A.reactivity) :=
    tendsto_l2_opNorm_exp_sub_one_div_nhdsGT A
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hpos_ev] with t (ht : 0 < t) hpos
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    rw [show 1 - ‖exp ((t : 𝕜) • A)‖⁻¹ =
        ‖exp ((t : 𝕜) • A)‖⁻¹ * (‖exp ((t : 𝕜) • A)‖ - 1) by field_simp [hpos.ne']] at h1
    have hmul := div_le_div_of_nonneg_right h1 ht.le
    calc ‖exp ((t : 𝕜) • A)‖⁻¹ * ((‖exp ((t : 𝕜) • A)‖ - 1) / t)
      _ = ‖exp ((t : 𝕜) • A)‖⁻¹ * (‖exp ((t : 𝕜) • A)‖ - 1) / t := by ring
      _ ≤ Real.log ‖exp ((t : 𝕜) • A)‖ / t := hmul
      _ = t⁻¹ * Real.log ‖exp ((t : 𝕜) • A)‖ := by rw [div_eq_inv_mul]
  · filter_upwards [self_mem_nhdsWithin, hpos_ev] with t (ht : 0 < t) hpos
    have h1 := Real.log_le_sub_one_of_pos hpos
    have hmul := div_le_div_of_nonneg_right h1 ht.le
    simpa [div_eq_inv_mul] using hmul

/-- **Asymptotic logarithmic growth rate equals spectral abscissa**:
`t⁻¹ * Real.log ‖exp ((t : 𝕜) • A)‖ → A.spectralAbscissa` as `t → +∞`. -/
theorem tendsto_inv_mul_log_l2_opNorm_exp_atTop [Nonempty ι] (A : Matrix ι ι 𝕜) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log ‖exp ((t : 𝕜) • A)‖) atTop (𝓝 A.spectralAbscissa) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := A.spectralAbscissa + ε / 3
  let N : Matrix ι ι ℂ := A.toComplex - (M : ℂ) • (1 : Matrix ι ι ℂ)
  let T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := toEuclideanCLM (𝕜 := ℂ) N
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    .restrictScalars ℚ ℂ _
  have hspec_neg : ∀ z ∈ spectrum ℂ T, z.re ≤ -(ε / 3) := fun z hz ↦ by
    have hzN : z ∈ spectrum ℂ N := by
      rw [← AlgEquiv.spectrum_eq (toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv N]
      exact hz
    have hzM : z + (M : ℂ) ∈ spectrum ℂ A.toComplex := by
      have heq : (z + (M : ℂ)) • (1 : Matrix ι ι ℂ) - A.toComplex = z • 1 - N := by
        simp only [N]; rw [add_smul]; abel
      rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, heq,
        ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff]
    have hle := re_le_spectralAbscissa hzM
    simp only [Complex.add_re, Complex.ofReal_re, M] at hle
    linarith
  have hspec_exp : ∀ w ∈ spectrum ℂ (exp T), ‖w‖₊ < 1 := by
    intro w hw
    have hw' : w ∈ exp '' spectrum ℂ T := by rwa [← spectrum.map_exp]
    obtain ⟨z, hz, rfl⟩ := hw'
    rw [← NNReal.coe_lt_coe, coe_nnNorm, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp,
      NNReal.coe_one, Real.exp_lt_one_iff]
    exact (hspec_neg z hz).trans_lt (neg_lt_zero.mpr (by positivity))
  have hρ := spectrum.spectralRadius_lt_of_forall_lt _ (r := 1) fun z hz ↦ by
    simpa [eNorm_eq_nnNorm] using ENNReal.coe_lt_coe.2 (hspec_exp z hz)
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.coe_one, ENNReal.ofReal_lt_one] at hρ
  obtain ⟨C, hC0, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt _ hρ
  simp only [one_pow, mul_one] at hC
  let K : ℝ := C * Real.exp ‖T‖
  have hK0 : 0 < K := by positivity
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : 𝕜) • A)‖ ≤ K * Real.exp (t * M) := fun t ht ↦ by
    have hexp_N : ‖exp ((t : ℂ) • N)‖ ≤ K := by
      rw [← l2_opNorm_toEuclideanCLM, Matrix.toEuclideanCLM_exp, map_smul]
      exact TauCeti.norm_exp_smul_le_mul_exp_norm_of_norm_exp_pow_le
        ContinuousLinearMap.norm_id_le hC ht
    have hrewrite : ‖exp ((t : 𝕜) • A)‖ = Real.exp (t * M) * ‖exp ((t : ℂ) • N)‖ := by
      rw [← l2_opNorm_toComplex, toComplex_exp, toComplex_smul_real]
      dsimp only [N]
      exact norm_exp_smul_sub_add_smul_one A.toComplex M t
    rw [hrewrite, mul_comm K]
    exact mul_le_mul_of_nonneg_left hexp_N (Real.exp_pos _).le
  let N₀ : ℝ := max 1 (|Real.log K| / (ε / 3))
  refine ⟨N₀, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hlow_exp : Real.exp (t * A.spectralAbscissa) ≤ ‖exp ((t : 𝕜) • A)‖ :=
    exp_smul_spectralAbscissa_le_l2_opNorm_exp A ht0.le
  have hnorm_pos : 0 < ‖exp ((t : 𝕜) • A)‖ := lt_of_lt_of_le (Real.exp_pos _) hlow_exp
  have hlow_log : A.spectralAbscissa ≤ t⁻¹ * Real.log ‖exp ((t : 𝕜) • A)‖ := by
    have h1 := Real.log_le_log (Real.exp_pos _) hlow_exp
    rw [Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht0.le)
    simpa [inv_mul_cancel_left₀ ht0.ne'] using h2
  have hup_log : t⁻¹ * Real.log ‖exp ((t : 𝕜) • A)‖ ≤ M + t⁻¹ * Real.log K := by
    have h1 := Real.log_le_log hnorm_pos (hbound t ht0.le)
    rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht0.le)
    have hrhs : t⁻¹ * (Real.log K + t * M) = M + t⁻¹ * Real.log K := by
      field_simp [ht0.ne']; ring
    exact h2.trans_eq hrhs
  have hlogK_lt : t⁻¹ * |Real.log K| ≤ ε / 3 := by
    have hN2 : |Real.log K| / (ε / 3) ≤ t := (le_max_right _ _).trans ht
    have hmul : |Real.log K| ≤ t * (ε / 3) := (div_le_iff₀ (by positivity)).mp hN2
    rw [inv_mul_eq_div, div_le_iff₀ ht0]
    linarith
  have hlogK_le : t⁻¹ * Real.log K ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr ht0.le)).trans hlogK_lt
  dsimp only [M] at hup_log
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Reactivity iff transient growth**: a square matrix `A` is reactive (`0 < A.reactivity`) if
and only if there exists `t > 0` with `1 < ‖exp ((t : 𝕜) • A)‖`. -/
theorem isReactive_iff_exists_one_lt_l2_opNorm_exp (A : Matrix ι ι 𝕜) :
    A.IsReactive ↔ ∃ t : ℝ, 0 < t ∧ 1 < ‖exp ((t : 𝕜) • A)‖ := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · have h0 : ∀ x : ℝ, exp ((x : 𝕜) • A) = 0 := fun _ ↦ Subsingleton.elim _ _
    simp only [IsReactive, reactivity_of_isEmpty, lt_self_iff_false, false_iff, not_exists,
      not_and, not_lt]
    intro x _
    rw [h0 x, norm_zero]
    exact zero_le_one
  constructor
  · intro hre
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (‖exp ((t : 𝕜) • A)‖ - 1) / t :=
      (tendsto_l2_opNorm_exp_sub_one_div_nhdsGT A).eventually (Ioi_mem_nhds hre)
    obtain ⟨t, hpos, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hgt : 0 < ‖exp ((t : 𝕜) • A)‖ - 1 := by
      have hm := mul_pos ht0 hpos
      rwa [mul_div_cancel₀ _ ht0.ne'] at hm
    exact ⟨t, ht0, by linarith⟩
  · rintro ⟨t, ht0, hgt⟩
    by_contra hnonpos
    rw [isReactive_iff, not_lt] at hnonpos
    have hle := (l2_opNorm_exp_le_exp_smul_reactivity A ht0.le).trans
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht0.le hnonpos))
    linarith

end SemigroupEnvelope

end Matrix
