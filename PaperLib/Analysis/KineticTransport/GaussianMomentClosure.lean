/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.Analysis.KineticTransport.GaussianMoments
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable

import PaperLib.Analysis.KineticTransport.BackwardHeatPolynomials
import PaperLib.Analysis.KineticTransport.BackwardHeatSmoothing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Univariate Gaussian-EQMOM Closure and Strict Hyperbolicity

This module develops the univariate $n$-node Gaussian extended quadrature method of moments
(Gaussian-EQMOM) closure on top of `KineticTransport.heatPolyOp` and
`KineticTransport.gaussianMoment` under standard Lean axioms: admissible mixture parameters and
densities, Jacobian invertibility, inverse-function closure coefficients, companion flux matrices,
strict hyperbolicity via backward-heat smoothing, and concrete positive/singular witnesses.

Foundational outline
(cf. Huang, Li, and Yong, *SIAM J. Appl. Math.* 80 (2020), 206--231; Marchisio and Fox,
*Computational Models for Polydisperse Particulate and Multiphase Systems*, Cambridge University
Press, 2013; Yuan, Laurent, and Fox, *J. Aerosol Sci.* 51 (2012), 1--23):

- module overview.
- `KineticTransport.IsGaussianEqmomParam`,
  `KineticTransport.isGaussianEqmomParam_def`, `KineticTransport.isGaussianEqmomParam_iff`,
  `KineticTransport.gaussianEqmomDensity`, `KineticTransport.gaussianEqmomDensity_def`,
  `KineticTransport.gaussianEqmomDensity_apply`.
-
  `KineticTransport.integrable_pow_mul_gaussianEqmomDensity`,
  `KineticTransport.integral_pow_mul_gaussianEqmomDensity`.
- `KineticTransport.gaussianEqmomPack`,
  `KineticTransport.gaussianEqmomParamEquiv`, `KineticTransport.gaussianEqmomParamEquiv_apply`,
  `KineticTransport.gaussianEqmomParamEquiv_symm_apply`, `KineticTransport.gaussianEqmomMap`,
  `KineticTransport.gaussianEqmomMap_def`, `KineticTransport.gaussianEqmomMap_apply`,
  `KineticTransport.gaussianEqmomNextMoment`, `KineticTransport.gaussianEqmomNextMoment_def`,
  `KineticTransport.gaussianEqmomJacobian`, `KineticTransport.gaussianEqmomJacobian_def`.
- `KineticTransport.hasStrictFDerivAt_gaussianEqmomMap`,
  `KineticTransport.isUnit_det_gaussianEqmomJacobian`,
  `KineticTransport.gaussianEqmomJacobianCLE`,
  `KineticTransport.hasStrictFDerivAt_gaussianEqmomMap_equiv`.
- `KineticTransport.gaussianEqmomNextMomentGrad`,
  `KineticTransport.gaussianEqmomNextMomentGrad_def`,
  `KineticTransport.hasStrictFDerivAt_gaussianEqmomNextMoment`,
  `KineticTransport.gaussianEqmomClosureCoeff`, `KineticTransport.gaussianEqmomClosureCoeff_def`,
  `KineticTransport.gaussianEqmomClosureCoeff_vecMul_jacobian`,
  `KineticTransport.exists_localInverse_gaussianEqmomClosure`.
- `KineticTransport.gaussianEqmomCharPoly`,
  `KineticTransport.gaussianEqmomCharPoly_def`, `KineticTransport.monic_gaussianEqmomCharPoly`,
  `KineticTransport.degree_gaussianEqmomCharPoly`,
  `KineticTransport.natDegree_gaussianEqmomCharPoly`, `KineticTransport.gaussianEqmomFluxMatrix`,
  `KineticTransport.gaussianEqmomFluxMatrix_def`,
  `KineticTransport.gaussianEqmomFluxMatrix_castSucc_apply`,
  `KineticTransport.gaussianEqmomFluxMatrix_last_apply`,
  `KineticTransport.charpoly_gaussianEqmomFluxMatrix`,
  `KineticTransport.splits_heatPolyOp_gaussianEqmomCharPoly`,
  `KineticTransport.splits_gaussianEqmomCharPoly`,
  `KineticTransport.separable_gaussianEqmomCharPoly`,
  `KineticTransport.isDiagonalizable_gaussianEqmomFluxMatrix`,
  `KineticTransport.exists_strictMono_eigenvalues_gaussianEqmomFluxMatrix`.
- `KineticTransport.isGaussianEqmomParam_fin_one`,
  `KineticTransport.isGaussianEqmomParam_fin_two`,
  `KineticTransport.det_gaussianEqmomJacobian_eq_zero_of_eq`,
  `KineticTransport.det_gaussianEqmomJacobian_eq_zero_of_not_injective`.

## References

* Huang Qian, Chen Yihong, Yong Wen-An, *Discrete-velocity-direction models of BGK-type with
  minimum entropy: I. Basic idea*, arXiv:2206.00572 (2022) (source licensed under CC BY 4.0).
-/

public section

open PaperLib PaperLib.Matrix
namespace KineticTransport

open Filter MeasureTheory Matrix Polynomial ProbabilityTheory Topology
open scoped NNReal

/-! ### 1. Admissible Gaussian-EQMOM Parameters and Mixture Density -/

/-- Admissible parameter predicate for the univariate $n$-node Gaussian-EQMOM closure: positive
node count $n > 0$, strictly positive weights $w_i > 0$, pairwise distinct abscissae $v_i$, and
strictly positive shared variance $\vartheta > 0$. -/
def IsGaussianEqmomParam {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) : Prop :=
  0 < n ∧ (∀ i, 0 < w i) ∧ Function.Injective v ∧ 0 < ϑ

/-- Definitional expansion of `IsGaussianEqmomParam`. -/
theorem isGaussianEqmomParam_def {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) :
    IsGaussianEqmomParam w v ϑ ↔ 0 < n ∧ (∀ i, 0 < w i) ∧ Function.Injective v ∧ 0 < ϑ := by
  rfl

/-- Characterization of `IsGaussianEqmomParam`. -/
theorem isGaussianEqmomParam_iff {n : ℕ} {w v : Fin n → ℝ} {ϑ : ℝ} :
    IsGaussianEqmomParam w v ϑ ↔ 0 < n ∧ (∀ i, 0 < w i) ∧ Function.Injective v ∧ 0 < ϑ := by
  rfl

/-- The univariate $n$-node Gaussian-EQMOM mixture density
$f(w, v, \vartheta; \xi) = \sum_{i=1}^n w_i g_{v_i, \vartheta_+}(\xi)$. -/
noncomputable def gaussianEqmomDensity {n : ℕ} (w v : Fin n → ℝ) (ϑ ξ : ℝ) : ℝ :=
  ∑ i : Fin n, w i * gaussianPDFReal (v i) ϑ.toNNReal ξ

/-- Unapplied functional expansion of `gaussianEqmomDensity`. -/
theorem gaussianEqmomDensity_def {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) :
    gaussianEqmomDensity w v ϑ =
      fun ξ ↦ ∑ i : Fin n, w i * gaussianPDFReal (v i) ϑ.toNNReal ξ := by rfl

/-- Pointwise evaluation of `gaussianEqmomDensity`. -/
@[simp]
theorem gaussianEqmomDensity_apply {n : ℕ} (w v : Fin n → ℝ) (ϑ ξ : ℝ) :
    gaussianEqmomDensity w v ϑ ξ =
      ∑ i : Fin n, w i * gaussianPDFReal (v i) ϑ.toNNReal ξ := by rfl

private lemma pow_mul_gaussianEqmomDensity_eq {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) (k : ℕ) :
    (fun ξ : ℝ ↦ ξ ^ k * gaussianEqmomDensity w v ϑ ξ) =
      fun ξ : ℝ ↦ ∑ i : Fin n, w i * (ξ ^ k * gaussianPDFReal (v i) ϑ.toNNReal ξ) := by
  ext ξ; rw [gaussianEqmomDensity_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Every monomial moment integrand $\xi \mapsto \xi^k f(w, v, \vartheta; \xi)$ is Lebesgue
integrable on $\mathbb{R}$. -/
theorem integrable_pow_mul_gaussianEqmomDensity {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ ξ ^ k * gaussianEqmomDensity w v ϑ ξ) := by
  by_cases hϑ : 0 < ϑ
  · have hϑ_ne : ϑ.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt hϑ
    rw [pow_mul_gaussianEqmomDensity_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_pow_mul_gaussianPDFReal (v i) hϑ_ne k).const_mul (w i)
  · have h0 : ϑ.toNNReal = 0 := Real.toNNReal_eq_zero.mpr (not_lt.mp hϑ)
    have heq : (fun ξ : ℝ ↦ ξ ^ k * gaussianEqmomDensity w v ϑ ξ) = 0 := by
      ext ξ; simp [gaussianEqmomDensity_apply, h0, gaussianPDFReal_zero_var]
    rw [heq]; exact integrable_zero ℝ ℝ volume

/-- For $\vartheta > 0$, the $k$-th raw moment of `gaussianEqmomDensity w v ϑ` equals
$\sum_{i=1}^n w_i \Delta_k(v_i, \vartheta)$. -/
theorem integral_pow_mul_gaussianEqmomDensity {n : ℕ} (w v : Fin n → ℝ)
    {ϑ : ℝ} (hϑ : 0 < ϑ) (k : ℕ) :
    (∫ ξ : ℝ, ξ ^ k * gaussianEqmomDensity w v ϑ ξ) =
      ∑ i : Fin n, w i * gaussianMoment k (v i) ϑ := by
  have hϑ_ne : ϑ.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt hϑ
  rw [pow_mul_gaussianEqmomDensity_eq, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_const_mul, integral_pow_mul_gaussianPDFReal (v i) hϑ k]
  · exact fun i _ ↦ (integrable_pow_mul_gaussianPDFReal (v i) hϑ_ne k).const_mul (w i)

/-! ### 2. Parameter Coordinate Equivalence, Moment Map, and Jacobian -/

/-- Linear equivalence packing $(w, v, \vartheta) \in \mathbb{R}^n \times \mathbb{R}^n \times
\mathbb{R}$ into $\mathbb{R}^{2n+1}$. -/
noncomputable def gaussianEqmomPack (n : ℕ) :
    ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (2 * n + 1) → ℝ) where
  toFun p k :=
    if h1 : k.val < n then p.1 ⟨k.val, h1⟩
    else if h2 : k.val < 2 * n then p.2.1 ⟨k.val - n, by omega⟩
    else p.2.2
  map_add' p q := by
    ext k; by_cases h1 : k.val < n <;> [simp [h1]; by_cases h2 : k.val < 2 * n <;> simp [h1, h2]]
  map_smul' c p := by
    ext k; by_cases h1 : k.val < n <;> [simp [h1]; by_cases h2 : k.val < 2 * n <;> simp [h1, h2]]
  invFun y :=
    (fun i : Fin n ↦ y ⟨i.val, by omega⟩, fun i : Fin n ↦ y ⟨n + i.val, by omega⟩,
      y ⟨2 * n, by omega⟩)
  left_inv p := by
    rcases p with ⟨w, v, ϑ⟩
    refine Prod.ext (funext fun i ↦ by simp [i.isLt]) (Prod.ext (funext fun i ↦ ?_) ?_)
    · simp [show ¬ n + i.val < n by omega, show n + i.val < 2 * n by omega]
    · simp [show ¬ 2 * n < n by omega]
  right_inv y := by
    ext k; by_cases h1 : k.val < n
    · simp [h1]
    · by_cases h2 : k.val < 2 * n
      · simp [h1, h2, show (⟨n + (k.val - n), by omega⟩ : Fin (2 * n + 1)) = k from
          Fin.ext (by dsimp; omega)]
      · simp [h1, h2, show (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) = k from
          Fin.ext (by dsimp; omega)]

/-- Continuous linear equivalence packing $(w, v, \vartheta) \in \mathbb{R}^n \times
\mathbb{R}^n \times \mathbb{R}$ into $\mathbb{R}^{2n+1}$. -/
noncomputable def gaussianEqmomParamEquiv (n : ℕ) :
    ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (2 * n + 1) → ℝ) :=
  (gaussianEqmomPack n).toContinuousLinearEquiv

/-- Forward coordinate evaluation of `gaussianEqmomParamEquiv`. -/
@[simp]
theorem gaussianEqmomParamEquiv_apply (n : ℕ)
    (p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ) (k : Fin (2 * n + 1)) :
    gaussianEqmomParamEquiv n p k =
      if h1 : k.val < n then p.1 ⟨k.val, h1⟩
      else if h2 : k.val < 2 * n then p.2.1 ⟨k.val - n, by omega⟩
      else p.2.2 := by rfl

/-- Inverse coordinate extraction of `gaussianEqmomParamEquiv`. -/
@[simp]
theorem gaussianEqmomParamEquiv_symm_apply (n : ℕ) (y : Fin (2 * n + 1) → ℝ) :
    (gaussianEqmomParamEquiv n).symm y =
      (fun i : Fin n ↦ y ⟨i.val, by omega⟩, fun i : Fin n ↦ y ⟨n + i.val, by omega⟩,
        y ⟨2 * n, by omega⟩) := by rfl

/-- The univariate $n$-node Gaussian-EQMOM moment map
$(w, v, \vartheta) \mapsto \bigl(\sum_{i=1}^n w_i \Delta_k(v_i, \vartheta)\bigr)_{0\le k\le 2n}$.
-/
noncomputable def gaussianEqmomMap (n : ℕ) :
    (Fin n → ℝ) × (Fin n → ℝ) × ℝ → (Fin (2 * n + 1) → ℝ) :=
  fun p k ↦ ∑ i : Fin n, p.1 i * gaussianMoment k.val (p.2.1 i) p.2.2

/-- Unapplied functional definition of `gaussianEqmomMap`. -/
theorem gaussianEqmomMap_def (n : ℕ) :
    gaussianEqmomMap n =
      fun p k ↦ ∑ i : Fin n, p.1 i * gaussianMoment k.val (p.2.1 i) p.2.2 := by rfl

/-- Coordinatewise evaluation of `gaussianEqmomMap`. -/
@[simp]
theorem gaussianEqmomMap_apply (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (k : Fin (2 * n + 1)) :
    gaussianEqmomMap n p k = ∑ i : Fin n, p.1 i * gaussianMoment k.val (p.2.1 i) p.2.2 := by rfl

/-- The next-order unclosed Gaussian moment
$M_{2n+1}(w, v, \vartheta) = \sum_{i=1}^n w_i \Delta_{2n+1}(v_i, \vartheta)$. -/
noncomputable def gaussianEqmomNextMoment (n : ℕ) (w v : Fin n → ℝ) (ϑ : ℝ) : ℝ :=
  ∑ i : Fin n, w i * gaussianMoment (2 * n + 1) (v i) ϑ

/-- Explicit finite-sum formula for `gaussianEqmomNextMoment`. -/
theorem gaussianEqmomNextMoment_def (n : ℕ) (w v : Fin n → ℝ) (ϑ : ℝ) :
    gaussianEqmomNextMoment n w v ϑ =
      ∑ i : Fin n, w i * gaussianMoment (2 * n + 1) (v i) ϑ := by rfl

/-- The $(2n + 1) \times (2n + 1)$ Jacobian matrix of `gaussianEqmomMap n` with respect to the
packed coordinates $(w, v, \vartheta)$ at `(w, v, ϑ)`. -/
noncomputable def gaussianEqmomJacobian {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  Matrix.of fun k j ↦
    if h1 : j.val < n then gaussianMoment k.val (v ⟨j.val, h1⟩) ϑ
    else if h2 : j.val < 2 * n then
      w ⟨j.val - n, by omega⟩ * (k.val : ℝ) *
        gaussianMoment (k.val - 1) (v ⟨j.val - n, by omega⟩) ϑ
    else
      ∑ i : Fin n,
        w i * (((k.val : ℝ) * ((k.val : ℝ) - 1) / 2) * gaussianMoment (k.val - 2) (v i) ϑ)

/-- Definitional expansion of `gaussianEqmomJacobian`. -/
theorem gaussianEqmomJacobian_def {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) :
    gaussianEqmomJacobian w v ϑ = Matrix.of fun k j ↦
      if h1 : j.val < n then gaussianMoment k.val (v ⟨j.val, h1⟩) ϑ
      else if h2 : j.val < 2 * n then
        w ⟨j.val - n, by omega⟩ * (k.val : ℝ) *
          gaussianMoment (k.val - 1) (v ⟨j.val - n, by omega⟩) ϑ
      else ∑ i : Fin n,
        w i * (((k.val : ℝ) * ((k.val : ℝ) - 1) / 2) * gaussianMoment (k.val - 2) (v i) ϑ) := by rfl

private lemma contDiff_weighted_gaussianMoment (n m : ℕ) :
    ContDiff ℝ ⊤
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
        ∑ i : Fin n, p.1 i * gaussianMoment m (p.2.1 i) p.2.2) :=
  ContDiff.sum fun i _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp
      contDiff_fst).mul
      ((contDiff_gaussianMoment m).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp
          (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)))

private lemma hasDerivAt_gaussianMoment_center_gen (m : ℕ) (v ϑ : ℝ) :
    HasDerivAt (fun x ↦ gaussianMoment m x ϑ) ((m : ℝ) * gaussianMoment (m - 1) v ϑ) v := by
  cases m with
  | zero => simpa using hasDerivAt_gaussianMoment_center_zero v ϑ
  | succ m => simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_gaussianMoment_center_succ m v ϑ

private lemma hasDerivAt_gaussianMoment_var_gen (m : ℕ) (v ϑ : ℝ) :
    HasDerivAt (fun s ↦ gaussianMoment m v s)
      (((m : ℝ) * ((m : ℝ) - 1) / 2) * gaussianMoment (m - 2) v ϑ) ϑ := by
  rcases m with _ | _ | m
  · simpa using hasDerivAt_gaussianMoment_var_zero v ϑ
  · simpa using hasDerivAt_gaussianMoment_var_one v ϑ
  · rw [show m + 1 + 1 - 2 = m by omega]
    convert hasDerivAt_gaussianMoment_var_add_two m v ϑ using 2; push_cast; ring

private lemma hasDerivAt_weighted_gaussianMoment (n m : ℕ) (w v : Fin n → ℝ) (ϑ : ℝ)
    (j : Fin (2 * n + 1)) :
    HasDerivAt
      (fun t : ℝ ↦
        let p := (w, v, ϑ) + t • (gaussianEqmomParamEquiv n).symm (Pi.single j (1 : ℝ))
        ∑ i : Fin n, p.1 i * gaussianMoment m (p.2.1 i) p.2.2)
      (if h1 : j.val < n then gaussianMoment m (v ⟨j.val, h1⟩) ϑ
      else if h2 : j.val < 2 * n then
        w ⟨j.val - n, by omega⟩ * (m : ℝ) * gaussianMoment (m - 1) (v ⟨j.val - n, by omega⟩) ϑ
      else
        ∑ i : Fin n, w i * (((m : ℝ) * ((m : ℝ) - 1) / 2) * gaussianMoment (m - 2) (v i) ϑ))
      0 := by
  let s : Fin (2 * n + 1) → ℝ := Pi.single j 1
  have hfun :
      (fun t : ℝ ↦
        let p := (w, v, ϑ) + t • (gaussianEqmomParamEquiv n).symm s
        ∑ i : Fin n, p.1 i * gaussianMoment m (p.2.1 i) p.2.2) =
      fun t : ℝ ↦ ∑ i : Fin n, (w i + t * s ⟨i.val, by omega⟩) *
        gaussianMoment m (v i + t * s ⟨n + i.val, by omega⟩) (ϑ + t * s ⟨2 * n, by omega⟩) :=
    funext fun t ↦ Finset.sum_congr rfl fun i _ ↦ by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hs0 : ∀ (a : ℕ) (ha : a < 2 * n + 1), a ≠ j.val → s ⟨a, ha⟩ = 0 := fun a ha hne ↦ by
    simp [s, Fin.ext_iff, hne]
  rw [hfun]
  by_cases h1 : j.val < n
  · rw [dite_eq_left h1]; let i₀ : Fin n := ⟨j.val, h1⟩
    have hsi (i : Fin n) : s ⟨i.val, by omega⟩ = if i = i₀ then 1 else 0 := by
      by_cases hi : i = i₀
      · rw [hi]; simp [s, show (⟨i₀.val, by omega⟩ : Fin (2 * n + 1)) = j from Fin.ext rfl]
      · simp [hi, hs0 i.val (by omega) fun h ↦ hi (Fin.ext h)]
    have hsv (i : Fin n) : s ⟨n + i.val, by omega⟩ = 0 := hs0 (n + i.val) (by omega) (by omega)
    have hsϑ : s ⟨2 * n, by omega⟩ = 0 := hs0 (2 * n) (by omega) (by omega)
    simp_rw [hsi, hsv, hsϑ, mul_zero, add_zero]
    simpa [i₀] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (show HasDerivAt (fun t : ℝ ↦ w i + t * (if i = i₀ then 1 else 0))
          (if i = i₀ then 1 else 0) 0 from by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          (if i = i₀ then (1 : ℝ) else 0)).const_add (w i)).mul_const
        (gaussianMoment m (v i) ϑ)
  · rw [dite_eq_right h1]
    by_cases h2 : j.val < 2 * n
    · rw [dite_eq_left h2]; let i₀ : Fin n := ⟨j.val - n, by omega⟩
      have hsw (i : Fin n) : s ⟨i.val, by omega⟩ = 0 := hs0 i.val (by omega) (by omega)
      have hsv (i : Fin n) : s ⟨n + i.val, by omega⟩ = if i = i₀ then 1 else 0 := by
        by_cases hi : i = i₀
        · rw [hi]
          simp [s, show (⟨n + i₀.val, by omega⟩ : Fin (2 * n + 1)) = j from
            Fin.ext (by dsimp [i₀]; omega)]
        · simp [hi, hs0 (n + i.val) (by omega) fun h ↦ hi (Fin.ext (by dsimp [i₀]; omega))]
      have hsϑ : s ⟨2 * n, by omega⟩ = 0 := hs0 (2 * n) (by omega) (by omega)
      simp_rw [hsw, hsv, hsϑ, mul_zero, add_zero]
      have hd : HasDerivAt
          (fun t : ℝ ↦ ∑ i : Fin n, w i *
            gaussianMoment m (v i + t * (if i = i₀ then 1 else 0)) ϑ)
          (∑ i : Fin n, w i * (((m : ℝ) * gaussianMoment (m - 1) (v i) ϑ) *
            (if i = i₀ then (1 : ℝ) else 0))) 0 :=
        HasDerivAt.fun_sum fun i _ ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ v i + t * (if i = i₀ then (1 : ℝ) else 0))
              (if i = i₀ then 1 else 0) 0 := by
            simpa using
              ((hasDerivAt_id (0 : ℝ)).mul_const (if i = i₀ then (1 : ℝ) else 0)).const_add (v i)
          have hg := hasDerivAt_gaussianMoment_center_gen m
            (v i + 0 * (if i = i₀ then (1 : ℝ) else 0)) ϑ
          simpa [mul_zero, add_zero] using (hg.comp 0 hlin).const_mul (w i)
      simpa [i₀, mul_assoc] using hd
    · rw [dite_eq_right h2]
      have hj : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) = j := Fin.ext (by dsimp; omega)
      have hsw (i : Fin n) : s ⟨i.val, by omega⟩ = 0 := hs0 i.val (by omega) (by omega)
      have hsv (i : Fin n) : s ⟨n + i.val, by omega⟩ = 0 := hs0 (n + i.val) (by omega) (by omega)
      simp_rw [hsw, hsv, mul_zero, add_zero, show s ⟨2 * n, by omega⟩ = 1 by simp [s, hj],
        mul_one]
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hlin : HasDerivAt (fun t : ℝ ↦ ϑ + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add ϑ
      have hg := hasDerivAt_gaussianMoment_var_gen m (v i) ϑ
      rw [show ϑ = ϑ + 0 by ring] at hg
      simpa using (hg.comp 0 hlin).const_mul (w i)

private lemma eq_sum_smul_single {m : ℕ} (y : Fin m → ℝ) :
    y = ∑ j : Fin m, y j • Pi.single j (1 : ℝ) := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

private lemma hasStrictFDerivAt_of_basis_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → E} {p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ}
    (hf : ContDiff ℝ ⊤ f) (L : (Fin (2 * n + 1) → ℝ) →L[ℝ] E)
    (hdir : ∀ j : Fin (2 * n + 1),
      HasDerivAt (fun t : ℝ ↦ f (p + t • (gaussianEqmomParamEquiv n).symm (Pi.single j 1)))
        (L (Pi.single j 1)) 0) :
    HasStrictFDerivAt f (L.comp (gaussianEqmomParamEquiv n).toContinuousLinearMap) p := by
  have hstrict := hf.hasStrictFDerivAt (x := p) (by simp)
  set f' := fderiv ℝ f p
  have hbasis : ∀ j : Fin (2 * n + 1),
      f' ((gaussianEqmomParamEquiv n).symm (Pi.single j 1)) = L (Pi.single j 1) := fun j ↦ by
    let ej := (gaussianEqmomParamEquiv n).symm (Pi.single j (1 : ℝ))
    have hpath : HasDerivAt (fun t : ℝ ↦ p + t • ej) ej 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add p
    exact ((by simpa [zero_smul, add_zero] using hstrict.hasFDerivAt :
      HasFDerivAt f f' (p + (0 : ℝ) • ej)).comp_hasDerivAt 0 hpath).unique (hdir j)
  have heq : f' = L.comp (gaussianEqmomParamEquiv n).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun q ↦ ?_
    have hq := eq_sum_smul_single (gaussianEqmomParamEquiv n q)
    have hq' : q = ∑ j : Fin (2 * n + 1),
        (gaussianEqmomParamEquiv n q j) • (gaussianEqmomParamEquiv n).symm (Pi.single j 1) :=
      (gaussianEqmomParamEquiv n).injective <| by
        rw [map_sum]; simp_rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]; exact hq
    conv_lhs => rw [hq', map_sum]
    simp_rw [map_smul, hbasis, ← map_smul]; rw [← map_sum, ← hq]; rfl
  rwa [← heq]

/-- Strict Fréchet differentiability of `gaussianEqmomMap n` with explicit Jacobian matrix
`gaussianEqmomJacobian w v ϑ`. -/
theorem hasStrictFDerivAt_gaussianEqmomMap {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) :
    HasStrictFDerivAt (gaussianEqmomMap n)
      ((Matrix.toLin' (gaussianEqmomJacobian w v ϑ)).toContinuousLinearMap.comp
        (gaussianEqmomParamEquiv n).toContinuousLinearMap)
      (w, v, ϑ) := by
  refine hasStrictFDerivAt_of_basis_eq
    (contDiff_pi.mpr fun (k : Fin (2 * n + 1)) ↦ contDiff_weighted_gaussianMoment n k.val) _
    fun j ↦ hasDerivAt_pi.mpr fun k ↦ ?_
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single, gaussianEqmomJacobian_def] using
    hasDerivAt_weighted_gaussianMoment n k.val w v ϑ j

private lemma prod_X_sub_C_sq_dvd_of_eval_zero {n : ℕ} {R : ℝ[X]} {v : Fin n → ℝ}
    (hv : Function.Injective v)
    (h0 : ∀ i, R.eval (v i) = 0) (h1 : ∀ i, (Polynomial.derivative R).eval (v i) = 0) :
    (∏ i : Fin n, (X - C (v i)) ^ 2) ∣ R := by
  refine Finset.prod_dvd_of_coprime ?_ fun i _ ↦ ?_
  · exact fun i _ j _ hij ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hv.ne hij)).isUnit).pow
  · obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (h0 i)
    have hQ0 : Q.eval (v i) = 0 := by
      have hder := congrArg (fun p : ℝ[X] ↦ p.eval (v i)) (congrArg Polynomial.derivative hQ)
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
        at hder
      linarith [h1 i]
    obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
    exact ⟨S, by rw [hQ, hS]; ring⟩

private lemma eval_heatPolyOp_sum_fin {m : ℕ} (c : Fin m → ℝ) (v ϑ : ℝ) :
    (heatPolyOp ϑ (∑ k : Fin m, C (c k) * X ^ k.val)).eval v =
      ∑ k : Fin m, c k * gaussianMoment k.val v ϑ := by
  rw [map_sum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul,
      Polynomial.eval_mul, Polynomial.eval_C, gaussianMoment_def]

private lemma eval_derivative_heatPolyOp_sum_fin {m : ℕ} (c : Fin m → ℝ) (v ϑ : ℝ) :
    (Polynomial.derivative (heatPolyOp ϑ (∑ k : Fin m, C (c k) * X ^ k.val))).eval v =
      ∑ k : Fin m, c k * ((k.val : ℝ) * gaussianMoment (k.val - 1) v ϑ) := by
  rw [← heatPolyOp_derivative, map_sum, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  rcases hk : k.val with _ | k'
  · simp
  · rw [show k' + 1 - 1 = k' by omega, ← mul_assoc, ← map_mul, ← Polynomial.smul_eq_C_mul,
      LinearMap.map_smul, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      gaussianMoment_def]; push_cast; ring

private lemma eval_derivative_two_heatPolyOp_sum_fin {m : ℕ} (c : Fin m → ℝ) (v ϑ : ℝ) :
    (Polynomial.derivative
        (Polynomial.derivative (heatPolyOp ϑ (∑ k : Fin m, C (c k) * X ^ k.val)))).eval v =
      ∑ k : Fin m, c k * ((k.val : ℝ) * ((k.val : ℝ) - 1) * gaussianMoment (k.val - 2) v ϑ) := by
  rw [← heatPolyOp_derivative, ← heatPolyOp_derivative, map_sum, map_sum, map_sum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  rcases hk : k.val with _ | _ | k'
  · simp
  · simp
  · rw [show k' + 1 + 1 - 1 = k' + 1 by omega, ← mul_assoc, ← map_mul,
      Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, show k' + 1 - 1 = k' by omega,
      ← mul_assoc, ← map_mul, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
      Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, gaussianMoment_def]
    push_cast; ring

private lemma eval_derivative_two_X_sub_C_sq_mul (a : ℝ) (H : ℝ[X]) :
    (Polynomial.derivative (Polynomial.derivative ((X - C a) ^ 2 * H))).eval a =
      2 * H.eval a := by
  simp only [sq, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, map_add,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero]; ring

/-- Under `IsGaussianEqmomParam w v ϑ`, the EQMOM moment Jacobian `gaussianEqmomJacobian w v ϑ`
has invertible determinant. -/
theorem isUnit_det_gaussianEqmomJacobian {n : ℕ} {w v : Fin n → ℝ} {ϑ : ℝ}
    (h : IsGaussianEqmomParam w v ϑ) : IsUnit (gaussianEqmomJacobian w v ϑ).det := by
  rcases h with ⟨hn, hw, hv, _⟩
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let P : ℝ[X] := ∑ k : Fin (2 * n + 1), C (c k) * X ^ k.val
  let R : ℝ[X] := heatPolyOp ϑ P
  have hR_deg : R.natDegree ≤ 2 * n := (natDegree_heatPolyOp ϑ P).le.trans <|
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
  have hR0 : ∀ i : Fin n, R.eval (v i) = 0 := fun i ↦ by
    have hcol := congrFun hc ⟨i.val, by omega⟩
    rw [Pi.zero_apply, Matrix.vecMul, dotProduct] at hcol
    rw [eval_heatPolyOp_sum_fin]; simpa [gaussianEqmomJacobian_def, i.isLt] using hcol
  have hR1 : ∀ i : Fin n, (Polynomial.derivative R).eval (v i) = 0 := fun i ↦ by
    have hcol := congrFun hc ⟨n + i.val, by omega⟩
    rw [Pi.zero_apply, Matrix.vecMul, dotProduct] at hcol
    have hwi : w i * (Polynomial.derivative R).eval (v i) = 0 := by
      rw [eval_derivative_heatPolyOp_sum_fin, Finset.mul_sum]; convert hcol using 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gaussianEqmomJacobian_def, Matrix.of_apply, dite_eq_right (show ¬ n + i.val < n by omega),
        dite_eq_left (show n + i.val < 2 * n by omega),
        show (⟨n + i.val - n, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)]; ring
    exact (mul_eq_zero.mp hwi).resolve_left (hw i).ne'
  have hR2_sum :
      ∑ i : Fin n, w i * (Polynomial.derivative (Polynomial.derivative R)).eval (v i) = 0 := by
    have hcol := congrFun hc ⟨2 * n, by omega⟩
    rw [Pi.zero_apply, Matrix.vecMul, dotProduct] at hcol
    have hsum : ∑ k : Fin (2 * n + 1), c k * (∑ i : Fin n, w i *
        (((k.val : ℝ) * ((k.val : ℝ) - 1) / 2) * gaussianMoment (k.val - 2) (v i) ϑ)) = 0 := by
      simpa [gaussianEqmomJacobian_def, show ¬ 2 * n < n by omega, Nat.lt_irrefl (2 * n)]
        using hcol
    have hswap : ∑ i : Fin n, w i * (Polynomial.derivative (Polynomial.derivative R)).eval (v i) =
        2 * ∑ k : Fin (2 * n + 1), c k * (∑ i : Fin n, w i *
          (((k.val : ℝ) * ((k.val : ℝ) - 1) / 2) * gaussianMoment (k.val - 2) (v i) ϑ)) := by
      dsimp only [R, P]; simp_rw [eval_derivative_two_heatPolyOp_sum_fin, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hswap, hsum, mul_zero]
  let D : ℝ[X] := ∏ i : Fin n, (X - C (v i)) ^ 2
  have hD_monic : D.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (v i)).pow 2
  have hD_deg : D.natDegree = 2 * n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (v i)).pow 2]
    simp [mul_comm]
  obtain ⟨Q, hRQ⟩ := prod_X_sub_C_sq_dvd_of_eval_zero hv hR0 hR1
  obtain ⟨q, hQq⟩ : ∃ q : ℝ, R = C q * D := by
    by_cases hRzero : R = 0
    · exact ⟨0, by simp [hRzero]⟩
    · have hQzero : Q ≠ 0 := fun h0 ↦ hRzero (by rw [hRQ, h0, mul_zero])
      have hmul_deg : R.natDegree = D.natDegree + Q.natDegree :=
        hRQ ▸ Polynomial.natDegree_mul hD_monic.ne_zero hQzero
      exact ⟨Q.coeff 0, by conv_lhs =>
        rw [hRQ, Polynomial.eq_C_of_natDegree_eq_zero (by omega : Q.natDegree = 0), mul_comm]⟩
  have hR2_eval : ∀ i : Fin n, (Polynomial.derivative (Polynomial.derivative R)).eval (v i) =
      2 * q * ∏ j ∈ Finset.univ.erase i, (v i - v j) ^ 2 := fun i ↦ by
    have hfac : R = (X - C (v i)) ^ 2 *
        (C q * ∏ j ∈ Finset.univ.erase i, (X - C (v j)) ^ 2) := by
      rw [hQq]; dsimp only [D]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (X - C (v j)) ^ 2) (Finset.mem_univ i)]
      ring
    rw [hfac, eval_derivative_two_X_sub_C_sq_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, mul_assoc]
    congr 2; exact Finset.prod_congr rfl fun j _ ↦ by simp
  have hq_eq : (2 * q) * ∑ i : Fin n, w i * ∏ j ∈ Finset.univ.erase i, (v i - v j) ^ 2 = 0 := by
    rw [Finset.mul_sum]; convert hR2_sum using 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hR2_eval i]; ring
  have hpos_sum : 0 < ∑ i : Fin n, w i * ∏ j ∈ Finset.univ.erase i, (v i - v j) ^ 2 :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (Finset.prod_pos fun j hj ↦
      sq_pos_of_ne_zero (sub_ne_zero.mpr (hv.ne (Finset.mem_erase.mp hj).1.symm))))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hq0 : q = 0 :=
    (mul_eq_zero.mp hq_eq).elim (fun _ ↦ by linarith) fun h0 ↦ absurd h0 hpos_sum.ne'
  have hP_zero : P = 0 := by
    by_contra hPne
    exact ((heatPolyOp_ne_zero_iff ϑ P).mpr hPne)
      (by change R = 0; rw [hQq, hq0, map_zero, zero_mul])
  apply hc0; ext k
  have hk := congrArg (fun f : ℝ[X] ↦ f.coeff k.val) hP_zero
  rw [Matrix.coeff_sum_fin_C_mul_X_pow, dite_eq_left k.isLt] at hk; simpa using hk

/-- Invertible continuous linear equivalence induced by the Jacobian of `gaussianEqmomMap n` at
an admissible parameter tuple `(w, v, ϑ)`. -/
noncomputable def gaussianEqmomJacobianCLE {n : ℕ} {w v : Fin n → ℝ} {ϑ : ℝ}
    (h : IsGaussianEqmomParam w v ϑ) :
    ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (2 * n + 1) → ℝ) :=
  (gaussianEqmomParamEquiv n).trans
    ((Matrix.toLin'OfInv
      (Matrix.nonsing_inv_mul _ (isUnit_det_gaussianEqmomJacobian h))
      (Matrix.mul_nonsing_inv _ (isUnit_det_gaussianEqmomJacobian h))).toContinuousLinearEquiv)

/-- Reformulation of `hasStrictFDerivAt_gaussianEqmomMap` with the continuous linear equivalence
`gaussianEqmomJacobianCLE h`. -/
theorem hasStrictFDerivAt_gaussianEqmomMap_equiv {n : ℕ} {w v : Fin n → ℝ} {ϑ : ℝ}
    (h : IsGaussianEqmomParam w v ϑ) :
    HasStrictFDerivAt (gaussianEqmomMap n)
      ((gaussianEqmomJacobianCLE h :
        ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) →L[ℝ] (Fin (2 * n + 1) → ℝ)))
      (w, v, ϑ) := by
  have heq : (gaussianEqmomJacobianCLE h :
      ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) →L[ℝ] (Fin (2 * n + 1) → ℝ)) =
      (Matrix.toLin' (gaussianEqmomJacobian w v ϑ)).toContinuousLinearMap.comp
        (gaussianEqmomParamEquiv n).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun p ↦ funext fun i ↦ ?_
    simp [gaussianEqmomJacobianCLE]
  rw [heq]; exact hasStrictFDerivAt_gaussianEqmomMap w v ϑ

/-! ### 3. Closure Coefficients and Inverse-Function Closure -/

/-- Packed parameter gradient of the next-order moment `gaussianEqmomNextMoment n`. -/
noncomputable def gaussianEqmomNextMomentGrad {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) :
    Fin (2 * n + 1) → ℝ :=
  fun j ↦
    if h1 : j.val < n then
      gaussianMoment (2 * n + 1) (v ⟨j.val, h1⟩) ϑ
    else if h2 : j.val < 2 * n then
      w ⟨j.val - n, by omega⟩ * ((2 * n + 1 : ℕ) : ℝ) *
        gaussianMoment (2 * n) (v ⟨j.val - n, by omega⟩) ϑ
    else
      ∑ i : Fin n,
        w i * ((((2 * n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) / 2) *
          gaussianMoment (2 * n - 1) (v i) ϑ)

/-- Definitional expansion of `gaussianEqmomNextMomentGrad`. -/
theorem gaussianEqmomNextMomentGrad_def {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) :
    gaussianEqmomNextMomentGrad w v ϑ =
      fun j ↦
        if h1 : j.val < n then
          gaussianMoment (2 * n + 1) (v ⟨j.val, h1⟩) ϑ
        else if h2 : j.val < 2 * n then
          w ⟨j.val - n, by omega⟩ * ((2 * n + 1 : ℕ) : ℝ) *
            gaussianMoment (2 * n) (v ⟨j.val - n, by omega⟩) ϑ
        else
          ∑ i : Fin n,
            w i * ((((2 * n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) / 2) *
              gaussianMoment (2 * n - 1) (v i) ϑ) := by rfl

/-- Strict Fréchet differentiability of the next-order moment function `gaussianEqmomNextMoment n`
at `(w, v, ϑ)`. -/
theorem hasStrictFDerivAt_gaussianEqmomNextMoment {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) :
    HasStrictFDerivAt
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ gaussianEqmomNextMoment n p.1 p.2.1 p.2.2)
      ((∑ j : Fin (2 * n + 1),
          gaussianEqmomNextMomentGrad w v ϑ j • ContinuousLinearMap.proj (R := ℝ) j).comp
        (gaussianEqmomParamEquiv n).toContinuousLinearMap)
      (w, v, ϑ) := by
  refine hasStrictFDerivAt_of_basis_eq (contDiff_weighted_gaussianMoment n (2 * n + 1)) _
    fun j ↦ ?_
  have h2 := hasDerivAt_weighted_gaussianMoment n (2 * n + 1) w v ϑ j
  have hsub2 : 2 * n + 1 - 2 = 2 * n - 1 := by omega
  convert h2 using 1
  rw [sum_apply, Finset.sum_eq_single j]
  · simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one, gaussianEqmomNextMomentGrad_def]
    by_cases h1 : j.val < n
    · simp [h1]
    · by_cases h2' : j.val < 2 * n
      · simp [h1, h2']
      · simp only [h1, ↓reduceDIte, h2', hsub2]
        exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  · intro k _ hkj; simp [hkj.symm]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- The EQMOM flux-closure coefficient vector
$a(w, v, \vartheta) = \nabla_{(w,v,\vartheta)} M_{2n+1} \cdot J(w, v, \vartheta)^{-1}$. -/
noncomputable def gaussianEqmomClosureCoeff {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) :
    Fin (2 * n + 1) → ℝ :=
  gaussianEqmomNextMomentGrad w v ϑ ᵥ* (gaussianEqmomJacobian w v ϑ)⁻¹

/-- Definitional expansion of `gaussianEqmomClosureCoeff`. -/
theorem gaussianEqmomClosureCoeff_def {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ) :
    gaussianEqmomClosureCoeff w v ϑ =
      gaussianEqmomNextMomentGrad w v ϑ ᵥ* (gaussianEqmomJacobian w v ϑ)⁻¹ := by rfl

/-- Under `IsGaussianEqmomParam w v ϑ`, the closure coefficient vector solves
$a \, J(w, v, \vartheta) = \nabla_{(w,v,\vartheta)} M_{2n+1}$. -/
theorem gaussianEqmomClosureCoeff_vecMul_jacobian {n : ℕ} {w v : Fin n → ℝ} {ϑ : ℝ}
    (h : IsGaussianEqmomParam w v ϑ) :
    gaussianEqmomClosureCoeff w v ϑ ᵥ* gaussianEqmomJacobian w v ϑ =
      gaussianEqmomNextMomentGrad w v ϑ := by
  rw [gaussianEqmomClosureCoeff_def, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (isUnit_det_gaussianEqmomJacobian h), Matrix.vecMul_one]

/-- Inverse-function theorem for the Gaussian-EQMOM moment closure: near any admissible parameter
tuple `(w, v, ϑ)`, `gaussianEqmomMap n` admits a local inverse `e.symm` on an open neighborhood of
`gaussianEqmomMap n (w, v, ϑ)`, and the induced closed next-moment map has strict Fréchet
derivative given by dot product with `gaussianEqmomClosureCoeff w v ϑ`. -/
theorem exists_localInverse_gaussianEqmomClosure {n : ℕ}
    {w v : Fin n → ℝ} {ϑ : ℝ} (h : IsGaussianEqmomParam w v ϑ) :
    ∃ e : OpenPartialHomeomorph ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) (Fin (2 * n + 1) → ℝ),
      (e : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → Fin (2 * n + 1) → ℝ) = gaussianEqmomMap n ∧
        (w, v, ϑ) ∈ e.source ∧
        gaussianEqmomMap n (w, v, ϑ) ∈ e.target ∧
        e.symm (gaussianEqmomMap n (w, v, ϑ)) = (w, v, ϑ) ∧
        HasStrictFDerivAt e.symm (gaussianEqmomJacobianCLE h).symm.toContinuousLinearMap
          (gaussianEqmomMap n (w, v, ϑ)) ∧
        HasStrictFDerivAt
          (fun m ↦ gaussianEqmomNextMoment n (e.symm m).1 (e.symm m).2.1 (e.symm m).2.2)
          (∑ j : Fin (2 * n + 1),
            gaussianEqmomClosureCoeff w v ϑ j • ContinuousLinearMap.proj (R := ℝ) j)
          (gaussianEqmomMap n (w, v, ϑ)) := by
  have hf := hasStrictFDerivAt_gaussianEqmomMap_equiv h
  refine ⟨hf.toOpenPartialHomeomorph (gaussianEqmomMap n), rfl,
    hf.mem_toOpenPartialHomeomorph_source, hf.image_mem_toOpenPartialHomeomorph_target,
    hf.localInverse_apply_image, hf.to_localInverse, ?_⟩
  have hg := hasStrictFDerivAt_gaussianEqmomNextMoment w v ϑ
  rw [← hf.localInverse_apply_image] at hg
  refine HasStrictFDerivAt.congr_fderiv
    (hg.comp (gaussianEqmomMap n (w, v, ϑ)) hf.to_localInverse) ?_
  ext x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have heq : gaussianEqmomParamEquiv n ((gaussianEqmomJacobianCLE h).symm x) =
      (gaussianEqmomJacobian w v ϑ)⁻¹ *ᵥ x := by
    rw [gaussianEqmomJacobianCLE, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.apply_symm_apply]; rfl
  rw [heq]; simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Matrix.dotProduct_mulVec (gaussianEqmomNextMomentGrad w v ϑ)
    (gaussianEqmomJacobian w v ϑ)⁻¹ x

/-! ### 4. Companion Flux Matrix and Strict Hyperbolicity -/

/-- Characteristic polynomial $P_a(X) = X^{2n+1} - \sum_{k=0}^{2n} a_k X^k$ of the $(2n+1) \times
(2n+1)$ EQMOM companion flux matrix. -/
noncomputable def gaussianEqmomCharPoly {n : ℕ} (a : Fin (2 * n + 1) → ℝ) : ℝ[X] :=
  X ^ (2 * n + 1) - ∑ k : Fin (2 * n + 1), C (a k) * X ^ k.val

/-- Definitional expansion of `gaussianEqmomCharPoly`. -/
theorem gaussianEqmomCharPoly_def {n : ℕ} (a : Fin (2 * n + 1) → ℝ) :
    gaussianEqmomCharPoly a =
      X ^ (2 * n + 1) - ∑ k : Fin (2 * n + 1), C (a k) * X ^ k.val := by rfl

private lemma degree_sum_fin_lt {n : ℕ} (a : Fin (2 * n + 1) → ℝ) :
    (∑ k : Fin (2 * n + 1), C (a k) * X ^ k.val).degree < ((2 * n + 1 : ℕ) : WithBot ℕ) :=
  (Polynomial.degree_sum_le _ _).trans_lt <|
    (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * n + 1))).mpr fun k _ ↦
      (Polynomial.degree_C_mul_X_pow_le k.val (a k)).trans_lt (WithBot.coe_lt_coe.mpr k.isLt)

/-- `gaussianEqmomCharPoly a` is monic. -/
theorem monic_gaussianEqmomCharPoly {n : ℕ} (a : Fin (2 * n + 1) → ℝ) :
    (gaussianEqmomCharPoly a).Monic := Polynomial.monic_X_pow_sub (degree_sum_fin_lt a)

/-- `gaussianEqmomCharPoly a` has degree `2 * n + 1`. -/
theorem degree_gaussianEqmomCharPoly {n : ℕ} (a : Fin (2 * n + 1) → ℝ) :
    (gaussianEqmomCharPoly a).degree = (2 * n + 1 : ℕ) := by
  rw [gaussianEqmomCharPoly_def, Polynomial.degree_sub_eq_left_of_degree_lt] <;>
    rw [Polynomial.degree_X_pow]
  exact degree_sum_fin_lt a

/-- `gaussianEqmomCharPoly a` has natural degree `2 * n + 1`. -/
theorem natDegree_gaussianEqmomCharPoly {n : ℕ} (a : Fin (2 * n + 1) → ℝ) :
    (gaussianEqmomCharPoly a).natDegree = 2 * n + 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_gaussianEqmomCharPoly a)

/-- The $(2n + 1) \times (2n + 1)$ transposed companion flux matrix associated to `a`: rows `0`
through `2 * n - 1` shift upward by one moment index and row `2 * n` holds `a`. -/
noncomputable def gaussianEqmomFluxMatrix {n : ℕ} (a : Fin (2 * n + 1) → ℝ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  (Matrix.companion (2 * n + 1) (gaussianEqmomCharPoly a))ᵀ

/-- Definitional expansion of `gaussianEqmomFluxMatrix`. -/
theorem gaussianEqmomFluxMatrix_def {n : ℕ} (a : Fin (2 * n + 1) → ℝ) :
    gaussianEqmomFluxMatrix a =
      (Matrix.companion (2 * n + 1) (gaussianEqmomCharPoly a))ᵀ := by rfl

/-- Non-final rows of `gaussianEqmomFluxMatrix a` shift forward to the next moment coordinate. -/
@[simp]
theorem gaussianEqmomFluxMatrix_castSucc_apply {n : ℕ} (a : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n)) (j : Fin (2 * n + 1)) :
    gaussianEqmomFluxMatrix a i.castSucc j = if j = i.succ then 1 else 0 := by
  rw [gaussianEqmomFluxMatrix_def, Matrix.transpose_apply, Matrix.companion_castSucc_apply]

/-- The final row of `gaussianEqmomFluxMatrix a` equals the closure coefficient vector `a`. -/
@[simp]
theorem gaussianEqmomFluxMatrix_last_apply {n : ℕ} (a : Fin (2 * n + 1) → ℝ)
    (j : Fin (2 * n + 1)) : gaussianEqmomFluxMatrix a (Fin.last (2 * n)) j = a j := by
  rw [gaussianEqmomFluxMatrix_def, Matrix.transpose_apply, Matrix.companion_last_apply,
    gaussianEqmomCharPoly_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right (Nat.ne_of_lt j.isLt), zero_sub, neg_neg, Matrix.coeff_sum_fin_C_mul_X_pow,
    dite_eq_left j.isLt]

/-- The characteristic polynomial of `gaussianEqmomFluxMatrix a` equals `gaussianEqmomCharPoly a`.
-/
theorem charpoly_gaussianEqmomFluxMatrix {n : ℕ} (a : Fin (2 * n + 1) → ℝ) :
    (gaussianEqmomFluxMatrix a).charpoly = gaussianEqmomCharPoly a := by
  rw [gaussianEqmomFluxMatrix_def, Matrix.charpoly_transpose,
    Matrix.charpoly_companion (monic_gaussianEqmomCharPoly a) (degree_gaussianEqmomCharPoly a)]

/-- Under `IsGaussianEqmomParam w v ϑ`, the forward-heat polynomial
$\mathcal{T}_\vartheta(P_{a(w,v,\vartheta)})$ has double roots at all $v_i$ and splits over
$\mathbb{R}$. -/
theorem splits_heatPolyOp_gaussianEqmomCharPoly {n : ℕ} {w v : Fin n → ℝ} {ϑ : ℝ}
    (h : IsGaussianEqmomParam w v ϑ) :
    (heatPolyOp ϑ (gaussianEqmomCharPoly (gaussianEqmomClosureCoeff w v ϑ))).Splits := by
  rcases h with ⟨hn, hw, hv, hϑ⟩
  let a := gaussianEqmomClosureCoeff w v ϑ
  let P := gaussianEqmomCharPoly a
  let R := heatPolyOp ϑ P
  have hcol := gaussianEqmomClosureCoeff_vecMul_jacobian ⟨hn, hw, hv, hϑ⟩
  have hRm : R.Monic := Monic.heatPolyOp (monic_gaussianEqmomCharPoly a) ϑ
  have hRdeg : R.natDegree = 2 * n + 1 := by
    rw [natDegree_heatPolyOp, natDegree_gaussianEqmomCharPoly]
  have hR0 : ∀ i : Fin n, R.eval (v i) = 0 := fun i ↦ by
    have hj := congrFun hcol ⟨i.val, by omega⟩
    rw [Matrix.vecMul, dotProduct] at hj
    have hsum : ∑ k : Fin (2 * n + 1), a k * gaussianMoment k.val (v i) ϑ =
        gaussianMoment (2 * n + 1) (v i) ϑ := by
      simpa [a, gaussianEqmomJacobian_def, gaussianEqmomNextMomentGrad_def, i.isLt] using hj
    dsimp only [R, P]; rw [gaussianEqmomCharPoly_def, map_sub, Polynomial.eval_sub,
      ← gaussianMoment_def, eval_heatPolyOp_sum_fin, hsum, sub_self]
  have hR1 : ∀ i : Fin n, (Polynomial.derivative R).eval (v i) = 0 := fun i ↦ by
    have hj := congrFun hcol ⟨n + i.val, by omega⟩
    rw [Matrix.vecMul, dotProduct] at hj
    have hidx : (⟨n + i.val - n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    have hsum : w i *
        ∑ k : Fin (2 * n + 1), a k * ((k.val : ℝ) * gaussianMoment (k.val - 1) (v i) ϑ) =
        w i * (((2 * n + 1 : ℕ) : ℝ) * gaussianMoment (2 * n) (v i) ϑ) := by
      rw [Finset.mul_sum]; convert hj using 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [gaussianEqmomJacobian_def, Matrix.of_apply,
          dite_eq_right (show ¬ n + i.val < n by omega),
          dite_eq_left (show n + i.val < 2 * n by omega), hidx]; ring
      · rw [gaussianEqmomNextMomentGrad_def]; dsimp only
        rw [dite_eq_right (show ¬ n + i.val < n by omega),
          dite_eq_left (show n + i.val < 2 * n by omega), hidx]; ring
    have hcancel := mul_left_cancel₀ (hw i).ne' hsum
    have hder_pow : (heatPolyOp ϑ (Polynomial.derivative (X ^ (2 * n + 1) : ℝ[X]))).eval (v i) =
        ((2 * n + 1 : ℕ) : ℝ) * gaussianMoment (2 * n) (v i) ϑ := by
      rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, ← Polynomial.smul_eq_C_mul,
        LinearMap.map_smul, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        gaussianMoment_def]
    dsimp only [R, P]; rw [gaussianEqmomCharPoly_def, ← heatPolyOp_derivative, map_sub, map_sub,
      Polynomial.eval_sub, hder_pow, heatPolyOp_derivative, eval_derivative_heatPolyOp_sum_fin,
      hcancel, sub_self]
  let D : ℝ[X] := ∏ i : Fin n, (X - C (v i)) ^ 2
  have hDm : D.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (v i)).pow 2
  have hDdeg : D.natDegree = 2 * n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (v i)).pow 2]
    simp [mul_comm]
  obtain ⟨Q, hRQ⟩ := prod_X_sub_C_sq_dvd_of_eval_zero hv hR0 hR1
  have hQne : Q ≠ 0 := fun h0 ↦ hRm.ne_zero (by rw [hRQ, h0, mul_zero])
  have hQdeg : Q.natDegree = 1 := by
    have := hRQ ▸ Polynomial.natDegree_mul hDm.ne_zero hQne; omega
  have hQm : Q.Monic := by
    have hl := hRQ ▸ Polynomial.leadingCoeff_mul D Q
    rw [hRm.leadingCoeff, hDm.leadingCoeff, one_mul] at hl
    exact Polynomial.Monic.def.mpr hl.symm
  change R.Splits; rw [hRQ]
  exact (Polynomial.Splits.prod fun i _ ↦ (Polynomial.Splits.X_sub_C (v i)).pow 2).mul
    (by rw [hQm.eq_X_add_C hQdeg]; exact Polynomial.Splits.X_add_C _)

/-- Under `IsGaussianEqmomParam w v ϑ`, `gaussianEqmomCharPoly (gaussianEqmomClosureCoeff w v ϑ)`
splits over `ℝ`. -/
theorem splits_gaussianEqmomCharPoly {n : ℕ} {w v : Fin n → ℝ} {ϑ : ℝ}
    (h : IsGaussianEqmomParam w v ϑ) :
    (gaussianEqmomCharPoly (gaussianEqmomClosureCoeff w v ϑ)).Splits := by
  rw [← heatPolyOp_neg_apply_self ϑ (gaussianEqmomCharPoly (gaussianEqmomClosureCoeff w v ϑ))]
  exact splits_heatPolyOp_neg h.2.2.2.le (splits_heatPolyOp_gaussianEqmomCharPoly h)

/-- Under `IsGaussianEqmomParam w v ϑ`, `gaussianEqmomCharPoly (gaussianEqmomClosureCoeff w v ϑ)`
is separable over `ℝ`. -/
theorem separable_gaussianEqmomCharPoly {n : ℕ} {w v : Fin n → ℝ} {ϑ : ℝ}
    (h : IsGaussianEqmomParam w v ϑ) :
    (gaussianEqmomCharPoly (gaussianEqmomClosureCoeff w v ϑ)).Separable := by
  let a := gaussianEqmomClosureCoeff w v ϑ
  have hRne : heatPolyOp ϑ (gaussianEqmomCharPoly a) ≠ 0 :=
    (Monic.heatPolyOp (monic_gaussianEqmomCharPoly a) ϑ).ne_zero
  rw [← heatPolyOp_neg_apply_self ϑ (gaussianEqmomCharPoly a)]
  exact separable_heatPolyOp_neg h.2.2.2 hRne (splits_heatPolyOp_gaussianEqmomCharPoly h)

/-- Strict hyperbolicity: under `IsGaussianEqmomParam w v ϑ`, the EQMOM companion flux matrix
`gaussianEqmomFluxMatrix (gaussianEqmomClosureCoeff w v ϑ)` is diagonalizable over `ℝ`. -/
theorem isDiagonalizable_gaussianEqmomFluxMatrix {n : ℕ} {w v : Fin n → ℝ} {ϑ : ℝ}
    (h : IsGaussianEqmomParam w v ϑ) :
    (gaussianEqmomFluxMatrix (gaussianEqmomClosureCoeff w v ϑ)).IsDiagonalizable := by
  let A := gaussianEqmomFluxMatrix (gaussianEqmomClosureCoeff w v ϑ)
  have haev :
      Polynomial.aeval A (gaussianEqmomCharPoly (gaussianEqmomClosureCoeff w v ϑ)) = 0 := by
    rw [← charpoly_gaussianEqmomFluxMatrix]; exact Matrix.aeval_self_charpoly A
  exact Matrix.isDiagonalizable_of_squarefree_splits_aeval_eq_zero
    (separable_gaussianEqmomCharPoly h).squarefree (splits_gaussianEqmomCharPoly h) haev

/-- Spectral hyperbolicity theorem: under `IsGaussianEqmomParam w v ϑ`, `gaussianEqmomFluxMatrix`
admits $2n + 1$ strictly increasing real eigenvalues $e_0 < e_1 < \dots < e_{2n}$ with explicit
Vandermonde eigenvectors, Vandermonde diagonalization `u⁻¹ * A * u = Matrix.diagonal e`, and
spectrum `Set.range e`. -/
theorem exists_strictMono_eigenvalues_gaussianEqmomFluxMatrix {n : ℕ}
    {w v : Fin n → ℝ} {ϑ : ℝ} (h : IsGaussianEqmomParam w v ϑ) :
    ∃ (e : Fin (2 * n + 1) → ℝ) (u : GL (Fin (2 * n + 1)) ℝ),
      StrictMono e ∧
        (∀ k, (gaussianEqmomCharPoly (gaussianEqmomClosureCoeff w v ϑ)).eval (e k) = 0) ∧
        (∀ k, gaussianEqmomFluxMatrix (gaussianEqmomClosureCoeff w v ϑ) *ᵥ
            (fun j ↦ e k ^ j.val) = e k • (fun j ↦ e k ^ j.val)) ∧
        ((u⁻¹ : GL (Fin (2 * n + 1)) ℝ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) *
          gaussianEqmomFluxMatrix (gaussianEqmomClosureCoeff w v ϑ) *
          (u : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) = Matrix.diagonal e ∧
        spectrum ℝ (gaussianEqmomFluxMatrix (gaussianEqmomClosureCoeff w v ϑ)) = Set.range e := by
  let a := gaussianEqmomClosureCoeff w v ϑ
  let A := gaussianEqmomFluxMatrix a
  let p := gaussianEqmomCharPoly a
  have hpnd : p.roots.Nodup := Polynomial.nodup_roots (separable_gaussianEqmomCharPoly h)
  obtain ⟨k, r, m, hr, hm, hmc, hpeq⟩ :=
    monic_splits_factorization (monic_gaussianEqmomCharPoly a) (splits_gaussianEqmomCharPoly h)
  have hp_prod : p = ∏ i : Fin k, (X - C (r i)) := by
    dsimp only [p]; rw [hpeq]
    exact Finset.prod_congr rfl fun i _ ↦ by
      have hle : m i ≤ 1 := hmc i ▸ Multiset.nodup_iff_count_le_one.mp hpnd (r i)
      have hge := hm i; rw [show m i = 1 by omega, pow_one]
  have hk_eq : k = 2 * n + 1 := by
    have hd := congrArg Polynomial.natDegree hp_prod
    rw [natDegree_gaussianEqmomCharPoly a,
      Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _] at hd
    simpa using hd.symm
  let e : Fin (2 * n + 1) → ℝ := r ∘ Fin.cast hk_eq.symm
  have he : StrictMono e := hr.comp fun _ _ hij ↦ hij
  have he_root : ∀ j : Fin (2 * n + 1), p.eval (e j) = 0 := fun j ↦ by
    rw [hp_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (Fin.cast hk_eq.symm j)) (by simp [e])
  have he_vec : ∀ j : Fin (2 * n + 1), A *ᵥ (fun i : Fin (2 * n + 1) ↦ e j ^ i.val) =
      e j • (fun i : Fin (2 * n + 1) ↦ e j ^ i.val) := fun j ↦ by
    ext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · have hev := he_root j; dsimp only [p] at hev
      rw [gaussianEqmomCharPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finsetSum, sub_eq_zero] at hev
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.val_last, A,
        gaussianEqmomFluxMatrix_last_apply]
      simpa [pow_succ'] using hev.symm
    · rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.val_castSucc,
        Finset.sum_eq_single i'.succ]
      · simp [A, pow_succ']
      · intro l _ hli; simp [A, hli]
      · exact fun hi ↦ absurd (Finset.mem_univ i'.succ) hi
  let V : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ := (Matrix.vandermonde e)ᵀ
  have hV_unit : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr he.injective
  let u : GL (Fin (2 * n + 1)) ℝ := Matrix.nonsingInvUnit V hV_unit
  have hAV : A * V = V * Matrix.diagonal e := by
    ext i j; have hij := congrFun (he_vec j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hij
    rw [Matrix.mul_apply, Matrix.mul_diagonal]; simpa [V, mul_comm] using hij
  have hu_conj : ((u⁻¹ : GL (Fin (2 * n + 1)) ℝ) :
        Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) * A *
        (u : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) = Matrix.diagonal e := by
    change V⁻¹ * A * V = Matrix.diagonal e
    rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV_unit,
      Matrix.one_mul]
  have hspec : spectrum ℝ A = Set.range e := by
    let U : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ := u
    let U' : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ := (u⁻¹ : GL _ ℝ)
    have h1 : U * U' = 1 := by simp [U, U']
    have h2 : U' * U = 1 := by simp [U, U']
    let φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ ≃ₐ[ℝ]
        Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
      { toFun := fun M ↦ U' * M * U, invFun := fun M ↦ U * M * U'
        left_inv := fun M ↦ by simp only [mul_assoc, h1, mul_one]; rw [← mul_assoc, h1, one_mul]
        right_inv := fun M ↦ by simp only [mul_assoc, h2, mul_one]; rw [← mul_assoc, h2, one_mul]
        map_mul' := fun M N ↦ by simp only [mul_assoc]; rw [← mul_assoc U U', h1, one_mul]
        map_add' := fun M N ↦ by simp [mul_add, add_mul]
        map_smul' := fun r M ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    have hφ := AlgEquiv.spectrum_eq φ A
    change spectrum ℝ (U' * A * U) = spectrum ℝ A at hφ
    rw [show U' * A * U = Matrix.diagonal e from hu_conj, spectrum_diagonal] at hφ
    exact hφ.symm
  exact ⟨e, u, he, he_root, he_vec, hu_conj, hspec⟩

/-! ### 5. Concrete Witnesses and Node-Collision Counterexample -/

/-- Non-degenerate $n = 1$ positive witness: $(w, v, \vartheta) = (![1], ![0], 1)$ satisfies
`IsGaussianEqmomParam` and its $3 \times 3$ EQMOM companion flux matrix is diagonalizable. -/
theorem isGaussianEqmomParam_fin_one :
    IsGaussianEqmomParam (![1] : Fin 1 → ℝ) (![0] : Fin 1 → ℝ) 1 ∧
      (gaussianEqmomFluxMatrix
        (gaussianEqmomClosureCoeff (![1] : Fin 1 → ℝ) (![0] : Fin 1 → ℝ) 1)).IsDiagonalizable :=
  let h : IsGaussianEqmomParam (![1] : Fin 1 → ℝ) (![0] : Fin 1 → ℝ) 1 :=
    ⟨Nat.one_pos, fun i ↦ by fin_cases i; exact one_pos,
      fun i j _ ↦ Subsingleton.elim i j, one_pos⟩
  ⟨h, isDiagonalizable_gaussianEqmomFluxMatrix h⟩

/-- Non-degenerate multi-node ($n = 2$) positive witness: $(w, v, \vartheta) = (![1, 2], ![-1, 1],
1)$ satisfies `IsGaussianEqmomParam` with nontrivial node injectivity, invertible $5 \times 5$
Jacobian, and diagonalizable $5 \times 5$ EQMOM companion flux matrix with 5 strictly increasing
real eigenvalues. -/
theorem isGaussianEqmomParam_fin_two :
    let w : Fin 2 → ℝ := ![1, 2]
    let v : Fin 2 → ℝ := ![-1, 1]
    IsGaussianEqmomParam w v 1 ∧
      IsUnit (gaussianEqmomJacobian w v 1).det ∧
      (gaussianEqmomFluxMatrix (gaussianEqmomClosureCoeff w v 1)).IsDiagonalizable :=
  let w : Fin 2 → ℝ := ![1, 2]
  let v : Fin 2 → ℝ := ![-1, 1]
  have h : IsGaussianEqmomParam w v 1 :=
    ⟨Nat.zero_lt_two, fun i ↦ by fin_cases i <;> norm_num [w],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [v] <;> norm_num at hij,
      one_pos⟩
  ⟨h, isUnit_det_gaussianEqmomJacobian h, isDiagonalizable_gaussianEqmomFluxMatrix h⟩

/-- Coalescing nodes (`v i = v j` for `i ≠ j`) force two identical columns in
`gaussianEqmomJacobian w v ϑ` and hence zero determinant. -/
theorem det_gaussianEqmomJacobian_eq_zero_of_eq {n : ℕ} (w v : Fin n → ℝ) (ϑ : ℝ)
    {i j : Fin n} (hij : i ≠ j) (hv : v i = v j) :
    (gaussianEqmomJacobian w v ϑ).det = 0 := by
  let x : Fin (2 * n + 1) → ℝ :=
    Pi.single (⟨i.val, by omega⟩ : Fin (2 * n + 1)) 1 -
      Pi.single (⟨j.val, by omega⟩ : Fin (2 * n + 1)) 1
  have hx0 : x ≠ 0 := fun h ↦ by
    have hi := congrFun h ⟨i.val, by omega⟩
    have hne : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨j.val, by omega⟩ :=
      fun heq ↦ hij (Fin.ext (congrArg (Fin.val : Fin (2 * n + 1) → ℕ) heq))
    simp [x, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hi
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx0, by
    ext k; simp only [x, Matrix.mulVec_sub, Matrix.mulVec_single, Pi.sub_apply, Pi.zero_apply]
    simp [gaussianEqmomJacobian_def, i.isLt, j.isLt, hv]⟩

/-- Node-collision sharpness witness for $n = 2$: taking $w = ![1, 1]$, $v = ![0, 0]$, and
$\vartheta = 1$ violates only node injectivity and causes `gaussianEqmomJacobian` to be singular
(`det = 0`, `¬ IsUnit det`). -/
theorem det_gaussianEqmomJacobian_eq_zero_of_not_injective :
    (0 < (2 : ℕ)) ∧ (∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i) ∧ (0 < (1 : ℝ)) ∧
      ¬ Function.Injective (![0, 0] : Fin 2 → ℝ) ∧
      (gaussianEqmomJacobian (![1, 1] : Fin 2 → ℝ) (![0, 0] : Fin 2 → ℝ) 1).det = 0 ∧
      ¬ IsUnit (gaussianEqmomJacobian (![1, 1] : Fin 2 → ℝ) (![0, 0] : Fin 2 → ℝ) 1).det := by
  have hdet := det_gaussianEqmomJacobian_eq_zero_of_eq ![1, 1] ![0, 0] 1
    (by decide : (0 : Fin 2) ≠ 1) rfl
  refine ⟨Nat.zero_lt_two, fun i ↦ by fin_cases i <;> exact one_pos, one_pos,
    fun hinj ↦ absurd (hinj rfl : (0 : Fin 2) = 1) (by decide), hdet, by simp [hdet]⟩

end KineticTransport
