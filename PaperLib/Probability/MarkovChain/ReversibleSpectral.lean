module

public import PaperLib.Probability.MarkovChain.RelaxationTime

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Biorthogonal Spectral Expansion, Spectral Projections, and Positive-Spectrum Aperiodicity

Biorthogonal left/right mean-zero eigenbasis (`leftEigenvec`, `rightEigenvec`) for finite-state
reversible stochastic matrices with strictly positive stationary measure $\pi > 0$, spectral
expansion of vectors and $t$-step distributions (`spectral_expansion_vec`,
`spectral_expansion_vecMul_pow`, `vecMul_pow_sub_pi_eq`), spectral projections (`spectralProj`)
onto $\mu$-eigenspaces with uniqueness collapse (`spectralProj_eq_smul_of_unique`), aperiodicity,
primitivity, and invertibility from strictly positive real spectrum
(`isAperiodic_of_isIrreducible_of_isReversible_of_spectrum_pos`,
`isPrimitive_of_isIrreducible_of_isReversible_of_spectrum_pos`, `isUnit_of_spectrum_pos`,
`vecMul_pow_ne_of_ne`), and concrete positive and negative witnesses on `Fin 2` and `Fin 3`.

## Main declarations

* `Matrix.leftEigenvec`, `Matrix.rightEigenvec`, `Matrix.rightEigenvec_eq_leftEigenvec_div`,
  `Matrix.leftEigenvec_vecMul`, `Matrix.mulVec_rightEigenvec`,
  `Matrix.leftEigenvec_dotProduct_rightEigenvec`, `Matrix.leftEigenvec_dotProduct_one`,
  `Matrix.pi_dotProduct_rightEigenvec`, `Matrix.leftEigenvec_ne_zero`,
  `Matrix.rightEigenvec_ne_zero`: biorthogonal left and right mean-zero eigenvectors of a
  reversible stochastic matrix.
* `Matrix.leftEigenvec_vecMul_pow`, `Matrix.spectral_expansion_vec`,
  `Matrix.spectral_expansion_vecMul_pow`, `Matrix.vecMul_pow_sub_pi_eq`: spectral expansion of
  arbitrary vectors and $t$-step pushforwards $\alpha P^t$.
* `Matrix.spectralProj`, `Matrix.spectralProj_vecMul`, `Matrix.spectralProj_dotProduct_one`,
  `Matrix.dotProduct_rightEigenvec_eq_zero_of_vecMul_eq`, `Matrix.spectralProj_eq_smul_of_unique`:
  spectral projections onto real eigenspaces and explicit formula for simple eigenvalues.
* `Matrix.pow_two_diag_pos_of_isReversible`, `Matrix.matrixPeriod_dvd_two_of_isReversible`,
  `Matrix.neg_one_mem_spectrum_of_isIrreducible_of_matrixPeriod_eq_two`,
  `Matrix.isAperiodic_of_isIrreducible_of_isReversible_of_spectrum_pos`,
  `Matrix.isPrimitive_of_isIrreducible_of_isReversible_of_spectrum_pos`,
  `Matrix.isUnit_of_spectrum_pos`, `Matrix.vecMul_pow_ne_of_ne`,
  `Matrix.meanZeroEigenvalues_pos_of_spectrum_pos`: positive-spectrum aperiodicity, primitivity,
  invertibility, and non-attainment of equilibrium in finite time.
* `Matrix.charpoly_flipChainFinTwo`, `Matrix.birthDeathFinThree`, `Matrix.birthDeathPiFinThree`:
  concrete positive and negative witnesses on `Fin 2` and `Fin 3`
  (`pos_of_mem_spectrum_flipChainFinTwo`, `spectralProj_flipChainFinTwo_half`,
  `isAperiodic_birthDeathFinThree`, `isPrimitive_birthDeathFinThree`,
  `neg_one_mem_spectrum_swapMatrixFinTwo`, `matrixPeriod_swapMatrixFinTwo`,
  `zero_mem_spectrum_lazyChain_swapMatrixFinTwo`).

## References

* Roberto Fernandez, Francesco Manzo, Matteo Quattropani, Elisabetta Scoppola, *Quasi-stationary
  distributions of non-absorbing Markov chains*, arXiv:2409.19246 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset

namespace Matrix

open ProbabilityTheory

/-! ### 1. Biorthogonal left/right eigenbasis and spectral expansion -/

section BiorthogonalEigenbasis

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}

/-- Left mean-zero eigenvector $\varphi_j(y) = \sqrt{\pi(y)}\, u_j(y)$ associated to the $j$-th
orthonormal eigenbasis vector $u_j$ of `symmetrizedMarkov P π` on `meanZeroSubmodule π`. -/
noncomputable def leftEigenvec (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) (y : S) : ℝ :=
  √(π y) * (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) y

lemma leftEigenvec_def (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    leftEigenvec hP hrev hπ j =
      fun y ↦ √(π y) * (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) y := rfl

@[simp, grind =]
lemma leftEigenvec_apply (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) (y : S) :
    leftEigenvec hP hrev hπ j y =
      √(π y) * (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) y := rfl

/-- Right mean-zero eigenvector $\psi_j(x) = u_j(x) / \sqrt{\pi(x)}$ associated to the $j$-th
orthonormal eigenbasis vector $u_j$ of `symmetrizedMarkov P π` on `meanZeroSubmodule π`. -/
noncomputable def rightEigenvec (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) (x : S) : ℝ :=
  (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) x / √(π x)

lemma rightEigenvec_def (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    rightEigenvec hP hrev hπ j =
      fun x ↦ (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) x / √(π x) := rfl

@[simp, grind =]
lemma rightEigenvec_apply (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) (x : S) :
    rightEigenvec hP hrev hπ j x =
      (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) x / √(π x) := rfl

/-- Detailed-balance duality relation $\psi_j(x) = \varphi_j(x) / \pi(x)$ when $\pi > 0$. -/
lemma rightEigenvec_eq_leftEigenvec_div (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) (x : S) :
    rightEigenvec hP hrev hπ j x = leftEigenvec hP hrev hπ j x / π x := by
  have hsq : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
  rw [rightEigenvec_apply, leftEigenvec_apply, div_eq_div_iff hsq (hπ x).ne']
  calc (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) x * π x
      = (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) x * (√(π x) * √(π x)) := by
          rw [Real.mul_self_sqrt (hπ x).le]
    _ = √(π x) * (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) x * √(π x) := by
          ring

private lemma leftEigenvec_eq_pi_mul_rightEigenvec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) (x : S) :
    leftEigenvec hP hrev hπ j x = π x * rightEigenvec hP hrev hπ j x := by
  rw [rightEigenvec_eq_leftEigenvec_div hP hrev hπ j x, mul_div_cancel₀ _ (hπ x).ne']

/-- Each `leftEigenvec` is a left eigenvector of $P$ with eigenvalue `meanZeroEigenvalues`. -/
theorem leftEigenvec_vecMul (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    leftEigenvec hP hrev hπ j ᵥ* P =
      meanZeroEigenvalues hP hrev hπ j • leftEigenvec hP hrev hπ j := by
  ext y
  set u : EuclideanSpace ℝ S := (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S)
  have hterm (x : S) :
      √(π x) * u x * P x y = √(π y) * (symmetrizedMarkov P π y x * u x) := by
    have hsx : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
    rw [symmetrizedMarkov_apply, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hsx]
    calc (√(π x) * u x * P x y) * √(π x)
        = (√(π x) * √(π x)) * P x y * u x := by ring
      _ = (π x * P x y) * u x := by rw [Real.mul_self_sqrt (hπ x).le]
      _ = (π y * P y x) * u x := by rw [hrev x y]
      _ = ((√(π y) * √(π y)) * P y x) * u x := by rw [Real.mul_self_sqrt (hπ y).le]
      _ = √(π y) * (√(π y) * P y x * u x) := by ring
  have hmul := congrFun (mulVec_meanZeroEigenvectorBasis hP hrev hπ j) y
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmul
  simp only [vecMul, dotProduct, leftEigenvec_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ x : S, √(π x) * u x * P x y
      = ∑ x : S, √(π y) * (symmetrizedMarkov P π y x * u x) :=
          sum_congr rfl fun x _ ↦ hterm x
    _ = √(π y) * ∑ x : S, symmetrizedMarkov P π y x * u x := (mul_sum ..).symm
    _ = √(π y) * (meanZeroEigenvalues hP hrev hπ j * u y) := by rw [hmul]
    _ = meanZeroEigenvalues hP hrev hπ j * (√(π y) * u y) := by ring

/-- Each `rightEigenvec` is a right eigenvector of $P$ with eigenvalue `meanZeroEigenvalues`. -/
theorem mulVec_rightEigenvec (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    P *ᵥ rightEigenvec hP hrev hπ j =
      meanZeroEigenvalues hP hrev hπ j • rightEigenvec hP hrev hπ j := by
  rw [mulVec_eq_smul_iff_symmetrizedMarkov hπ]
  have hfun : (fun x ↦ √(π x) * rightEigenvec hP hrev hπ j x) =
      ⇑(meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) := by
    ext x
    rw [rightEigenvec_apply, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne']
  rw [hfun]
  exact mulVec_meanZeroEigenvectorBasis hP hrev hπ j

/-- Biorthogonality of the left and right mean-zero eigenvectors: $\varphi_i \cdot \psi_j =
\delta_{i, j}$. -/
@[simp]
theorem leftEigenvec_dotProduct_rightEigenvec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (i j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    leftEigenvec hP hrev hπ i ⬝ᵥ rightEigenvec hP hrev hπ j = if i = j then 1 else 0 := by
  have hdot : leftEigenvec hP hrev hπ i ⬝ᵥ rightEigenvec hP hrev hπ j =
      ⟪meanZeroEigenvectorBasis hP hrev hπ i, meanZeroEigenvectorBasis hP hrev hπ j⟫ := by
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, leftEigenvec_apply, rightEigenvec_apply]
    refine sum_congr rfl fun x _ ↦ ?_
    have hsx : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
    field_simp [hsx]
  rw [hdot, orthonormal_iff_ite.mp (meanZeroEigenvectorBasis hP hrev hπ).orthonormal i j]

/-- Every `leftEigenvec` has zero total sum: $\varphi_j \cdot \mathbf{1} = 0$. -/
@[simp]
theorem leftEigenvec_dotProduct_one (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    leftEigenvec hP hrev hπ j ⬝ᵥ (fun _ ↦ 1) = 0 := by
  simp only [dotProduct, leftEigenvec_apply, mul_one]
  exact mem_meanZeroSubmodule_iff_sum.mp (meanZeroEigenvectorBasis hP hrev hπ j).property

/-- Every `rightEigenvec` is $\pi$-mean-zero: $\pi \cdot \psi_j = 0$. -/
@[simp]
theorem pi_dotProduct_rightEigenvec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    π ⬝ᵥ rightEigenvec hP hrev hπ j = 0 := by
  have h : π ⬝ᵥ rightEigenvec hP hrev hπ j = leftEigenvec hP hrev hπ j ⬝ᵥ (fun _ ↦ 1) := by
    simp only [dotProduct, mul_one]
    exact sum_congr rfl fun x _ ↦ (leftEigenvec_eq_pi_mul_rightEigenvec hP hrev hπ j x).symm
  rw [h, leftEigenvec_dotProduct_one]

/-- Every `leftEigenvec` is nonzero. -/
lemma leftEigenvec_ne_zero (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    leftEigenvec hP hrev hπ j ≠ 0 := by
  intro h0
  have h1 := leftEigenvec_dotProduct_rightEigenvec hP hrev hπ j j
  simp [h0] at h1

/-- Every `rightEigenvec` is nonzero. -/
lemma rightEigenvec_ne_zero (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    rightEigenvec hP hrev hπ j ≠ 0 := by
  intro h0
  have h1 := leftEigenvec_dotProduct_rightEigenvec hP hrev hπ j j
  simp [h0] at h1

/-- Multi-step left eigenvector identity: $\varphi_j P^t = \lambda_j^t \varphi_j$. -/
theorem leftEigenvec_vecMul_pow (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) (t : ℕ) :
    leftEigenvec hP hrev hπ j ᵥ* P ^ t =
      (meanZeroEigenvalues hP hrev hπ j) ^ t • leftEigenvec hP hrev hπ j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, leftEigenvec_vecMul, smul_smul,
      ← pow_succ]

/-- Multi-step right eigenvector identity: $P^t \psi_j = \lambda_j^t \psi_j$. -/
theorem pow_mulVec_rightEigenvec (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) (t : ℕ) :
    P ^ t *ᵥ rightEigenvec hP hrev hπ j =
      (meanZeroEigenvalues hP hrev hπ j) ^ t • rightEigenvec hP hrev hπ j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, mulVec_rightEigenvec, smul_smul,
      ← pow_succ]

/-- Spectral expansion of an arbitrary vector $\alpha : S \to \mathbb{R}$ in the biorthogonal
eigenbasis: $\alpha = (\alpha \cdot \mathbf{1})\,\pi + \sum_j (\alpha \cdot \psi_j)\,\varphi_j$. -/
theorem spectral_expansion_vec (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (α : S → ℝ) :
    α = (α ⬝ᵥ fun _ ↦ 1) • π +
      ∑ j, (α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j := by
  let b := meanZeroEigenvectorBasis hP hrev hπ
  set v : EuclideanSpace ℝ S := WithLp.toLp 2 (fun x ↦ α x / √(π x))
  set c : ℝ := ⟪sqrtVec π, v⟫
  set w : EuclideanSpace ℝ S := v - c • sqrtVec π
  have hc_eq : c = α ⬝ᵥ fun _ ↦ 1 := by
    rw [show c = ⟪sqrtVec π, v⟫ from rfl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, sqrtVec_apply, v, dotProduct, mul_one]
    exact sum_congr rfl fun x _ ↦
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne'
  have hw_mem : w ∈ meanZeroSubmodule π := by
    rw [mem_meanZeroSubmodule_iff, inner_sub_right, inner_smul_right,
      inner_sqrtVec_self hπ_prob.nonneg, hπ_prob.sum_eq_one, mul_one, sub_self]
  have hrepr := congrArg (fun u : meanZeroSubmodule π ↦ (u : EuclideanSpace ℝ S))
    (b.sum_repr' ⟨w, hw_mem⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hrepr
  have hcoeff (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
      ⟪b j, (⟨w, hw_mem⟩ : meanZeroSubmodule π)⟫ = α ⬝ᵥ rightEigenvec hP hrev hπ j := by
    rw [Submodule.coe_inner]
    have horth : ⟪(b j : EuclideanSpace ℝ S), sqrtVec π⟫ = 0 := by
      rw [real_inner_comm]
      exact mem_meanZeroSubmodule_iff.mp (b j).property
    change ⟪(b j : EuclideanSpace ℝ S), v - c • sqrtVec π⟫ = α ⬝ᵥ rightEigenvec hP hrev hπ j
    rw [inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, v, dotProduct, rightEigenvec_apply]
    exact sum_congr rfl fun x _ ↦ by ring
  have hv_eq : v = c • sqrtVec π +
      ∑ j, (α ⬝ᵥ rightEigenvec hP hrev hπ j) • (b j : EuclideanSpace ℝ S) := by
    have hadd : v = c • sqrtVec π + w := (add_sub_cancel _ _).symm
    rw [hadd, ← hrepr]
    congr 1
    exact sum_congr rfl fun j _ ↦ by rw [hcoeff j]
  ext y
  have hvy := congrArg (fun u : EuclideanSpace ℝ S ↦ u y) hv_eq
  have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
  have hsum_y : (∑ j, (α ⬝ᵥ rightEigenvec hP hrev hπ j) • (b j : EuclideanSpace ℝ S)) y =
      ∑ j, (α ⬝ᵥ rightEigenvec hP hrev hπ j) * (b j : EuclideanSpace ℝ S) y := by
    simp [smul_eq_mul]
  simp only [PiLp.add_apply, PiLp.smul_apply, sqrtVec_apply, smul_eq_mul, hsum_y, v] at hvy
  have hmul := congrArg (fun t ↦ √(π y) * t) hvy
  rw [mul_div_cancel₀ _ hsy, mul_add, mul_sum] at hmul
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, leftEigenvec_apply]
  calc α y
      = √(π y) * (c * √(π y)) +
          ∑ j, √(π y) * ((α ⬝ᵥ rightEigenvec hP hrev hπ j) * (b j : EuclideanSpace ℝ S) y) :=
          hmul
    _ = (α ⬝ᵥ fun _ ↦ 1) * π y +
          ∑ j, (α ⬝ᵥ rightEigenvec hP hrev hπ j) * (√(π y) * (b j : EuclideanSpace ℝ S) y) := by
        rw [← hc_eq]; congr 1
        · rw [← mul_assoc, mul_comm (√(π y)) c, mul_assoc, Real.mul_self_sqrt (hπ y).le]
        · exact sum_congr rfl fun j _ ↦ by ring

/-- Spectral expansion of the $t$-step pushforward $\alpha P^t$:
$\alpha P^t = (\alpha \cdot \mathbf{1})\,\pi + \sum_j \lambda_j^t (\alpha \cdot \psi_j)\,\varphi_j$.
-/
theorem spectral_expansion_vecMul_pow (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (α : S → ℝ) (t : ℕ) :
    α ᵥ* P ^ t = (α ⬝ᵥ fun _ ↦ 1) • π +
      ∑ j, (meanZeroEigenvalues hP hrev hπ j) ^ t •
        (α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j := by
  conv_lhs => rw [spectral_expansion_vec hP hrev hπ_prob hπ α]
  have hstat : (π ᵥ* P ^ t) = π := (hrev.isStationaryMeasure hP).pow t
  rw [add_vecMul, smul_vecMul, hstat, sum_vecMul]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [smul_vecMul, leftEigenvec_vecMul_pow, smul_comm]

/-- Spectral expansion of the deviation $\alpha P^t - \pi$ whenever $\sum_x \alpha(x) = 1$. -/
theorem vecMul_pow_sub_pi_eq (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) {α : S → ℝ} (hα : ∑ x, α x = 1) (t : ℕ) :
    α ᵥ* P ^ t - π =
      ∑ j, (meanZeroEigenvalues hP hrev hπ j) ^ t •
        (α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j := by
  have hdot : α ⬝ᵥ (fun _ ↦ 1) = 1 := by simpa [dotProduct] using hα
  rw [spectral_expansion_vecMul_pow hP hrev hπ_prob hπ α t, hdot, one_smul, add_sub_cancel_left]

end BiorthogonalEigenbasis

/-! ### 2. Spectral projections onto real eigenspaces -/

section SpectralProj

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}

/-- Spectral projection of $\alpha : S \to \mathbb{R}$ onto the mean-zero $\mu$-eigenspace of $P$:
$\Pi_\mu \alpha = \sum_{j : \lambda_j = \mu} (\alpha \cdot \psi_j)\,\varphi_j$. -/
noncomputable def spectralProj (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (μ : ℝ) (α : S → ℝ) : S → ℝ := by
  classical exact ∑ j with meanZeroEigenvalues hP hrev hπ j = μ,
    (α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j

lemma spectralProj_def (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (μ : ℝ) (α : S → ℝ)
    [DecidablePred (fun j ↦ meanZeroEigenvalues hP hrev hπ j = μ)] :
    spectralProj hP hrev hπ μ α =
      ∑ j with meanZeroEigenvalues hP hrev hπ j = μ,
        (α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j := by
  classical
  unfold spectralProj
  congr 1
  ext j
  simp

lemma spectralProj_apply (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (μ : ℝ) (α : S → ℝ) (y : S)
    [DecidablePred (fun j ↦ meanZeroEigenvalues hP hrev hπ j = μ)] :
    spectralProj hP hrev hπ μ α y =
      ∑ j with meanZeroEigenvalues hP hrev hπ j = μ,
        (α ⬝ᵥ rightEigenvec hP hrev hπ j) * leftEigenvec hP hrev hπ j y := by
  rw [spectralProj_def]
  simp [Finset.sum_apply]

@[simp]
lemma spectralProj_zero (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (μ : ℝ) :
    spectralProj hP hrev hπ μ 0 = 0 := by
  classical
  rw [spectralProj_def]
  simp

@[simp]
lemma spectralProj_smul (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (μ c : ℝ) (α : S → ℝ) :
    spectralProj hP hrev hπ μ (c • α) = c • spectralProj hP hrev hπ μ α := by
  classical
  simp only [spectralProj_def, smul_dotProduct, smul_sum, smul_eq_mul, smul_smul]

/-- Additivity of `spectralProj` in the vector argument. -/
lemma spectralProj_add (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (μ : ℝ) (α β : S → ℝ) :
    spectralProj hP hrev hπ μ (α + β) =
      spectralProj hP hrev hπ μ α + spectralProj hP hrev hπ μ β := by
  classical
  simp only [spectralProj_def, add_dotProduct, add_smul, sum_add_distrib]

@[simp]
lemma spectralProj_pi (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (μ : ℝ) :
    spectralProj hP hrev hπ μ π = 0 := by
  classical
  rw [spectralProj_def]
  simp

/-- Any `spectralProj` vector is a left $\mu$-eigenvector (or $0$) of $P$:
$(\Pi_\mu \alpha) P = \mu \cdot \Pi_\mu \alpha$. -/
theorem spectralProj_vecMul (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (μ : ℝ) (α : S → ℝ) :
    spectralProj hP hrev hπ μ α ᵥ* P = μ • spectralProj hP hrev hπ μ α := by
  classical
  rw [spectralProj_def, sum_vecMul, smul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hμ : meanZeroEigenvalues hP hrev hπ j = μ := (mem_filter.mp hj).2
  rw [smul_vecMul, leftEigenvec_vecMul, hμ, smul_comm]

/-- Pushing forward by $P$ before applying `spectralProj` scales by $\mu$:
$\Pi_\mu(\alpha P) = \mu \cdot \Pi_\mu \alpha$. -/
theorem spectralProj_vecMul_left (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (μ : ℝ) (α : S → ℝ) :
    spectralProj hP hrev hπ μ (α ᵥ* P) = μ • spectralProj hP hrev hπ μ α := by
  classical
  simp only [spectralProj_def, smul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hμ : meanZeroEigenvalues hP hrev hπ j = μ := (mem_filter.mp hj).2
  rw [← dotProduct_mulVec, mulVec_rightEigenvec, hμ, dotProduct_smul, smul_eq_mul, smul_smul]

/-- Every `spectralProj` vector has zero total sum: $(\Pi_\mu \alpha) \cdot \mathbf{1} = 0$. -/
@[simp]
theorem spectralProj_dotProduct_one (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (μ : ℝ) (α : S → ℝ) :
    spectralProj hP hrev hπ μ α ⬝ᵥ (fun _ ↦ 1) = 0 := by
  classical
  rw [spectralProj_def, sum_dotProduct]
  exact sum_eq_zero fun j _ ↦ by rw [smul_dotProduct, leftEigenvec_dotProduct_one, smul_zero]

private lemma spectralProj_leftEigenvec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (μ : ℝ)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    spectralProj hP hrev hπ μ (leftEigenvec hP hrev hπ j) =
      by classical exact if meanZeroEigenvalues hP hrev hπ j = μ
        then leftEigenvec hP hrev hπ j else 0 := by
  classical
  rw [spectralProj_def]
  have hterm (i : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
      (leftEigenvec hP hrev hπ j ⬝ᵥ rightEigenvec hP hrev hπ i) •
        leftEigenvec hP hrev hπ i =
        if i = j then leftEigenvec hP hrev hπ j else 0 := by
    rw [leftEigenvec_dotProduct_rightEigenvec]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, Ne.symm]
  simp_rw [hterm]
  split_ifs with hj
  · simp [hj]
  · refine sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := fun heq ↦ hj (heq ▸ (mem_filter.mp hi).2)
    simp [hij]

/-- Idempotence of the spectral projection: $\Pi_\mu(\Pi_\mu \alpha) = \Pi_\mu \alpha$. -/
@[simp]
theorem spectralProj_spectralProj (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (μ : ℝ) (α : S → ℝ) :
    spectralProj hP hrev hπ μ (spectralProj hP hrev hπ μ α) = spectralProj hP hrev hπ μ α := by
  classical
  rw [spectralProj_def]
  simp only [spectralProj_def, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  congr 1
  have hterm (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
      (α ⬝ᵥ rightEigenvec hP hrev hπ j) *
        (leftEigenvec hP hrev hπ j ⬝ᵥ rightEigenvec hP hrev hπ i) =
        if j = i then α ⬝ᵥ rightEigenvec hP hrev hπ i else 0 := by
    rw [leftEigenvec_dotProduct_rightEigenvec]
    split_ifs with hji <;> simp [hji]
  simp_rw [hterm]
  simp [hi]

/-- Orthogonality of distinct spectral projections: $\Pi_{\mu_1}(\Pi_{\mu_2} \alpha) = 0$ for
$\mu_1 \ne \mu_2$. -/
theorem spectralProj_spectralProj_of_ne (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂)
    (α : S → ℝ) :
    spectralProj hP hrev hπ μ₁ (spectralProj hP hrev hπ μ₂ α) = 0 := by
  classical
  rw [spectralProj_def]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [spectralProj_def, sum_dotProduct]
  have h0 : (∑ j ∈ univ.filter (fun j ↦ meanZeroEigenvalues hP hrev hπ j = μ₂),
      ((α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j) ⬝ᵥ
        rightEigenvec hP hrev hπ i) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    have hij : j ≠ i := fun heq ↦
      hne (((mem_filter.mp hi).2).symm.trans (heq ▸ (mem_filter.mp hj).2))
    simp [smul_dotProduct, hij]
  rw [h0, zero_smul]

/-- Any left $\mu$-eigenvector $w P = \mu w$ is orthogonal to every right eigenvector $\psi_j$ with
$\lambda_j \ne \mu$. -/
theorem dotProduct_rightEigenvec_eq_zero_of_vecMul_eq (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) {w : S → ℝ} {μ : ℝ}
    (hw : w ᵥ* P = μ • w) {j : Fin (Module.finrank ℝ (meanZeroSubmodule π))}
    (hj : meanZeroEigenvalues hP hrev hπ j ≠ μ) :
    w ⬝ᵥ rightEigenvec hP hrev hπ j = 0 := by
  have h1 : μ * (w ⬝ᵥ rightEigenvec hP hrev hπ j) =
      meanZeroEigenvalues hP hrev hπ j * (w ⬝ᵥ rightEigenvec hP hrev hπ j) := by
    calc μ * (w ⬝ᵥ rightEigenvec hP hrev hπ j)
        = (μ • w) ⬝ᵥ rightEigenvec hP hrev hπ j := by rw [smul_dotProduct, smul_eq_mul]
      _ = (w ᵥ* P) ⬝ᵥ rightEigenvec hP hrev hπ j := by rw [hw]
      _ = w ⬝ᵥ (P *ᵥ rightEigenvec hP hrev hπ j) := (dotProduct_mulVec _ _ _).symm
      _ = w ⬝ᵥ (meanZeroEigenvalues hP hrev hπ j • rightEigenvec hP hrev hπ j) := by
            rw [mulVec_rightEigenvec]
      _ = meanZeroEigenvalues hP hrev hπ j * (w ⬝ᵥ rightEigenvec hP hrev hπ j) := by
            rw [dotProduct_smul, smul_eq_mul]
  have hmul : (meanZeroEigenvalues hP hrev hπ j - μ) * (w ⬝ᵥ rightEigenvec hP hrev hπ j) = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hj)

/-- Explicit formula for `spectralProj` onto a simple eigenvalue $\mu$: if $j_0$ is the unique
index with $\lambda_{j_0} = \mu$ and $w \ne 0$ satisfies $w P = \mu w$ and $w \cdot \mathbf{1} = 0$,
then $\Pi_\mu \alpha = \frac{\alpha \cdot (w / \pi)}{\sum_x w(x)^2 / \pi(x)}\, w$. -/
theorem spectralProj_eq_smul_of_unique (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    {μ : ℝ} (huniq : ∃! j, meanZeroEigenvalues hP hrev hπ j = μ)
    {w : S → ℝ} (hw : w ᵥ* P = μ • w) (hw0 : w ≠ 0) (hw1 : w ⬝ᵥ (fun _ ↦ 1) = 0)
    (α : S → ℝ) :
    spectralProj hP hrev hπ μ α =
      ((α ⬝ᵥ (fun x ↦ w x / π x)) / (∑ x, w x ^ 2 / π x)) • w := by
  classical
  obtain ⟨j₀, hj₀, hj₀_uniq⟩ := huniq
  have hfilt : univ.filter (fun j ↦ meanZeroEigenvalues hP hrev hπ j = μ) = {j₀} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h ↦ hj₀_uniq j h, fun h ↦ h ▸ hj₀⟩
  have hw_exp : w = (w ⬝ᵥ rightEigenvec hP hrev hπ j₀) • leftEigenvec hP hrev hπ j₀ := by
    have h0 := spectral_expansion_vec hP hrev hπ_prob hπ w
    rw [hw1, zero_smul, zero_add] at h0
    conv_lhs => rw [h0]
    exact sum_eq_single j₀ (fun j _ hne ↦ by
      have hj_ne : meanZeroEigenvalues hP hrev hπ j ≠ μ := fun heq ↦ hne (hj₀_uniq j heq)
      rw [dotProduct_rightEigenvec_eq_zero_of_vecMul_eq hP hrev hπ hw hj_ne, zero_smul])
      (fun hj₀_mem ↦ absurd (mem_univ j₀) hj₀_mem)
  set c : ℝ := w ⬝ᵥ rightEigenvec hP hrev hπ j₀
  have hc0 : c ≠ 0 := fun h ↦ hw0 (by rw [hw_exp, h, zero_smul])
  have hw_div (x : S) : w x / π x = c * rightEigenvec hP hrev hπ j₀ x := by
    have hwx : w x = c * leftEigenvec hP hrev hπ j₀ x := by
      simpa [c] using congrFun hw_exp x
    rw [hwx, rightEigenvec_eq_leftEigenvec_div hP hrev hπ j₀ x, mul_div_assoc']
  have hnum : α ⬝ᵥ (fun x ↦ w x / π x) = c * (α ⬝ᵥ rightEigenvec hP hrev hπ j₀) := by
    simp only [dotProduct]
    calc ∑ x, α x * (w x / π x)
        = ∑ x, c * (α x * rightEigenvec hP hrev hπ j₀ x) :=
            sum_congr rfl fun x _ ↦ by rw [hw_div x]; ring
      _ = c * ∑ x, α x * rightEigenvec hP hrev hπ j₀ x := (mul_sum ..).symm
  have hden : (∑ x, w x ^ 2 / π x) = c ^ 2 := by
    have hdot : leftEigenvec hP hrev hπ j₀ ⬝ᵥ rightEigenvec hP hrev hπ j₀ = 1 := by simp
    calc ∑ x, w x ^ 2 / π x
        = ∑ x, w x * (w x / π x) := sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x, (c * leftEigenvec hP hrev hπ j₀ x) * (c * rightEigenvec hP hrev hπ j₀ x) :=
          sum_congr rfl fun x _ ↦ by rw [hw_div x, congrFun hw_exp x]; rfl
      _ = c ^ 2 * (leftEigenvec hP hrev hπ j₀ ⬝ᵥ rightEigenvec hP hrev hπ j₀) := by
          rw [dotProduct, mul_sum]
          exact sum_congr rfl fun x _ ↦ by ring
      _ = c ^ 2 := by rw [hdot, mul_one]
  rw [spectralProj_def, hfilt, sum_singleton, hnum, hden, hw_exp, smul_smul]
  congr 1
  field_simp [hc0]

end SpectralProj

/-! ### 3. Positive spectrum implies aperiodicity, primitivity, and invertibility -/

section PositiveSpectrum

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}

/-- Every reversible stochastic matrix with strictly positive measure $\pi > 0$ has strictly
positive two-step return probabilities $(P^2)_{x, x} > 0$. -/
theorem pow_two_diag_pos_of_isReversible (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (x : S) :
    0 < (P ^ 2) x x := by
  have hex : ∃ y : S, P x y ≠ 0 := by
    by_contra hno
    push Not at hno
    have hsum : ∑ y : S, P x y = 0 := sum_eq_zero fun y _ ↦ hno y
    linarith [hP.row_sum x]
  obtain ⟨y, hy0⟩ := hex
  have hxy : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) hy0.symm
  have hprod_pos : 0 < π y * P y x := by
    rw [← hrev x y]
    exact mul_pos (hπ x) hxy
  have hyx : 0 < P y x := by
    refine lt_of_le_of_ne (hP.nonneg y x) fun h0 ↦ ?_
    rw [← h0, mul_zero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  rw [pow_two, Matrix.mul_apply]
  exact sum_pos' (fun z _ ↦ mul_nonneg (hP.nonneg x z) (hP.nonneg z x))
    ⟨y, mem_univ y, mul_pos hxy hyx⟩

/-- Specialization of `pow_two_diag_pos_of_isReversible` using irreducibility and `IsProbDist`. -/
theorem pow_two_diag_pos_of_isIrreducible_of_isReversible (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (x : S) :
    0 < (P ^ 2) x x :=
  pow_two_diag_pos_of_isReversible hP hrev
    (hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)) x

/-- On a nonempty finite state space, the period of any reversible stochastic matrix ($\pi > 0$)
divides $2$. -/
theorem matrixPeriod_dvd_two_of_isReversible [Nonempty S] (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) :
    matrixPeriod P ∣ 2 := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have h1 : statePeriod P x₀ ∣ 2 :=
    statePeriod_dvd_of_pow_pos (by omega) (pow_two_diag_pos_of_isReversible hP hrev hπ x₀)
  have h2 : matrixPeriod P ∣ statePeriod P x₀ := by
    rw [matrixPeriod_def]
    exact gcd_dvd (mem_univ x₀)
  exact dvd_trans h2 h1

/-- Irreducible reversible form of `matrixPeriod_dvd_two_of_isReversible`. -/
theorem matrixPeriod_dvd_two_of_isIrreducible_of_isReversible (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) :
    matrixPeriod P ∣ 2 :=
  have : Nonempty S := hπ.nonempty
  matrixPeriod_dvd_two_of_isReversible hP hrev
    (hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP))

/-- Every irreducible stochastic matrix of period $2$ has $-1$ in its real spectrum, witnessed by
the alternating $\pm 1$ vector on its two cyclic classes. -/
theorem neg_one_mem_spectrum_of_isIrreducible_of_matrixPeriod_eq_two [Nonempty S]
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hper : matrixPeriod P = 2) :
    (-1 : ℝ) ∈ spectrum ℝ P := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  let v : S → ℝ := fun x ↦ if firstPassageTime P x₀ x % 2 = 0 then 1 else -1
  have hv0 : v ≠ 0 := by
    intro h0
    have hx := congrFun h0 x₀
    dsimp only [v, Pi.zero_apply] at hx
    split_ifs at hx <;> norm_num at hx
  have hpar (x y : S) (hxy : 0 < P x y) :
      (firstPassageTime P x₀ x + 1) % 2 = firstPassageTime P x₀ y % 2 := by
    set m₁ : ℕ := firstPassageTime P x₀ x
    have hm₁ : 0 < (P ^ m₁) x₀ x := pow_firstPassageTime_pos (hIrr.hasAccess x₀ x)
    have hstep : 0 < (P ^ (m₁ + 1)) x₀ y :=
      pow_apply_add_pos_of_pos hP.nonneg hm₁ (by simpa [pow_one] using hxy)
    have hmod := (exists_pow_cyclic_pos_iff_modEq hIrr x₀ y (m₁ + 1)).mp
      ⟨0, by simpa using hstep⟩
    rw [hper] at hmod
    exact_mod_cast hmod
  have hmul (x y : S) : P x y * v y = -(P x y * v x) := by
    by_cases h0 : P x y = 0
    · simp [h0]
    · have hpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm h0)
      have hp := hpar x y hpos
      have hvy : v y = -v x := by
        dsimp only [v]
        rcases Nat.mod_two_eq_zero_or_one (firstPassageTime P x₀ x) with hx0 | hx1
        · have hy1 : firstPassageTime P x₀ y % 2 = 1 := by omega
          simp [hx0, hy1]
        · have hy0 : firstPassageTime P x₀ y % 2 = 0 := by omega
          simp [hx1, hy0]
      rw [hvy]; ring
  have hPv : P *ᵥ v = (-1 : ℝ) • v := by
    ext x
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, neg_one_mul]
    calc ∑ y : S, P x y * v y
        = ∑ y : S, -(P x y * v x) := sum_congr rfl fun y _ ↦ hmul x y
      _ = -(∑ y : S, P x y * v x) := by rw [sum_neg_distrib]
      _ = -((∑ y : S, P x y) * v x) := by rw [sum_mul]
      _ = -v x := by rw [hP.row_sum x, one_mul]
  exact mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, hPv⟩

/-- An irreducible reversible stochastic matrix with strictly positive real spectrum is aperiodic.
-/
theorem isAperiodic_of_isIrreducible_of_isReversible_of_spectrum_pos
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hpos : ∀ r ∈ spectrum ℝ P, 0 < r) :
    P.IsAperiodic := by
  have hne : Nonempty S := hπ.nonempty
  have hdvd := matrixPeriod_dvd_two_of_isIrreducible_of_isReversible hP hIrr hrev hπ
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact (isAperiodic_iff_matrixPeriod_eq_one hIrr).mpr h1
  · exfalso
    have hneg1 : (-1 : ℝ) ∈ spectrum ℝ P :=
      neg_one_mem_spectrum_of_isIrreducible_of_matrixPeriod_eq_two hP hIrr h2
    linarith [hpos (-1) hneg1]

/-- An irreducible reversible stochastic matrix with strictly positive real spectrum is primitive.
-/
theorem isPrimitive_of_isIrreducible_of_isReversible_of_spectrum_pos
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hpos : ∀ r ∈ spectrum ℝ P, 0 < r) :
    P.IsPrimitive :=
  (isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr
    ⟨hIrr, isAperiodic_of_isIrreducible_of_isReversible_of_spectrum_pos hP hIrr hrev hπ hpos⟩

/-- A real square matrix whose real spectrum is strictly positive is a unit (invertible). -/
theorem isUnit_of_spectrum_pos {P : Matrix S S ℝ} (hpos : ∀ r ∈ spectrum ℝ P, 0 < r) :
    IsUnit P := by
  by_contra hnu
  have h0 : (0 : ℝ) ∈ spectrum ℝ P := by
    rw [spectrum.mem_iff, map_zero, zero_sub]
    exact fun hneg ↦ hnu (by simpa using hneg.neg)
  linarith [hpos 0 h0]

/-- An invertible matrix with stationary measure $\pi$ never maps $\alpha \ne \pi$ to $\pi$ in any
finite number of steps: $\alpha P^t \ne \pi$ for all $t \in \mathbb{N}$. -/
theorem vecMul_pow_ne_of_ne {P : Matrix S S ℝ} {π α : S → ℝ}
    (hstat : IsStationaryMeasure P π) (hunit : IsUnit P) (hne : α ≠ π) (t : ℕ) :
    α ᵥ* P ^ t ≠ π := by
  obtain ⟨u, hu⟩ := hunit.pow t
  set Uinv : Matrix S S ℝ := ↑(u⁻¹)
  have hmul : P ^ t * Uinv = 1 := by
    rw [← hu]
    exact u.mul_inv
  have hπ_pow : π ᵥ* P ^ t = π := hstat.pow t
  intro heq
  apply hne
  calc α = α ᵥ* 1 := (vecMul_one α).symm
    _ = α ᵥ* (P ^ t * Uinv) := by rw [hmul]
    _ = (α ᵥ* P ^ t) ᵥ* Uinv := (vecMul_vecMul _ _ _).symm
    _ = (π ᵥ* P ^ t) ᵥ* Uinv := by rw [heq, hπ_pow]
    _ = π ᵥ* (P ^ t * Uinv) := vecMul_vecMul _ _ _
    _ = π ᵥ* 1 := by rw [hmul]
    _ = π := vecMul_one π

/-- Every mean-zero eigenvalue of a reversible stochastic matrix ($\pi > 0$) with strictly positive
real spectrum is strictly positive. -/
theorem meanZeroEigenvalues_pos_of_spectrum_pos (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ' : ∀ x, 0 < π x)
    (hpos : ∀ r ∈ spectrum ℝ P, 0 < r)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    0 < meanZeroEigenvalues hP hrev hπ' j :=
  hpos _ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr
    ⟨rightEigenvec hP hrev hπ' j, rightEigenvec_ne_zero hP hrev hπ' j,
      mulVec_rightEigenvec hP hrev hπ' j⟩)

end PositiveSpectrum

/-! ### 4. Concrete positive and negative witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

private lemma isProbDist_unifFinTwo_rev : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Characteristic polynomial factorization for `flipChainFinTwo`:
$p(X) = (X - 1/2)(X - 1)$. -/
lemma charpoly_flipChainFinTwo :
    flipChainFinTwo.charpoly =
      (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ)) := by
  open Polynomial in
  rw [charpoly, det_fin_two]
  simp only [charmatrix_apply, flipChainFinTwo_apply, diagonal_apply_eq,
    diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_sub]
  have hc1 : (1 : ℝ[X]) = C (3 / 4 : ℝ) + C (1 / 4 : ℝ) := by rw [← map_add]; norm_num
  have hc2 : C (1 / 2 : ℝ) = C (3 / 4 : ℝ) - C (1 / 4 : ℝ) := by rw [← map_sub]; norm_num
  norm_num
  rw [hc1, hc2]
  ring

/-- The real spectrum of `flipChainFinTwo` is $\{1/2, 1\}$, hence strictly positive. -/
theorem pos_of_mem_spectrum_flipChainFinTwo :
    ∀ r ∈ spectrum ℝ flipChainFinTwo, 0 < r := by
  intro r hr
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_flipChainFinTwo] at hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
  rcases hr with rfl | rfl <;> norm_num

/-- Positive `Fin 2` witness: `flipChainFinTwo` is invertible and never reaches uniform equilibrium
in finite time when started at state `0`. -/
theorem flipChainFinTwo_dirac_pow_ne_unif (t : ℕ) :
    Pi.single (0 : Fin 2) (1 : ℝ) ᵥ* flipChainFinTwo ^ t ≠ fun _ ↦ (1 / 2 : ℝ) := by
  have hstat := isReversibleMeasure_flipChainFinTwo.isStationaryMeasure
    isStochasticMatrix_flipChainFinTwo
  have hunit : IsUnit flipChainFinTwo := isUnit_of_spectrum_pos pos_of_mem_spectrum_flipChainFinTwo
  have hne : Pi.single (0 : Fin 2) (1 : ℝ) ≠ fun _ ↦ (1 / 2 : ℝ) := fun h ↦ by
    have h0 := congrFun h 0
    simp at h0
  exact vecMul_pow_ne_of_ne hstat hunit hne t

/-- Explicit evaluation of `spectralProj` at the unique non-trivial eigenvalue $1 / 2$ of
`flipChainFinTwo` applied to the point mass at $0$, via `spectralProj_eq_smul_of_unique`. -/
theorem spectralProj_flipChainFinTwo_half :
    spectralProj isStochasticMatrix_flipChainFinTwo isReversibleMeasure_flipChainFinTwo
        (fun _ ↦ by norm_num) (1 / 2) (Pi.single (0 : Fin 2) (1 : ℝ)) =
      fun i : Fin 2 ↦ if i = 0 then 1 / 2 else -1 / 2 := by
  set π : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hrank : Module.finrank ℝ (meanZeroSubmodule (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) = 1 := by
    have h := finrank_meanZeroSubmodule isProbDist_unifFinTwo_rev
    rw [Fintype.card_fin] at h
    exact Nat.succ_injective h
  have hex : ∃ j, meanZeroEigenvalues isStochasticMatrix_flipChainFinTwo
      isReversibleMeasure_flipChainFinTwo (fun _ ↦ by norm_num) j = 1 / 2 := by
    have hcp := charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues
      isStochasticMatrix_flipChainFinTwo isReversibleMeasure_flipChainFinTwo
      isProbDist_unifFinTwo_rev (fun _ ↦ by norm_num)
    have hroot : flipChainFinTwo.charpoly.IsRoot (1 / 2 : ℝ) := by
      rw [charpoly_flipChainFinTwo]
      simp
    rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
      prod_eq_zero_iff] at hroot
    rcases hroot with h1 | ⟨j, _, hj⟩
    · norm_num at h1
    · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hj
      exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  obtain ⟨j₀, hj₀⟩ := hex
  have huniq : ∃! j, meanZeroEigenvalues isStochasticMatrix_flipChainFinTwo
      isReversibleMeasure_flipChainFinTwo (fun _ ↦ by norm_num) j = 1 / 2 :=
    ⟨j₀, hj₀, fun j _ ↦ Fin.ext
      ((Nat.lt_one_iff.mp (j.isLt.trans_eq hrank)).trans
        (Nat.lt_one_iff.mp (j₀.isLt.trans_eq hrank)).symm)⟩
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hw : w ᵥ* flipChainFinTwo = (1 / 2 : ℝ) • w := by
    ext j
    fin_cases j <;> norm_num [w, vecMul, dotProduct, Fin.sum_univ_two, flipChainFinTwo_apply]
  have hw0 : w ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [w] at h0
  have hw1 : w ⬝ᵥ (fun _ ↦ 1) = 0 := by
    norm_num [w, dotProduct, Fin.sum_univ_two]
  have hsp := spectralProj_eq_smul_of_unique isStochasticMatrix_flipChainFinTwo
    isReversibleMeasure_flipChainFinTwo isProbDist_unifFinTwo_rev (fun _ ↦ by norm_num)
    huniq hw hw0 hw1 (Pi.single (0 : Fin 2) (1 : ℝ))
  rw [hsp]
  ext i
  fin_cases i <;>
    norm_num [w, π, dotProduct, Fin.sum_univ_two, Pi.single_apply, smul_eq_mul]

/-- Aperiodic reversible 3-state lazy birth-death chain on `Fin 3` with stationary distribution
$(1 / 4, 1 / 2, 1 / 4)$ and strictly positive spectrum $\{1, 3 / 4, 1 / 2\}$. -/
noncomputable def birthDeathFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j : Fin 3 ↦
    if i = j then 3 / 4
    else if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then 1 / 4
    else if i = 1 ∧ (j = 0 ∨ j = 2) then 1 / 8
    else 0

lemma birthDeathFinThree_def :
    birthDeathFinThree = of fun i j : Fin 3 ↦
      if i = j then 3 / 4
      else if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then 1 / 4
      else if i = 1 ∧ (j = 0 ∨ j = 2) then 1 / 8
      else 0 := rfl

@[simp, grind =]
lemma birthDeathFinThree_apply (i j : Fin 3) :
    birthDeathFinThree i j =
      if i = j then 3 / 4
      else if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then 1 / 4
      else if i = 1 ∧ (j = 0 ∨ j = 2) then 1 / 8
      else 0 := rfl

/-- Non-uniform stationary probability distribution $(1 / 4, 1 / 2, 1 / 4)$ for
`birthDeathFinThree`. -/
noncomputable def birthDeathPiFinThree (i : Fin 3) : ℝ := if i = 1 then 1 / 2 else 1 / 4

lemma birthDeathPiFinThree_def :
    birthDeathPiFinThree = fun i : Fin 3 ↦ if i = 1 then 1 / 2 else 1 / 4 := rfl

@[simp, grind =]
lemma birthDeathPiFinThree_apply (i : Fin 3) :
    birthDeathPiFinThree i = if i = 1 then 1 / 2 else 1 / 4 := rfl

/-- `birthDeathPiFinThree` is a probability distribution on `Fin 3`. -/
lemma isProbDist_birthDeathPiFinThree : IsProbDist birthDeathPiFinThree :=
  ⟨fun i ↦ by fin_cases i <;> norm_num [birthDeathPiFinThree_apply],
    by norm_num [Fin.sum_univ_three, birthDeathPiFinThree_apply]⟩

/-- `birthDeathFinThree` is a row-stochastic matrix on `Fin 3`. -/
lemma isStochasticMatrix_birthDeathFinThree : IsStochasticMatrix birthDeathFinThree :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [birthDeathFinThree_apply],
    fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_three, birthDeathFinThree_apply]⟩

/-- `birthDeathFinThree` is reversible with respect to `birthDeathPiFinThree`. -/
lemma isReversibleMeasure_birthDeathFinThree :
    IsReversibleMeasure birthDeathFinThree birthDeathPiFinThree := fun i j ↦ by
  fin_cases i <;> fin_cases j <;>
    norm_num [birthDeathFinThree_apply, birthDeathPiFinThree_apply]

/-- `birthDeathFinThree` is irreducible on `Fin 3` (with strictly positive square). -/
lemma isIrreducible_birthDeathFinThree : birthDeathFinThree.IsIrreducible := by
  rw [isIrreducible_iff_exists_pow_pos isStochasticMatrix_birthDeathFinThree.nonneg]
  intro i j
  refine ⟨2, by omega, ?_⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_three, birthDeathFinThree_apply]

/-- Characteristic polynomial factorization for `birthDeathFinThree`:
$p(X) = (X - 1)(X - 3/4)(X - 1/2)$. -/
lemma charpoly_birthDeathFinThree :
    birthDeathFinThree.charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) *
        (Polynomial.X - Polynomial.C (3 / 4 : ℝ)) *
        (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) := by
  open Polynomial in
  have h00 : birthDeathFinThree 0 0 = 3 / 4 := by norm_num
  have h01 : birthDeathFinThree 0 1 = 1 / 4 := by norm_num
  have h02 : birthDeathFinThree 0 2 = 0 := by norm_num
  have h10 : birthDeathFinThree 1 0 = 1 / 8 := by norm_num
  have h11 : birthDeathFinThree 1 1 = 3 / 4 := by norm_num
  have h12 : birthDeathFinThree 1 2 = 1 / 8 := by norm_num
  have h20 : birthDeathFinThree 2 0 = 0 := by norm_num
  have h21 : birthDeathFinThree 2 1 = 1 / 4 := by norm_num
  have h22 : birthDeathFinThree 2 2 = 3 / 4 := by norm_num
  rw [charpoly, det_fin_three]
  simp only [charmatrix_apply, h00, h01, h02, h10, h11, h12, h20, h21, h22, diagonal_apply_eq,
    diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1),
    zero_sub, map_zero, map_one, sub_zero, mul_zero, zero_mul, add_zero,
    neg_mul, mul_neg, neg_neg]
  have hC_mul (a b : ℝ) : C a * C b = C (a * b) := (map_mul C a b).symm
  have hC_pow (a : ℝ) (n : ℕ) : C a ^ n = C (a ^ n) := (map_pow C a n).symm
  have hC_add (a b : ℝ) : C a + C b = C (a + b) := (map_add C a b).symm
  have hC_sub (a b : ℝ) : C a - C b = C (a - b) := (map_sub C a b).symm
  have hC_two : (2 : ℝ[X]) = C (2 : ℝ) := (C_ofNat 2).symm
  have hC_three : (3 : ℝ[X]) = C (3 : ℝ) := (C_ofNat 3).symm
  have hC_one : (1 : ℝ[X]) = C (1 : ℝ) := (map_one C).symm
  ring_nf
  simp only [hC_two, hC_three, mul_assoc, hC_pow, hC_mul]
  have ha : C ((3 / 4 : ℝ) ^ 2 * 3) - C (1 / 8 * (1 / 4 * 2 : ℝ)) = C (13 / 8 : ℝ) := by
    rw [hC_sub]; norm_num
  have hb : C (3 / 4 * (1 / 8 * (1 / 4 * 2 : ℝ))) - C ((3 / 4 : ℝ) ^ 3) = -C (3 / 8 : ℝ) := by
    rw [hC_sub, ← map_neg]; norm_num
  have hc : C (3 / 4 * 3 : ℝ) = C (9 / 4 : ℝ) := by norm_num
  have hd : (1 : ℝ[X]) + C (3 / 4 : ℝ) + C (1 / 2 : ℝ) = C (9 / 4 : ℝ) := by
    rw [hC_one, hC_add, hC_add]; norm_num
  have he : C (3 / 4 : ℝ) + C (3 / 4 * (1 / 2 : ℝ)) + C (1 / 2 : ℝ) = C (13 / 8 : ℝ) := by
    rw [hC_add, hC_add]; norm_num
  have hf : C (3 / 4 * (1 / 2 : ℝ)) = C (3 / 8 : ℝ) := by norm_num
  linear_combination X * (ha - he) - X ^ 2 * (hc - hd) + hb + hf

/-- The real spectrum of `birthDeathFinThree` is $\{1, 3 / 4, 1 / 2\}$, hence strictly positive. -/
theorem pos_of_mem_spectrum_birthDeathFinThree :
    ∀ r ∈ spectrum ℝ birthDeathFinThree, 0 < r := by
  intro r hr
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_birthDeathFinThree] at hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
  rcases hr with (rfl | rfl) | rfl <;> norm_num

/-- Positive `Fin 3` witness: `birthDeathFinThree` is aperiodic. -/
theorem isAperiodic_birthDeathFinThree : birthDeathFinThree.IsAperiodic :=
  isAperiodic_of_isIrreducible_of_isReversible_of_spectrum_pos
    isStochasticMatrix_birthDeathFinThree isIrreducible_birthDeathFinThree
    isReversibleMeasure_birthDeathFinThree isProbDist_birthDeathPiFinThree
    pos_of_mem_spectrum_birthDeathFinThree

/-- Positive `Fin 3` witness: `birthDeathFinThree` is primitive. -/
theorem isPrimitive_birthDeathFinThree : birthDeathFinThree.IsPrimitive :=
  isPrimitive_of_isIrreducible_of_isReversible_of_spectrum_pos
    isStochasticMatrix_birthDeathFinThree isIrreducible_birthDeathFinThree
    isReversibleMeasure_birthDeathFinThree isProbDist_birthDeathPiFinThree
    pos_of_mem_spectrum_birthDeathFinThree

/-- Positive `Fin 3` witness: started at state `0`, `birthDeathFinThree` never hits its
non-uniform stationary law `(1 / 4, 1 / 2, 1 / 4)` in finite time. -/
theorem birthDeathFinThree_dirac_pow_ne_pi (t : ℕ) :
    Pi.single (0 : Fin 3) (1 : ℝ) ᵥ* birthDeathFinThree ^ t ≠ birthDeathPiFinThree := by
  have hstat := isReversibleMeasure_birthDeathFinThree.isStationaryMeasure
    isStochasticMatrix_birthDeathFinThree
  have hunit := isUnit_of_spectrum_pos pos_of_mem_spectrum_birthDeathFinThree
  have hne : Pi.single (0 : Fin 3) (1 : ℝ) ≠ birthDeathPiFinThree := fun h ↦ by
    have h0 := congrFun h 0
    simp [birthDeathPiFinThree_apply] at h0
  exact vecMul_pow_ne_of_ne hstat hunit hne t

/-- Negative witness on `Fin 2`: the period-2 swap matrix has $-1 \in \mathrm{spectrum}\ \mathbb{R}$
and fails the positive-spectrum hypothesis (as well as aperiodicity). -/
theorem neg_one_mem_spectrum_swapMatrixFinTwo :
    (-1 : ℝ) ∈ spectrum ℝ swapMatrixFinTwo := by
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr
    ⟨fun i : Fin 2 ↦ if i = 0 then 1 else -1, fun h ↦ ?_, ?_⟩
  · have h0 := congrFun h 0
    norm_num at h0
  · ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two, swapMatrixFinTwo_apply]

/-- Sharpness witness for `matrixPeriod_dvd_two_of_isReversible`: `matrixPeriod swapMatrixFinTwo =
2`. -/
theorem matrixPeriod_swapMatrixFinTwo : matrixPeriod swapMatrixFinTwo = 2 := by
  have hdvd := matrixPeriod_dvd_two_of_isIrreducible_of_isReversible
    isStochasticMatrix_swapMatrixFinTwo isIrreducible_swapMatrixFinTwo
    isReversibleMeasure_swapMatrixFinTwo isProbDist_unifFinTwo_rev
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exfalso
    exact not_isAperiodic_swapMatrixFinTwo
      ((isAperiodic_iff_matrixPeriod_eq_one isIrreducible_swapMatrixFinTwo).mpr h1)
  · exact h2

/-- Negative witness showing strict positivity `0 < r` on `spectrum ℝ P` cannot be relaxed to
`0 ≤ r` in `isUnit_of_spectrum_pos` or `vecMul_pow_ne_of_ne`: `swapMatrixFinTwo.lazyChain` is
primitive and reversible with nonnegative spectrum, yet $0 \in \mathrm{spectrum}\ \mathbb{R}$, it is
not a unit, and it hits equilibrium in one step. -/
theorem zero_mem_spectrum_lazyChain_swapMatrixFinTwo :
    (0 : ℝ) ∈ spectrum ℝ swapMatrixFinTwo.lazyChain ∧
      ¬ IsUnit swapMatrixFinTwo.lazyChain ∧
      Pi.single (0 : Fin 2) (1 : ℝ) ᵥ* swapMatrixFinTwo.lazyChain ^ 1 = fun _ ↦ (1 / 2 : ℝ) := by
  have h0 : (0 : ℝ) ∈ spectrum ℝ swapMatrixFinTwo.lazyChain := by
    refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨fun i : Fin 2 ↦ if i = 0 then 1 else -1, fun h ↦ ?_, ?_⟩
    · have h0 := congrFun h 0
      norm_num at h0
    · ext i
      fin_cases i <;>
        norm_num [mulVec, dotProduct, Fin.sum_univ_two, lazyChain_apply, swapMatrixFinTwo_apply]
  have hnu : ¬ IsUnit swapMatrixFinTwo.lazyChain := by
    rw [spectrum.mem_iff, map_zero, zero_sub] at h0
    exact fun hunit ↦ h0 (by simpa using hunit.neg)
  have hhit :
      Pi.single (0 : Fin 2) (1 : ℝ) ᵥ* swapMatrixFinTwo.lazyChain ^ 1 = fun _ ↦ (1 / 2 : ℝ) := by
    ext j
    fin_cases j <;>
      norm_num [pow_one, vecMul, dotProduct, Fin.sum_univ_two, lazyChain_apply,
        swapMatrixFinTwo_apply]
  exact ⟨h0, hnu, hhit⟩

end Witnesses

end Matrix
