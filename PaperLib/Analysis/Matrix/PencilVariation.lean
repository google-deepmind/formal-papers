/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Directional Eigenvalue Variation for Hermitian Matrix Pencils and Residual Bounds

This module establishes spectral perturbation and residual bounds for Hermitian matrices over an
arbitrary `RCLike` scalar field `𝕜` acting on `EuclideanSpace 𝕜 n`:

1. **First Hadamard variation, simple-eigenvalue differentiability, and unconditional Dini
   variation for Hermitian pencils**: after proving the smooth Hellmann–Feynman formula over
   `[RCLike 𝕜]`, we prove that at any simple sorted eigenvalue `λ_m(t₀)` of `H₀ + (t : 𝕜) • F` the
   function `t ↦ (hH₀.add_real_smul hF t).eigenvalues₀ m` is differentiable with derivative
   `RCLike.re ⟪x, F.toEuclideanLin x⟫_𝕜` (without assuming differentiability or continuity of
   eigenvectors a priori), deduce continuity of `t ↦ RCLike.re ⟪x t, F.toEuclideanLin (x t)⟫_𝕜` and
   exact `[0, 1]` integral variation on simple intervals, and establish Nakatsukasa's unconditional
   one-sided Dini directional slope and fencing bounds across eigenvalue crossings.
2. **Hermitian resolvent, Krylov–Bogoliubov, Kato–Temple, and Parlett residual bounds**:
   eigenbasis residual expansions yield `δ * ‖y‖ ≤ ‖((μ : 𝕜) • 1 - B).toEuclideanLin y‖`, the
   Krylov–Bogoliubov–Weinstein inclusion bound, `(θ - α) * (β - θ) ≤ ‖A x - θ • x‖ ^ 2`, and
   Parlett's quadratic bound `|θ - λ_i| ≤ ‖A x - θ • x‖ ^ 2 / δ`, together with `Fin 2` witnesses.

## Main declarations

- **Hadamard & simple-eigenvalue variation over `[RCLike 𝕜]`**: `Matrix.IsHermitian.add_real_smul`,
  `Matrix.hasDerivAt_eigenpair_eq_rclike`, `Matrix.hadamard_first_variation_rclike_scalar`,
  `Matrix.hadamard_first_variation_rclike`, `Matrix.hadamard_first_variation_linear_rclike`,
  `Matrix.eigenpair_sub_eq_integral_of_hasDerivAt`,
  `Matrix.abs_eigenpair_sub_le_integral_of_hasDerivAt`,
  `Matrix.IsHermitian.hasDerivAt_pencil_eigenvalues₀_of_simple`,
  `Matrix.IsHermitian.continuousOn_re_inner_pencil_of_simple`,
  `Matrix.IsHermitian.eigenvalues₀_pencil_one_sub_zero_eq_integral_of_simple`,
  `Matrix.IsHermitian.abs_eigenvalues₀_pencil_one_sub_zero_le_integral_of_simple`.
- **Unconditional Dini pencil variation**: `Matrix.IsHermitian.abs_eigenvalues₀_pencil_sub_le`,
  `Matrix.IsHermitian.lipschitzWith_pencil_eigenvalues₀`,
  `Matrix.IsHermitian.continuous_pencil_eigenvalues₀`,
  `Matrix.IsHermitian.add_real_smul_zero_eigenvalues₀`,
  `Matrix.IsHermitian.add_real_smul_one_eigenvalues₀`,
  `Matrix.IsHermitian.exists_unit_eigenvector_liminf_right_slope_eigenvalues₀_le`,
  `Matrix.IsHermitian.exists_unit_eigenvector_liminf_right_slope_neg_eigenvalues₀_le`,
  `Matrix.IsHermitian.abs_eigenvalues₀_pencil_sub_le_of_hasDerivWithinAt`,
  `Matrix.IsHermitian.abs_eigenvalues₀_pencil_one_sub_zero_le_of_integral`,
  `Matrix.IsHermitian.abs_eigenvalues₀_pencil_one_sub_zero_le_of_linear_bound`.
- **Hermitian residual bounds**: `Matrix.IsHermitian.mul_norm_le_norm_sub_smul_toEuclideanLin`,
  `Matrix.IsHermitian.mul_norm_le_norm_toEuclideanLin_sub_smul`,
  `Matrix.IsHermitian.exists_eigenvalues_abs_sub_le_norm_residual`,
  `Matrix.IsHermitian.kato_temple_product_le_norm_residual_sq`,
  `Matrix.IsHermitian.abs_rayleigh_sub_eigenvalues_le_sq_div_gap`.
- **`Fin 2` crossing & tightness witnesses**: `Matrix.pencil_crossing_eigenvalues₀_finTwo`,
  `Matrix.not_differentiableAt_pencil_crossing_finTwo`,
  `Matrix.kato_temple_parlett_tightness_finTwo`.

## References

* Irina-Beatrice Haas, Yuji Nakatsukasa, *Sharp error bounds for approximate eigenvalues and
  singular values from subspace methods*, arXiv:2506.01207 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### First Hadamard Variation over `[RCLike 𝕜]` -/

section PencilHermitian

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- For Hermitian matrices `H₀` and `F` over `[RCLike 𝕜]`, the real affine pencil
`H₀ + (t : 𝕜) • F` is Hermitian for every `t : ℝ`. -/
theorem IsHermitian.add_real_smul {H₀ F : Matrix n n 𝕜} (hH₀ : H₀.IsHermitian)
    (hF : F.IsHermitian) (t : ℝ) : (H₀ + (t : 𝕜) • F).IsHermitian := by
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, hH₀.eq, hF.eq, RCLike.star_def,
    RCLike.conj_ofReal]

private lemma hasDerivAt_pencil_entry (H₀ F : Matrix n n 𝕜) (t₀ : ℝ) (i j : n) :
    HasDerivAt (fun t : ℝ ↦ (H₀ + (t : 𝕜) • F) i j) (F i j) t₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : 𝕜)) 1 t₀ := by
    simpa using (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt t₀ (hasDerivAt_id t₀)
  have h2 : HasDerivAt (fun t : ℝ ↦ (t : 𝕜) * F i j) (F i j) t₀ := by
    simpa only [one_mul] using h1.mul_const (F i j)
  exact (h2.const_add (H₀ i j)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    dsimp only; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul])

end PencilHermitian

section HadamardVariationRCLike

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma hasDerivAt_toEuclideanLin_apply_rclike {A : ℝ → Matrix n n 𝕜} {A' : Matrix n n 𝕜}
    {u : ℝ → EuclideanSpace 𝕜 n} {u' : EuclideanSpace 𝕜 n} {t₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) (hu : HasDerivAt u u' t₀) :
    HasDerivAt (fun t ↦ (A t).toEuclideanLin (u t))
      (A'.toEuclideanLin (u t₀) + (A t₀).toEuclideanLin u') t₀ := by
  let e : EuclideanSpace 𝕜 n ≃L[ℝ] (n → 𝕜) :=
    (WithLp.linearEquiv 2 ℝ (n → 𝕜)).toContinuousLinearEquiv
  have hu_coord : ∀ j : n, HasDerivAt (fun t ↦ u t j) (u' j) t₀ := fun j ↦
    hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hu) j
  have hpi : HasDerivAt (fun t ↦ ((A t).toEuclideanLin (u t)).ofLp)
      (A'.toEuclideanLin (u t₀) + (A t₀).toEuclideanLin u').ofLp t₀ := by
    rw [hasDerivAt_pi]; intro k
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ (hA k j).mul (hu_coord j)) using 1
    · rfl
    · rw [Finset.sum_add_distrib]; rfl
  exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hpi

/-- Differentiating `(A t).toEuclideanLin (u t) = (lam t : 𝕜) • (u t)` at `t₀` over `[RCLike 𝕜]`
yields `A'.toEuclideanLin (u t₀) + (A t₀).toEuclideanLin u' =
(lam' : 𝕜) • u t₀ + (lam t₀ : 𝕜) • u'`. -/
theorem hasDerivAt_eigenpair_eq_rclike {A : ℝ → Matrix n n 𝕜} {A' : Matrix n n 𝕜}
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace 𝕜 n} {t₀ lam' : ℝ} {u' : EuclideanSpace 𝕜 n}
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = (lam t : 𝕜) • (u t))
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀)
    (hlam : HasDerivAt lam lam' t₀) (hu : HasDerivAt u u' t₀) :
    A'.toEuclideanLin (u t₀) + (A t₀).toEuclideanLin u' =
      (lam' : 𝕜) • (u t₀) + (lam t₀ : 𝕜) • u' := by
  have hrhs : HasDerivAt (fun t : ℝ ↦ (lam t : 𝕜) • u t)
      ((lam' : 𝕜) • u t₀ + (lam t₀ : 𝕜) • u') t₀ := by
    have hfun : (fun t : ℝ ↦ (lam t : 𝕜) • u t) = (fun t : ℝ ↦ lam t • u t) :=
      funext fun t ↦ (RCLike.real_smul_eq_coe_smul (K := 𝕜) (lam t) (u t)).symm
    have hval : (lam' : 𝕜) • u t₀ + (lam t₀ : 𝕜) • u' = lam t₀ • u' + lam' • u t₀ := by
      rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜),
        ← RCLike.real_smul_eq_coe_smul (K := 𝕜), add_comm]
    rw [hfun, hval]; exact hlam.smul hu
  exact (hasDerivAt_toEuclideanLin_apply_rclike hA hu).unique (hrhs.congr_of_eventuallyEq heig)

/-- **First Hadamard Variation (scalar form over `𝕜`)**: when `A t₀` is Hermitian and `‖u t₀‖ = 1`,
`(lam' : 𝕜) = ⟪u t₀, A'.toEuclideanLin (u t₀)⟫_𝕜`. -/
theorem hadamard_first_variation_rclike_scalar {A : ℝ → Matrix n n 𝕜} {A' : Matrix n n 𝕜}
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace 𝕜 n} {t₀ lam' : ℝ} {u' : EuclideanSpace 𝕜 n}
    (hHerm : (A t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = (lam t : 𝕜) • (u t))
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀)
    (hlam : HasDerivAt lam lam' t₀) (hu : HasDerivAt u u' t₀) (hnorm : ‖u t₀‖ = 1) :
    (lam' : 𝕜) = ⟪u t₀, A'.toEuclideanLin (u t₀)⟫_𝕜 := by
  have hdiff := congrArg (fun w ↦ ⟪u t₀, w⟫_𝕜) (hasDerivAt_eigenpair_eq_rclike heig hA hlam hu)
  simp only [inner_add_right, inner_smul_right] at hdiff
  have hsymm : ⟪u t₀, (A t₀).toEuclideanLin u'⟫_𝕜 = (lam t₀ : 𝕜) * ⟪u t₀, u'⟫_𝕜 := by
    rw [← (isSymmetric_toEuclideanLin_iff.mpr hHerm) (u t₀) u', heig.self_of_nhds,
      inner_smul_left, RCLike.conj_ofReal]
  have hunit : ⟪u t₀, u t₀⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
  rw [hsymm, hunit, mul_one] at hdiff; linear_combination -hdiff

/-- **First Hadamard Variation (Hellmann–Feynman theorem over `[RCLike 𝕜]`)**: when `A t₀` is
Hermitian and `‖u t₀‖ = 1`, `lam' = RCLike.re ⟪u t₀, A'.toEuclideanLin (u t₀)⟫_𝕜`. -/
theorem hadamard_first_variation_rclike {A : ℝ → Matrix n n 𝕜} {A' : Matrix n n 𝕜}
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace 𝕜 n} {t₀ lam' : ℝ} {u' : EuclideanSpace 𝕜 n}
    (hHerm : (A t₀).IsHermitian)
    (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (u t) = (lam t : 𝕜) • (u t))
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀)
    (hlam : HasDerivAt lam lam' t₀) (hu : HasDerivAt u u' t₀) (hnorm : ‖u t₀‖ = 1) :
    lam' = RCLike.re ⟪u t₀, A'.toEuclideanLin (u t₀)⟫_𝕜 := by
  simpa using congrArg RCLike.re
    (hadamard_first_variation_rclike_scalar hHerm heig hA hlam hu hnorm)

/-- First Hadamard variation for a linear Hermitian pencil `t ↦ H₀ + (t : 𝕜) • F`. -/
theorem hadamard_first_variation_linear_rclike {H₀ F : Matrix n n 𝕜}
    {lam : ℝ → ℝ} {u : ℝ → EuclideanSpace 𝕜 n} {t₀ lam' : ℝ} {u' : EuclideanSpace 𝕜 n}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian)
    (heig : ∀ᶠ t : ℝ in 𝓝 t₀, (H₀ + (t : 𝕜) • F).toEuclideanLin (u t) = (lam t : 𝕜) • (u t))
    (hlam : HasDerivAt lam lam' t₀) (hu : HasDerivAt u u' t₀) (hnorm : ‖u t₀‖ = 1) :
    lam' = RCLike.re ⟪u t₀, F.toEuclideanLin (u t₀)⟫_𝕜 :=
  hadamard_first_variation_rclike (hH₀.add_real_smul hF t₀) heig
    (hasDerivAt_pencil_entry H₀ F t₀) hlam hu hnorm

/-- **Integral Hellmann–Feynman identity** on `[0, 1]` for a differentiable unit-norm eigenpair
`(lam, u)` of `H₀ + (t : 𝕜) • F` across `Set.Icc 0 1`. -/
theorem eigenpair_sub_eq_integral_of_hasDerivAt {H₀ F : Matrix n n 𝕜}
    {lam lam' : ℝ → ℝ} {u u' : ℝ → EuclideanSpace 𝕜 n}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian)
    (heig : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (H₀ + (t : 𝕜) • F).toEuclideanLin (u t) = (lam t : 𝕜) • u t)
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t‖ = 1)
    (hlam : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt lam (lam' t) t)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' t) t) :
    lam 1 - lam 0 = ∫ t in (0 : ℝ)..1, RCLike.re ⟪u t, F.toEuclideanLin (u t)⟫_𝕜 := by
  have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
    fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun t : ℝ ↦ RCLike.re ⟪u t, F.toEuclideanLin (u t)⟫_𝕜)
      (Set.Icc 0 1) := RCLike.continuous_re.comp_continuousOn
    (hu_cont.inner (F.toEuclideanLin.continuous_of_finiteDimensional.comp_continuousOn hu_cont))
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht ↦ (hlam t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_)
    (hg_cont.intervalIntegrable_of_Icc zero_le_one)).symm
  have ht_Icc := Set.Ioo_subset_Icc_self ht
  exact (hadamard_first_variation_linear_rclike hH₀ hF
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) heig)
    (hlam t ht_Icc) (hu t ht_Icc) (hnorm t ht_Icc)) ▸ hlam t ht_Icc

/-- **Integral Hellmann–Feynman variation bound** on `[0, 1]` for a differentiable unit-norm
eigenpair `(lam, u)` of `H₀ + (t : 𝕜) • F`. -/
theorem abs_eigenpair_sub_le_integral_of_hasDerivAt {H₀ F : Matrix n n 𝕜}
    {lam lam' : ℝ → ℝ} {u u' : ℝ → EuclideanSpace 𝕜 n}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian)
    (heig : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (H₀ + (t : 𝕜) • F).toEuclideanLin (u t) = (lam t : 𝕜) • u t)
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t‖ = 1)
    (hlam : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt lam (lam' t) t)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' t) t) :
    |lam 1 - lam 0| ≤ ∫ t in (0 : ℝ)..1, |RCLike.re ⟪u t, F.toEuclideanLin (u t)⟫_𝕜| := by
  rw [eigenpair_sub_eq_integral_of_hasDerivAt hH₀ hF heig hnorm hlam hu]
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
    (f := fun t ↦ RCLike.re ⟪u t, F.toEuclideanLin (u t)⟫_𝕜) zero_le_one

end HadamardVariationRCLike

/-! ### Unconditional Dini Directional Slope and Integral Variation of Sorted Eigenvalues -/

section SubspaceHelpers

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

private lemma eq_smul_of_re_inner_eq_of_mem_spanIndices_le {d : ℕ}
    (T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n)
    (b : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 n))
    {μ : Fin d → ℝ} (hb : ∀ j, T (b j) = (μ j : 𝕜) • b j)
    {s : Set (Fin d)} {c : ℝ} (hc : ∀ j ∈ s, μ j ≤ c)
    {u : EuclideanSpace 𝕜 n} (hu_mem : u ∈ b.spanIndices s) (hu_norm : ‖u‖ = 1)
    (hu_ray : RCLike.re ⟪T u, u⟫_𝕜 = c) : T u = (c : 𝕜) • u := by
  have hparseval : ∑ j : Fin d, ‖b.repr u j‖ ^ 2 = 1 := by
    simpa [b.repr_apply_apply, hu_norm] using b.sum_sq_norm_inner_right u
  have hsum_zero : ∑ j : Fin d, (c - μ j) * ‖b.repr u j‖ ^ 2 = 0 := by
    have hray := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis T b hb u
    have hc_sum : c = ∑ j : Fin d, c * ‖b.repr u j‖ ^ 2 := by
      rw [← Finset.mul_sum, hparseval, mul_one]
    have hsub : ∑ j : Fin d, (c - μ j) * ‖b.repr u j‖ ^ 2 =
        (∑ j : Fin d, c * ‖b.repr u j‖ ^ 2) - ∑ j : Fin d, μ j * ‖b.repr u j‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ sub_mul c (μ j) _
    linarith
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ (c - μ j) * ‖b.repr u j‖ ^ 2 := by
    intro j _; by_cases hj : j ∈ s
    · exact mul_nonneg (sub_nonneg.mpr (hc j hj)) (sq_nonneg _)
    · rw [b.repr_eq_zero_of_mem_spanIndices hu_mem hj]; simp
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
  apply b.repr.injective; ext j
  rw [b.repr_apply_of_eigenbasis T hb u j, map_smul, PiLp.smul_apply, smul_eq_mul]
  rcases mul_eq_zero.mp (hterm_zero j (Finset.mem_univ j)) with hcj | hrepr
  · rw [(sub_eq_zero.mp hcj).symm]
  · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hrepr)]

private lemma eq_smul_of_re_inner_eq_of_le_mem_spanIndices {d : ℕ}
    (T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n)
    (b : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 n))
    {μ : Fin d → ℝ} (hb : ∀ j, T (b j) = (μ j : 𝕜) • b j)
    {s : Set (Fin d)} {c : ℝ} (hc : ∀ j ∈ s, c ≤ μ j)
    {u : EuclideanSpace 𝕜 n} (hu_mem : u ∈ b.spanIndices s) (hu_norm : ‖u‖ = 1)
    (hu_ray : RCLike.re ⟪T u, u⟫_𝕜 = c) : T u = (c : 𝕜) • u := by
  have hneg := eq_smul_of_re_inner_eq_of_mem_spanIndices_le (-T) b (μ := fun j ↦ -μ j)
    (fun j ↦ by rw [LinearMap.neg_apply, hb j, RCLike.ofReal_neg, neg_smul]) (c := -c)
    (fun j hj ↦ neg_le_neg (hc j hj)) hu_mem hu_norm
    (by rw [LinearMap.neg_apply, inner_neg_left, map_neg, hu_ray])
  rw [LinearMap.neg_apply, RCLike.ofReal_neg, neg_smul] at hneg; exact neg_inj.mp hneg

private lemma exists_unit_mem_inf_of_finrank_gt (W V : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    (hdim : Fintype.card n < Module.finrank 𝕜 W + Module.finrank 𝕜 V) :
    ∃ z : EuclideanSpace 𝕜 n, ‖z‖ = 1 ∧ z ∈ W ∧ z ∈ V := by
  have hinf : W ⊓ V ≠ ⊥ :=
    Submodule.inf_ne_bot_of_finrank_lt (by rw [finrank_euclideanSpace]; exact hdim)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hwW, hwV⟩ := Submodule.mem_inf.mp hw
  refine ⟨((‖w‖⁻¹ : ℝ) : 𝕜) • w, ?_, W.smul_mem _ hwW, V.smul_mem _ hwV⟩
  rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]

end SubspaceHelpers

section PencilDiniVariation

open scoped Matrix.Norms.L2Operator

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Weyl Perturbation Bound for Sorted Pencil Eigenvalues**: for Hermitian matrices `H₀` and `F`
over `[RCLike 𝕜]`, each decreasingly sorted eigenvalue of `H₀ + (t : 𝕜) • F` satisfies
`|(hH₀.add_real_smul hF t).eigenvalues₀ m - (hH₀.add_real_smul hF s).eigenvalues₀ m| ≤
|t - s| * ‖F‖` in the Euclidean operator norm. -/
theorem IsHermitian.abs_eigenvalues₀_pencil_sub_le {H₀ F : Matrix n n 𝕜}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian) (m : Fin (Fintype.card n)) (t s : ℝ) :
    |(hH₀.add_real_smul hF t).eigenvalues₀ m - (hH₀.add_real_smul hF s).eigenvalues₀ m| ≤
      |t - s| * ‖F‖ := by
  have hsub : (H₀ + (t : 𝕜) • F) - (H₀ + (s : 𝕜) • F) = ((t - s : ℝ) : 𝕜) • F := by
    rw [add_sub_add_left_eq_sub, ← sub_smul, ← RCLike.ofReal_sub]
  refine ((hH₀.add_real_smul hF t).abs_eigenvalues₀_sub_le_norm
    (hH₀.add_real_smul hF s) m).trans_eq ?_
  rw [hsub, norm_smul, RCLike.norm_ofReal]

/-- Each decreasingly sorted eigenvalue `t ↦ (hH₀.add_real_smul hF t).eigenvalues₀ m` of a
Hermitian matrix pencil `H₀ + (t : 𝕜) • F` is globally `‖F‖₊`-Lipschitz on `ℝ` with respect to
the Euclidean operator norm on `F`. -/
theorem IsHermitian.lipschitzWith_pencil_eigenvalues₀ {H₀ F : Matrix n n 𝕜}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian) (m : Fin (Fintype.card n)) :
    LipschitzWith ‖F‖₊ (fun t : ℝ ↦ (hH₀.add_real_smul hF t).eigenvalues₀ m) :=
  LipschitzWith.of_dist_le_mul fun t s ↦ by
    rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, mul_comm]
    exact hH₀.abs_eigenvalues₀_pencil_sub_le hF m t s

/-- Each decreasingly sorted eigenvalue `t ↦ (hH₀.add_real_smul hF t).eigenvalues₀ m` of a
Hermitian matrix pencil `H₀ + (t : 𝕜) • F` depends continuously on `t : ℝ`. -/
theorem IsHermitian.continuous_pencil_eigenvalues₀ {H₀ F : Matrix n n 𝕜}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian) (m : Fin (Fintype.card n)) :
    Continuous (fun t : ℝ ↦ (hH₀.add_real_smul hF t).eigenvalues₀ m) :=
  (hH₀.lipschitzWith_pencil_eigenvalues₀ hF m).continuous

/-- At `t = 0`, the pencil `H₀ + (t : 𝕜) • F` has the same sorted eigenvalues as `H₀`. -/
theorem IsHermitian.add_real_smul_zero_eigenvalues₀ {H₀ F : Matrix n n 𝕜}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian) (m : Fin (Fintype.card n)) :
    (hH₀.add_real_smul hF 0).eigenvalues₀ m = hH₀.eigenvalues₀ m :=
  congrFun (LinearMap.IsSymmetric.eigenvalues_congr (by simp)
    (isSymmetric_toEuclideanLin_iff.mpr (hH₀.add_real_smul hF 0))
    (isSymmetric_toEuclideanLin_iff.mpr hH₀) finrank_euclideanSpace) m

/-- At `t = 1`, the pencil `H₀ + (t : 𝕜) • F` has the same sorted eigenvalues as `H₀ + F`. -/
theorem IsHermitian.add_real_smul_one_eigenvalues₀ {H₀ F : Matrix n n 𝕜}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian) (m : Fin (Fintype.card n)) :
    (hH₀.add_real_smul hF 1).eigenvalues₀ m = (hH₀.add hF).eigenvalues₀ m :=
  congrFun (LinearMap.IsSymmetric.eigenvalues_congr (by simp)
    (isSymmetric_toEuclideanLin_iff.mpr (hH₀.add_real_smul hF 1))
    (isSymmetric_toEuclideanLin_iff.mpr (hH₀.add hF)) finrank_euclideanSpace) m

private lemma eq_smul_eigenvectorBasis_of_simple {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {m : Fin (Fintype.card n)} (hsimple : ∀ j, j ≠ m → hA.eigenvalues₀ j ≠ hA.eigenvalues₀ m)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1)
    (heig : A.toEuclideanLin x = ((hA.eigenvalues₀ m : ℝ) : 𝕜) • x) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ x = α •
      (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace m := by
  let hS := isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  have hb_eig : ∀ j, A.toEuclideanLin (b j) = ((hA.eigenvalues₀ j : ℝ) : 𝕜) • b j := fun j ↦ by
    simpa only [Matrix.IsHermitian.eigenvalues₀] using
      hS.apply_eigenvectorBasis finrank_euclideanSpace j
  have hzero : ∀ j, j ≠ m → b.repr x j = 0 := fun j hj ↦ by
    have h1 := b.repr_apply_of_eigenbasis A.toEuclideanLin hb_eig x j
    rw [heig, map_smul, PiLp.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.mp (show ((hA.eigenvalues₀ m - hA.eigenvalues₀ j : ℝ) : 𝕜) *
        b.repr x j = 0 by push_cast; linear_combination h1)).resolve_left
      (RCLike.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hsimple j hj).symm))
  have hx_eq : x = b.repr x m • b m := by
    conv_lhs => rw [← b.sum_repr x]
    exact Finset.sum_eq_single m (fun j _ hj ↦ by rw [hzero j hj, zero_smul])
      fun hm ↦ (hm (Finset.mem_univ m)).elim
  refine ⟨b.repr x m, ?_, hx_eq⟩
  rw [hx_eq, norm_smul, b.orthonormal.1 m, mul_one] at hx; exact hx

private lemma exists_pos_gap_orthog_of_simple {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {m : Fin (Fintype.card n)} (hsimple : ∀ j, j ≠ m → hA.eigenvalues₀ j ≠ hA.eigenvalues₀ m)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1)
    (heig : A.toEuclideanLin x = ((hA.eigenvalues₀ m : ℝ) : 𝕜) • x) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ w : EuclideanSpace 𝕜 n, ⟪x, w⟫_𝕜 = 0 →
      γ * ‖w‖ ≤ ‖A.toEuclideanLin w - ((hA.eigenvalues₀ m : ℝ) : 𝕜) • w‖ := by
  let hS := isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  obtain ⟨α, hα, hx_eq⟩ := eq_smul_eigenvectorBasis_of_simple hA hsimple hx heig
  have hγ_ex : ∃ γ : ℝ, 0 < γ ∧ ∀ j ≠ m, γ ≤ |hA.eigenvalues₀ j - hA.eigenvalues₀ m| := by
    by_cases hs : (Finset.univ.erase m).Nonempty
    · exact ⟨(Finset.univ.erase m).inf' hs fun j ↦ |hA.eigenvalues₀ j - hA.eigenvalues₀ m|,
        (Finset.lt_inf'_iff hs).mpr fun j hj ↦
          abs_pos.mpr (sub_ne_zero.mpr (hsimple j (Finset.ne_of_mem_erase hj))),
        fun j hj ↦ Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩
    · exact ⟨1, one_pos, fun j hj ↦
        (hs ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).elim⟩
  obtain ⟨γ, hγ_pos, hγ_le⟩ := hγ_ex
  refine ⟨γ, hγ_pos, fun w hxw ↦ le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  have hwm : b.repr w m = 0 := by
    rw [hx_eq, inner_smul_left] at hxw; rw [b.repr_apply_apply]
    exact (mul_eq_zero.mp hxw).resolve_left
      (star_ne_zero.mpr (norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)))
  let S : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n :=
    A.toEuclideanLin - ((hA.eigenvalues₀ m : ℝ) : 𝕜) • LinearMap.id
  have hS_eig : ∀ j, S (b j) = ((hA.eigenvalues₀ j - hA.eigenvalues₀ m : ℝ) : 𝕜) • b j := fun j ↦ by
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [show A.toEuclideanLin (b j) = ((hA.eigenvalues₀ j : ℝ) : 𝕜) • b j by
      simpa only [Matrix.IsHermitian.eigenvalues₀] using
        hS.apply_eigenvectorBasis finrank_euclideanSpace j, ← sub_smul]
    push_cast; rfl
  change (γ * ‖w‖) ^ 2 ≤ ‖S w‖ ^ 2
  rw [mul_pow, ← show ∑ j, ‖b.repr w j‖ ^ 2 = ‖w‖ ^ 2 by
      simpa [b.repr_apply_apply] using b.sum_sq_norm_inner_right w,
    Finset.mul_sum, LinearMap.sq_norm_apply_eq_sum_of_eigenbasis S b hS_eig w]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases eq_or_ne j m with rfl | hj
  · simp [hwm]
  · rw [RCLike.norm_ofReal]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ_pos.le (hγ_le j hj) 2) (sq_nonneg _)

private lemma pencil_simple_orthog_decomp {H₀ F : Matrix n n 𝕜}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian) (m : Fin (Fintype.card n)) (t₀ : ℝ)
    (hsimple : ∀ j, j ≠ m →
      (hH₀.add_real_smul hF t₀).eigenvalues₀ j ≠ (hH₀.add_real_smul hF t₀).eigenvalues₀ m)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1)
    (heig : (H₀ + (t₀ : 𝕜) • F).toEuclideanLin x =
      (((hH₀.add_real_smul hF t₀).eigenvalues₀ m : ℝ) : 𝕜) • x) :
    ∃ (c : ℝ → 𝕜) (w : ℝ → EuclideanSpace 𝕜 n),
      (∀ s, (isSymmetric_toEuclideanLin_iff.mpr (hH₀.add_real_smul hF s)).eigenvectorBasis
          finrank_euclideanSpace m = c s • x + w s) ∧
      (∀ s, ‖c s‖ ^ 2 + ‖w s‖ ^ 2 = 1) ∧ Tendsto w (𝓝 t₀) (𝓝 0) ∧
      ∀ s, (((hH₀.add_real_smul hF s).eigenvalues₀ m -
          (hH₀.add_real_smul hF t₀).eigenvalues₀ m : ℝ) : 𝕜) * c s = ((s - t₀ : ℝ) : 𝕜) *
          (c s * ⟪x, F.toEuclideanLin x⟫_𝕜 + ⟪x, F.toEuclideanLin (w s)⟫_𝕜) := by
  let hH := hH₀.add_real_smul hF; let lam : ℝ → ℝ := fun s ↦ (hH s).eigenvalues₀ m
  let u : ℝ → EuclideanSpace 𝕜 n := fun s ↦
    (isSymmetric_toEuclideanLin_iff.mpr (hH s)).eigenvectorBasis finrank_euclideanSpace m
  let c : ℝ → 𝕜 := fun s ↦ ⟪x, u s⟫_𝕜; let w : ℝ → EuclideanSpace 𝕜 n := fun s ↦ u s - c s • x
  have hu_norm : ∀ s : ℝ, ‖u s‖ = 1 := fun s ↦
    ((isSymmetric_toEuclideanLin_iff.mpr (hH s)).eigenvectorBasis
      finrank_euclideanSpace).orthonormal.1 m
  have hu_eig : ∀ s : ℝ, (H₀ + (s : 𝕜) • F).toEuclideanLin (u s) = (lam s : 𝕜) • u s := fun s ↦ by
    simpa only [lam, Matrix.IsHermitian.eigenvalues₀] using
      (isSymmetric_toEuclideanLin_iff.mpr (hH s)).apply_eigenvectorBasis finrank_euclideanSpace m
  have hxw : ∀ s : ℝ, ⟪x, w s⟫_𝕜 = 0 := fun s ↦ by
    simp [w, c, inner_sub_right, inner_smul_right, hx]
  have hpencil : ∀ (s : ℝ) (y : EuclideanSpace 𝕜 n), (H₀ + (s : 𝕜) • F).toEuclideanLin y =
      (H₀ + (t₀ : 𝕜) • F).toEuclideanLin y + ((s - t₀ : ℝ) : 𝕜) • F.toEuclideanLin y :=
    fun s y ↦ by
      rw [show (s : 𝕜) = (t₀ : 𝕜) + ((s - t₀ : ℝ) : 𝕜) by push_cast; ring, add_smul, ← add_assoc,
        map_add, map_smul]; rfl
  obtain ⟨γ, hγ_pos, hγ_gap⟩ := exists_pos_gap_orthog_of_simple (hH t₀) hsimple hx heig
  let F_clm := F.toEuclideanLin.toContinuousLinearMap
  have hw_bound : ∀ s, ‖w s‖ ≤ γ⁻¹ * (|lam s - lam t₀| + |s - t₀| * ‖F_clm‖) := fun s ↦ by
    have hres : (H₀ + (t₀ : 𝕜) • F).toEuclideanLin (w s) - (lam t₀ : 𝕜) • w s =
        ((lam s - lam t₀ : ℝ) : 𝕜) • u s - ((s - t₀ : ℝ) : 𝕜) • F.toEuclideanLin (u s) := by
      have hstep : (H₀ + (t₀ : 𝕜) • F).toEuclideanLin (u s) +
          ((s - t₀ : ℝ) : 𝕜) • F.toEuclideanLin (u s) = (lam s : 𝕜) • u s :=
        (hpencil s (u s)).symm.trans (hu_eig s)
      have hw_app : (H₀ + (t₀ : 𝕜) • F).toEuclideanLin (w s) =
          (H₀ + (t₀ : 𝕜) • F).toEuclideanLin (u s) - (c s * (lam t₀ : 𝕜)) • x := by
        simp only [w, map_sub, map_smul, heig, smul_smul]; rfl
      rw [hw_app, eq_sub_of_add_eq hstep, show (lam t₀ : 𝕜) • w s = (lam t₀ : 𝕜) • u s -
          (c s * (lam t₀ : 𝕜)) • x by simp only [w, smul_sub, smul_smul, mul_comm],
        sub_sub_sub_cancel_right, sub_right_comm, ← sub_smul, ← RCLike.ofReal_sub]
    have hle := (hγ_gap (w s) (hxw s)).trans (hres.symm ▸ norm_sub_le _ _)
    rw [norm_smul, RCLike.norm_ofReal, hu_norm s, mul_one, norm_smul, RCLike.norm_ofReal] at hle
    have hF_le : ‖F.toEuclideanLin (u s)‖ ≤ ‖F_clm‖ := by
      simpa [F_clm, hu_norm s] using F_clm.le_opNorm (u s)
    exact (le_inv_mul_iff₀ hγ_pos).mpr (hle.trans (by gcongr))
  have hw_lim : Tendsto w (𝓝 t₀) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hw_bound ?_)
    have h1 : Tendsto (fun s ↦ |lam s - lam t₀|) (𝓝 t₀) (𝓝 0) := by
      simpa [lam] using (((hH₀.continuous_pencil_eigenvalues₀ hF m).tendsto t₀).sub
        (tendsto_const_nhds (x := lam t₀))).abs
    have h2 : Tendsto (fun s ↦ |s - t₀|) (𝓝 t₀) (𝓝 0) := by
      simpa using ((continuousAt_id (x := t₀)).tendsto.sub (tendsto_const_nhds (x := t₀))).abs
    simpa using (h1.add (h2.mul_const ‖F_clm‖)).const_mul γ⁻¹
  refine ⟨c, w, fun s ↦ (add_sub_cancel _ _).symm, fun s ↦ ?_, hw_lim, fun s ↦ ?_⟩
  · have hpyth := @norm_add_sq 𝕜 _ _ _ _ (c s • x) (w s)
    rw [add_sub_cancel, hu_norm s, one_pow, norm_smul, hx, mul_one, inner_smul_left, hxw s,
      mul_zero, map_zero, mul_zero, add_zero] at hpyth; exact hpyth.symm
  · have hpair := congrArg (fun v ↦ ⟪x, v⟫_𝕜) (hu_eig s)
    rw [hpencil s (u s), inner_add_right, inner_smul_right, inner_smul_right,
      ← (isSymmetric_toEuclideanLin_iff.mpr (hH t₀)) x (u s), heig, inner_smul_left,
      RCLike.conj_ofReal] at hpair
    have hFu : ⟪x, F.toEuclideanLin (u s)⟫_𝕜 =
        c s * ⟪x, F.toEuclideanLin x⟫_𝕜 + ⟪x, F.toEuclideanLin (w s)⟫_𝕜 := by
      conv_lhs => rw [← add_sub_cancel (c s • x) (u s)]
      rw [map_add, map_smul, inner_add_right, inner_smul_right]
    rw [hFu] at hpair; change ((lam s - lam t₀ : ℝ) : 𝕜) * c s = _
    rw [show ((lam s - lam t₀ : ℝ) : 𝕜) = (lam s : 𝕜) - (lam t₀ : 𝕜) from RCLike.ofReal_sub _ _,
      show ((s - t₀ : ℝ) : 𝕜) = (s : 𝕜) - (t₀ : 𝕜) from RCLike.ofReal_sub _ _]
    have hpair' : (lam t₀ : 𝕜) * c s + ((s : 𝕜) - (t₀ : 𝕜)) *
        (c s * ⟪x, F.toEuclideanLin x⟫_𝕜 + ⟪x, F.toEuclideanLin (w s)⟫_𝕜) = (lam s : 𝕜) * c s := by
      simpa only [RCLike.ofReal_sub] using hpair
    linear_combination -hpair'

/-- **Simple-Eigenvalue Differentiability of Sorted Pencil Eigenvalues**: if the `m`-th sorted
eigenvalue `λ_m(t₀)` of `H₀ + (t₀ : 𝕜) • F` is simple and `x` is any unit eigenvector of
`H₀ + (t₀ : 𝕜) • F` at `λ_m(t₀)`, then `t ↦ (hH₀.add_real_smul hF t).eigenvalues₀ m` has derivative
`RCLike.re ⟪x, F.toEuclideanLin x⟫_𝕜` at `t₀` (without assuming differentiability of eigenvectors).
-/
theorem IsHermitian.hasDerivAt_pencil_eigenvalues₀_of_simple {H₀ F : Matrix n n 𝕜}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian) (m : Fin (Fintype.card n)) (t₀ : ℝ)
    (hsimple : ∀ j : Fin (Fintype.card n), j ≠ m →
      (hH₀.add_real_smul hF t₀).eigenvalues₀ j ≠ (hH₀.add_real_smul hF t₀).eigenvalues₀ m)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1)
    (heig : (H₀ + (t₀ : 𝕜) • F).toEuclideanLin x =
      (((hH₀.add_real_smul hF t₀).eigenvalues₀ m : ℝ) : 𝕜) • x) :
    HasDerivAt (fun t : ℝ ↦ (hH₀.add_real_smul hF t).eigenvalues₀ m)
      (RCLike.re ⟪x, F.toEuclideanLin x⟫_𝕜) t₀ := by
  let lam : ℝ → ℝ := fun s ↦ (hH₀.add_real_smul hF s).eigenvalues₀ m
  obtain ⟨c, w, -, hcw_sq, hw_lim, hpair⟩ :=
    pencil_simple_orthog_decomp hH₀ hF m t₀ hsimple hx heig
  have hc_ev : ∀ᶠ s in 𝓝 t₀, (1 / 2 : ℝ) ≤ ‖c s‖ :=
    (hw_lim.norm.eventually (gt_mem_nhds (show ‖(0 : EuclideanSpace 𝕜 n)‖ < 1 / 2 by simp))).mono
      fun s hs ↦ by nlinarith [hcw_sq s, norm_nonneg (c s), norm_nonneg (w s)]
  let F_clm := F.toEuclideanLin.toContinuousLinearMap
  have herr_lim : Tendsto (fun s ↦ (c s)⁻¹ * ⟪x, F.toEuclideanLin (w s)⟫_𝕜) (𝓝 t₀) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hc_ev.mono fun s hs ↦ ?_)
      (by simpa using hw_lim.norm.const_mul (2 * ‖F_clm‖)))
    rw [norm_mul, norm_inv]
    have h1 : ‖c s‖⁻¹ ≤ 2 := (inv_le_comm₀ (by positivity) (by positivity)).mpr (by linarith)
    have h2 : ‖⟪x, F.toEuclideanLin (w s)⟫_𝕜‖ ≤ ‖F_clm‖ * ‖w s‖ := by
      simpa [F_clm, hx] using (norm_inner_le_norm x (F_clm (w s))).trans
        (mul_le_mul_of_nonneg_left (F_clm.le_opNorm (w s)) (norm_nonneg x))
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hasDerivAt_iff_tendsto_slope]
  refine (by simpa using (tendsto_const_nhds.add (RCLike.continuous_re.continuousAt.tendsto.comp
    herr_lim)).mono_left nhdsWithin_le_nhds :
      Tendsto (fun s ↦ RCLike.re ⟪x, F.toEuclideanLin x⟫_𝕜 +
        RCLike.re ((c s)⁻¹ * ⟪x, F.toEuclideanLin (w s)⟫_𝕜)) (𝓝[≠] t₀)
        (𝓝 (RCLike.re ⟪x, F.toEuclideanLin x⟫_𝕜))).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hc_ev.filter_mono nhdsWithin_le_nhds] with s hs hc_half
  have hs0 : ((s - t₀ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (sub_ne_zero.mpr hs)
  have hc0 : c s ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hquot : ((slope lam t₀ s : ℝ) : 𝕜) =
      ⟪x, F.toEuclideanLin x⟫_𝕜 + (c s)⁻¹ * ⟪x, F.toEuclideanLin (w s)⟫_𝕜 := by
    rw [slope_def_field]; apply mul_right_cancel₀ hc0; apply mul_left_cancel₀ hs0
    calc ((s - t₀ : ℝ) : 𝕜) * ((((lam s - lam t₀) / (s - t₀) : ℝ) : 𝕜) * c s)
        = ((lam s - lam t₀ : ℝ) : 𝕜) * c s := by
          rw [← mul_assoc, ← RCLike.ofReal_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr hs)]
      _ = ((s - t₀ : ℝ) : 𝕜) *
          ((⟪x, F.toEuclideanLin x⟫_𝕜 + (c s)⁻¹ * ⟪x, F.toEuclideanLin (w s)⟫_𝕜) * c s) := by
          rw [← mul_assoc, hpair s]; field_simp [hc0]
  simpa [lam] using (congrArg RCLike.re hquot).symm

/-- **Rayleigh Continuity for Arbitrary Unit Eigenvector Selections at a Simple Eigenvalue**: if
`λ_m(t)` is simple for every `t ∈ Set.Icc a b` and `x t` is any unit eigenvector of
`H₀ + (t : 𝕜) • F` at `λ_m(t)` on `Set.Icc a b` (without assuming continuity of `x`), then
`t ↦ RCLike.re ⟪x t, F.toEuclideanLin (x t)⟫_𝕜` is continuous on `Set.Icc a b`. -/
theorem IsHermitian.continuousOn_re_inner_pencil_of_simple {H₀ F : Matrix n n 𝕜}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian) (m : Fin (Fintype.card n)) {a b : ℝ}
    (hsimple : ∀ t ∈ Set.Icc a b, ∀ j ≠ m,
      (hH₀.add_real_smul hF t).eigenvalues₀ j ≠ (hH₀.add_real_smul hF t).eigenvalues₀ m)
    {x : ℝ → EuclideanSpace 𝕜 n} (hx_norm : ∀ t ∈ Set.Icc a b, ‖x t‖ = 1)
    (heig : ∀ t ∈ Set.Icc a b, (H₀ + (t : 𝕜) • F).toEuclideanLin (x t) =
      (((hH₀.add_real_smul hF t).eigenvalues₀ m : ℝ) : 𝕜) • x t) :
    ContinuousOn (fun t ↦ RCLike.re ⟪x t, F.toEuclideanLin (x t)⟫_𝕜) (Set.Icc a b) := by
  let hH := hH₀.add_real_smul hF
  let u : ℝ → EuclideanSpace 𝕜 n := fun s ↦
    (isSymmetric_toEuclideanLin_iff.mpr (hH s)).eigenvectorBasis finrank_euclideanSpace m
  have hu_norm : ∀ s : ℝ, ‖u s‖ = 1 := fun s ↦
    ((isSymmetric_toEuclideanLin_iff.mpr (hH s)).eigenvectorBasis
      finrank_euclideanSpace).orthonormal.1 m
  have heq_on : Set.EqOn (fun t ↦ RCLike.re ⟪x t, F.toEuclideanLin (x t)⟫_𝕜)
      (fun t ↦ RCLike.re ⟪u t, F.toEuclideanLin (u t)⟫_𝕜) (Set.Icc a b) := fun t ht ↦ by
    obtain ⟨α, hα, hx_eq⟩ := eq_smul_eigenvectorBasis_of_simple (hH t) (hsimple t ht)
      (hx_norm t ht) (heig t ht)
    have hα_mul : star α * α = 1 := by rw [RCLike.star_def, RCLike.conj_mul, hα]; simp
    change RCLike.re ⟪x t, F.toEuclideanLin (x t)⟫_𝕜 = RCLike.re ⟪u t, F.toEuclideanLin (u t)⟫_𝕜
    rw [show x t = α • u t from hx_eq, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      show (starRingEnd 𝕜) α * α = 1 from hα_mul, one_mul]
  refine ContinuousOn.congr (fun t₀ ht₀ ↦ ContinuousAt.continuousWithinAt ?_) heq_on
  have hu0_eig : (H₀ + (t₀ : 𝕜) • F).toEuclideanLin (u t₀) =
      ((hH t₀).eigenvalues₀ m : 𝕜) • u t₀ := by
    simpa only [Matrix.IsHermitian.eigenvalues₀] using
      (isSymmetric_toEuclideanLin_iff.mpr (hH t₀)).apply_eigenvectorBasis finrank_euclideanSpace m
  obtain ⟨c, w, hu_eq, hcw_sq, hw_lim, -⟩ :=
    pencil_simple_orthog_decomp hH₀ hF m t₀ (hsimple t₀ ht₀) (hu_norm t₀) hu0_eig
  let F_clm := F.toEuclideanLin.toContinuousLinearMap
  let M : ℝ := ‖⟪u t₀, F.toEuclideanLin (u t₀)⟫_𝕜‖ + 2 * ‖F_clm‖
  have hdiff_le : ∀ s : ℝ, ‖⟪u s, F.toEuclideanLin (u s)⟫_𝕜 -
      ⟪u t₀, F.toEuclideanLin (u t₀)⟫_𝕜‖ ≤ M * ‖w s‖ := fun s ↦ by
    have hc_le : ‖c s‖ ≤ 1 := by nlinarith [hcw_sq s, sq_nonneg ‖w s‖, norm_nonneg (c s)]
    have hw_le : ‖w s‖ ≤ 1 := by nlinarith [hcw_sq s, sq_nonneg ‖c s‖, norm_nonneg (w s)]
    have hsplit : ⟪u s, F.toEuclideanLin (u s)⟫_𝕜 - ⟪u t₀, F.toEuclideanLin (u t₀)⟫_𝕜 =
        ((-‖w s‖ ^ 2 : ℝ) : 𝕜) * ⟪u t₀, F.toEuclideanLin (u t₀)⟫_𝕜 +
          star (c s) * ⟪u t₀, F.toEuclideanLin (w s)⟫_𝕜 + ⟪w s, F.toEuclideanLin (u s)⟫_𝕜 := by
      have hid : star (c s) * c s - 1 = ((-‖w s‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
          show ‖c s‖ ^ 2 = 1 - ‖w s‖ ^ 2 from eq_sub_of_add_eq (hcw_sq s)]; push_cast; ring
      have hexp1 : ⟪u s, F.toEuclideanLin (u s)⟫_𝕜 =
          ⟪c s • u t₀, F.toEuclideanLin (u s)⟫_𝕜 + ⟪w s, F.toEuclideanLin (u s)⟫_𝕜 := by
        rw [show u s = c s • u t₀ + w s from hu_eq s, inner_add_left]
      have hexp2 : ⟪c s • u t₀, F.toEuclideanLin (u s)⟫_𝕜 =
          (star (c s) * c s) * ⟪u t₀, F.toEuclideanLin (u t₀)⟫_𝕜 +
            star (c s) * ⟪u t₀, F.toEuclideanLin (w s)⟫_𝕜 := by
        have hu_s : u s = c s • u t₀ + w s := hu_eq s; conv_lhs => rw [hu_s]
        rw [map_add, map_smul, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, ← mul_assoc, RCLike.star_def]
      rw [hexp1, hexp2, show (star (c s) * c s) * ⟪u t₀, F.toEuclideanLin (u t₀)⟫_𝕜 +
          star (c s) * ⟪u t₀, F.toEuclideanLin (w s)⟫_𝕜 + ⟪w s, F.toEuclideanLin (u s)⟫_𝕜 -
          ⟪u t₀, F.toEuclideanLin (u t₀)⟫_𝕜 =
        (star (c s) * c s - 1) * ⟪u t₀, F.toEuclideanLin (u t₀)⟫_𝕜 +
          star (c s) * ⟪u t₀, F.toEuclideanLin (w s)⟫_𝕜 + ⟪w s, F.toEuclideanLin (u s)⟫_𝕜 by
        ring, hid]
    have ht1 : ‖((-‖w s‖ ^ 2 : ℝ) : 𝕜) * ⟪u t₀, F.toEuclideanLin (u t₀)⟫_𝕜‖ ≤
        ‖⟪u t₀, F.toEuclideanLin (u t₀)⟫_𝕜‖ * ‖w s‖ := by
      rw [norm_mul, RCLike.norm_ofReal, abs_neg, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (w s)]) (norm_nonneg _)
    have ht2 : ‖star (c s) * ⟪u t₀, F.toEuclideanLin (w s)⟫_𝕜‖ ≤ ‖F_clm‖ * ‖w s‖ := by
      rw [norm_mul, norm_star]
      have h1 : ‖⟪u t₀, F.toEuclideanLin (w s)⟫_𝕜‖ ≤ ‖F_clm‖ * ‖w s‖ := by
        simpa [F_clm, hu_norm t₀] using (norm_inner_le_norm (u t₀) (F_clm (w s))).trans
          (mul_le_mul_of_nonneg_left (F_clm.le_opNorm (w s)) (norm_nonneg _))
      exact (mul_le_mul hc_le h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ht3 : ‖⟪w s, F.toEuclideanLin (u s)⟫_𝕜‖ ≤ ‖F_clm‖ * ‖w s‖ := by
      have hFu : ‖F.toEuclideanLin (u s)‖ ≤ ‖F_clm‖ := by
        simpa [F_clm, hu_norm s] using F_clm.le_opNorm (u s)
      exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hFu
        (norm_nonneg _))).trans_eq (mul_comm _ _)
    rw [hsplit]
    calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖⟪u t₀, F.toEuclideanLin (u t₀)⟫_𝕜‖ * ‖w s‖ + ‖F_clm‖ * ‖w s‖) + ‖F_clm‖ * ‖w s‖ :=
          add_le_add (add_le_add ht1 ht2) ht3
      _ = M * ‖w s‖ := by simp only [M]; ring
  exact RCLike.continuous_re.continuousAt.tendsto.comp <| tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_le (by simpa using hw_lim.norm.const_mul M)

/-- **Simple-Eigenvalue Integral Hellmann–Feynman Identity on `[0, 1]`**: if `λ_m(t)` is simple for
all `t ∈ [0, 1]` and `x t` is any unit eigenvector of `H₀ + (t : 𝕜) • F` at `λ_m(t)` on `[0, 1]`
(without assuming differentiability or continuity of `x` a priori), then
`(hH₀.add hF).eigenvalues₀ m - hH₀.eigenvalues₀ m = ∫ t in 0..1, re ⟪x t, F (x t)⟫_𝕜`. -/
theorem IsHermitian.eigenvalues₀_pencil_one_sub_zero_eq_integral_of_simple {H₀ F : Matrix n n 𝕜}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian) (m : Fin (Fintype.card n))
    (hsimple : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ≠ m,
      (hH₀.add_real_smul hF t).eigenvalues₀ j ≠ (hH₀.add_real_smul hF t).eigenvalues₀ m)
    {x : ℝ → EuclideanSpace 𝕜 n} (hx_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t‖ = 1)
    (heig : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H₀ + (t : 𝕜) • F).toEuclideanLin (x t) =
      (((hH₀.add_real_smul hF t).eigenvalues₀ m : ℝ) : 𝕜) • x t) :
    (hH₀.add hF).eigenvalues₀ m - hH₀.eigenvalues₀ m =
      ∫ t in (0 : ℝ)..1, RCLike.re ⟪x t, F.toEuclideanLin (x t)⟫_𝕜 := by
  rw [← hH₀.add_real_smul_one_eigenvalues₀ hF m, ← hH₀.add_real_smul_zero_eigenvalues₀ hF m]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hH₀.continuous_pencil_eigenvalues₀ hF m).continuousOn
    (fun t ht ↦ hH₀.hasDerivAt_pencil_eigenvalues₀_of_simple hF m t
      (hsimple t (Set.Ioo_subset_Icc_self ht)) (hx_norm t (Set.Ioo_subset_Icc_self ht))
      (heig t (Set.Ioo_subset_Icc_self ht)))
    ((hH₀.continuousOn_re_inner_pencil_of_simple hF m hsimple hx_norm
      heig).intervalIntegrable_of_Icc zero_le_one)).symm

/-- **Simple-Eigenvalue Integral Variation Bound on `[0, 1]`**: if `λ_m(t)` is simple for all
`t ∈ [0, 1]` and `x t` is any unit eigenvector of `H₀ + (t : 𝕜) • F` at `λ_m(t)` on `[0, 1]`, then
`|(hH₀.add hF).eigenvalues₀ m - hH₀.eigenvalues₀ m| ≤ ∫ t in 0..1, |re ⟪x t, F (x t)⟫_𝕜|`. -/
theorem IsHermitian.abs_eigenvalues₀_pencil_one_sub_zero_le_integral_of_simple
    {H₀ F : Matrix n n 𝕜} (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian) (m : Fin (Fintype.card n))
    (hsimple : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ≠ m,
      (hH₀.add_real_smul hF t).eigenvalues₀ j ≠ (hH₀.add_real_smul hF t).eigenvalues₀ m)
    {x : ℝ → EuclideanSpace 𝕜 n} (hx_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t‖ = 1)
    (heig : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H₀ + (t : 𝕜) • F).toEuclideanLin (x t) =
      (((hH₀.add_real_smul hF t).eigenvalues₀ m : ℝ) : 𝕜) • x t) :
    |(hH₀.add hF).eigenvalues₀ m - hH₀.eigenvalues₀ m| ≤
      ∫ t in (0 : ℝ)..1, |RCLike.re ⟪x t, F.toEuclideanLin (x t)⟫_𝕜| := by
  rw [hH₀.eigenvalues₀_pencil_one_sub_zero_eq_integral_of_simple hF m hsimple hx_norm heig]
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
    (f := fun t ↦ RCLike.re ⟪x t, F.toEuclideanLin (x t)⟫_𝕜) zero_le_one

private lemma re_inner_pencil_step (H₀ : Matrix n n 𝕜) {F : Matrix n n 𝕜} (hF : F.IsHermitian)
    (t δ : ℝ) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪(H₀ + ((t + δ : ℝ) : 𝕜) • F).toEuclideanLin x, x⟫_𝕜 =
      RCLike.re ⟪(H₀ + (t : 𝕜) • F).toEuclideanLin x, x⟫_𝕜 +
        δ * RCLike.re ⟪x, F.toEuclideanLin x⟫_𝕜 := by
  have hlin : (H₀ + ((t + δ : ℝ) : 𝕜) • F).toEuclideanLin x =
      (H₀ + (t : 𝕜) • F).toEuclideanLin x + (δ : 𝕜) • F.toEuclideanLin x := by
    rw [RCLike.ofReal_add, add_smul, ← add_assoc, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
  rw [hlin, inner_add_left, map_add, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
    (isSymmetric_toEuclideanLin_iff.mpr hF) x x]

private lemma extract_unit_subseq_pencil_rayleigh {H₀ F : Matrix n n 𝕜}
    (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian) (m : Fin (Fintype.card n)) (t : ℝ)
    (V : Submodule 𝕜 (EuclideanSpace 𝕜 n)) {z : ℕ → EuclideanSpace 𝕜 n}
    (hz_norm : ∀ k, ‖z k‖ = 1) (hz_V : ∀ k, z k ∈ V) :
    ∃ u : EuclideanSpace 𝕜 n, ‖u‖ = 1 ∧ u ∈ V ∧
      ∃ φ : ℕ → ℕ,
        Tendsto (fun k ↦ t + ((φ k : ℝ) + 1)⁻¹) atTop (𝓝[>] t) ∧
        Tendsto (fun k ↦ RCLike.re ⟪z (φ k), F.toEuclideanLin (z (φ k))⟫_𝕜)
          atTop (𝓝 (RCLike.re ⟪u, F.toEuclideanLin u⟫_𝕜)) ∧
        Tendsto (fun k ↦ (hH₀.add_real_smul hF (t + ((φ k : ℝ) + 1)⁻¹)).eigenvalues₀ m)
          atTop (𝓝 ((hH₀.add_real_smul hF t).eigenvalues₀ m)) ∧
        Tendsto (fun k ↦ RCLike.re
            ⟪(H₀ + ((t + ((φ k : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • F).toEuclideanLin (z (φ k)), z (φ k)⟫_𝕜)
          atTop (𝓝 (RCLike.re ⟪(H₀ + (t : 𝕜) • F).toEuclideanLin u, u⟫_𝕜)) := by
  have hK : IsCompact (Metric.sphere (0 : EuclideanSpace 𝕜 n) 1 ∩ (V : Set (EuclideanSpace 𝕜 n))) :=
    (isCompact_sphere 0 1).inter_right V.isClosed_of_finiteDimensional
  obtain ⟨u, ⟨hu_sph, hu_V⟩, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq fun k ↦
    ⟨mem_sphere_zero_iff_norm.mpr (hz_norm k), hz_V k⟩
  have hF_c : Continuous F.toEuclideanLin := F.toEuclideanLin.continuous_of_finiteDimensional
  have hT_c : Continuous (H₀ + (t : 𝕜) • F).toEuclideanLin :=
    (H₀ + (t : 𝕜) • F).toEuclideanLin.continuous_of_finiteDimensional
  have hray_F : Tendsto (fun k ↦ RCLike.re ⟪z (φ k), F.toEuclideanLin (z (φ k))⟫_𝕜)
      atTop (𝓝 (RCLike.re ⟪u, F.toEuclideanLin u⟫_𝕜)) :=
    RCLike.continuous_re.continuousAt.tendsto.comp
      (hφ_lim.inner (hF_c.continuousAt.tendsto.comp hφ_lim))
  have hray_t : Tendsto
      (fun k ↦ RCLike.re ⟪(H₀ + (t : 𝕜) • F).toEuclideanLin (z (φ k)), z (φ k)⟫_𝕜)
      atTop (𝓝 (RCLike.re ⟪(H₀ + (t : 𝕜) • F).toEuclideanLin u, u⟫_𝕜)) :=
    RCLike.continuous_re.continuousAt.tendsto.comp
      ((hT_c.continuousAt.tendsto.comp hφ_lim).inner hφ_lim)
  have hδ0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hδφ : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := hδ0.comp hφ_mono.tendsto_atTop
  have hhφ : Tendsto (fun k : ℕ ↦ t + ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add hδφ
  have hstep_lim : Tendsto (fun k ↦ RCLike.re
      ⟪(H₀ + ((t + ((φ k : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • F).toEuclideanLin (z (φ k)), z (φ k)⟫_𝕜)
      atTop (𝓝 (RCLike.re ⟪(H₀ + (t : 𝕜) • F).toEuclideanLin u, u⟫_𝕜)) := by
    simp_rw [re_inner_pencil_step H₀ hF t _ _]; simpa using hray_t.add (hδφ.mul hray_F)
  exact ⟨u, mem_sphere_zero_iff_norm.mp hu_sph, hu_V, φ,
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhφ
      (Eventually.of_forall fun k ↦ by simp only [Set.mem_Ioi, lt_add_iff_pos_right]; positivity),
    hray_F, ((hH₀.continuous_pencil_eigenvalues₀ hF m).tendsto t).comp hhφ, hstep_lim⟩

/-- **Unconditional Right-Hand Dini Directional Slope Upper Bound (Nakatsukasa)**: at every `t : ℝ`
there exists a unit eigenvector `u` of `H₀ + (t : 𝕜) • F` at eigenvalue `λ_m(t)` whose Rayleigh
quotient `RCLike.re ⟪u, F.toEuclideanLin u⟫_𝕜` bounds the right-hand `liminf` slope of `λ_m`. -/
theorem IsHermitian.exists_unit_eigenvector_liminf_right_slope_eigenvalues₀_le
    {H₀ F : Matrix n n 𝕜} (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian)
    (m : Fin (Fintype.card n)) (t : ℝ) :
    ∃ u : EuclideanSpace 𝕜 n, ‖u‖ = 1 ∧
      (H₀ + (t : 𝕜) • F).toEuclideanLin u =
        (((hH₀.add_real_smul hF t).eigenvalues₀ m : ℝ) : 𝕜) • u ∧
      ∀ r : ℝ, RCLike.re ⟪u, F.toEuclideanLin u⟫_𝕜 < r →
        ∃ᶠ z in 𝓝[>] t,
          slope (fun s ↦ (hH₀.add_real_smul hF s).eigenvalues₀ m) t z < r := by
  classical
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  let hH := hH₀.add_real_smul hF
  let hT : ∀ s : ℝ, (H₀ + (s : 𝕜) • F).toEuclideanLin.IsSymmetric :=
    fun s ↦ isSymmetric_toEuclideanLin_iff.mpr (hH s)
  let b_t := (hT t).eigenvectorBasis hn; let V_minus := b_t.spanIndices ↑(Finset.Ici m)
  have hVdim : Module.finrank 𝕜 V_minus = Fintype.card n - (m : ℕ) := by
    rw [b_t.finrank_spanIndices, Fin.card_Ici]
  have hex : ∀ k : ℕ, ∃ z : EuclideanSpace 𝕜 n, ‖z‖ = 1 ∧ z ∈ V_minus ∧
      (hH (t + ((k : ℝ) + 1)⁻¹)).eigenvalues₀ m ≤
        RCLike.re ⟪(H₀ + ((t + ((k : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • F).toEuclideanLin z, z⟫_𝕜 := fun k ↦ by
    obtain ⟨W_k, hWk_dim, hWk_low⟩ :=
      (hT (t + ((k : ℝ) + 1)⁻¹)).exists_submodule_forall_unit_eigenvalue_le_re_inner hn m
    obtain ⟨z, hz_norm, hz_Wk, hz_Vm⟩ :=
      exists_unit_mem_inf_of_finrank_gt W_k V_minus (by have := m.isLt; omega)
    exact ⟨z, hz_norm, hz_Vm, hWk_low z hz_Wk hz_norm⟩
  choose z hz_norm hz_Vm hz_low using hex
  have hVm_le : ∀ {x : EuclideanSpace 𝕜 n}, x ∈ V_minus → ‖x‖ = 1 →
      RCLike.re ⟪(H₀ + (t : 𝕜) • F).toEuclideanLin x, x⟫_𝕜 ≤ (hH t).eigenvalues₀ m :=
    fun hx hnx ↦ by
      simpa [Matrix.IsHermitian.eigenvalues₀, hnx] using
        (hT t).re_inner_apply_self_le_of_mem_spanIndices hn
          (fun _ hik ↦ (hT t).eigenvalues_antitone hn (by simpa using hik)) hx
  have hslope : ∀ k : ℕ, slope (fun s ↦ (hH s).eigenvalues₀ m) t (t + ((k : ℝ) + 1)⁻¹) ≤
      RCLike.re ⟪z k, F.toEuclideanLin (z k)⟫_𝕜 := fun k ↦ by
    have hδ_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hstep := re_inner_pencil_step H₀ hF t (((k : ℝ) + 1)⁻¹) (z k)
    have hz_up := hVm_le (hz_Vm k) (hz_norm k); have hlow_k := hz_low k
    rw [slope_def_field, show t + ((k : ℝ) + 1)⁻¹ - t = ((k : ℝ) + 1)⁻¹ by ring, div_le_iff₀ hδ_pos]
    linarith
  obtain ⟨u, hu_norm, hu_Vm, φ, hhφ_within, hray_F, heig_lim, hstep_lim⟩ :=
    extract_unit_subseq_pencil_rayleigh hH₀ hF m t V_minus hz_norm hz_Vm
  have hu_ray : RCLike.re ⟪(H₀ + (t : 𝕜) • F).toEuclideanLin u, u⟫_𝕜 = (hH t).eigenvalues₀ m :=
    le_antisymm (hVm_le hu_Vm hu_norm)
      (le_of_tendsto_of_tendsto heig_lim hstep_lim (Eventually.of_forall fun k ↦ hz_low (φ k)))
  refine ⟨u, hu_norm, eq_smul_of_re_inner_eq_of_mem_spanIndices_le _ b_t
    ((hT t).apply_eigenvectorBasis hn)
    (fun _ hik ↦ (hT t).eigenvalues_antitone hn (by simpa using hik)) hu_Vm hu_norm hu_ray,
    fun r hr ↦ hhφ_within.frequently ((hray_F.eventually (gt_mem_nhds hr)).mono
      fun k hk ↦ (hslope (φ k)).trans_lt hk).frequently⟩

/-- **Dual Unconditional Right-Hand Dini Directional Slope Bound**: at every `t : ℝ` there exists a
unit eigenvector `u` of `H₀ + (t : 𝕜) • F` at `λ_m(t)` such that `-re ⟪u, F.toEuclideanLin u⟫_𝕜`
bounds the right-hand `liminf` slope of `s ↦ -(hH₀.add_real_smul hF s).eigenvalues₀ m`. -/
theorem IsHermitian.exists_unit_eigenvector_liminf_right_slope_neg_eigenvalues₀_le
    {H₀ F : Matrix n n 𝕜} (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian)
    (m : Fin (Fintype.card n)) (t : ℝ) :
    ∃ u : EuclideanSpace 𝕜 n, ‖u‖ = 1 ∧
      (H₀ + (t : 𝕜) • F).toEuclideanLin u =
        (((hH₀.add_real_smul hF t).eigenvalues₀ m : ℝ) : 𝕜) • u ∧
      ∀ r : ℝ, -RCLike.re ⟪u, F.toEuclideanLin u⟫_𝕜 < r →
        ∃ᶠ z in 𝓝[>] t,
          slope (fun s ↦ -(hH₀.add_real_smul hF s).eigenvalues₀ m) t z < r := by
  classical
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  let hH := hH₀.add_real_smul hF
  let hT : ∀ s : ℝ, (H₀ + (s : 𝕜) • F).toEuclideanLin.IsSymmetric :=
    fun s ↦ isSymmetric_toEuclideanLin_iff.mpr (hH s)
  let b_t := (hT t).eigenvectorBasis hn; let V_plus := b_t.spanIndices ↑(Finset.Iic m)
  have hVdim : Module.finrank 𝕜 V_plus = (m : ℕ) + 1 := by
    rw [b_t.finrank_spanIndices, Fin.card_Iic]
  have hex : ∀ k : ℕ, ∃ z : EuclideanSpace 𝕜 n, ‖z‖ = 1 ∧ z ∈ V_plus ∧
      RCLike.re ⟪(H₀ + ((t + ((k : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • F).toEuclideanLin z, z⟫_𝕜 ≤
        (hH (t + ((k : ℝ) + 1)⁻¹)).eigenvalues₀ m := fun k ↦ by
    let W'_k := ((hT (t + ((k : ℝ) + 1)⁻¹)).eigenvectorBasis hn).spanIndices ↑(Finset.Ici m)
    have hWk_dim : Module.finrank 𝕜 W'_k = Fintype.card n - (m : ℕ) := by
      rw [OrthonormalBasis.finrank_spanIndices, Fin.card_Ici]
    obtain ⟨z, hz_norm, hz_Wk, hz_Vp⟩ :=
      exists_unit_mem_inf_of_finrank_gt W'_k V_plus (by have := m.isLt; omega)
    refine ⟨z, hz_norm, hz_Vp, ?_⟩
    calc RCLike.re ⟪(H₀ + ((t + ((k : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • F).toEuclideanLin z, z⟫_𝕜
        ≤ (hT (t + ((k : ℝ) + 1)⁻¹)).eigenvalues hn m * ‖z‖ ^ 2 :=
          (hT (t + ((k : ℝ) + 1)⁻¹)).re_inner_apply_self_le_of_mem_spanIndices hn
            (fun _ hik ↦ (hT (t + ((k : ℝ) + 1)⁻¹)).eigenvalues_antitone hn
              (by simpa using hik)) hz_Wk
      _ = (hH (t + ((k : ℝ) + 1)⁻¹)).eigenvalues₀ m := by
          simp [Matrix.IsHermitian.eigenvalues₀, hz_norm]
  choose z hz_norm hz_Vp hz_up using hex
  have hVp_ge : ∀ {x : EuclideanSpace 𝕜 n}, x ∈ V_plus → ‖x‖ = 1 →
      (hH t).eigenvalues₀ m ≤ RCLike.re ⟪(H₀ + (t : 𝕜) • F).toEuclideanLin x, x⟫_𝕜 :=
    fun hx hnx ↦ by
      simpa [Matrix.IsHermitian.eigenvalues₀, hnx] using
        (hT t).le_re_inner_apply_self_of_mem_spanIndices hn
          (fun _ hik ↦ (hT t).eigenvalues_antitone hn (by simpa using hik)) hx
  have hslope : ∀ k : ℕ, slope (fun s ↦ -(hH s).eigenvalues₀ m) t (t + ((k : ℝ) + 1)⁻¹) ≤
      -RCLike.re ⟪z k, F.toEuclideanLin (z k)⟫_𝕜 := fun k ↦ by
    have hδ_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hstep := re_inner_pencil_step H₀ hF t (((k : ℝ) + 1)⁻¹) (z k)
    have hz_low := hVp_ge (hz_Vp k) (hz_norm k); have hup_k := hz_up k
    rw [slope_def_field, show t + ((k : ℝ) + 1)⁻¹ - t = ((k : ℝ) + 1)⁻¹ by ring, div_le_iff₀ hδ_pos]
    linarith
  obtain ⟨u, hu_norm, hu_Vp, φ, hhφ_within, hray_F, heig_lim, hstep_lim⟩ :=
    extract_unit_subseq_pencil_rayleigh hH₀ hF m t V_plus hz_norm hz_Vp
  have hu_ray : RCLike.re ⟪(H₀ + (t : 𝕜) • F).toEuclideanLin u, u⟫_𝕜 = (hH t).eigenvalues₀ m :=
    le_antisymm
      (le_of_tendsto_of_tendsto hstep_lim heig_lim (Eventually.of_forall fun k ↦ hz_up (φ k)))
      (hVp_ge hu_Vp hu_norm)
  refine ⟨u, hu_norm, eq_smul_of_re_inner_eq_of_le_mem_spanIndices _ b_t
    ((hT t).apply_eigenvectorBasis hn)
    (fun _ hik ↦ (hT t).eigenvalues_antitone hn (by simpa using hik)) hu_Vp hu_norm hu_ray,
    fun r hr ↦ hhφ_within.frequently (((hray_F.neg).eventually (gt_mem_nhds hr)).mono
      fun k hk ↦ (hslope (φ k)).trans_lt hk).frequently⟩

/-- **Unconditional Dini Fencing Bound for Sorted Pencil Eigenvalues**: if `a ≤ b`, `B` is
continuous on `[a, b]` with `B a = 0` and right derivative `B' t` on `[a, b)`, and every unit
eigenvector `u` of `H₀ + (t : 𝕜) • F` at `λ_m(t)` satisfies `|re ⟪u, F u⟫_𝕜| ≤ B' t` for
`t ∈ [a, b)`, then `|λ_m(b) - λ_m(a)| ≤ B b`. -/
theorem IsHermitian.abs_eigenvalues₀_pencil_sub_le_of_hasDerivWithinAt
    {H₀ F : Matrix n n 𝕜} (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian)
    (m : Fin (Fintype.card n)) {a b : ℝ} (hab : a ≤ b) {B B' : ℝ → ℝ}
    (hB_cont : ContinuousOn B (Set.Icc a b)) (hBa : B a = 0)
    (hB_deriv : ∀ t ∈ Set.Ico a b, HasDerivWithinAt B (B' t) (Set.Ici t) t)
    (hbound : ∀ t ∈ Set.Ico a b, ∀ u : EuclideanSpace 𝕜 n, ‖u‖ = 1 →
      (H₀ + (t : 𝕜) • F).toEuclideanLin u =
        (((hH₀.add_real_smul hF t).eigenvalues₀ m : ℝ) : 𝕜) • u →
      |RCLike.re ⟪u, F.toEuclideanLin u⟫_𝕜| ≤ B' t) :
    |(hH₀.add_real_smul hF b).eigenvalues₀ m -
      (hH₀.add_real_smul hF a).eigenvalues₀ m| ≤ B b := by
  let lam : ℝ → ℝ := fun s ↦ (hH₀.add_real_smul hF s).eigenvalues₀ m
  have hlam_cont : Continuous lam := hH₀.continuous_pencil_eigenvalues₀ hF m
  have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
  have hupper : lam b - lam a ≤ B b := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary
      (f := fun s ↦ lam s - lam a) (hlam_cont.continuousOn.sub continuousOn_const)
      (by simp [hBa]) hB_cont hB_deriv (fun t ht r hr ↦ ?_) hb_mem
    obtain ⟨u, hu_norm, hu_eig, hu_slope⟩ :=
      hH₀.exists_unit_eigenvector_liminf_right_slope_eigenvalues₀_le hF m t
    refine (hu_slope r (((le_abs_self _).trans (hbound t ht u hu_norm hu_eig)).trans_lt hr)).mono
      fun z hz ↦ ?_
    rwa [show slope (fun s ↦ lam s - lam a) t z = slope lam t z by
      simp only [slope_def_field]; ring]
  have hlower : lam a - lam b ≤ B b := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary
      (f := fun s ↦ lam a - lam s) (continuousOn_const.sub hlam_cont.continuousOn)
      (by simp [hBa]) hB_cont hB_deriv (fun t ht r hr ↦ ?_) hb_mem
    obtain ⟨u, hu_norm, hu_eig, hu_slope⟩ :=
      hH₀.exists_unit_eigenvector_liminf_right_slope_neg_eigenvalues₀_le hF m t
    refine (hu_slope r (((neg_le_abs _).trans (hbound t ht u hu_norm hu_eig)).trans_lt hr)).mono
      fun z hz ↦ ?_
    rwa [show slope (fun s ↦ lam a - lam s) t z = slope (fun s ↦ -lam s) t z by
      simp only [slope_def_field]; ring]
  exact abs_sub_le_iff.mpr ⟨hupper, hlower⟩

/-- **Unconditional Integral Variation Bound on `[0, 1]`**: if `g` is continuous on `[0, 1]` and
`|RCLike.re ⟪u, F.toEuclideanLin u⟫_𝕜| ≤ g t` for every `t ∈ [0, 1)` and every unit eigenvector `u`
of `H₀ + (t : 𝕜) • F` at `λ_m(t)`, then
`|(hH₀.add hF).eigenvalues₀ m - hH₀.eigenvalues₀ m| ≤ ∫ t in (0 : ℝ)..1, g t`. -/
theorem IsHermitian.abs_eigenvalues₀_pencil_one_sub_zero_le_of_integral
    {H₀ F : Matrix n n 𝕜} (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian)
    (m : Fin (Fintype.card n)) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ u : EuclideanSpace 𝕜 n, ‖u‖ = 1 →
      (H₀ + (t : 𝕜) • F).toEuclideanLin u =
        (((hH₀.add_real_smul hF t).eigenvalues₀ m : ℝ) : 𝕜) • u →
      |RCLike.re ⟪u, F.toEuclideanLin u⟫_𝕜| ≤ g t) :
    |(hH₀.add hF).eigenvalues₀ m - hH₀.eigenvalues₀ m| ≤ ∫ t in (0 : ℝ)..1, g t := by
  let g_ext : ℝ → ℝ := fun s ↦ g (max 0 (min 1 s))
  have hg_ext_cont : Continuous g_ext :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_ext_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, g_ext s = g s := fun s hs ↦ by
    simp only [g_ext, min_eq_right hs.2, max_eq_right hs.1]
  let B : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, g_ext s
  have hB_deriv_all : ∀ t : ℝ, HasDerivAt B (g_ext t) t := fun t ↦
    (intervalIntegral.integral_hasStrictDerivAt_right (hg_ext_cont.intervalIntegrable _ _)
      hg_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg_ext_cont.continuousAt).hasDerivAt
  have hmain := hH₀.abs_eigenvalues₀_pencil_sub_le_of_hasDerivWithinAt hF m zero_le_one
    (Differentiable.continuous fun t ↦ (hB_deriv_all t).differentiableAt).continuousOn
    intervalIntegral.integral_same
    (fun t ht ↦ hg_ext_eq t ⟨ht.1, ht.2.le⟩ ▸ (hB_deriv_all t).hasDerivWithinAt) hbound
  dsimp only [B] at hmain
  rw [hH₀.add_real_smul_one_eigenvalues₀ hF m, hH₀.add_real_smul_zero_eigenvalues₀ hF m,
    intervalIntegral.integral_congr fun s hs ↦
      hg_ext_eq s (by rwa [Set.uIcc_of_le zero_le_one] at hs)] at hmain
  exact hmain

/-- **Unconditional Linear-in-`t` Rayleigh Bound on `[0, 1]`**: if every unit eigenvector `u` of
`H₀ + (t : 𝕜) • F` at `λ_m(t)` satisfies `|RCLike.re ⟪u, F.toEuclideanLin u⟫_𝕜| ≤ 2 * C * t` on
`Set.Ico 0 1`, then `|(hH₀.add hF).eigenvalues₀ m - hH₀.eigenvalues₀ m| ≤ C`. -/
theorem IsHermitian.abs_eigenvalues₀_pencil_one_sub_zero_le_of_linear_bound
    {H₀ F : Matrix n n 𝕜} (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian)
    (m : Fin (Fintype.card n)) {C : ℝ}
    (hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ u : EuclideanSpace 𝕜 n, ‖u‖ = 1 →
      (H₀ + (t : 𝕜) • F).toEuclideanLin u =
        (((hH₀.add_real_smul hF t).eigenvalues₀ m : ℝ) : 𝕜) • u →
      |RCLike.re ⟪u, F.toEuclideanLin u⟫_𝕜| ≤ 2 * C * t) :
    |(hH₀.add hF).eigenvalues₀ m - hH₀.eigenvalues₀ m| ≤ C := by
  have hB_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ C * s ^ 2) (2 * C * t) (Set.Ici t) t := fun t _ ↦ by
    convert ((hasDerivAt_pow 2 t).const_mul C).hasDerivWithinAt using 1; ring
  simpa using hH₀.abs_eigenvalues₀_pencil_sub_le_of_hasDerivWithinAt hF m zero_le_one
    (continuous_const.mul (continuous_pow 2)).continuousOn (by simp) hB_deriv hbound

end PencilDiniVariation

/-! ### Hermitian Resolvent, Krylov–Bogoliubov, and Kato–Temple / Parlett Residual Bounds -/

section HermitianResidualBounds

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma sum_eigenvectorBasis_repr_sq {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (y : EuclideanSpace 𝕜 n) : ∑ j : n, ‖hA.eigenvectorBasis.repr y j‖ ^ 2 = ‖y‖ ^ 2 := by
  simpa [hA.eigenvectorBasis.repr_apply_apply] using hA.eigenvectorBasis.sum_sq_norm_inner_right y

private lemma norm_toEuclideanLin_sub_smul_sq_eq_sum {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (μ : ℝ) (y : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin y - (μ : 𝕜) • y‖ ^ 2 =
      ∑ j : n, (μ - hA.eigenvalues j) ^ 2 * ‖hA.eigenvectorBasis.repr y j‖ ^ 2 := by
  let b := hA.eigenvectorBasis
  let S : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n := A.toEuclideanLin - (μ : 𝕜) • LinearMap.id
  have hS_eig : ∀ j : n, S (b j) = ((hA.eigenvalues j - μ : ℝ) : 𝕜) • b j := fun j ↦ by
    simp only [S, b, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hA.toEuclideanLin_eigenvectorBasis, ← sub_smul]; push_cast; rfl
  change ‖S y‖ ^ 2 = _; rw [← sum_eigenvectorBasis_repr_sq hA (S y)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [b.repr_apply_of_eigenbasis S hS_eig y j, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]; ring

private lemma re_inner_toEuclideanLin_eq_sum {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (y : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜 =
      ∑ j : n, hA.eigenvalues j * ‖hA.eigenvectorBasis.repr y j‖ ^ 2 := by
  let b := hA.eigenvectorBasis
  have hinner : ⟪y, A.toEuclideanLin y⟫_𝕜 =
      ((∑ j : n, hA.eigenvalues j * ‖b.repr y j‖ ^ 2 : ℝ) : 𝕜) := by
    conv_lhs => rw [← b.sum_repr y]
    rw [hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis]; push_cast; rfl
  rw [hinner, RCLike.ofReal_re]

/-- **Hermitian Spectral-Gap Lower Bound**: if `∀ j, δ ≤ |μ - hB.eigenvalues j|`, then
`δ * ‖y‖ ≤ ‖B.toEuclideanLin y - (μ : 𝕜) • y‖` for every `y : EuclideanSpace 𝕜 n`. -/
theorem IsHermitian.mul_norm_le_norm_toEuclideanLin_sub_smul {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) {μ δ : ℝ} (hgap : ∀ j : n, δ ≤ |μ - hB.eigenvalues j|)
    (y : EuclideanSpace 𝕜 n) : δ * ‖y‖ ≤ ‖B.toEuclideanLin y - (μ : 𝕜) • y‖ := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ (norm_nonneg y)).trans (norm_nonneg _)
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, ← sum_eigenvectorBasis_repr_sq hB y, Finset.mul_sum,
      norm_toEuclideanLin_sub_smul_sq_eq_sum hB μ y]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (μ - hB.eigenvalues j)]; exact pow_le_pow_left₀ hδ.le (hgap j) 2

/-- **Hermitian Resolvent Lower Bound**: if `∀ j, δ ≤ |μ - hB.eigenvalues j|`, then
`δ * ‖y‖ ≤ ‖((μ : 𝕜) • (1 : Matrix n n 𝕜) - B).toEuclideanLin y‖` for all `y`. -/
theorem IsHermitian.mul_norm_le_norm_sub_smul_toEuclideanLin {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) {μ δ : ℝ} (hgap : ∀ j : n, δ ≤ |μ - hB.eigenvalues j|)
    (y : EuclideanSpace 𝕜 n) : δ * ‖y‖ ≤ ‖((μ : 𝕜) • (1 : Matrix n n 𝕜) - B).toEuclideanLin y‖ := by
  have hone : (1 : Matrix n n 𝕜).toEuclideanLin y = y := by ext k; simp
  rw [show ((μ : 𝕜) • (1 : Matrix n n 𝕜) - B).toEuclideanLin y =
      -(B.toEuclideanLin y - (μ : 𝕜) • y) by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hone, neg_sub], norm_neg]
  exact hB.mul_norm_le_norm_toEuclideanLin_sub_smul hgap y

/-- **Krylov–Bogoliubov–Weinstein Bound**: for any Hermitian matrix `A` on `[Nonempty n]`, `θ : ℝ`,
and unit `x : EuclideanSpace 𝕜 n`, some eigenvalue `hA.eigenvalues j` lies within
`‖A.toEuclideanLin x - (θ : 𝕜) • x‖` of `θ`. -/
theorem IsHermitian.exists_eigenvalues_abs_sub_le_norm_residual [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (θ : ℝ) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    ∃ j : n, |θ - hA.eigenvalues j| ≤ ‖A.toEuclideanLin x - (θ : 𝕜) • x‖ := by
  obtain ⟨j₀, -, hj₀⟩ :=
    Finset.exists_min_image Finset.univ (fun j : n ↦ |θ - hA.eigenvalues j|) Finset.univ_nonempty
  exact ⟨j₀, by simpa [hx] using
    hA.mul_norm_le_norm_toEuclideanLin_sub_smul (fun j ↦ hj₀ j (Finset.mem_univ j)) x⟩

/-- **Kato–Temple Residual Product Inequality**: for `hA : A.IsHermitian`, unit `x` with Rayleigh
quotient `θ = RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜`, and `∀ j, 0 ≤ (λ_j - α) * (λ_j - β)`, one has
`(θ - α) * (β - θ) ≤ ‖A.toEuclideanLin x - (θ : 𝕜) • x‖ ^ 2`. -/
theorem IsHermitian.kato_temple_product_le_norm_residual_sq {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1)
    {θ : ℝ} (hθ : θ = RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜) {α β : ℝ}
    (hgap : ∀ j : n, 0 ≤ (hA.eigenvalues j - α) * (hA.eigenvalues j - β)) :
    (θ - α) * (β - θ) ≤ ‖A.toEuclideanLin x - (θ : 𝕜) • x‖ ^ 2 := by
  let w : n → ℝ := fun j ↦ ‖hA.eigenvectorBasis.repr x j‖ ^ 2
  have hw_sum : ∑ j : n, w j = 1 := by rw [sum_eigenvectorBasis_repr_sq hA x, hx, one_pow]
  have hlin : ∑ j : n, (hA.eigenvalues j - θ) * w j = 0 := by
    have hsplit : ∑ j : n, (hA.eigenvalues j - θ) * w j =
        (∑ j : n, hA.eigenvalues j * w j) - θ * ∑ j : n, w j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ sub_mul _ _ _
    rw [hsplit, hθ, re_inner_toEuclideanLin_eq_sum hA x, hw_sum, mul_one, sub_self]
  have hid : ‖A.toEuclideanLin x - (θ : 𝕜) • x‖ ^ 2 - (θ - α) * (β - θ) =
      ∑ j : n, (hA.eigenvalues j - α) * (hA.eigenvalues j - β) * w j := by
    rw [norm_toEuclideanLin_sub_smul_sq_eq_sum hA θ x, show (θ - α) * (β - θ) =
      ∑ j : n, (θ - α) * (β - θ) * w j by rw [← Finset.mul_sum, hw_sum, mul_one],
      ← Finset.sum_sub_distrib]
    calc ∑ j : n, ((θ - hA.eigenvalues j) ^ 2 * w j - (θ - α) * (β - θ) * w j)
        = (∑ j : n, ((θ - hA.eigenvalues j) ^ 2 * w j - (θ - α) * (β - θ) * w j)) +
            (2 * θ - α - β) * ∑ j : n, (hA.eigenvalues j - θ) * w j := by rw [hlin]; ring
      _ = ∑ j : n, (hA.eigenvalues j - α) * (hA.eigenvalues j - β) * w j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hnonneg : 0 ≤ ∑ j : n, (hA.eigenvalues j - α) * (hA.eigenvalues j - β) * w j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hgap j) (sq_nonneg _)
  linarith

/-- **Parlett's Quadratic Rayleigh-Quotient Residual Bound**: if `hA.eigenvalues i` is closest to
`θ = RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜` (`‖x‖ = 1`) and `∀ j ≠ i, δ ≤ |θ - hA.eigenvalues j|`
with `0 < δ`, then `|θ - hA.eigenvalues i| ≤ ‖A.toEuclideanLin x - (θ : 𝕜) • x‖ ^ 2 / δ`. -/
theorem IsHermitian.abs_rayleigh_sub_eigenvalues_le_sq_div_gap {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1)
    {θ : ℝ} (hθ : θ = RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜)
    {i : n} (hi : ∀ j : n, |θ - hA.eigenvalues i| ≤ |θ - hA.eigenvalues j|)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ j : n, j ≠ i → δ ≤ |θ - hA.eigenvalues j|) :
    |θ - hA.eigenvalues i| ≤ ‖A.toEuclideanLin x - (θ : 𝕜) • x‖ ^ 2 / δ := by
  rw [le_div_iff₀ hδ]
  rcases le_or_gt δ |θ - hA.eigenvalues i| with hfar | hnear
  · have hlin := hA.mul_norm_le_norm_toEuclideanLin_sub_smul hi x; rw [hx, mul_one] at hlin
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hlin 2, abs_nonneg (θ - hA.eigenvalues i)]
  · rcases le_or_gt (hA.eigenvalues i) θ with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hnear ⊢
      have hkt := hA.kato_temple_product_le_norm_residual_sq hx hθ
        (α := hA.eigenvalues i) (β := θ + δ) fun j ↦ by
          rcases eq_or_ne j i with rfl | hji
          · simp
          · rcases le_abs.mp (hgap j hji) with h | h <;> nlinarith
      simpa using hkt
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt.le)] at hnear ⊢
      have hkt := hA.kato_temple_product_le_norm_residual_sq hx hθ
        (α := θ - δ) (β := hA.eigenvalues i) fun j ↦ by
          rcases eq_or_ne j i with rfl | hji
          · simp
          · rcases le_abs.mp (hgap j hji) with h | h <;> nlinarith
      linarith

end HermitianResidualBounds

/-! ### Non-Vacuity, Eigenvalue-Crossing, and Residual Tightness Witnesses (`Fin 2`) -/

section PencilVariationWitnesses

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isHermitian_diagonal_finTwo (a b : ℝ) :
    (Matrix.diagonal ![(a : 𝕜), (b : 𝕜)]).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diagonal_finTwo_eigenvalues₀ (a b : ℝ)
    (h0lt : 0 < Fintype.card (Fin 2)) (h1lt : 1 < Fintype.card (Fin 2)) :
    (isHermitian_diagonal_finTwo (𝕜 := 𝕜) a b).eigenvalues₀ ⟨0, h0lt⟩ = max a b ∧
    (isHermitian_diagonal_finTwo (𝕜 := 𝕜) a b).eigenvalues₀ ⟨1, h1lt⟩ = min a b := by
  let hD := isHermitian_diagonal_finTwo (𝕜 := 𝕜) a b
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 2)) = 2 := finrank_euclideanSpace
  let hS := isSymmetric_toEuclideanLin_iff.mpr hD
  have hcast : ∀ idx : Fin (Fintype.card (Fin 2)),
      hD.eigenvalues₀ idx = hS.eigenvalues hn (Fin.cast (Fintype.card_fin 2) idx) :=
    fun idx ↦ hS.eigenvalues_cast finrank_euclideanSpace hn (Fintype.card_fin 2) idx
  have hdiag_apply : ∀ j : Fin 2, (Matrix.diagonal ![(a : 𝕜), (b : 𝕜)]).toEuclideanLin
      (EuclideanSpace.basisFun (Fin 2) 𝕜 j) =
      (![a, b] j : 𝕜) • EuclideanSpace.basisFun (Fin 2) 𝕜 j := fun j ↦ by
    ext k; fin_cases j <;> fin_cases k <;>
      simp [toLpLin_apply, EuclideanSpace.basisFun_apply, -algebraMap_smul]
  rcases le_total b a with hba | hab
  · have hant : Antitone ![a, b] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
    have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hS hn
      (EuclideanSpace.basisFun (Fin 2) 𝕜).toBasis hant hdiag_apply
    rw [hcast ⟨0, h0lt⟩, hcast ⟨1, h1lt⟩]; simp [heq, max_eq_left hba, min_eq_right hba]
  · let w := (EuclideanSpace.basisFun (Fin 2) 𝕜).reindex (Equiv.swap (0 : Fin 2) 1)
    have hant : Antitone ![b, a] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
    have hw_apply : ∀ j : Fin 2, (Matrix.diagonal ![(a : 𝕜), (b : 𝕜)]).toEuclideanLin (w j) =
        (![b, a] j : 𝕜) • w j := fun j ↦ by
      fin_cases j <;> [simpa [w] using hdiag_apply 1; simpa [w] using hdiag_apply 0]
    have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hS hn w.toBasis hant hw_apply
    rw [hcast ⟨0, h0lt⟩, hcast ⟨1, h1lt⟩]; simp [heq, max_eq_right hab, min_eq_left hab]

/-- **Eigenvalue-crossing witness (`Fin 2`)**: for `H₀ = diagonal ![0, 1]` and
`F = diagonal ![2, 0]` over `[RCLike 𝕜]`, the sorted eigenvalues of `H₀ + (t : 𝕜) • F` are
`max (2 * t) 1` and `min (2 * t) 1`, crossing with multiplicity `2` at `t = 1 / 2`
(`eigenvalues₀ 0 = eigenvalues₀ 1 = 1`) with `‖F‖ = 2` and variation
`|(hH 1).eigenvalues₀ 0 - (hH 0).eigenvalues₀ 0| = 1 ≤ 2 = ‖F‖`. -/
theorem pencil_crossing_eigenvalues₀_finTwo
    (h0lt : 0 < Fintype.card (Fin 2)) (h1lt : 1 < Fintype.card (Fin 2)) :
    ∃ (hH₀ : (Matrix.diagonal ![(0 : 𝕜), 1]).IsHermitian)
      (hF : (Matrix.diagonal ![(2 : 𝕜), 0]).IsHermitian),
      (∀ t : ℝ,
        (hH₀.add_real_smul hF t).eigenvalues₀ ⟨0, h0lt⟩ = max (2 * t) 1 ∧
        (hH₀.add_real_smul hF t).eigenvalues₀ ⟨1, h1lt⟩ = min (2 * t) 1) ∧
      (hH₀.add_real_smul hF (1 / 2)).eigenvalues₀ ⟨0, h0lt⟩ = 1 ∧
      (hH₀.add_real_smul hF (1 / 2)).eigenvalues₀ ⟨1, h1lt⟩ = 1 ∧
      |(hH₀.add_real_smul hF 1).eigenvalues₀ ⟨0, h0lt⟩ -
        (hH₀.add_real_smul hF 0).eigenvalues₀ ⟨0, h0lt⟩| = 1 ∧
      ‖Matrix.diagonal ![(2 : 𝕜), 0]‖ = 2 ∧
      |(hH₀.add hF).eigenvalues₀ ⟨0, h0lt⟩ - hH₀.eigenvalues₀ ⟨0, h0lt⟩| ≤ 2 := by
  have hH₀ : (Matrix.diagonal ![(0 : 𝕜), 1]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hF : (Matrix.diagonal ![(2 : 𝕜), 0]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hall : ∀ t : ℝ,
      (hH₀.add_real_smul hF t).eigenvalues₀ ⟨0, h0lt⟩ = max (2 * t) 1 ∧
      (hH₀.add_real_smul hF t).eigenvalues₀ ⟨1, h1lt⟩ = min (2 * t) 1 := fun t ↦ by
    have heq : Matrix.diagonal ![(0 : 𝕜), 1] + (t : 𝕜) • Matrix.diagonal ![(2 : 𝕜), 0] =
        Matrix.diagonal ![((2 * t : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.smul_apply, -algebraMap_smul, -map_mul, RCLike.ofReal_mul, RCLike.ofReal_ofNat,
          mul_comm]
    have hcongr := LinearMap.IsSymmetric.eigenvalues_congr (congrArg toEuclideanLin heq)
      (isSymmetric_toEuclideanLin_iff.mpr (hH₀.add_real_smul hF t))
      (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagonal_finTwo (𝕜 := 𝕜) (2 * t) 1))
      finrank_euclideanSpace
    obtain ⟨h0, h1⟩ := diagonal_finTwo_eigenvalues₀ (𝕜 := 𝕜) (2 * t) 1 h0lt h1lt
    exact ⟨(congrFun hcongr ⟨0, h0lt⟩).trans h0, (congrFun hcongr ⟨1, h1lt⟩).trans h1⟩
  have hnormF : ‖Matrix.diagonal ![(2 : 𝕜), 0]‖ = 2 := by
    rw [l2_opNorm_diagonal]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm ![(2 : 𝕜), 0] 0)
  refine ⟨hH₀, hF, hall, ?_, ?_, ?_, hnormF, ?_⟩ <;>
    simp only [(hall _).1, (hall _).2, ← hH₀.add_real_smul_one_eigenvalues₀ hF,
      ← hH₀.add_real_smul_zero_eigenvalues₀ hF] <;> norm_num

/-- At the `Fin 2` eigenvalue crossing `t = 1 / 2`, the top sorted eigenvalue
`t ↦ (hH₀.add_real_smul hF t).eigenvalues₀ 0` is **not** differentiable. -/
theorem not_differentiableAt_pencil_crossing_finTwo
    (h0lt : 0 < Fintype.card (Fin 2))
    (hH₀ : (Matrix.diagonal ![(0 : 𝕜), 1]).IsHermitian)
    (hF : (Matrix.diagonal ![(2 : 𝕜), 0]).IsHermitian) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (hH₀.add_real_smul hF t).eigenvalues₀ ⟨0, h0lt⟩) (1 / 2) := by
  intro hdiff
  obtain ⟨_, _, hall, -⟩ := pencil_crossing_eigenvalues₀_finTwo (𝕜 := 𝕜) h0lt (by decide)
  rw [show (fun t : ℝ ↦ (hH₀.add_real_smul hF t).eigenvalues₀ ⟨0, h0lt⟩) =
    fun t : ℝ ↦ max (2 * t) 1 from funext fun t ↦ (hall t).1] at hdiff
  have hd := hdiff.hasDerivAt
  have hleft : HasDerivWithinAt (fun t : ℝ ↦ max (2 * t) 1) 0 (Set.Iic (1 / 2 : ℝ)) (1 / 2) :=
    (hasDerivWithinAt_const (1 / 2 : ℝ) _ (1 : ℝ)).congr
      (fun t ht ↦ max_eq_right (by linarith [Set.mem_Iic.mp ht])) (by norm_num)
  have hright : HasDerivWithinAt (fun t : ℝ ↦ max (2 * t) 1) 2 (Set.Ici (1 / 2 : ℝ)) (1 / 2) :=
    ((by simpa using (hasDerivWithinAt_id (1 / 2 : ℝ) (Set.Ici (1 / 2 : ℝ))).const_mul (2 : ℝ) :
        HasDerivWithinAt (fun t : ℝ ↦ 2 * t) 2 _ _)).congr
      (fun t ht ↦ max_eq_left (by linarith [Set.mem_Ici.mp ht])) (by norm_num)
  linarith [(uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hleft,
    (uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hright]

/-- **Kato–Temple and Parlett exact-tightness witness (`Fin 2`)**: for `A = diagonal ![0, 2]` over
`[RCLike 𝕜]` and unit vector `x = (3 / 5, 4 / 5)`, `θ = 32 / 25`, `‖A x - θ • x‖ ^ 2 = 576 / 625`,
and both Kato–Temple with `(α, β) = (0, 2)` and Parlett at eigenvalue `2` with gap `δ = 32 / 25`
achieve exact equality. -/
theorem kato_temple_parlett_tightness_finTwo :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![(0 : 𝕜), 2]
    let x : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![(3 / 5 : 𝕜), (4 / 5 : 𝕜)]
    let θ : ℝ := RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜
    ∃ hA : A.IsHermitian,
      ‖x‖ = 1 ∧ θ = 32 / 25 ∧
      ‖A.toEuclideanLin x - (θ : 𝕜) • x‖ ^ 2 = 576 / 625 ∧
      (θ - 0) * (2 - θ) = ‖A.toEuclideanLin x - (θ : 𝕜) • x‖ ^ 2 ∧
      ∃ i : Fin 2, hA.eigenvalues i = 2 ∧ (∀ j : Fin 2, j ≠ i → hA.eigenvalues j = 0) ∧
        |θ - hA.eigenvalues i| = ‖A.toEuclideanLin x - (θ : 𝕜) • x‖ ^ 2 / (32 / 25) := by
  intro A x θ
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, norm_div, RCLike.norm_ofNat]
      norm_num
    nlinarith [norm_nonneg x]
  have hAx : A.toEuclideanLin x = WithLp.toLp 2 ![(0 : 𝕜), (8 / 5 : 𝕜)] := by
    ext k; fin_cases k <;> simp [A, x, toLpLin_apply, mulVec_diagonal]; norm_num
  have hθ_val : θ = 32 / 25 := by
    change RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = 32 / 25
    rw [hAx, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [x, RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀,
      map_ofNat]
    rw [show (0 : 𝕜) * (3 / 5) + 8 / 5 * (4 / 5) = ((32 / 25 : ℝ) : 𝕜) by push_cast; ring,
      RCLike.ofReal_re]
  have hres_sq : ‖A.toEuclideanLin x - (θ : 𝕜) • x‖ ^ 2 = 576 / 625 := by
    have hsub : WithLp.toLp 2 ![(0 : 𝕜), (8 / 5 : 𝕜)] - (((32 / 25 : ℝ) : 𝕜) • x) =
        WithLp.toLp 2 ![((-96 / 125 : ℝ) : 𝕜), ((72 / 125 : ℝ) : 𝕜)] := by
      ext k; fin_cases k
      · simp only [x, Nat.succ_eq_add_one, Nat.reduceAdd, map_div₀, Fin.zero_eta, Fin.isValue,
          PiLp.sub_apply, cons_val_zero, PiLp.smul_apply, smul_eq_mul, zero_sub, map_neg]
        push_cast; ring
      · simp only [x, Nat.succ_eq_add_one, Nat.reduceAdd, map_div₀, Fin.mk_one, Fin.isValue,
          PiLp.sub_apply, cons_val_one, cons_val_fin_one, PiLp.smul_apply, smul_eq_mul, map_neg]
        push_cast; ring
    rw [hAx, hθ_val, hsub, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp; norm_num
  have h0lt : 0 < Fintype.card (Fin 2) := by decide
  have h1lt : 1 < Fintype.card (Fin 2) := by decide
  obtain ⟨heig0, heig1⟩ := diagonal_finTwo_eigenvalues₀ (𝕜 := 𝕜) 0 2 h0lt h1lt
  have hcongr : hA.eigenvalues₀ = (isHermitian_diagonal_finTwo (𝕜 := 𝕜) 0 2).eigenvalues₀ :=
    LinearMap.IsSymmetric.eigenvalues_congr (congrArg toEuclideanLin (by push_cast; rfl))
      (isSymmetric_toEuclideanLin_iff.mpr hA)
      (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagonal_finTwo (𝕜 := 𝕜) 0 2))
      finrank_euclideanSpace
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  have hi2 : hA.eigenvalues (e ⟨0, h0lt⟩) = 2 := by
    rw [hA.eigenvalues_apply_equivOfCardEq, hcongr, heig0]; norm_num
  have hj0 : ∀ j : Fin 2, j ≠ e ⟨0, h0lt⟩ → hA.eigenvalues j = 0 := fun j hj ↦ by
    have hne0 : (e.symm j).val ≠ 0 := fun h0 ↦
      hj (by rw [← e.apply_symm_apply j, show e.symm j = ⟨0, h0lt⟩ from Fin.ext h0])
    have hlt2 : (e.symm j).val < 2 := (e.symm j).isLt.trans_eq (Fintype.card_fin 2)
    rw [← e.apply_symm_apply j, hA.eigenvalues_apply_equivOfCardEq,
      show e.symm j = ⟨1, h1lt⟩ from Fin.ext (show (e.symm j).val = 1 by omega), hcongr, heig1]
    norm_num
  refine ⟨hA, hx_norm, hθ_val, hres_sq, ?_, e ⟨0, h0lt⟩, hi2, hj0, ?_⟩
  · rw [hres_sq, hθ_val]; norm_num
  · rw [hres_sq, hθ_val, hi2]; norm_num

end PencilVariationWitnesses

end Matrix

end
