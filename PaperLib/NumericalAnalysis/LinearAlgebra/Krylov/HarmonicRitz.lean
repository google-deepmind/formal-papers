module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Harmonic Ritz Values and Local GMRES Convergence

Develops GMRES residuals `Matrix.gmresResidual`, residual polynomials `Matrix.IsGmresResidualPoly`
(existence, uniqueness before breakdown, exact degree under strict change, step-`1` orthogonality),
harmonic Ritz value multisets `Matrix.harmonicRitzValues` over `ℂ` with normalized root-product and
quotient factorizations, biorthogonal eigenbases `Matrix.IsBiorthogonalEigenbasis`, eigenvector
condition numbers `Matrix.eigenvectorCond`, the Cao and Dolean--Marchand--Modave--Raynaud local
harmonic Ritz GMRES convergence bounds, and four explicit matrix witnesses.

## Main declarations

- `Matrix.gmresResidual*`, `Matrix.norm_gmresResidual_*`, `Matrix.gmresResidual_antitone`,
  `Matrix.gmresResidual_eq_zero_*`, `Matrix.IsGmresResidualPoly*`,
  `Matrix.exists_isGmresResidualPoly`, `Matrix.isGmresResidualPoly_one_of_orth`,
  `Matrix.IsGmresResidualPoly.{ne_zero,zero_notMem_roots,unique_of_le_krylovBreakdownIdx}`,
  `Matrix.IsGmresResidualPoly.natDegree_eq_of_gmresResidual_ne`.
- `Matrix.harmonicRitzValues*`, `Matrix.zero_notMem_harmonicRitzValues`,
  `Matrix.eq_prod_one_sub_inv_mul_X_of_eval_zero`, `Matrix.harmonicRitzValues_one_sub_C_mul_X`,
  `Matrix.eval_eq_prod_one_sub_div_harmonicRitzValues`,
  `Matrix.exists_quotient_poly_of_le_harmonicRitzValues`.
- `Matrix.eigenvectorCond*`, `Matrix.one_le_eigenvectorCond_of_inner_eq_one`,
  `Matrix.IsBiorthogonalEigenbasis*`, `Matrix.isBiorthogonalEigenbasis_of_*`,
  `Matrix.eigenvectorCond_conj_diagonal_le`,
  `Matrix.exists_isBiorthogonalEigenbasis_of_injective`,
  `Matrix.IsBiorthogonalEigenbasis.{spectral_expansion,inner_aeval_eq,aeval_eq_sum,eigval_ne_zero}`.
- `Matrix.harmonicRitzFilter*`, `Matrix.norm_gmresResidual_add_le_*`,
  `Matrix.div_norm_gmresResidual_add_le_harmonicRitz*`.
- `Matrix.exists_harmonicRitz_local_bound_fin_three`,
  `Matrix.exists_gmresResidual_stagnation_unitary_fin_three`,
  `Matrix.exists_harmonicRitzValue_mem_spectrum_diag_fin_four`,
  `Matrix.exists_harmonicRitz_repeated_eigenvalue_sharpness_fin_nine`.

## References

* Victorita Dolean, Pierre Marchand, Axel Modave, Timothée Raynaud, *Preconditioning of GMRES
  for Helmholtz problems with quasimodes*, arXiv:2511.04512 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Polynomial

namespace Matrix

open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### 1. GMRES residuals and residual polynomials -/

section GMRESResidual
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma inv_toEuclideanLin_apply {A : Matrix I I 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧ A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hd := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul A hd, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hd, toLpLin_one, LinearMap.id_apply]⟩

private lemma injective_toEuclideanLin {A : Matrix I I 𝕜} (hA : IsUnit A) :
    Function.Injective A.toEuclideanLin := fun x y h ↦ by
  have h' := congr_arg A⁻¹.toEuclideanLin h
  rwa [(inv_toEuclideanLin_apply hA x).1, (inv_toEuclideanLin_apply hA y).1] at h'

/-- The $k$-th GMRES residual $b - A x_k$ for $A x = b$ with initial guess $x_0$. -/
noncomputable def gmresResidual (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    EuclideanSpace 𝕜 I := b - A.toEuclideanLin (A.gmresIterate b x₀ k)

/-- Definitional expansion of `Matrix.gmresResidual`. -/
theorem gmresResidual_def (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.gmresResidual b x₀ k = b - A.toEuclideanLin (A.gmresIterate b x₀ k) := by rfl

/-- The `0`-th GMRES residual equals the initial residual $b - A x_0$. -/
@[simp, grind =] theorem gmresResidual_zero (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) :
    A.gmresResidual b x₀ 0 = b - A.toEuclideanLin x₀ := by simp [gmresResidual_def]

/-- Infimum residual-polynomial characterization of `‖A.gmresResidual b x₀ k‖`. -/
theorem norm_gmresResidual_eq_sInf_residualPolySet {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) : ‖A.gmresResidual b x₀ k‖ =
      sInf ((fun p : 𝕜[X] ↦ ‖(aeval A.toEuclideanLin p) (b - A.toEuclideanLin x₀)‖) ''
        Polynomial.residualPolySet 𝕜 k) := norm_sub_gmresIterate_eq_sInf_residualPolySet hA b x₀ k

/-- Upper bound on `‖A.gmresResidual b x₀ k‖` from any polynomial $p \in \mathcal{P}_k^{(1)}$. -/
theorem norm_gmresResidual_le_of_mem_residualPolySet {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) {p : 𝕜[X]} (hp : p ∈ Polynomial.residualPolySet 𝕜 k) :
    ‖A.gmresResidual b x₀ k‖ ≤ ‖(aeval A.toEuclideanLin p) (b - A.toEuclideanLin x₀)‖ :=
  (isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ k).2 ⟨p, hp, rfl⟩

/-- Monotonicity of GMRES residual norms: $k_1 \le k_2 \implies \|r_{k_2}\|_2 \le \|r_{k_1}\|_2$. -/
theorem gmresResidual_antitone {A : Matrix I I 𝕜} (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) :
    Antitone (fun k ↦ ‖A.gmresResidual b x₀ k‖) := fun k₁ k₂ hk ↦
  (isLeast_norm_sub_gmresIterate hA b x₀ k₂).2 ⟨A.gmresIterate b x₀ k₁,
    Module.End.krylovSubspace_mono _ _ hk (gmresIterate_sub_mem_krylovSubspace hA b x₀ k₁), rfl⟩

/-- Vanishing of the GMRES residual for $k \ge m(A, b - A x_0)$. -/
theorem gmresResidual_eq_zero_of_krylovBreakdownIdx_le {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : A.krylovBreakdownIdx (b - A.toEuclideanLin x₀) ≤ k) :
    A.gmresResidual b x₀ k = 0 := by
  rw [gmresResidual_def, ← weightedGmresIterate_one, krylovBreakdownIdx_def] at *
  exact sub_toEuclideanLin_weightedGmresIterate_eq_zero_of_finrank_le
    (PosDef.one : (1 : Matrix I I 𝕜).PosDef) hA b x₀ hk

/-- Finite termination of GMRES residuals in at most $|I|$ steps. -/
theorem gmresResidual_eq_zero_of_card_le {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    A.gmresResidual b x₀ k = 0 := sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA b x₀ hk

/-- Predicate asserting that $p \in \mathcal{P}_l^{(1)}(\mathbb{K})$ is a step-$l$ GMRES
residual polynomial for $(A, b, x_0)$, i.e., $p(A)(b - A x_0) = r_l$. -/
def IsGmresResidualPoly (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (l : ℕ) (p : 𝕜[X]) : Prop :=
  p ∈ Polynomial.residualPolySet 𝕜 l ∧
    (aeval A.toEuclideanLin p) (b - A.toEuclideanLin x₀) = A.gmresResidual b x₀ l

/-- Definitional expansion of `Matrix.IsGmresResidualPoly`. -/
theorem isGmresResidualPoly_def (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (l : ℕ)
    (p : 𝕜[X]) : A.IsGmresResidualPoly b x₀ l p ↔ p ∈ Polynomial.residualPolySet 𝕜 l ∧
      (aeval A.toEuclideanLin p) (b - A.toEuclideanLin x₀) = A.gmresResidual b x₀ l := by rfl

/-- Characterization of `Matrix.IsGmresResidualPoly`. -/
@[simp, grind =] theorem isGmresResidualPoly_iff {A : Matrix I I 𝕜} {b x₀ : EuclideanSpace 𝕜 I}
    {l : ℕ} {p : 𝕜[X]} : A.IsGmresResidualPoly b x₀ l p ↔ p ∈ Polynomial.residualPolySet 𝕜 l ∧
      (aeval A.toEuclideanLin p) (b - A.toEuclideanLin x₀) = A.gmresResidual b x₀ l := by rfl

/-- Every GMRES residual polynomial is nonzero (as $p(0) = 1$). -/
theorem IsGmresResidualPoly.ne_zero {A : Matrix I I 𝕜} {b x₀ : EuclideanSpace 𝕜 I} {l : ℕ}
    {p : 𝕜[X]} (hp : A.IsGmresResidualPoly b x₀ l p) : p ≠ 0 := fun h0 ↦ by
  have h1 := (Polynomial.mem_residualPolySet_iff.mp hp.1).2; rw [h0, eval_zero] at h1
  exact zero_ne_one h1

/-- Zero is never a root of a GMRES residual polynomial. -/
theorem IsGmresResidualPoly.zero_notMem_roots {A : Matrix I I 𝕜} {b x₀ : EuclideanSpace 𝕜 I}
    {l : ℕ} {p : 𝕜[X]} (hp : A.IsGmresResidualPoly b x₀ l p) : (0 : 𝕜) ∉ p.roots := by
  rw [mem_roots hp.ne_zero, IsRoot.def, (Polynomial.mem_residualPolySet_iff.mp hp.1).2]
  exact one_ne_zero

/-- Existence of a step-$l$ GMRES residual polynomial for any nonsingular matrix `A`. -/
theorem exists_isGmresResidualPoly {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (l : ℕ) : ∃ p : 𝕜[X], A.IsGmresResidualPoly b x₀ l p := by
  let r₀ := b - A.toEuclideanLin x₀
  obtain ⟨q, hq_deg, hq_eq⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp
    (gmresIterate_sub_mem_krylovSubspace hA b x₀ l)
  refine ⟨1 - X * q, Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨q, hq_deg, rfl⟩, ?_⟩
  rw [show (aeval A.toEuclideanLin (1 - X * q)) r₀ =
      r₀ - A.toEuclideanLin ((aeval A.toEuclideanLin q) r₀) by
      simp [map_sub, map_mul, aeval_X, mul_apply_eq_comp], hq_eq, map_sub, gmresResidual_def]
  simp only [r₀]; abel

/-- Uniqueness of the step-$l$ GMRES residual polynomial before Krylov breakdown. -/
theorem IsGmresResidualPoly.unique_of_le_krylovBreakdownIdx {A : Matrix I I 𝕜} (hA : IsUnit A)
    {b x₀ : EuclideanSpace 𝕜 I} {l : ℕ}
    (hl : l ≤ A.krylovBreakdownIdx (b - A.toEuclideanLin x₀)) {p₁ p₂ : 𝕜[X]}
    (hp₁ : A.IsGmresResidualPoly b x₀ l p₁) (hp₂ : A.IsGmresResidualPoly b x₀ l p₂) :
    p₁ = p₂ := by
  let r₀ := b - A.toEuclideanLin x₀
  obtain ⟨q₁, hq₁_deg, rfl⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hp₁.1
  obtain ⟨q₂, hq₂_deg, rfl⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hp₂.1
  let q : 𝕜[X] := q₂ - q₁
  rcases eq_or_ne q 0 with hq0 | hq_ne
  · rw [show q₁ = q₂ from (sub_eq_zero.mp hq0).symm]
  have hq_nat : q.natDegree < l := by
    have h := Polynomial.mem_degreeLT.mp (Submodule.sub_mem _ hq₂_deg hq₁_deg)
    rw [degree_eq_natDegree hq_ne] at h; exact_mod_cast h
  have hq0 : (aeval A.toEuclideanLin q) r₀ = 0 := injective_toEuclideanLin hA (Eq.trans (by
    have hsub : aeval A.toEuclideanLin ((1 - X * q₁) - (1 - X * q₂)) =
        aeval A.toEuclideanLin (1 - X * q₁) - aeval A.toEuclideanLin (1 - X * q₂) := map_sub _ _ _
    have hdiff : (aeval A.toEuclideanLin ((1 - X * q₁) - (1 - X * q₂))) r₀ = 0 := by
      rw [hsub, LinearMap.sub_apply]
      change (aeval A.toEuclideanLin (1 - X * q₁)) r₀ -
        (aeval A.toEuclideanLin (1 - X * q₂)) r₀ = 0
      rw [hp₁.2, hp₂.2, sub_self]
    rwa [show (1 - X * q₁) - (1 - X * q₂) = X * q by simp only [q]; ring,
      map_mul, aeval_X, mul_apply_eq_comp] at hdiff) (map_zero _).symm)
  have hli : LinearIndependent 𝕜 (fun j : Fin l ↦ (A.toEuclideanLin ^ (j : ℕ)) r₀) := by
    refine linearIndependent_iff_card_le_finrank_span.mpr ?_
    change Fintype.card (Fin l) ≤ Module.finrank 𝕜
      (Submodule.span 𝕜 (Set.range fun j : Fin l ↦ (A.toEuclideanLin ^ (j : ℕ)) r₀))
    rw [show Submodule.span 𝕜 (Set.range fun j : Fin l ↦ (A.toEuclideanLin ^ (j : ℕ)) r₀) =
        Module.End.krylovSubspace A.toEuclideanLin r₀ l by
      rw [Module.End.krylovSubspace_def]; congr 1; ext y; simp only [Set.mem_range, Set.mem_image,
        Set.mem_Iio]; exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, j.isLt, hj⟩, fun ⟨j, hj, hy⟩ ↦ ⟨⟨j, hj⟩, hy⟩⟩,
      krylovSubspace_finrank_eq_of_le A r₀ hl, Fintype.card_fin]
  have hq_sum : q = ∑ j : Fin l, C (q.coeff (j : ℕ)) * X ^ (j : ℕ) := by
    conv_lhs => rw [Polynomial.as_sum_range' q l hq_nat, ← Fin.sum_univ_eq_sum_range]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have hlin : (∑ j : Fin l, q.coeff (j : ℕ) • (A.toEuclideanLin ^ (j : ℕ)) r₀) = 0 := by
    rw [← hq0]; conv_rhs => enter [1, 2]; rw [hq_sum]
    simp only [map_sum, LinearMap.sum_apply, map_mul, aeval_C, aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply]
  exact absurd (by
    rw [hq_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [linearIndependent_iff'.mp hli Finset.univ _ hlin j (Finset.mem_univ j),
        map_zero, zero_mul]) hq_ne

/-- Exact degree of a step-$l$ GMRES residual polynomial when $1 \le l$ and $r_l \ne r_{l-1}$. -/
theorem IsGmresResidualPoly.natDegree_eq_of_gmresResidual_ne {A : Matrix I I 𝕜} (hA : IsUnit A)
    {b x₀ : EuclideanSpace 𝕜 I} {l : ℕ} (hl : 1 ≤ l) {p : 𝕜[X]}
    (hp : A.IsGmresResidualPoly b x₀ l p)
    (hne : A.gmresResidual b x₀ l ≠ A.gmresResidual b x₀ (l - 1)) : p.natDegree = l := by
  refine le_antisymm (natDegree_le_of_degree_le
    (Polynomial.mem_degreeLE.mp (Polynomial.mem_residualPolySet_iff.mp hp.1).1)) ?_
  by_contra! hlt
  obtain ⟨q, hq_deg, rfl⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp
    (Polynomial.mem_residualPolySet_iff.mpr ⟨Polynomial.mem_degreeLE.mpr
      (degree_le_of_natDegree_le (by omega : p.natDegree ≤ l - 1)),
      (Polynomial.mem_residualPolySet_iff.mp hp.1).2⟩)
  let r₀ := b - A.toEuclideanLin x₀
  let W := (Module.End.krylovSubspace A.toEuclideanLin r₀ (l - 1)).map A.toEuclideanLin
  have hr_prev : A.gmresResidual b x₀ (l - 1) = r₀ - W.starProjection r₀ := by
    rw [gmresResidual_def, gmresIterate_def, map_add,
      (inv_toEuclideanLin_apply hA (W.starProjection r₀)).2]; simp only [r₀]; abel
  let y := W.starProjection r₀ - A.toEuclideanLin ((aeval A.toEuclideanLin q) r₀)
  have hr_curr : A.gmresResidual b x₀ l = A.gmresResidual b x₀ (l - 1) + y := by
    rw [← hp.2, hr_prev, show (aeval A.toEuclideanLin (1 - X * q)) r₀ =
      r₀ - A.toEuclideanLin ((aeval A.toEuclideanLin q) r₀) by
      simp [map_sub, map_mul, aeval_X, mul_apply_eq_comp]]; simp only [y]; abel
  have hpyth : ‖A.gmresResidual b x₀ l‖ ^ 2 = ‖A.gmresResidual b x₀ (l - 1)‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [hr_curr, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (by
      rw [hr_prev]; exact Submodule.starProjection_inner_eq_zero r₀ y (Submodule.sub_mem W
        (Submodule.starProjection_apply_mem W r₀) (Submodule.mem_map_of_mem
          (Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨q, hq_deg, rfl⟩))))]
  have hsq : ‖A.gmresResidual b x₀ l‖ ^ 2 ≤ ‖A.gmresResidual b x₀ (l - 1)‖ ^ 2 := sq_le_sq.mpr
    (by have h := gmresResidual_antitone hA b x₀ (Nat.sub_le l 1)
        rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hy0 : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  exact hne (by rw [hr_curr, hy0, add_zero])

/-- Step-`1` orthogonality characterization of GMRES residual polynomials. -/
theorem isGmresResidualPoly_one_of_orth {A : Matrix I I 𝕜} (hA : IsUnit A)
    {b x₀ : EuclideanSpace 𝕜 I} (hr₀ : b - A.toEuclideanLin x₀ ≠ 0) {c : 𝕜}
    (horth : ⟪A.toEuclideanLin (b - A.toEuclideanLin x₀),
      (b - A.toEuclideanLin x₀) - c • A.toEuclideanLin (b - A.toEuclideanLin x₀)⟫_𝕜 = 0) :
    A.IsGmresResidualPoly b x₀ 1 (1 - C c * X) := by
  let r₀ := b - A.toEuclideanLin x₀
  have hp_mem : (1 - C c * X : 𝕜[X]) ∈ Polynomial.residualPolySet 𝕜 1 :=
    Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr
      ⟨C c, Polynomial.mem_degreeLT.mpr (degree_C_le.trans_lt (by simp)), by rw [mul_comm]⟩
  have h1_mem := gmresIterate_sub_mem_krylovSubspace hA b x₀ 1
  rw [Module.End.krylovSubspace_one, Submodule.mem_span_singleton] at h1_mem
  obtain ⟨c', hc'⟩ := h1_mem
  have hr1 : A.gmresResidual b x₀ 1 = r₀ - c' • A.toEuclideanLin r₀ := by
    rw [gmresResidual_def, eq_add_of_sub_eq' hc'.symm, map_add, map_smul]; simp only [r₀]; abel
  have hpyth : ‖A.gmresResidual b x₀ 1‖ ^ 2 =
      ‖r₀ - c • A.toEuclideanLin r₀‖ ^ 2 + ‖(c - c') • A.toEuclideanLin r₀‖ ^ 2 := by
    rw [hr1, show r₀ - c' • A.toEuclideanLin r₀ =
      (r₀ - c • A.toEuclideanLin r₀) + (c - c') • A.toEuclideanLin r₀ by rw [sub_smul]; abel,
      sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (by
        rw [inner_smul_right, ← inner_conj_symm _ (A.toEuclideanLin r₀), horth,
          map_zero (starRingEnd 𝕜), mul_zero])]
  have haeval : (aeval A.toEuclideanLin (1 - C c * X)) r₀ = r₀ - c • A.toEuclideanLin r₀ := by
    simp [map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
  have hopt := haeval ▸ norm_gmresResidual_le_of_mem_residualPolySet hA b x₀ 1 hp_mem
  have hsq_le : ‖A.gmresResidual b x₀ 1‖ ^ 2 ≤ ‖r₀ - c • A.toEuclideanLin r₀‖ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hce : c = c' := sub_eq_zero.mp ((smul_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))))).resolve_right
    (fun h0 ↦ hr₀ (injective_toEuclideanLin hA (h0.trans (map_zero _).symm))))
  exact ⟨hp_mem, by change (aeval A.toEuclideanLin (1 - C c * X)) r₀ = _; rw [haeval, hr1, ← hce]⟩
end GMRESResidual

/-! ### 2. Harmonic Ritz values and normalized quotient factorization -/

section HarmonicRitzValues

/-- The multiset of harmonic Ritz values of a complex polynomial $p \in \mathbb{C}[X]$, defined
as its root multiset `p.roots` counted with algebraic multiplicity. -/
noncomputable def harmonicRitzValues (p : ℂ[X]) : Multiset ℂ := p.roots

/-- Definitional expansion of `Matrix.harmonicRitzValues`. -/
theorem harmonicRitzValues_def (p : ℂ[X]) : harmonicRitzValues p = p.roots := by rfl

/-- Membership characterization for `Matrix.harmonicRitzValues`. -/
@[simp, grind =] theorem mem_harmonicRitzValues_iff {p : ℂ[X]} {ν : ℂ} :
    ν ∈ harmonicRitzValues p ↔ ν ∈ p.roots := by rfl

/-- Zero does not belong to `harmonicRitzValues p` whenever $p(0) = 1$. -/
theorem zero_notMem_harmonicRitzValues {p : ℂ[X]} (hp : p.eval 0 = 1) :
    (0 : ℂ) ∉ harmonicRitzValues p := by
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  rw [mem_harmonicRitzValues_iff, mem_roots hp0, IsRoot.def, hp]; exact one_ne_zero

/-- Normalized linear-factor product decomposition: when $p \in \mathbb{C}[X]$ satisfies $p(0) = 1$,
$p = \prod_{\nu \in \mathrm{roots}(p)} (1 - \nu^{-1} X)$. -/
theorem eq_prod_one_sub_inv_mul_X_of_eval_zero {p : ℂ[X]} (hp : p.eval 0 = 1) :
    p = ((harmonicRitzValues p).map fun ν : ℂ ↦ 1 - C ν⁻¹ * X).prod := by
  have hfac := (IsAlgClosed.splits p).eq_prod_roots
  have hroot0 : ∀ ν ∈ p.roots, ν ≠ 0 := fun ν hν hν0 ↦
    zero_notMem_harmonicRitzValues hp (mem_harmonicRitzValues_iff.mpr (hν0 ▸ hν))
  have heval0 : p.leadingCoeff * (p.roots.map fun ν ↦ -ν).prod = 1 := by
    have h0 := congr_arg (eval 0) hfac; simpa [hp, eval_multiset_prod] using h0.symm
  have hmap : p.roots.map (fun ν ↦ X - C ν) = p.roots.map (fun ν ↦ C (-ν) * (1 - C ν⁻¹ * X)) :=
    Multiset.map_congr rfl fun ν hν ↦ by
      simp only [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul,
        mul_inv_cancel₀ (hroot0 ν hν), C_neg, C_1]; ring
  conv_lhs =>
    rw [hfac, hmap, Multiset.prod_map_mul, show (p.roots.map fun ν ↦ C (-ν)).prod =
      C (p.roots.map fun ν ↦ -ν).prod by rw [map_multiset_prod, Multiset.map_map]; rfl,
      ← mul_assoc, ← C_mul, show p.leadingCoeff * (p.roots.map fun ν ↦ -ν).prod = 1 from heval0,
      C_1, one_mul]
  rfl

/-- Pointwise evaluation formula for `Matrix.harmonicRitzValues`. -/
theorem eval_eq_prod_one_sub_div_harmonicRitzValues {p : ℂ[X]} (hp : p.eval 0 = 1) (z : ℂ) :
    p.eval z = ((harmonicRitzValues p).map fun ν : ℂ ↦ 1 - z / ν).prod := by
  conv_lhs => rw [eq_prod_one_sub_inv_mul_X_of_eval_zero hp]
  rw [eval_multiset_prod, Multiset.map_map]; congr 1
  exact Multiset.map_congr rfl fun ν _ ↦ by
    simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X, div_eq_mul_inv]
    ring

/-- Harmonic Ritz multiset of a degree-$1$ normalized polynomial $1 - c X$ ($c \ne 0$). -/
@[simp, grind =] theorem harmonicRitzValues_one_sub_C_mul_X {c : ℂ} (hc : c ≠ 0) :
    harmonicRitzValues (1 - C c * X) = {c⁻¹} := by
  rw [harmonicRitzValues_def, show 1 - C c * X = C (-c) * (X - C c⁻¹) by
    simp only [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hc, C_neg, C_1]; ring,
    roots_C_mul _ (neg_ne_zero.mpr hc), roots_X_sub_C]

/-- Normalized quotient factorization for `N_J ≤ harmonicRitzValues p`. -/
theorem exists_quotient_poly_of_le_harmonicRitzValues {l : ℕ} {p : ℂ[X]}
    (hp : p ∈ Polynomial.residualPolySet ℂ l) {N_J : Multiset ℂ}
    (hNJ : N_J ≤ harmonicRitzValues p) : ∃ q ∈ Polynomial.degreeLE ℂ (l - N_J.card),
      q.eval 0 = 1 ∧ q * (N_J.map fun ν : ℂ ↦ 1 - C ν⁻¹ * X).prod = p := by
  obtain ⟨hp_deg, hp0⟩ := Polynomial.mem_residualPolySet_iff.mp hp
  let R : Multiset ℂ := harmonicRitzValues p - N_J
  let q : ℂ[X] := (R.map fun ν : ℂ ↦ 1 - C ν⁻¹ * X).prod
  have hsum : ∀ S : Multiset ℂ, (S.map fun ν : ℂ ↦ (1 - C ν⁻¹ * X).natDegree).sum ≤ S.card :=
    fun S ↦ by induction S using Multiset.induction_on with
    | empty => simp
    | cons ν S ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      have h1 : (1 - C ν⁻¹ * X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))); omega
  have hdeg_R : q.natDegree ≤ R.card := (Polynomial.natDegree_multiset_prod_le _).trans (by
    rw [Multiset.map_map]; exact hsum R)
  have hcard_p : (harmonicRitzValues p).card ≤ l := (Polynomial.card_roots' p).trans
    (natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp_deg))
  rw [Multiset.card_sub hNJ] at hdeg_R
  exact ⟨q, Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le (by omega)), by
    simp only [q, eval_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_one fun t ht ↦ by rcases Multiset.mem_map.mp ht with ⟨ν, _, rfl⟩; simp,
    by rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.sub_add_cancel hNJ]
       exact (eq_prod_one_sub_inv_mul_X_of_eval_zero hp0).symm⟩

end HarmonicRitzValues

/-! ### 3. Biorthogonal eigenbases and eigenvector condition numbers -/

section EigenvectorCond
variable {I : Type*} [Fintype I]

/-- The eigenvector condition number $\kappa(\hat{v}, v) = \|\hat{v}\|_2 \|v\|_2$ of a left/right
eigenvector pair. -/
noncomputable def eigenvectorCond (vHat v : EuclideanSpace ℂ I) : ℝ := ‖vHat‖ * ‖v‖

/-- Definitional expansion of `Matrix.eigenvectorCond`. -/
theorem eigenvectorCond_def (vHat v : EuclideanSpace ℂ I) :
    eigenvectorCond vHat v = ‖vHat‖ * ‖v‖ := by rfl

/-- Nonnegativity of `Matrix.eigenvectorCond`. -/
theorem eigenvectorCond_nonneg (vHat v : EuclideanSpace ℂ I) : 0 ≤ eigenvectorCond vHat v :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Biorthogonal normalization $\langle \hat{v}, v \rangle = 1$ forces
$\kappa(\hat{v}, v) \ge 1$. -/
theorem one_le_eigenvectorCond_of_inner_eq_one {vHat v : EuclideanSpace ℂ I}
    (h : ⟪vHat, v⟫_ℂ = 1) : 1 ≤ eigenvectorCond vHat v := by
  have h1 : (1 : ℝ) = ‖⟪vHat, v⟫_ℂ‖ := by rw [h, norm_one]
  exact h1 ▸ norm_inner_le_norm vHat v
end EigenvectorCond

section BiorthogonalEigenbasis
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A tuple `(lam, v, vHat)` is a **biorthogonal eigenbasis** for $A \in M_{I \times I}(\mathbb{C})$
if $A v_i = \lambda_i v_i$, $A^* \hat{v}_i = \overline{\lambda_i} \hat{v}_i$, and
$\langle \hat{v}_i, v_j \rangle = \delta_{i j}$ for all $i, j \in I$. -/
def IsBiorthogonalEigenbasis (A : Matrix I I ℂ) (lam : I → ℂ)
    (v vHat : I → EuclideanSpace ℂ I) : Prop :=
  (∀ i, A.toEuclideanLin (v i) = lam i • v i) ∧
  (∀ i, Aᴴ.toEuclideanLin (vHat i) = star (lam i) • vHat i) ∧
  (∀ i j, ⟪vHat i, v j⟫_ℂ = if i = j then 1 else 0)

/-- Definitional expansion of `Matrix.IsBiorthogonalEigenbasis`. -/
theorem isBiorthogonalEigenbasis_def (A : Matrix I I ℂ) (lam : I → ℂ)
    (v vHat : I → EuclideanSpace ℂ I) : A.IsBiorthogonalEigenbasis lam v vHat ↔
      (∀ i, A.toEuclideanLin (v i) = lam i • v i) ∧
      (∀ i, Aᴴ.toEuclideanLin (vHat i) = star (lam i) • vHat i) ∧
      (∀ i j, ⟪vHat i, v j⟫_ℂ = if i = j then 1 else 0) := by rfl

/-- Characterization of `Matrix.IsBiorthogonalEigenbasis`. -/
@[simp, grind =] theorem isBiorthogonalEigenbasis_iff {A : Matrix I I ℂ} {lam : I → ℂ}
    {v vHat : I → EuclideanSpace ℂ I} : A.IsBiorthogonalEigenbasis lam v vHat ↔
      (∀ i, A.toEuclideanLin (v i) = lam i • v i) ∧
      (∀ i, Aᴴ.toEuclideanLin (vHat i) = star (lam i) • vHat i) ∧
      (∀ i j, ⟪vHat i, v j⟫_ℂ = if i = j then 1 else 0) := by rfl

/-- Construction of a biorthogonal eigenbasis from a diagonalization $A = V \mathrm{diag}(\lambda)
V^{-1}$ with `IsUnit V`: $v_i = V e_i$ and $\hat{v}_i = (V^{-1})^* e_i$. -/
theorem isBiorthogonalEigenbasis_of_conj_diagonal {A V : Matrix I I ℂ} {lam : I → ℂ}
    (hV : IsUnit V) (hA : A = V * diagonal lam * V⁻¹) :
    A.IsBiorthogonalEigenbasis lam
      (fun i ↦ V.toEuclideanLin (EuclideanSpace.single i 1))
      (fun i ↦ (V⁻¹)ᴴ.toEuclideanLin (EuclideanSpace.single i 1)) := by
  have hdetV := V.isUnit_iff_isUnit_det.mp hV
  have hAV : A * V = V * diagonal lam := by
    rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul V hdetV, Matrix.mul_one]
  have hAh : Aᴴ * (V⁻¹)ᴴ = (V⁻¹)ᴴ * diagonal (star ∘ lam) := by
    calc Aᴴ * (V⁻¹)ᴴ = (V⁻¹ * A)ᴴ := by rw [conjTranspose_mul]
      _ = (diagonal lam * V⁻¹)ᴴ := by
          rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul V hdetV, Matrix.one_mul]
      _ = (V⁻¹)ᴴ * diagonal (star ∘ lam) := by rw [conjTranspose_mul, diagonal_conjTranspose]; rfl
  have hmul : ∀ (M N : Matrix I I ℂ) (d : I → ℂ) (i : I), M * N = N * diagonal d →
      M.toEuclideanLin (N.toEuclideanLin (EuclideanSpace.single i 1)) =
        d i • N.toEuclideanLin (EuclideanSpace.single i 1) := fun M N d i hMN ↦ by
    have hdiag : (diagonal d).toEuclideanLin (EuclideanSpace.single i 1) =
        d i • EuclideanSpace.single i 1 := by
      apply WithLp.ofLp_injective 2; ext r; simp [toEuclideanLin, toLpLin_apply,
        EuclideanSpace.single]
    rw [show M.toEuclideanLin (N.toEuclideanLin (EuclideanSpace.single i 1)) =
      N.toEuclideanLin ((diagonal d).toEuclideanLin (EuclideanSpace.single i 1)) by
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hMN], hdiag, map_smul]
  refine ⟨fun i ↦ hmul A V lam i hAV, fun i ↦ hmul Aᴴ (V⁻¹)ᴴ (star ∘ lam) i hAh, fun i j ↦ ?_⟩
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_conjTranspose, show V⁻¹.toEuclideanLin (V.toEuclideanLin
      (EuclideanSpace.single j 1)) = EuclideanSpace.single j 1 by
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        nonsing_inv_mul V hdetV, toLpLin_one, LinearMap.id_apply],
    EuclideanSpace.inner_single_left, PiLp.single_apply]; simp

/-- For $A = V \mathrm{diag}(\lambda) V^{-1}$, every eigenvector condition number is bounded by
$\kappa_2(V)$. -/
theorem eigenvectorCond_conj_diagonal_le (V : Matrix I I ℂ) (i : I) :
    eigenvectorCond ((V⁻¹)ᴴ.toEuclideanLin (EuclideanSpace.single i 1))
      (V.toEuclideanLin (EuclideanSpace.single i 1)) ≤ V.l2CondNumber := by
  have he : ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ I)‖ = 1 := by simp
  have h1 := (V⁻¹)ᴴ.l2_opNorm_mulVec (EuclideanSpace.single i 1)
  have h2 := V.l2_opNorm_mulVec (EuclideanSpace.single i 1)
  rw [he, mul_one, l2_opNorm_conjTranspose] at h1; rw [he, mul_one] at h2
  rw [eigenvectorCond_def, l2CondNumber_def, mul_comm ‖V‖ ‖V⁻¹‖]
  exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

private lemma inner_eq_zero_of_eigenvector_ne {A : Matrix I I ℂ} {lam : I → ℂ}
    {v vHat : I → EuclideanSpace ℂ I} (hlam : Function.Injective lam)
    (hv : ∀ i, A.toEuclideanLin (v i) = lam i • v i)
    (hvHat : ∀ i, Aᴴ.toEuclideanLin (vHat i) = star (lam i) • vHat i)
    {i j : I} (hij : i ≠ j) : ⟪vHat i, v j⟫_ℂ = 0 := by
  have hpair : lam j * ⟪vHat i, v j⟫_ℂ = lam i * ⟪vHat i, v j⟫_ℂ := calc
    lam j * ⟪vHat i, v j⟫_ℂ = ⟪vHat i, lam j • v j⟫_ℂ := (inner_smul_right _ _ _).symm
    _ = ⟪vHat i, A.toEuclideanLin (v j)⟫_ℂ := by rw [hv j]
    _ = ⟪Aᴴ.toEuclideanLin (vHat i), v j⟫_ℂ := by
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    _ = ⟪star (lam i) • vHat i, v j⟫_ℂ := by rw [hvHat i]
    _ = lam i * ⟪vHat i, v j⟫_ℂ := by rw [inner_smul_left, ← RCLike.star_def, star_star]
  exact (mul_eq_zero.mp (by linear_combination hpair :
    (lam j - lam i) * ⟪vHat i, v j⟫_ℂ = 0)).resolve_left
    (sub_ne_zero.mpr (hlam.ne fun h ↦ hij h.symm))

/-- Biorthogonal eigenbasis from normalized simple-spectrum left/right eigenpairs. -/
theorem isBiorthogonalEigenbasis_of_injective {A : Matrix I I ℂ} {lam : I → ℂ}
    {v vHat : I → EuclideanSpace ℂ I} (hlam : Function.Injective lam)
    (hv : ∀ i, A.toEuclideanLin (v i) = lam i • v i)
    (hvHat : ∀ i, Aᴴ.toEuclideanLin (vHat i) = star (lam i) • vHat i)
    (hnorm : ∀ i, ⟪vHat i, v i⟫_ℂ = 1) : A.IsBiorthogonalEigenbasis lam v vHat :=
  ⟨hv, hvHat, fun i j ↦ by
    split_ifs with hij
    · subst hij; exact hnorm i
    · exact inner_eq_zero_of_eigenvector_ne hlam hv hvHat hij⟩

/-- Biorthogonal normalization from unnormalized nonzero simple-spectrum eigenpairs. -/
theorem exists_isBiorthogonalEigenbasis_of_injective {A : Matrix I I ℂ} {lam : I → ℂ}
    {v vHat : I → EuclideanSpace ℂ I} (hlam : Function.Injective lam)
    (hv : ∀ i, A.toEuclideanLin (v i) = lam i • v i) (hv_ne : ∀ i, v i ≠ 0)
    (hvHat : ∀ i, Aᴴ.toEuclideanLin (vHat i) = star (lam i) • vHat i)
    (hvHat_ne : ∀ i, vHat i ≠ 0) :
    ∃ vHat' : I → EuclideanSpace ℂ I, A.IsBiorthogonalEigenbasis lam v vHat' ∧
      ∀ i, eigenvectorCond (vHat' i) (v i) =
        eigenvectorCond (vHat i) (v i) / ‖⟪vHat i, v i⟫_ℂ‖ := by
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card (Module.End.eigenvectors_linearIndependent' A.toEuclideanLin lam hlam v
      fun i ↦ ⟨Module.End.mem_eigenspace_iff.mpr (hv i), hv_ne i⟩), finrank_euclideanSpace])
  have hdiag_ne : ∀ i : I, ⟪vHat i, v i⟫_ℂ ≠ 0 := fun i h0 ↦ by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (hspan ▸ Submodule.mem_top : vHat i ∈ Submodule.span ℂ (Set.range v))
    have hzero : ⟪vHat i, vHat i⟫_ℂ = 0 := by
      nth_rw 2 [← hc]; rw [inner_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_right]; rcases eq_or_ne i j with rfl | hij
      · rw [h0, mul_zero]
      · rw [inner_eq_zero_of_eigenvector_ne hlam hv hvHat hij, mul_zero]
    exact hvHat_ne i (inner_self_eq_zero.mp hzero)
  let vHat' : I → EuclideanSpace ℂ I := fun i ↦ (star ⟪vHat i, v i⟫_ℂ)⁻¹ • vHat i
  refine ⟨vHat', isBiorthogonalEigenbasis_of_injective hlam hv
    (fun i ↦ by simp only [vHat', map_smul, hvHat i, smul_smul, mul_comm])
    (fun i ↦ by simp only [vHat', inner_smul_left, ← RCLike.star_def, star_inv₀, star_star]
                exact inv_mul_cancel₀ (hdiag_ne i)), fun i ↦ ?_⟩
  simp only [eigenvectorCond_def, vHat', norm_smul, norm_inv, norm_star]; ring

/-- Right eigenvectors in a biorthogonal eigenbasis are linearly independent. -/
theorem IsBiorthogonalEigenbasis.linearIndependent_right {A : Matrix I I ℂ} {lam : I → ℂ}
    {v vHat : I → EuclideanSpace ℂ I} (hB : A.IsBiorthogonalEigenbasis lam v vHat) :
    LinearIndependent ℂ v := linearIndependent_iff'.mpr fun s c hsum i hi ↦ by
  have hinner := congr_arg (fun y ↦ ⟪vHat i, y⟫_ℂ) hsum
  rw [inner_zero_right, inner_sum, Finset.sum_eq_single i] at hinner
  · simpa [inner_smul_right, hB.2.2 i i] using hinner
  · intro j _ hji; simp [inner_smul_right, hB.2.2 i j, hji.symm]
  · exact fun hi' ↦ absurd hi hi'

/-- Spectral expansion in a biorthogonal eigenbasis:
$x = \sum_i \langle \hat{v}_i, x \rangle v_i$. -/
theorem IsBiorthogonalEigenbasis.spectral_expansion {A : Matrix I I ℂ} {lam : I → ℂ}
    {v vHat : I → EuclideanSpace ℂ I} (hB : A.IsBiorthogonalEigenbasis lam v vHat)
    (x : EuclideanSpace ℂ I) : x = ∑ i : I, ⟪vHat i, x⟫_ℂ • v i := by
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hB.linearIndependent_right, finrank_euclideanSpace])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (hspan ▸ Submodule.mem_top : x ∈ Submodule.span ℂ (Set.range v))
  rw [← hc]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; symm
  rw [inner_sum, Finset.sum_eq_single i]
  · simp [inner_smul_right, hB.2.2 i i]
  · intro j _ hji; simp [inner_smul_right, hB.2.2 i j, hji.symm]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Left-eigenvector polynomial pairing:
$\langle \hat{v}_i, q(A) x \rangle = q(\lambda_i) \langle \hat{v}_i, x \rangle$. -/
theorem IsBiorthogonalEigenbasis.inner_aeval_eq {A : Matrix I I ℂ} {lam : I → ℂ}
    {v vHat : I → EuclideanSpace ℂ I} (hB : A.IsBiorthogonalEigenbasis lam v vHat) (i : I)
    (q : ℂ[X]) (x : EuclideanSpace ℂ I) :
    ⟪vHat i, (aeval A.toEuclideanLin q) x⟫_ℂ = q.eval (lam i) * ⟪vHat i, x⟫_ℂ := by
  have hpow : ∀ n : ℕ, ⟪vHat i, (A.toEuclideanLin ^ n) x⟫_ℂ = lam i ^ n * ⟪vHat i, x⟫_ℂ := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
        ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hB.2.1 i,
        inner_smul_left, ← RCLike.star_def, star_star, ih, pow_succ', mul_assoc]
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, inner_add_right, eval_add, add_mul, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, inner_smul_right, eval_monomial, hpow n]; ring

/-- Polynomial spectral expansion:
$q(A) x = \sum_i q(\lambda_i) \langle \hat{v}_i, x \rangle v_i$. -/
theorem IsBiorthogonalEigenbasis.aeval_eq_sum {A : Matrix I I ℂ} {lam : I → ℂ}
    {v vHat : I → EuclideanSpace ℂ I} (hB : A.IsBiorthogonalEigenbasis lam v vHat)
    (q : ℂ[X]) (x : EuclideanSpace ℂ I) :
    (aeval A.toEuclideanLin q) x = ∑ i : I, (q.eval (lam i) * ⟪vHat i, x⟫_ℂ) • v i := by
  conv_lhs => rw [hB.spectral_expansion ((aeval A.toEuclideanLin q) x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hB.inner_aeval_eq i q x]

/-- Every eigenvalue of a nonsingular matrix admitting a biorthogonal eigenbasis is nonzero. -/
theorem IsBiorthogonalEigenbasis.eigval_ne_zero {A : Matrix I I ℂ} (hA : IsUnit A) {lam : I → ℂ}
    {v vHat : I → EuclideanSpace ℂ I} (hB : A.IsBiorthogonalEigenbasis lam v vHat) (i : I) :
    lam i ≠ 0 := fun h0 ↦ by
  have hvi : A.toEuclideanLin (v i) = 0 := by rw [hB.1 i, h0, zero_smul]
  have hzero : v i = 0 := injective_toEuclideanLin hA (hvi.trans (map_zero _).symm)
  have h1 := hB.2.2 i i; simp [hzero] at h1

end BiorthogonalEigenbasis

/-! ### 4. Harmonic Ritz filter and local GMRES convergence theorem -/

section HarmonicRitzConvergence
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The harmonic Ritz filter rational function
$s_\Lambda^N(z) = \prod_{\mu \in \Lambda} (1 - z / \mu) / \prod_{\nu \in N} (1 - z / \nu)$. -/
noncomputable def harmonicRitzFilter (Λ : Finset ℂ) (N : Multiset ℂ) (z : ℂ) : ℂ :=
  (∏ μ ∈ Λ, (1 - z / μ)) / (N.map fun ν ↦ 1 - z / ν).prod

/-- Definitional expansion of `Matrix.harmonicRitzFilter`. -/
theorem harmonicRitzFilter_def (Λ : Finset ℂ) (N : Multiset ℂ) (z : ℂ) :
    harmonicRitzFilter Λ N z = (∏ μ ∈ Λ, (1 - z / μ)) / (N.map fun ν ↦ 1 - z / ν).prod := by rfl

/-- Normalization at the origin: $s_\Lambda^N(0) = 1$. -/
@[simp, grind =] theorem harmonicRitzFilter_zero (Λ : Finset ℂ) (N : Multiset ℂ) :
    harmonicRitzFilter Λ N 0 = 1 := by
  rw [harmonicRitzFilter_def, Finset.prod_eq_one fun _ _ ↦ by simp,
    Multiset.prod_eq_one fun t ht ↦ by rcases Multiset.mem_map.mp ht with ⟨ν, _, rfl⟩; simp,
    div_one]

/-- Vanishing of `Matrix.harmonicRitzFilter` at every nonzero target eigenvalue
$\mu \in \Lambda$. -/
theorem harmonicRitzFilter_eq_zero_of_mem {Λ : Finset ℂ} {N : Multiset ℂ} {z : ℂ}
    (hz : z ∈ Λ) (hz0 : z ≠ 0) : harmonicRitzFilter Λ N z = 0 := by
  rw [harmonicRitzFilter_def, Finset.prod_eq_zero hz (by simp [div_self hz0]), zero_div]

/-- Cleared-denominator identity for `Matrix.harmonicRitzFilter` away from poles and $0 \in N$. -/
theorem harmonicRitzFilter_mul_prod_eq {Λ : Finset ℂ} {N : Multiset ℂ} (hN0 : (0 : ℂ) ∉ N)
    {z : ℂ} (hz : ∀ ν ∈ N, z ≠ ν) :
    harmonicRitzFilter Λ N z * (N.map fun ν ↦ 1 - z / ν).prod = ∏ μ ∈ Λ, (1 - z / μ) := by
  have hden : (N.map fun ν ↦ 1 - z / ν).prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ by
    rcases Multiset.mem_map.mp h0 with ⟨ν, hν, hfac⟩
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq (fun h ↦ hN0 (h ▸ hν))] at hfac; exact hz ν hν hfac
  rw [harmonicRitzFilter_def, div_mul_cancel₀ _ hden]

private lemma residualPoly_test_degree_mul {Λ : Finset ℂ} {q_m q : ℂ[X]} {m l J : ℕ}
    (hqm : q_m ∈ Polynomial.residualPolySet ℂ m) (hq_deg : q ∈ Polynomial.degreeLE ℂ (l - J))
    (hq0 : q.eval 0 = 1) (hΛ_card : Λ.card ≤ J) (hJl : J ≤ l) :
    q_m * (∏ μ ∈ Λ, (1 - C μ⁻¹ * X)) * q ∈ Polynomial.residualPolySet ℂ (l + m) := by
  let sΛ : ℂ[X] := ∏ μ ∈ Λ, (1 - C μ⁻¹ * X)
  have hs0 : sΛ.eval 0 = 1 := by simp [sΛ, eval_prod]
  have hs_deg : sΛ.natDegree ≤ Λ.card := (Polynomial.natDegree_prod_le Λ _).trans (by
    simpa using Finset.sum_le_card_nsmul Λ _ 1 fun μ _ ↦
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))))
  have hdeg : (q_m * sΛ * q).natDegree ≤ l + m := (natDegree_mul_le.trans (add_le_add
    (natDegree_mul_le.trans (add_le_add (natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp
      (Polynomial.mem_residualPolySet_iff.mp hqm).1)) hs_deg))
    (natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hq_deg)))).trans (by omega)
  refine Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le hdeg), ?_⟩
  rw [eval_mul, eval_mul, (Polynomial.mem_residualPolySet_iff.mp hqm).2, hs0, hq0, mul_one, mul_one]

/-- **Per-polynomial cleared-denominator local harmonic Ritz GMRES bound**: valid for any
diagonalizable nonsingular matrix `A` (even with repeated eigenvalues) and any
$q_m \in \mathcal{P}_m^{(1)}(\mathbb{C})$. -/
theorem norm_gmresResidual_add_le_sum_harmonicRitz {A : Matrix I I ℂ} (hA : IsUnit A)
    {lam : I → ℂ} {v vHat : I → EuclideanSpace ℂ I}
    (hB : A.IsBiorthogonalEigenbasis lam v vHat) {b x₀ : EuclideanSpace ℂ I} {l : ℕ} {p : ℂ[X]}
    (hp : A.IsGmresResidualPoly b x₀ l p) {J : ℕ} {N_J : Multiset ℂ}
    (hNJ_le : N_J ≤ harmonicRitzValues p) (hNJ_card : N_J.card = J)
    {Λ : Finset ℂ} (hΛ0 : (0 : ℂ) ∉ Λ) (hΛ_card : Λ.card ≤ J)
    (hdisj : ∀ i : I, lam i ∉ Λ → ∀ ν ∈ N_J, lam i ≠ ν) (m : ℕ)
    {q_m : ℂ[X]} (hqm : q_m ∈ Polynomial.residualPolySet ℂ m) :
    let cset := Finset.univ.filter fun i : I ↦ lam i ∉ Λ
    ‖A.gmresResidual b x₀ (l + m)‖ ≤
      (∑ i ∈ cset, eigenvectorCond (vHat i) (v i) *
        ‖harmonicRitzFilter Λ N_J (lam i)‖ * ‖q_m.eval (lam i)‖) *
        ‖A.gmresResidual b x₀ l‖ := by
  intro cset
  obtain ⟨q, hq_deg, hq0, hfac⟩ := exists_quotient_poly_of_le_harmonicRitzValues hp.1 hNJ_le
  have hp_nat : (harmonicRitzValues p).card ≤ l := (Polynomial.card_roots' p).trans
    (natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp
      (Polynomial.mem_residualPolySet_iff.mp hp.1).1))
  let sΛ : ℂ[X] := ∏ μ ∈ Λ, (1 - C μ⁻¹ * X); let P : ℂ[X] := q_m * sΛ * q
  have hP_mem : P ∈ Polynomial.residualPolySet ℂ (l + m) := residualPoly_test_degree_mul hqm
    (hNJ_card ▸ hq_deg) hq0 (hNJ_card ▸ hΛ_card)
    (hNJ_card ▸ (Multiset.card_le_card hNJ_le).trans hp_nat)
  let r₀ := b - A.toEuclideanLin x₀
  have hN0 : (0 : ℂ) ∉ N_J := fun h0 ↦
    hp.zero_notMem_roots (mem_harmonicRitzValues_iff.mp (Multiset.mem_of_le hNJ_le h0))
  have hsΛ_eval : ∀ z : ℂ, sΛ.eval z = ∏ μ ∈ Λ, (1 - z / μ) := fun z ↦ by
    simp only [sΛ, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, div_eq_mul_inv]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hdJ_eval : ∀ z : ℂ, ((N_J.map fun ν : ℂ ↦ 1 - C ν⁻¹ * X).prod).eval z =
      (N_J.map fun ν : ℂ ↦ 1 - z / ν).prod := fun z ↦ by
    rw [eval_multiset_prod, Multiset.map_map]; congr 1
    exact Multiset.map_congr rfl fun _ _ ↦ by
      simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X, div_eq_mul_inv]
      ring
  have hP_sum : (aeval A.toEuclideanLin P) r₀ = ∑ i ∈ cset, (q_m.eval (lam i) *
      harmonicRitzFilter Λ N_J (lam i) * ⟪vHat i, A.gmresResidual b x₀ l⟫_ℂ) • v i := by
    rw [hB.aeval_eq_sum P r₀, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : I ↦ lam i ∉ Λ)]
    have hkill : (∑ i ∈ Finset.univ.filter (fun i : I ↦ ¬ lam i ∉ Λ),
        (P.eval (lam i) * ⟪vHat i, r₀⟫_ℂ) • v i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hiΛ := not_not.mp (Finset.mem_filter.mp hi).2
      have hs0 : sΛ.eval (lam i) = 0 := by
        rw [hsΛ_eval]; exact Finset.prod_eq_zero hiΛ (by simp [div_self (fun h0 ↦ hΛ0 (h0 ▸ hiΛ))])
      simp [P, eval_mul, hs0]
    rw [hkill, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; congr 1
    have hrl : ⟪vHat i, A.gmresResidual b x₀ l⟫_ℂ = p.eval (lam i) * ⟪vHat i, r₀⟫_ℂ := by
      rw [← hp.2, hB.inner_aeval_eq i p r₀]
    have hfac_eval : p.eval (lam i) =
        q.eval (lam i) * (N_J.map fun ν : ℂ ↦ 1 - lam i / ν).prod := by
      rw [← hfac, eval_mul, hdJ_eval]
    calc P.eval (lam i) * ⟪vHat i, r₀⟫_ℂ
        = q_m.eval (lam i) * sΛ.eval (lam i) * q.eval (lam i) * ⟪vHat i, r₀⟫_ℂ := by
            simp [P, eval_mul]
      _ = q_m.eval (lam i) * (harmonicRitzFilter Λ N_J (lam i) *
            (N_J.map fun ν ↦ 1 - lam i / ν).prod) * q.eval (lam i) * ⟪vHat i, r₀⟫_ℂ := by
            rw [hsΛ_eval, harmonicRitzFilter_mul_prod_eq hN0 (hdisj i (Finset.mem_filter.mp hi).2)]
      _ = q_m.eval (lam i) * harmonicRitzFilter Λ N_J (lam i) *
            (q.eval (lam i) * (N_J.map fun ν ↦ 1 - lam i / ν).prod * ⟪vHat i, r₀⟫_ℂ) := by ring
      _ = q_m.eval (lam i) * harmonicRitzFilter Λ N_J (lam i) *
            ⟪vHat i, A.gmresResidual b x₀ l⟫_ℂ := by rw [← hfac_eval, ← hrl]
  refine (norm_gmresResidual_le_of_mem_residualPolySet hA b x₀ (l + m) hP_mem).trans ?_
  rw [hP_sum, Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, norm_mul, norm_mul]
  have hcs : ‖⟪vHat i, A.gmresResidual b x₀ l⟫_ℂ‖ * ‖v i‖ ≤
      eigenvectorCond (vHat i) (v i) * ‖A.gmresResidual b x₀ l‖ := by
    rw [eigenvectorCond_def, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
  calc ‖q_m.eval (lam i)‖ * ‖harmonicRitzFilter Λ N_J (lam i)‖ *
        ‖⟪vHat i, A.gmresResidual b x₀ l⟫_ℂ‖ * ‖v i‖
      = (‖harmonicRitzFilter Λ N_J (lam i)‖ * ‖q_m.eval (lam i)‖) *
          (‖⟪vHat i, A.gmresResidual b x₀ l⟫_ℂ‖ * ‖v i‖) := by ring
    _ ≤ (‖harmonicRitzFilter Λ N_J (lam i)‖ * ‖q_m.eval (lam i)‖) *
          (eigenvectorCond (vHat i) (v i) * ‖A.gmresResidual b x₀ l‖) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = eigenvectorCond (vHat i) (v i) * ‖harmonicRitzFilter Λ N_J (lam i)‖ *
          ‖q_m.eval (lam i)‖ * ‖A.gmresResidual b x₀ l‖ := by ring

/-- **Cao and Dolean--Marchand--Modave--Raynaud Local Harmonic Ritz GMRES Convergence Bound
(cleared-denominator form)**: valid for any diagonalizable `A` and $m \in \mathbb{N}$. -/
theorem norm_gmresResidual_add_le_harmonicRitz {A : Matrix I I ℂ} (hA : IsUnit A)
    {lam : I → ℂ} {v vHat : I → EuclideanSpace ℂ I}
    (hB : A.IsBiorthogonalEigenbasis lam v vHat) {b x₀ : EuclideanSpace ℂ I} {l : ℕ} {p : ℂ[X]}
    (hp : A.IsGmresResidualPoly b x₀ l p) {J : ℕ} {N_J : Multiset ℂ}
    (hNJ_le : N_J ≤ harmonicRitzValues p) (hNJ_card : N_J.card = J)
    {Λ : Finset ℂ} (hΛ0 : (0 : ℂ) ∉ Λ) (hΛ_card : Λ.card ≤ J)
    (hdisj : ∀ i : I, lam i ∉ Λ → ∀ ν ∈ N_J, lam i ≠ ν)
    (hcset : (Finset.univ.filter fun i : I ↦ lam i ∉ Λ).Nonempty) (m : ℕ) :
    let cset := Finset.univ.filter fun i : I ↦ lam i ∉ Λ
    ‖A.gmresResidual b x₀ (l + m)‖ ≤
      (∑ i ∈ cset, eigenvectorCond (vHat i) (v i)) *
        sSup ((fun i : I ↦ ‖harmonicRitzFilter Λ N_J (lam i)‖) '' (cset : Set I)) *
        sInf ((fun q : ℂ[X] ↦ sSup ((fun i : I ↦ ‖q.eval (lam i)‖) '' (cset : Set I))) ''
          Polynomial.residualPolySet ℂ m) * ‖A.gmresResidual b x₀ l‖ := by
  intro cset
  let S_hr : ℝ := sSup ((fun i : I ↦ ‖harmonicRitzFilter Λ N_J (lam i)‖) '' (cset : Set I))
  let K_sum : ℝ := ∑ i ∈ cset, eigenvectorCond (vHat i) (v i)
  have hS_fin := cset.finite_toSet.image (fun i : I ↦ ‖harmonicRitzFilter Λ N_J (lam i)‖)
  obtain ⟨i₀, hi₀⟩ := hcset
  have hS_nn : 0 ≤ S_hr := (norm_nonneg _).trans (le_csSup hS_fin.bddAbove ⟨i₀, hi₀, rfl⟩)
  let C : ℝ := K_sum * S_hr * ‖A.gmresResidual b x₀ l‖
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
    eigenvectorCond_nonneg _ _) hS_nn) (norm_nonneg _)
  have hfor : ∀ q_m ∈ Polynomial.residualPolySet ℂ m, ‖A.gmresResidual b x₀ (l + m)‖ ≤
        C * sSup ((fun i : I ↦ ‖q_m.eval (lam i)‖) '' (cset : Set I)) := fun q_m hqm ↦ by
    have hsum_le : (∑ i ∈ cset, eigenvectorCond (vHat i) (v i) *
        ‖harmonicRitzFilter Λ N_J (lam i)‖ * ‖q_m.eval (lam i)‖) ≤
        K_sum * S_hr * sSup ((fun i : I ↦ ‖q_m.eval (lam i)‖) '' (cset : Set I)) :=
      (Finset.sum_le_sum fun i hi ↦ mul_le_mul (mul_le_mul_of_nonneg_left
        (le_csSup hS_fin.bddAbove ⟨i, hi, rfl⟩) (eigenvectorCond_nonneg _ _))
        (le_csSup (cset.finite_toSet.image (fun i : I ↦ ‖q_m.eval (lam i)‖)).bddAbove
          ⟨i, hi, rfl⟩) (norm_nonneg _)
        (mul_nonneg (eigenvectorCond_nonneg _ _) hS_nn)).trans_eq
        (by rw [← Finset.sum_mul, ← Finset.sum_mul])
    exact (norm_gmresResidual_add_le_sum_harmonicRitz hA hB hp hNJ_le hNJ_card hΛ0 hΛ_card
      hdisj m hqm).trans ((mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)).trans_eq
      (by simp only [C]; ring))
  let E_set : Set ℝ := (fun q : ℂ[X] ↦ sSup ((fun i : I ↦ ‖q.eval (lam i)‖) '' (cset : Set I))) ''
    Polynomial.residualPolySet ℂ m
  have hE_ne : E_set.Nonempty := ⟨_, ⟨1, Polynomial.one_mem_residualPolySet m, rfl⟩⟩
  have hle_inf : ‖A.gmresResidual b x₀ (l + m)‖ ≤ C * sInf E_set := by
    rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
    · obtain ⟨_, ⟨q₀, hq₀, _⟩⟩ := hE_ne; have h0 := hfor q₀ hq₀
      rw [← hC0, zero_mul] at h0 ⊢; exact h0
    · exact (div_le_iff₀' hC_pos).mp (le_csInf hE_ne fun _ ⟨q_m, hqm, he⟩ ↦
        he ▸ (div_le_iff₀' hC_pos).mpr (hfor q_m hqm))
  exact hle_inf.trans_eq (by simp only [C]; ring)

/-- **Cao and Dolean--Marchand--Modave--Raynaud Local Harmonic Ritz GMRES Convergence Bound
(ratio form)**: valid whenever $r_l \ne 0$. -/
theorem div_norm_gmresResidual_add_le_harmonicRitz {A : Matrix I I ℂ} (hA : IsUnit A)
    {lam : I → ℂ} {v vHat : I → EuclideanSpace ℂ I}
    (hB : A.IsBiorthogonalEigenbasis lam v vHat) {b x₀ : EuclideanSpace ℂ I} {l : ℕ} {p : ℂ[X]}
    (hp : A.IsGmresResidualPoly b x₀ l p) (hrl : A.gmresResidual b x₀ l ≠ 0)
    {J : ℕ} {N_J : Multiset ℂ}
    (hNJ_le : N_J ≤ harmonicRitzValues p) (hNJ_card : N_J.card = J)
    {Λ : Finset ℂ} (hΛ0 : (0 : ℂ) ∉ Λ) (hΛ_card : Λ.card ≤ J)
    (hdisj : ∀ i : I, lam i ∉ Λ → ∀ ν ∈ N_J, lam i ≠ ν)
    (hcset : (Finset.univ.filter fun i : I ↦ lam i ∉ Λ).Nonempty) (m : ℕ) :
    let cset := Finset.univ.filter fun i : I ↦ lam i ∉ Λ
    ‖A.gmresResidual b x₀ (l + m)‖ / ‖A.gmresResidual b x₀ l‖ ≤
      (∑ i ∈ cset, eigenvectorCond (vHat i) (v i)) *
        sSup ((fun i : I ↦ ‖harmonicRitzFilter Λ N_J (lam i)‖) '' (cset : Set I)) *
        sInf ((fun q : ℂ[X] ↦ sSup ((fun i : I ↦ ‖q.eval (lam i)‖) '' (cset : Set I))) ''
          Polynomial.residualPolySet ℂ m) :=
  (div_le_iff₀ (norm_pos_iff.mpr hrl)).mpr
    (norm_gmresResidual_add_le_harmonicRitz hA hB hp hNJ_le hNJ_card hΛ0 hΛ_card hdisj hcset m)

/-- **Simple-spectrum specialization** over $\Lambda^{\mathrm{c}} = \sigma(A) \setminus \Lambda$. -/
theorem div_norm_gmresResidual_add_le_harmonicRitz_of_injective
    {A : Matrix I I ℂ} (hA : IsUnit A)
    {lam : I → ℂ} {v vHat : I → EuclideanSpace ℂ I}
    (hB : A.IsBiorthogonalEigenbasis lam v vHat) (hlam : Function.Injective lam)
    {b x₀ : EuclideanSpace ℂ I} {l : ℕ} {p : ℂ[X]}
    (hp : A.IsGmresResidualPoly b x₀ l p) (hrl : A.gmresResidual b x₀ l ≠ 0)
    {J : ℕ} {N_J : Multiset ℂ}
    (hNJ_le : N_J ≤ harmonicRitzValues p) (hNJ_card : N_J.card = J)
    {Λ : Finset ℂ} (hΛ_sub : Λ ⊆ Finset.univ.image lam) (hΛ_card : Λ.card = J)
    (hdisj : ∀ μ ∈ (Finset.univ.image lam) \ Λ, ∀ ν ∈ N_J, μ ≠ ν)
    (hcΛ : ((Finset.univ.image lam) \ Λ).Nonempty) (m : ℕ) :
    let cΛ := (Finset.univ.image lam) \ Λ
    ‖A.gmresResidual b x₀ (l + m)‖ / ‖A.gmresResidual b x₀ l‖ ≤
      (∑ μ ∈ cΛ, if h : ∃ i : I, lam i = μ then
          eigenvectorCond (vHat h.choose) (v h.choose) else 0) *
        sSup ((fun μ : ℂ ↦ ‖harmonicRitzFilter Λ N_J μ‖) '' (cΛ : Set ℂ)) *
        sInf ((fun q : ℂ[X] ↦ sSup ((fun μ : ℂ ↦ ‖q.eval μ‖) '' (cΛ : Set ℂ))) ''
          Polynomial.residualPolySet ℂ m) := by
  classical
  intro cΛ
  have hΛ0 : (0 : ℂ) ∉ Λ := fun h0 ↦ by
    rcases Finset.mem_image.mp (hΛ_sub h0) with ⟨i, -, hi⟩; exact hB.eigval_ne_zero hA i hi
  let cset := Finset.univ.filter fun i : I ↦ lam i ∉ Λ
  have himg_fin : cset.image lam = cΛ := by
    ext μ; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, cset, cΛ,
      Finset.mem_sdiff]
    exact ⟨fun ⟨i, hi, hμ⟩ ↦ ⟨⟨i, hμ⟩, hμ ▸ hi⟩, fun ⟨⟨i, hμ⟩, hnot⟩ ↦ ⟨i, hμ.symm ▸ hnot, hμ⟩⟩
  have hsum_eq : (∑ μ ∈ cΛ, if h : ∃ i : I, lam i = μ then
      eigenvectorCond (vHat h.choose) (v h.choose) else 0) =
      ∑ i ∈ cset, eigenvectorCond (vHat i) (v i) := by
    rw [← himg_fin, Finset.sum_image (fun _ _ _ _ h ↦ hlam h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hex : ∃ j : I, lam j = lam i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte, hlam hex.choose_spec]
  have himg_eq : ∀ f : ℂ → ℝ, (fun i : I ↦ f (lam i)) '' (cset : Set I) = f '' (cΛ : Set ℂ) :=
    fun f ↦ by
      ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, cset, cΛ, Finset.mem_sdiff, Finset.mem_image]
      exact ⟨fun ⟨i, hi, hy⟩ ↦ ⟨lam i, ⟨⟨i, rfl⟩, hi⟩, hy⟩,
        fun ⟨μ, ⟨⟨i, hi_eq⟩, hμ⟩, hy⟩ ↦ ⟨i, hi_eq ▸ hμ, by rwa [hi_eq]⟩⟩
  obtain ⟨μ₀, hμ₀⟩ := id hcΛ; obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hμ₀).1
  have hbound := div_norm_gmresResidual_add_le_harmonicRitz hA hB hp hrl hNJ_le hNJ_card hΛ0
    hΛ_card.le (fun i hi ν hν ↦ hdisj (lam i) (Finset.mem_sdiff.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩) ν hν)
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [hi₀] using (Finset.mem_sdiff.mp hμ₀).2⟩⟩ m
  dsimp only [cset] at hbound; simp only [hsum_eq, ← himg_eq]; exact hbound

end HarmonicRitzConvergence

/-! ### 5. Concrete non-normal, stagnation, spectral-overlap, and sharpness witnesses -/

section Witnesses

private lemma isUnit_of_mul_eq_one {n : ℕ} {V W : Matrix (Fin n) (Fin n) ℂ} (hVW : V * W = 1) :
    IsUnit V := isUnit_iff_exists_inv.mpr ⟨W, hVW⟩

private lemma isUnit_diagonal_of_ne_zero {n : ℕ} {d : Fin n → ℂ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (diagonal d) := isUnit_of_mul_eq_one (by
  rw [diagonal_mul_diagonal]
  exact (congr_arg diagonal (funext fun i ↦ mul_inv_cancel₀ (hd i))).trans diagonal_one)

private lemma natDegree_one_sub_C_mul_X {c : ℂ} (hc : c ≠ 0) : (1 - C c * X).natDegree = 1 := by
  have h1 : 1 - C c * X = -(C c * X) + C 1 := by rw [C_1]; ring
  rw [h1, natDegree_add_C, natDegree_neg, natDegree_C_mul hc, natDegree_X]

private lemma one_le_krylovBreakdownIdx_of_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {b : EuclideanSpace ℂ (Fin n)} (hb : b ≠ 0) : 1 ≤ A.krylovBreakdownIdx b :=
  Nat.pos_of_ne_zero (mt (krylovBreakdownIdx_eq_zero_iff A b).mp hb)

private lemma sInf_eval_one_le {I : Type*} {S : Set I} (hS : S.Nonempty) (hfin : S.Finite)
    (f : I → ℂ) (c : ℂ) {M : ℝ} (hM : ∀ i ∈ S, ‖(1 - C c * X).eval (f i)‖ ≤ M) :
    sInf ((fun q : ℂ[X] ↦ sSup ((fun i : I ↦ ‖q.eval (f i)‖) '' S)) ''
      Polynomial.residualPolySet ℂ 1) ≤ M :=
  csInf_le_of_le ⟨0, fun _ ⟨_, _, hq⟩ ↦ hq ▸ (norm_nonneg _).trans
    (le_csSup (hfin.image _).bddAbove ⟨hS.some, hS.some_mem, rfl⟩)⟩
    ⟨1 - C c * X, Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr
      ⟨C c, Polynomial.mem_degreeLT.mpr (degree_C_le.trans_lt (by simp)), by ring⟩, rfl⟩
    (csSup_le (hS.image _) (by rintro _ ⟨i, hi, rfl⟩; exact hM i hi))

private lemma sInf_eval_one_nonneg {I : Type*} {S : Set I} (hS : S.Nonempty) (hfin : S.Finite)
    (f : I → ℂ) : 0 ≤ sInf ((fun q : ℂ[X] ↦ sSup ((fun i : I ↦ ‖q.eval (f i)‖) '' S)) ''
      Polynomial.residualPolySet ℂ 1) :=
  le_csInf ⟨_, ⟨1, Polynomial.one_mem_residualPolySet 1, rfl⟩⟩ fun _ ⟨_, _, hq⟩ ↦ hq ▸
    (norm_nonneg _).trans (le_csSup (hfin.image _).bddAbove ⟨hS.some, hS.some_mem, rfl⟩)

private lemma inner_quad_single (a b c d x y z w : ℂ) :
    ⟪a • EuclideanSpace.single (1 : Fin 9) (1 : ℂ) + b • EuclideanSpace.single (3 : Fin 9) (1 : ℂ)
        + c • EuclideanSpace.single (5 : Fin 9) (1 : ℂ) +
        d • EuclideanSpace.single (7 : Fin 9) (1 : ℂ),
      x • EuclideanSpace.single (1 : Fin 9) (1 : ℂ) + y • EuclideanSpace.single (3 : Fin 9) (1 : ℂ)
        + z • EuclideanSpace.single (5 : Fin 9) (1 : ℂ) +
        w • EuclideanSpace.single (7 : Fin 9) (1 : ℂ)⟫_ℂ =
      x * star a + y * star b + z * star c + w * star d := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, PiLp.single_apply, ← RCLike.star_def]; norm_num

private lemma norm_gmresResidual_two_ge_of_orth {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : IsUnit A) {b u : EuclideanSpace ℂ I}
    (hu1 : ⟪u, A.toEuclideanLin b⟫_ℂ = 0) (hu2 : ⟪u, (A.toEuclideanLin ^ 2) b⟫_ℂ = 0) :
    ‖⟪u, b⟫_ℂ‖ ≤ ‖u‖ * ‖A.gmresResidual b 0 2‖ := by
  obtain ⟨p₂, hp₂⟩ := exists_isGmresResidualPoly hA b 0 2
  obtain ⟨q, hq_deg, rfl⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hp₂.1
  have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X := by
    ext k; rcases k with _ | _ | k
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_degree_lt ((Polynomial.mem_degreeLT.mp hq_deg).trans_le
        (by exact_mod_cast (by omega : 2 ≤ k + 2)))]
  have hr₂ : A.gmresResidual b 0 2 = b - q.coeff 0 • A.toEuclideanLin b -
      q.coeff 1 • (A.toEuclideanLin ^ 2) b := by
    rw [← hp₂.2, map_zero, sub_zero, hq_eq]
    simp [map_sub, map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, sq,
      mul_apply_eq_comp]; abel
  have hinner : ⟪u, A.gmresResidual b 0 2⟫_ℂ = ⟪u, b⟫_ℂ := by
    rw [hr₂, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hu1, hu2]; simp
  exact hinner ▸ norm_inner_le_norm u (A.gmresResidual b 0 2)

/-- Positive non-normal diagonalizable `Fin 3` witness verifying the unique step-`1` harmonic
Ritz value `725 / 21` and strict local contraction via
`div_norm_gmresResidual_add_le_harmonicRitz`. -/
theorem exists_harmonicRitz_local_bound_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (b : EuclideanSpace ℂ (Fin 3)),
      IsUnit A ∧ Aᴴ * A ≠ A * Aᴴ ∧ (∃ V : Matrix (Fin 3) (Fin 3) ℂ, IsUnit V ∧
        A = V * Matrix.diagonal ![1, 2, 20] * V⁻¹) ∧ 1 ≤ A.krylovBreakdownIdx b ∧
        A.IsGmresResidualPoly b 0 1 (1 - C (21 / 725 : ℂ) * X) ∧
        (1 - C (21 / 725 : ℂ) * X).natDegree = 1 ∧
        harmonicRitzValues (1 - C (21 / 725 : ℂ) * X) = {725 / 21} ∧
        A.gmresResidual b 0 1 ≠ 0 ∧ A.gmresResidual b 0 2 ≠ 0 ∧
        0 < ‖A.gmresResidual b 0 2‖ / ‖A.gmresResidual b 0 1‖ ∧
        ‖A.gmresResidual b 0 2‖ / ‖A.gmresResidual b 0 1‖ ≤
          (1 + Real.sqrt 2) * (2755 / 2816) * (1 / 3) ∧
        (1 + Real.sqrt 2) * (2755 / 2816) * (1 / 3) < 1 := by
  let lam : Fin 3 → ℂ := ![1, 2, 20]
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 2, 18], ![0, 0, 20]]
  let V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]]
  let W : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 1, -1], ![0, 0, 1]]
  let b : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
  have hVW : V * W = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, W, Matrix.mul_apply, Fin.sum_univ_three]
  have hV := isUnit_of_mul_eq_one hVW; have hVinv : V⁻¹ = W := Matrix.inv_eq_right_inv hVW
  have hAdiag : A = V * diagonal lam * V⁻¹ := by
    rw [hVinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, V, W, lam, Matrix.mul_apply, vecMul_diagonal, Fin.sum_univ_three]; norm_num
  have hA : IsUnit A := hAdiag ▸ (hV.mul (isUnit_diagonal_of_ne_zero fun i ↦ by
    fin_cases i <;> norm_num [lam])).mul (Matrix.isUnit_nonsing_inv_iff.mpr hV)
  have hnonnorm : Aᴴ * A ≠ A * Aᴴ := fun h ↦ by
    have h12 := congr_fun (congr_fun h 1) 2
    simp only [A, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h12; norm_num at h12
  have hb0 : b ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℂ (Fin 3) ↦ z 0) h; simp [b] at h0
  have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![1, 18, 20] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [toEuclideanLin, toLpLin_apply, A, b]
  have hA2b : (A.toEuclideanLin ^ 2) b = WithLp.toLp 2 ![1, 396, 400] := by
    change A.toEuclideanLin (A.toEuclideanLin b) = _; rw [hAb]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [toEuclideanLin, toLpLin_apply, A] <;> norm_num
  have horth1 : ⟪A.toEuclideanLin b, b - (21 / 725 : ℂ) • A.toEuclideanLin b⟫_ℂ = 0 := by
    rw [hAb]; simp [PiLp.inner_apply, Fin.sum_univ_three, b, map_ofNat]; norm_num
  have hp1 := isGmresResidualPoly_one_of_orth hA (x₀ := 0)
    (by simpa only [map_zero, sub_zero] using hb0) (by simpa only [map_zero, sub_zero] using horth1)
  let u : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![-360, -190, 189]
  have hu1 : ⟪u, A.toEuclideanLin b⟫_ℂ = 0 := by
    rw [hAb]; simp [PiLp.inner_apply, Fin.sum_univ_three, u, map_ofNat]; norm_num
  have hu2 : ⟪u, (A.toEuclideanLin ^ 2) b⟫_ℂ = 0 := by
    rw [hA2b]; simp [PiLp.inner_apply, Fin.sum_univ_three, u, map_ofNat]; norm_num
  have hub : ‖⟪u, b⟫_ℂ‖ = 171 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, u, b, map_ofNat]; norm_num
  have hr2_pos : 0 < ‖A.gmresResidual b 0 2‖ := by
    have hge := norm_gmresResidual_two_ge_of_orth hA hu1 hu2; by_contra! hle
    have h0 : ‖A.gmresResidual b 0 2‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [hub, h0, mul_zero] at hge; norm_num at hge
  have hr1_pos : 0 < ‖A.gmresResidual b 0 1‖ :=
    hr2_pos.trans_le (gmresResidual_antitone hA b 0 (by decide))
  let Λ : Finset ℂ := {20}; let N_J : Multiset ℂ := {725 / 21}
  have hp1_hr : harmonicRitzValues (1 - C (21 / 725 : ℂ) * X) = N_J := by
    rw [harmonicRitzValues_one_sub_C_mul_X (by norm_num)]; norm_num [N_J]
  have hbound := div_norm_gmresResidual_add_le_harmonicRitz hA
    (isBiorthogonalEigenbasis_of_conj_diagonal hV hAdiag) (x₀ := 0) (J := 1) (Λ := Λ)
    (N_J := N_J) hp1 (by simpa only [map_zero, sub_zero] using norm_ne_zero_iff.mp hr1_pos.ne')
    (by rw [hp1_hr]) (by simp [N_J]) (by norm_num [Λ]) (by simp [Λ]) (fun i hi ν hν ↦ by
      fin_cases i <;> [skip; skip; simp [lam, Λ] at hi] <;>
        (simp only [N_J, Multiset.mem_singleton] at hν; rw [hν]; norm_num [lam]))
    ⟨0, by simp [lam]; norm_num [Λ]⟩ 1
  dsimp only at hbound
  let cset := Finset.univ.filter fun i : Fin 3 ↦ lam i ∉ Λ
  have hcset_eq : cset = {0, 1} := by ext i; fin_cases i <;> simp [cset, lam] <;> norm_num [Λ]
  have hK : (∑ i ∈ cset, eigenvectorCond ((V⁻¹)ᴴ.toEuclideanLin (EuclideanSpace.single i 1))
      (V.toEuclideanLin (EuclideanSpace.single i 1))) = 1 + Real.sqrt 2 := by
    rw [hcset_eq, Finset.sum_pair (by decide), eigenvectorCond_def, eigenvectorCond_def]
    rw [show ‖(V⁻¹)ᴴ.toEuclideanLin (EuclideanSpace.single (0 : Fin 3) 1)‖ = 1 by
      simp [EuclideanSpace.norm_eq, toEuclideanLin, toLpLin_apply, Fin.sum_univ_three, hVinv, W,
        EuclideanSpace.single],
      show ‖V.toEuclideanLin (EuclideanSpace.single (0 : Fin 3) 1)‖ = 1 by
      simp [EuclideanSpace.norm_eq, toEuclideanLin, toLpLin_apply, Fin.sum_univ_three, V,
        EuclideanSpace.single],
      show ‖(V⁻¹)ᴴ.toEuclideanLin (EuclideanSpace.single (1 : Fin 3) 1)‖ = Real.sqrt 2 by
      rw [EuclideanSpace.norm_eq]; congr 1
      simp [toEuclideanLin, toLpLin_apply, Fin.sum_univ_three, hVinv, W,
        EuclideanSpace.single]; norm_num,
      show ‖V.toEuclideanLin (EuclideanSpace.single (1 : Fin 3) 1)‖ = 1 by
      simp [EuclideanSpace.norm_eq, toEuclideanLin, toLpLin_apply, Fin.sum_univ_three, V,
        EuclideanSpace.single]]; ring
  have hS_le : sSup ((fun i : Fin 3 ↦ ‖harmonicRitzFilter Λ N_J (lam i)‖) '' (cset : Set (Fin 3)))
      ≤ 2755 / 2816 := csSup_le ⟨_, ⟨0, by simp [cset, lam, Λ], rfl⟩⟩ (by
    rintro _ ⟨i, hi, rfl⟩; rw [hcset_eq] at hi; rcases Finset.mem_insert.mp hi with rfl | hi1
    · norm_num [harmonicRitzFilter_def, lam, Λ, N_J]
    · rw [Finset.mem_singleton.mp hi1]; norm_num [harmonicRitzFilter_def, lam, Λ, N_J])
  have hE_le := sInf_eval_one_le ⟨0, by simp [cset, lam, Λ]⟩ cset.finite_toSet lam (2 / 3)
    (M := 1 / 3) (fun i hi ↦ by
      rw [hcset_eq] at hi; rcases Finset.mem_insert.mp hi with rfl | hi1
      · norm_num [lam]
      · rw [Finset.mem_singleton.mp hi1]; norm_num [lam])
  have hE_nn := sInf_eval_one_nonneg ⟨0, by simp [cset, lam, Λ]⟩ cset.finite_toSet lam
  have hcomb : (1 + Real.sqrt 2) * (2755 / 2816) * (1 / 3) < 1 := by
    have hsq2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); nlinarith
  have hfin_bound : ‖A.gmresResidual b 0 2‖ / ‖A.gmresResidual b 0 1‖ ≤
      (1 + Real.sqrt 2) * (2755 / 2816) * (1 / 3) := by
    have hbound' : ‖A.gmresResidual b 0 2‖ / ‖A.gmresResidual b 0 1‖ ≤
        (∑ i ∈ cset, eigenvectorCond ((V⁻¹)ᴴ.toEuclideanLin (EuclideanSpace.single i 1))
          (V.toEuclideanLin (EuclideanSpace.single i 1))) *
        sSup ((fun i : Fin 3 ↦ ‖harmonicRitzFilter Λ N_J (lam i)‖) '' (cset : Set (Fin 3))) *
        sInf ((fun q : ℂ[X] ↦ sSup ((fun i : Fin 3 ↦ ‖q.eval (lam i)‖) ''
          (cset : Set (Fin 3)))) '' Polynomial.residualPolySet ℂ 1) := by simpa [cset] using hbound
    exact hbound'.trans (by
      rw [hK]; exact mul_le_mul (mul_le_mul_of_nonneg_left hS_le (by positivity)) hE_le hE_nn
        (mul_nonneg (by positivity) (by norm_num)))
  exact ⟨A, b, hA, hnonnorm, ⟨V, hV, hAdiag⟩, one_le_krylovBreakdownIdx_of_ne_zero A hb0, hp1,
    natDegree_one_sub_C_mul_X (by norm_num), hp1_hr, norm_ne_zero_iff.mp hr1_pos.ne',
    norm_ne_zero_iff.mp hr2_pos.ne', div_pos hr2_pos hr1_pos, hfin_bound, hcomb⟩

/-- Unitary cyclic permutation `3 × 3` stagnation witness: $r_1 = r_0$ with `natDegree p₁ = 0 < 1`
and `harmonicRitzValues p₁ = 0`. -/
theorem exists_gmresResidual_stagnation_unitary_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (b : EuclideanSpace ℂ (Fin 3)),
      A ∈ unitaryGroup (Fin 3) ℂ ∧ IsUnit A ∧ 1 ≤ A.krylovBreakdownIdx b ∧
        A.gmresResidual b 0 1 = A.gmresResidual b 0 0 ∧ ‖A.gmresResidual b 0 1‖ = 1 ∧
        A.IsGmresResidualPoly b 0 1 1 ∧ (1 : ℂ[X]).natDegree < 1 ∧
        harmonicRitzValues (1 : ℂ[X]) = 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  let b : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  have hU : A ∈ unitaryGroup (Fin 3) ℂ := mem_unitaryGroup_iff'.mpr (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three])
  have hA := isUnit_of_mul_eq_one (mem_unitaryGroup_iff.mp hU)
  have hb0 : b ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℂ (Fin 3) ↦ z 0) h; simp [b] at h0
  have hAb : A.toEuclideanLin b = EuclideanSpace.single 1 1 := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [toEuclideanLin, toLpLin_apply, A, b, EuclideanSpace.single]
  have horth : ⟪A.toEuclideanLin b, b - (0 : ℂ) • A.toEuclideanLin b⟫_ℂ = 0 := by
    rw [hAb]; simp [b, EuclideanSpace.inner_single_left]
  have hp1 : A.IsGmresResidualPoly b 0 1 1 := by
    have h := isGmresResidualPoly_one_of_orth hA (x₀ := 0)
      (by simpa only [map_zero, sub_zero] using hb0)
      (by simpa only [map_zero, sub_zero] using horth)
    simpa only [map_zero, zero_mul, sub_zero] using h
  have hr1 : A.gmresResidual b 0 1 = A.gmresResidual b 0 0 := by
    rw [← hp1.2, gmresResidual_zero]; simp
  exact ⟨A, b, hU, hA, one_le_krylovBreakdownIdx_of_ne_zero A hb0, hr1,
    by rw [hr1, gmresResidual_zero, map_zero, sub_zero]; simp [b], hp1, by simp,
    by simp [harmonicRitzValues_def]⟩

/-- Diagonal SPD `4 × 4` spectral-overlap witness: `2 ∈ harmonicRitzValues p₁` and
`2 ∈ σ(A) \ {1}`. -/
theorem exists_harmonicRitzValue_mem_spectrum_diag_fin_four :
    let lam : Fin 4 → ℂ := ![1, 2, 3, 6]
    let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal lam
    let b : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![6, 1, 2, 1]
    let p₁ : ℂ[X] := 1 - C (1 / 2 : ℂ) * X
    A.PosDef ∧ IsUnit A ∧ 1 ≤ A.krylovBreakdownIdx b ∧ A.IsGmresResidualPoly b 0 1 p₁ ∧
      p₁.natDegree = 1 ∧ harmonicRitzValues p₁ = {2} ∧ (2 : ℂ) ∈ Set.range lam ∧
      (2 : ℂ) ∈ (Finset.univ.image lam) \ ({1} : Finset ℂ) := by
  dsimp only; let lam : Fin 4 → ℂ := ![1, 2, 3, 6]; let A := Matrix.diagonal lam
  let b : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![6, 1, 2, 1]
  have hpos : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [lam]
  have hb0 : b ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℂ (Fin 4) ↦ z 0) h; simp [b] at h0
  have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![6, 2, 6, 6] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [toEuclideanLin, toLpLin_apply, mulVec_diagonal, A, lam, b]; norm_num
  have horth : ⟪A.toEuclideanLin b, b - (1 / 2 : ℂ) • A.toEuclideanLin b⟫_ℂ = 0 := by
    rw [hAb]; simp [PiLp.inner_apply, Fin.sum_univ_four, b, map_ofNat]; norm_num
  exact ⟨hpos, hpos.isUnit, one_le_krylovBreakdownIdx_of_ne_zero A hb0,
    isGmresResidualPoly_one_of_orth hpos.isUnit (x₀ := 0)
      (by simpa only [map_zero, sub_zero] using hb0)
      (by simpa only [map_zero, sub_zero] using horth),
    natDegree_one_sub_C_mul_X (by norm_num),
    by rw [harmonicRitzValues_one_sub_C_mul_X (by norm_num)]; norm_num, ⟨1, rfl⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 1), by norm_num⟩⟩

/-- Repeated-eigenvalue `9 × 9` sharpness witness: `A` is invertible and diagonalizable, `p₁` has
degree `1` with unique HR value `2003125 / 79 ∉ σ(A)`, each `λ ∈ {38, 39, 41, 42}` admits a
left/right eigenvector pair with `κ = 1`, yet the simple-spectrum prefactor `|Λ^c| = 4` fails. -/
theorem exists_harmonicRitz_repeated_eigenvalue_sharpness_fin_nine :
    let lam : Fin 9 → ℂ := ![38, 38, 39, 39, 41, 41, 42, 42, 40]
    let A : Matrix (Fin 9) (Fin 9) ℂ :=
      Matrix.diagonal lam + Matrix.single 3 1 (-1000) + Matrix.single 7 5 (-1000)
    let b : EuclideanSpace ℂ (Fin 9) := EuclideanSpace.single 1 1 + EuclideanSpace.single 5 1
    let Λ : Finset ℂ := {40}; let p₁ : ℂ[X] := 1 - C (79 / 2003125 : ℂ) * X
    let ν₁ : ℂ := 2003125 / 79; let cΛ := (Finset.univ.image lam) \ Λ
    IsUnit A ∧ (∃ V : Matrix (Fin 9) (Fin 9) ℂ, IsUnit V ∧ A = V * Matrix.diagonal lam * V⁻¹) ∧
      1 ≤ A.krylovBreakdownIdx b ∧ A.IsGmresResidualPoly b 0 1 p₁ ∧ p₁.natDegree = 1 ∧
      harmonicRitzValues p₁ = {ν₁} ∧ (∀ i : Fin 9, lam i ≠ ν₁) ∧ A.gmresResidual b 0 1 ≠ 0 ∧
      (∀ k ∈ ({0, 2, 4, 6} : Finset (Fin 9)), let e := EuclideanSpace.single k (1 : ℂ)
        A.toEuclideanLin e = lam k • e ∧ Aᴴ.toEuclideanLin e = star (lam k) • e ∧
        ⟪e, e⟫_ℂ = 1 ∧ eigenvectorCond e e = 1) ∧
      (cΛ.card : ℝ) * sSup ((fun μ : ℂ ↦ ‖harmonicRitzFilter Λ {ν₁} μ‖) '' (cΛ : Set ℂ)) *
        sInf ((fun q : ℂ[X] ↦ sSup ((fun μ : ℂ ↦ ‖q.eval μ‖) '' (cΛ : Set ℂ))) ''
          Polynomial.residualPolySet ℂ 1) <
        ‖A.gmresResidual b 0 2‖ / ‖A.gmresResidual b 0 1‖ := by
  dsimp only
  let lam : Fin 9 → ℂ := ![38, 38, 39, 39, 41, 41, 42, 42, 40]
  let A : Matrix (Fin 9) (Fin 9) ℂ :=
    Matrix.diagonal lam + Matrix.single 3 1 (-1000) + Matrix.single 7 5 (-1000)
  let V : Matrix (Fin 9) (Fin 9) ℂ := 1 + Matrix.single 3 1 1000 + Matrix.single 7 5 1000
  let W : Matrix (Fin 9) (Fin 9) ℂ := 1 - Matrix.single 3 1 1000 - Matrix.single 7 5 1000
  let b : EuclideanSpace ℂ (Fin 9) := EuclideanSpace.single 1 1 + EuclideanSpace.single 5 1
  have h13 : (1 : Fin 9) ≠ 3 := by decide
  have h17 : (1 : Fin 9) ≠ 7 := by decide
  have h53 : (5 : Fin 9) ≠ 3 := by decide
  have h57 : (5 : Fin 9) ≠ 7 := by decide
  have hVW : V * W = 1 := by
    simp only [V, W, add_mul, mul_sub, mul_one, one_mul, single_mul_single_of_ne _ _ _ _ h13,
      single_mul_single_of_ne _ _ _ _ h17, single_mul_single_of_ne _ _ _ _ h53,
      single_mul_single_of_ne _ _ _ _ h57]; abel
  have hV := isUnit_of_mul_eq_one hVW; have hVinv : V⁻¹ = W := Matrix.inv_eq_right_inv hVW
  have hsd : ∀ (i j : Fin 9) (c : ℂ),
      Matrix.single i j c * Matrix.diagonal lam = Matrix.single i j (c * lam j) := fun i j c ↦ by
    ext r s; simp only [Matrix.mul_diagonal, Matrix.single, Matrix.of_apply]
    split_ifs with h <;> simp_all
  have hds : ∀ (i j : Fin 9) (c : ℂ),
      Matrix.diagonal lam * Matrix.single i j c = Matrix.single i j (lam i * c) := fun i j c ↦ by
    ext r s; simp only [Matrix.diagonal_mul, Matrix.single, Matrix.of_apply]
    split_ifs with h <;> simp_all
  have hAdiag : A = V * Matrix.diagonal lam * V⁻¹ := by
    rw [hVinv]; simp only [V, W, add_mul, mul_sub, one_mul, hsd, hds,
      single_mul_single_of_ne _ _ _ _ h13, single_mul_single_of_ne _ _ _ _ h17,
      single_mul_single_of_ne _ _ _ _ h53, single_mul_single_of_ne _ _ _ _ h57]
    ext r s; by_cases hr3 : r = 3 <;> by_cases hs1 : s = 1 <;> by_cases hr7 : r = 7 <;>
      by_cases hs5 : s = 5 <;> simp [A, Matrix.single, lam, hr3, hs1, hr7, hs5, Ne.symm] <;>
      norm_num
  have hA : IsUnit A := hAdiag ▸ (hV.mul (isUnit_diagonal_of_ne_zero fun i ↦ by
    fin_cases i <;> norm_num [lam])).mul (Matrix.isUnit_nonsing_inv_iff.mpr hV)
  have hb0 : b ≠ 0 := fun h ↦ by
    have h1 := congr_arg (fun z : EuclideanSpace ℂ (Fin 9) ↦ z 1) h
    simp [b, EuclideanSpace.single] at h1
  have hsingle_A : ∀ k : Fin 9, A.toEuclideanLin (EuclideanSpace.single k 1) =
      lam k • EuclideanSpace.single k 1 +
      (if k = 1 then (-1000 : ℂ) • EuclideanSpace.single 3 1 else 0) +
      (if k = 5 then (-1000 : ℂ) • EuclideanSpace.single 7 1 else 0) := fun k ↦ by
    apply WithLp.ofLp_injective 2; ext r
    by_cases hk1 : k = 1 <;> by_cases hk5 : k = 5
    · exfalso; exact absurd (hk1.symm.trans hk5) (by decide)
    · subst hk1; simp [A, toEuclideanLin, toLpLin_apply, Matrix.single, EuclideanSpace.single,
        Function.swap, eq_comm]; split_ifs <;> ring
    · subst hk5; simp [A, toEuclideanLin, toLpLin_apply, Matrix.single, EuclideanSpace.single,
        Function.swap, eq_comm]; split_ifs <;> ring
    · simp [A, toEuclideanLin, toLpLin_apply, Matrix.single, EuclideanSpace.single, Function.swap,
        hk1, hk5, Ne.symm hk1, Ne.symm hk5]
  have hcsingle : ∀ (i j : Fin 9) (c : ℂ), (Matrix.single i j c)ᴴ = Matrix.single j i (star c) := by
    intro i j c; ext r s; simp only [conjTranspose_apply, Matrix.single, Matrix.of_apply]
    split_ifs with h1 h2 <;> simp_all [and_comm]
  have hsingle_Ah : ∀ k ∈ ({0, 2, 4, 6} : Finset (Fin 9)),
      Aᴴ.toEuclideanLin (EuclideanSpace.single k 1) = star (lam k) • EuclideanSpace.single k 1 :=
    fun k hk ↦ by
      have hk' : k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 := by simpa using hk
      have hk3 : k ≠ 3 := by rcases hk' with rfl | rfl | rfl | rfl <;> decide
      have hk7 : k ≠ 7 := by rcases hk' with rfl | rfl | rfl | rfl <;> decide
      apply WithLp.ofLp_injective 2; ext r
      simp [A, hcsingle, toEuclideanLin, toLpLin_apply, EuclideanSpace.single, hk3.symm, hk7.symm]
  have hAb : A.toEuclideanLin b = (38 : ℂ) • EuclideanSpace.single 1 1 +
      (-1000 : ℂ) • EuclideanSpace.single 3 1 + (41 : ℂ) • EuclideanSpace.single 5 1 +
      (-1000 : ℂ) • EuclideanSpace.single 7 1 := by
    simp only [b, map_add, hsingle_A 1, hsingle_A 5, ↓reduceIte]; norm_num [lam]; abel
  have hA2b : (A.toEuclideanLin ^ 2) b = (1444 : ℂ) • EuclideanSpace.single 1 1 +
      (-77000 : ℂ) • EuclideanSpace.single 3 1 + (1681 : ℂ) • EuclideanSpace.single 5 1 +
      (-83000 : ℂ) • EuclideanSpace.single 7 1 := by
    change A.toEuclideanLin (A.toEuclideanLin b) = _; rw [hAb]
    simp only [map_add, map_smul, hsingle_A 1, hsingle_A 3, hsingle_A 5, hsingle_A 7]
    norm_num [lam]; module
  have hb_quad : b = (1 : ℂ) • EuclideanSpace.single 1 1 + (0 : ℂ) • EuclideanSpace.single 3 1 +
      (1 : ℂ) • EuclideanSpace.single 5 1 + (0 : ℂ) • EuclideanSpace.single 7 1 := by simp [b]
  have horth1 : ⟪A.toEuclideanLin b, b - (79 / 2003125 : ℂ) • A.toEuclideanLin b⟫_ℂ = 0 := by
    rw [hAb, inner_sub_right, inner_smul_right, hb_quad, inner_quad_single, inner_quad_single]
    norm_num
  have hp1 := isGmresResidualPoly_one_of_orth hA (x₀ := 0)
    (by simpa only [map_zero, sub_zero] using hb0) (by simpa only [map_zero, sub_zero] using horth1)
  let u : EuclideanSpace ℂ (Fin 9) := (1000 : ℂ) • EuclideanSpace.single 1 1 +
    (572 : ℂ) • EuclideanSpace.single 3 1 + (1000 : ℂ) • EuclideanSpace.single 5 1 +
    (-493 : ℂ) • EuclideanSpace.single 7 1
  have hu1 : ⟪u, A.toEuclideanLin b⟫_ℂ = 0 := by rw [hAb, inner_quad_single]; norm_num
  have hu2 : ⟪u, (A.toEuclideanLin ^ 2) b⟫_ℂ = 0 := by rw [hA2b, inner_quad_single]; norm_num
  have hub : ‖⟪u, b⟫_ℂ‖ = 2000 := by rw [hb_quad, inner_quad_single]; norm_num
  have hu_sq : ‖u‖ ^ 2 = 2570233 := by
    rw [← RCLike.ofReal_inj (K := ℂ)]; push_cast
    rw [← inner_self_eq_norm_sq_to_K, inner_quad_single]; norm_num
  have hr2_gt_one : 1 < ‖A.gmresResidual b 0 2‖ := by
    have hge := norm_gmresResidual_two_ge_of_orth hA hu1 hu2; rw [hub] at hge
    have hu_lt : ‖u‖ < 1700 := by nlinarith [norm_nonneg u, hu_sq]
    nlinarith [norm_nonneg (A.gmresResidual b 0 2)]
  have hr1_lt_two : ‖A.gmresResidual b 0 1‖ < 2 := by
    have hle := gmresResidual_antitone hA b 0 (Nat.zero_le 1)
    have hr0 : ‖A.gmresResidual b 0 0‖ ^ 2 = 2 := by
      rw [gmresResidual_zero, map_zero, sub_zero, ← RCLike.ofReal_inj (K := ℂ)]
      push_cast; rw [← inner_self_eq_norm_sq_to_K, hb_quad, inner_quad_single]; norm_num
    nlinarith [norm_nonneg (A.gmresResidual b 0 1), norm_nonneg (A.gmresResidual b 0 0)]
  have hr1_pos : 0 < ‖A.gmresResidual b 0 1‖ :=
    (zero_lt_one.trans hr2_gt_one).trans_le (gmresResidual_antitone hA b 0 (by decide))
  let Λ : Finset ℂ := {40}; let cΛ := (Finset.univ.image lam) \ Λ
  have hcΛ_eq : cΛ = {38, 39, 41, 42} := by
    ext μ; simp only [cΛ, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert, Λ]
    constructor
    · rintro ⟨⟨i, hi⟩, hnot⟩; subst hi; fin_cases i <;> simp [lam] at hnot ⊢
    · rintro (rfl | rfl | rfl | rfl) <;>
        [exact ⟨⟨0, by simp [lam]⟩, by norm_num⟩; exact ⟨⟨2, by simp [lam]⟩, by norm_num⟩;
         exact ⟨⟨4, by simp [lam]⟩, by norm_num⟩; exact ⟨⟨6, by simp [lam]⟩, by norm_num⟩]
  have hcΛ_set : (cΛ : Set ℂ) = {38, 39, 41, 42} := by rw [hcΛ_eq]; simp
  have hS_le : sSup ((fun μ : ℂ ↦ ‖harmonicRitzFilter Λ {2003125 / 79} μ‖) ''
      (cΛ : Set ℂ)) ≤ 1 / 19 := csSup_le ⟨_, ⟨38, by rw [hcΛ_eq]; simp, rfl⟩⟩ (by
    rintro _ ⟨μ, hμ, rfl⟩; rw [hcΛ_set] at hμ
    rcases hμ with rfl | rfl | rfl | rfl <;> norm_num [harmonicRitzFilter_def, Λ])
  have hE_le : sInf ((fun q : ℂ[X] ↦ sSup ((fun μ : ℂ ↦ ‖q.eval μ‖) '' (cΛ : Set ℂ))) ''
      Polynomial.residualPolySet ℂ 1) ≤ 1 / 20 := by
    rw [hcΛ_set]; exact sInf_eval_one_le ⟨38, by simp⟩ (by simp) id (1 / 40) (by
      rintro μ (rfl | rfl | rfl | rfl) <;> norm_num)
  have hE_nn : 0 ≤ sInf ((fun q : ℂ[X] ↦ sSup ((fun μ : ℂ ↦ ‖q.eval μ‖) '' (cΛ : Set ℂ))) ''
      Polynomial.residualPolySet ℂ 1) := by
    rw [hcΛ_set]; exact sInf_eval_one_nonneg ⟨38, by simp⟩ (by simp) id
  have hrhs_lt : (cΛ.card : ℝ) *
      sSup ((fun μ : ℂ ↦ ‖harmonicRitzFilter Λ {2003125 / 79} μ‖) '' (cΛ : Set ℂ)) *
      sInf ((fun q : ℂ[X] ↦ sSup ((fun μ : ℂ ↦ ‖q.eval μ‖) '' (cΛ : Set ℂ))) ''
        Polynomial.residualPolySet ℂ 1) < 1 / 2 := by
    have hcard : cΛ.card = 4 := by
      rw [hcΛ_eq, Finset.card_insert_of_notMem (by norm_num),
        Finset.card_insert_of_notMem (by norm_num),
        Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
    have hmul : (4 : ℝ) * sSup ((fun μ : ℂ ↦ ‖harmonicRitzFilter Λ {2003125 / 79} μ‖) ''
        (cΛ : Set ℂ)) * sInf ((fun q : ℂ[X] ↦ sSup ((fun μ : ℂ ↦ ‖q.eval μ‖) '' (cΛ : Set ℂ))) ''
        Polynomial.residualPolySet ℂ 1) ≤ 4 * (1 / 19) * (1 / 20) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS_le (by norm_num)) hE_le hE_nn (by norm_num)
    rw [hcard]; linarith
  refine ⟨hA, ⟨V, hV, hAdiag⟩, one_le_krylovBreakdownIdx_of_ne_zero A hb0, hp1,
    natDegree_one_sub_C_mul_X (by norm_num),
    by rw [harmonicRitzValues_one_sub_C_mul_X (by norm_num)]; norm_num,
    fun i ↦ by fin_cases i <;> norm_num [lam], norm_ne_zero_iff.mp hr1_pos.ne',
    fun k hk ↦ ?_, hrhs_lt.trans ((lt_div_iff₀ hr1_pos).mpr (by linarith))⟩
  have hk' : k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 := by simpa using hk
  have hk1 : k ≠ 1 := by rcases hk' with rfl | rfl | rfl | rfl <;> decide
  have hk5 : k ≠ 5 := by rcases hk' with rfl | rfl | rfl | rfl <;> decide
  refine ⟨by rw [hsingle_A k]; simp [hk1, hk5, lam], hsingle_Ah k hk, by simp,
    by simp [eigenvectorCond_def]⟩

end Witnesses

end Matrix
