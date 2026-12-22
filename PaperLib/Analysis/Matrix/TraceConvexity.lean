module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Peierls' Inequality and Carlen's Trace-Function Convexity Theorem

For finite-dimensional matrix algebras `Matrix m m 𝕜` over an `RCLike` scalar field `𝕜`
($\mathbb{R}$ or $\mathbb{C}$), this module proves Peierls' variational eigenvalue inequality
(Peierls 1938) and Carlen's trace-function convexity theorem (Carlen 2010, *Trace inequalities
and quantum entropy: an introductory course*, Contemp. Math. 529, Theorem 2.10) for Hermitian
matrices via the continuous functional calculus `cfc`, without requiring differentiability of the
scalar convex function `f`:

1. **Spectral convex enclosure**: for Hermitian `A` with `spectrum ℝ A ⊆ I` and convex `I ⊆ ℝ`,
   every Rayleigh quotient `RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜` at a unit vector `u` lies in `I`;
   hence the set `{A | A.IsHermitian ∧ spectrum ℝ A ⊆ I}` is convex.
2. **Peierls' inequality**: for convex `f: ℝ → ℝ` on `I` with `spectrum ℝ A ⊆ I`, every unit
   vector `u` satisfies
   `f (RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜) ≤ RCLike.re ⟪u, (cfc f A).toEuclideanLin u⟫_𝕜`,
   and for any orthonormal basis `(b k)` of `EuclideanSpace 𝕜 m`,
   `∑ k, f (RCLike.re ⟪b k, A.toEuclideanLin (b k)⟫_𝕜) ≤ RCLike.re (cfc f A).trace`.
3. **Carlen's Theorem 2.10**: `A ↦ RCLike.re (cfc f A).trace` is convex on
   `{A: Matrix m m 𝕜 | A.IsHermitian ∧ spectrum ℝ A ⊆ I}` whenever `ConvexOn ℝ I f`. Specializing
   to `I = Set.Icc 0 1` yields convexity on the density matrices `{ρ | ρ.IsDensityMatrix}`. We
   also record polynomial and second-derivative (`f'' ≥ 0` on `(a, b)`) bridge lemmas.
4. **Non-vacuity and sharpness witnesses on `Fin 2`**: explicit non-commuting `2 × 2` density
   matrices realizing strict trace convexity for `f(x) = 2x^2 - x^3/2`, and a sharpness
   counterexample showing convexity fails once the spectrum leaves `[0, 4 / 3]`.

## Main declarations

- `Matrix.trace_eq_sum_inner`, `Matrix.re_trace_eq_sum_inner`,
  `Matrix.IsHermitian.re_inner_cfc_eq_sum`,
  `Matrix.IsHermitian.re_inner_toEuclideanLin_eq_sum_eigenvalues`,
  `Matrix.IsHermitian.re_inner_mem_of_spectrum_subset`,
  `Matrix.IsHermitian.spectrum_convex_combo_subset`,
  `Matrix.convex_setOf_isHermitian_spectrum_subset`.
- `Matrix.IsHermitian.peierls_inequality`, `Matrix.IsHermitian.re_inner_cfc_ge_of_convexOn`,
  `Matrix.IsHermitian.re_inner_cfc_le_of_concaveOn`,
  `Matrix.IsHermitian.re_trace_cfc_eq_sum_inner`,
  `Matrix.IsHermitian.sum_re_inner_le_re_trace_cfc`,
  `Matrix.IsHermitian.sum_re_diag_le_re_trace_cfc`.
- `Matrix.convexOn_re_trace_cfc`, `Matrix.convexOn_re_trace_cfc_univ`,
  `Matrix.convexOn_trace_cfc_real`, `Matrix.concaveOn_re_trace_cfc`,
  `Matrix.PosSemidef.spectrum_subset_Icc_of_re_trace_le`,
  `Matrix.IsDensityMatrix.spectrum_subset_Icc_zero_one`,
  `Matrix.convexOn_re_trace_cfc_isDensityMatrix`,
  `Matrix.re_trace_cfc_pow_eq_re_trace_pow`, `Matrix.re_trace_cfc_const_mul_pow_eq`,
  `Matrix.re_trace_cfc_polynomial_eq`, `Matrix.convexOn_Icc_of_deriv2_nonneg`,
  `Matrix.convexOn_Icc_of_hasDerivAt2_nonneg`.
- `Matrix.convexOn_cubic_sub_half_cube_Icc`, `Matrix.trace_convexity_density_witness_fin_two`,
  `Matrix.not_convexOn_trace_cfc_cubic_fin_two`.

## Source correspondence

- overall section.
- `trace_eq_sum_inner`, `re_trace_eq_sum_inner`,
  `IsHermitian.re_inner_cfc_eq_sum`, `IsHermitian.re_inner_toEuclideanLin_eq_sum_eigenvalues`,
  `IsHermitian.re_inner_mem_of_spectrum_subset`, `IsHermitian.spectrum_convex_combo_subset`,
  `convex_setOf_isHermitian_spectrum_subset`.
- `IsHermitian.peierls_inequality`,
  `IsHermitian.re_inner_cfc_ge_of_convexOn`, `IsHermitian.re_inner_cfc_le_of_concaveOn`,
  `IsHermitian.re_trace_cfc_eq_sum_inner`, `IsHermitian.sum_re_inner_le_re_trace_cfc`,
  `IsHermitian.sum_re_diag_le_re_trace_cfc`.
- `convexOn_re_trace_cfc`,
  `convexOn_re_trace_cfc_univ`, `convexOn_trace_cfc_real`, `concaveOn_re_trace_cfc`.
-
  `PosSemidef.spectrum_subset_Icc_of_re_trace_le`,
  `IsDensityMatrix.spectrum_subset_Icc_zero_one`, `convexOn_re_trace_cfc_isDensityMatrix`,
  `re_trace_cfc_pow_eq_re_trace_pow`, `re_trace_cfc_const_mul_pow_eq`,
  `re_trace_cfc_polynomial_eq`, `convexOn_Icc_of_deriv2_nonneg`,
  `convexOn_Icc_of_hasDerivAt2_nonneg`.
-
  `convexOn_cubic_sub_half_cube_Icc`, `trace_convexity_density_witness_fin_two`,
  `not_convexOn_trace_cfc_cubic_fin_two`.

## References

* Youle Wang, Guangxi Li, Xin Wang, *Variational quantum Gibbs state preparation with a
  truncated Taylor series*, arXiv:2005.08797 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial Set
open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### Section 1: Spectral Expansions, Trace-Basis Identities, and Spectral Convex Enclosure -/

section SpectralEnclosure

variable {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The matrix trace equals the sum of diagonal inner products `⟪b k, M.toEuclideanLin (b k)⟫`
in any orthonormal basis `(b k)` of `EuclideanSpace 𝕜 m`. -/
theorem trace_eq_sum_inner {ι : Type*} [Fintype ι] (M : Matrix m m 𝕜)
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 m)) :
    M.trace = ∑ k, ⟪b k, M.toEuclideanLin (b k)⟫_𝕜 := by
  have htr : M.toEuclideanLin.trace 𝕜 (EuclideanSpace 𝕜 m) = M.trace := by
    rw [LinearMap.trace_eq_matrix_trace 𝕜 (EuclideanSpace.basisFun m 𝕜).toBasis M.toEuclideanLin,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  rw [← htr, LinearMap.trace_eq_sum_inner M.toEuclideanLin b]

/-- The real part of the matrix trace equals `∑ k, RCLike.re ⟪b k, M.toEuclideanLin (b k)⟫` in
any orthonormal basis `(b k)` of `EuclideanSpace 𝕜 m`. -/
theorem re_trace_eq_sum_inner {ι : Type*} [Fintype ι] (M : Matrix m m 𝕜)
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 m)) :
    RCLike.re M.trace = ∑ k, RCLike.re ⟪b k, M.toEuclideanLin (b k)⟫_𝕜 := by
  rw [trace_eq_sum_inner M b, map_sum]

/-- Spectral expansion of the Rayleigh quotient of `cfc f A`: for Hermitian `A`,
`RCLike.re ⟪u, (cfc f A).toEuclideanLin u⟫_𝕜 =`
`∑ i, ‖⟪hA.eigenvectorBasis i, u⟫_𝕜‖ ^ 2 * f (hA.eigenvalues i)`. -/
theorem IsHermitian.re_inner_cfc_eq_sum {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (u : EuclideanSpace 𝕜 m) :
    RCLike.re ⟪u, (cfc f A).toEuclideanLin u⟫_𝕜 =
      ∑ i : m, ‖⟪hA.eigenvectorBasis i, u⟫_𝕜‖ ^ 2 * f (hA.eigenvalues i) := by
  let e := hA.eigenvectorBasis
  have hu : u = ∑ i : m, ⟪e i, u⟫_𝕜 • e i := (e.sum_repr' u).symm
  have hcfc : (cfc f A).toEuclideanLin u =
      ∑ i : m, (⟪e i, u⟫_𝕜 * (f (hA.eigenvalues i) : 𝕜)) • e i := by
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul,
      hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hA.toEuclideanLin_eigenvectorBasis i),
      smul_smul]
  have hinner : ⟪u, (cfc f A).toEuclideanLin u⟫_𝕜 =
      ∑ i : m, ((‖⟪e i, u⟫_𝕜‖ ^ 2 * f (hA.eigenvalues i) : ℝ) : 𝕜) := by
    rw [hcfc, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, mul_assoc, ← inner_conj_symm u (e i), mul_left_comm, RCLike.mul_conj,
      RCLike.ofReal_mul, RCLike.ofReal_pow, mul_comm]
  rw [hinner, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _

/-- Spectral expansion of the Rayleigh quotient of a Hermitian matrix `A`:
`RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 =`
`∑ i, ‖⟪hA.eigenvectorBasis i, u⟫_𝕜‖ ^ 2 * hA.eigenvalues i`. -/
theorem IsHermitian.re_inner_toEuclideanLin_eq_sum_eigenvalues {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) (u : EuclideanSpace 𝕜 m) :
    RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 =
      ∑ i : m, ‖⟪hA.eigenvectorBasis i, u⟫_𝕜‖ ^ 2 * hA.eigenvalues i := by
  have h := hA.re_inner_cfc_eq_sum (fun x ↦ x) u
  rwa [cfc_id' ℝ A hA.isSelfAdjoint] at h

/-- **Spectral convex enclosure for Rayleigh quotients**: if `A` is Hermitian, `I ⊆ ℝ` is convex
with `spectrum ℝ A ⊆ I`, and `‖u‖ = 1`, then `RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ∈ I`. -/
theorem IsHermitian.re_inner_mem_of_spectrum_subset {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    {I : Set ℝ} (hI : Convex ℝ I) (hspec : spectrum ℝ A ⊆ I)
    {u : EuclideanSpace 𝕜 m} (hu : ‖u‖ = 1) :
    RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ∈ I := by
  rw [hA.re_inner_toEuclideanLin_eq_sum_eigenvalues]
  refine hI.sum_mem (fun i _ ↦ sq_nonneg _) ?_ fun i _ ↦
    hspec (hA.eigenvalues_mem_spectrum_real i)
  have hparse := hA.eigenvectorBasis.sum_sq_norm_inner_right u
  rwa [hu, one_pow] at hparse

/-- Real scalar combinations of Hermitian matrices with spectra inside a convex set `I ⊆ ℝ`
retain spectra inside `I`. -/
theorem IsHermitian.spectrum_convex_combo_subset {A B : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {I : Set ℝ} (hI : Convex ℝ I)
    (hAs : spectrum ℝ A ⊆ I) (hBs : spectrum ℝ B ⊆ I)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    spectrum ℝ (a • A + b • B) ⊆ I := by
  have hC : (a • A + b • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all a)).add (hB.smul (IsSelfAdjoint.all b))
  intro x hx
  rw [hC.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  let u : EuclideanSpace 𝕜 m := hC.eigenvectorBasis i
  have hu : ‖u‖ = 1 := hC.eigenvectorBasis.orthonormal.1 i
  have hCu : RCLike.re ⟪u, (a • A + b • B).toEuclideanLin u⟫_𝕜 = hC.eigenvalues i := by
    rw [hC.toEuclideanLin_eigenvectorBasis i, inner_smul_right,
      hC.eigenvectorBasis.inner_eq_one i, mul_one, RCLike.ofReal_re]
  have hlin : RCLike.re ⟪u, (a • A + b • B).toEuclideanLin u⟫_𝕜 =
      a * RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 + b * RCLike.re ⟪u, B.toEuclideanLin u⟫_𝕜 := by
    rw [map_add, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, inner_smul_right, map_add, RCLike.re_ofReal_mul,
      RCLike.re_ofReal_mul]
  rw [← hCu, hlin]
  exact hI (hA.re_inner_mem_of_spectrum_subset hI hAs hu)
    (hB.re_inner_mem_of_spectrum_subset hI hBs hu) ha hb hab

/-- The set of Hermitian matrices with real spectrum contained in a convex set `I ⊆ ℝ` is
convex. -/
theorem convex_setOf_isHermitian_spectrum_subset {I : Set ℝ} (hI : Convex ℝ I) :
    Convex ℝ {A : Matrix m m 𝕜 | A.IsHermitian ∧ spectrum ℝ A ⊆ I} :=
  fun _ hA _ hB _ _ ha hb hab ↦
    ⟨(hA.1.smul (IsSelfAdjoint.all _)).add (hB.1.smul (IsSelfAdjoint.all _)),
      hA.1.spectrum_convex_combo_subset hB.1 hI hA.2 hB.2 ha hb hab⟩

end SpectralEnclosure

/-! ### Section 2: Peierls' Inequality -/

section Peierls

variable {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- **Peierls' inequality** (Rayleigh quotient form): if `A` is Hermitian with `spectrum ℝ A ⊆ I`,
`f : ℝ → ℝ` is convex on `I`, and `u` is a unit vector in `EuclideanSpace 𝕜 m`, then
`f (RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜) ≤ RCLike.re ⟪u, (cfc f A).toEuclideanLin u⟫_𝕜`. -/
theorem IsHermitian.peierls_inequality {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    {I : Set ℝ} (hspec : spectrum ℝ A ⊆ I) {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {u : EuclideanSpace 𝕜 m} (hu : ‖u‖ = 1) :
    f (RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜) ≤ RCLike.re ⟪u, (cfc f A).toEuclideanLin u⟫_𝕜 := by
  rw [hA.re_inner_toEuclideanLin_eq_sum_eigenvalues, hA.re_inner_cfc_eq_sum]
  refine hf.map_sum_le (fun i _ ↦ sq_nonneg _) ?_ fun i _ ↦
    hspec (hA.eigenvalues_mem_spectrum_real i)
  have hparse := hA.eigenvectorBasis.sum_sq_norm_inner_right u
  rwa [hu, one_pow] at hparse

/-- Synonym of `Matrix.IsHermitian.peierls_inequality` with `hf : ConvexOn ℝ I f` preceding
`hspec : spectrum ℝ A ⊆ I`. -/
theorem IsHermitian.re_inner_cfc_ge_of_convexOn {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) (hspec : spectrum ℝ A ⊆ I)
    {u : EuclideanSpace 𝕜 m} (hu : ‖u‖ = 1) :
    f (RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜) ≤ RCLike.re ⟪u, (cfc f A).toEuclideanLin u⟫_𝕜 :=
  hA.peierls_inequality hspec hf hu

/-- Concave dual of Peierls' inequality: if `f` is concave on `I` and `spectrum ℝ A ⊆ I`, then
`RCLike.re ⟪u, (cfc f A).toEuclideanLin u⟫_𝕜 ≤ f (RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜)` for every
unit vector `u`. -/
theorem IsHermitian.re_inner_cfc_le_of_concaveOn {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) (hspec : spectrum ℝ A ⊆ I)
    {u : EuclideanSpace 𝕜 m} (hu : ‖u‖ = 1) :
    RCLike.re ⟪u, (cfc f A).toEuclideanLin u⟫_𝕜 ≤ f (RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜) := by
  have h := hA.peierls_inequality hspec hf.neg hu
  simp only [Pi.neg_apply, cfc_neg, map_neg, LinearMap.neg_apply, inner_neg_right] at h
  exact neg_le_neg_iff.mp h

/-- Trace of `cfc f A` expanded in any orthonormal basis `(b k)` of `EuclideanSpace 𝕜 m`. -/
theorem IsHermitian.re_trace_cfc_eq_sum_inner {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    {ι : Type*} [Fintype ι] (f : ℝ → ℝ)
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 m)) :
    RCLike.re (cfc f A).trace = ∑ k, RCLike.re ⟪b k, (cfc f A).toEuclideanLin (b k)⟫_𝕜 := by
  rw [hA.trace_cfc, map_sum]
  simp_rw [RCLike.ofReal_re, hA.re_inner_cfc_eq_sum f (b _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul]
  have hb : ∑ k : ι, ‖⟪hA.eigenvectorBasis i, b k⟫_𝕜‖ ^ 2 = 1 := by
    have h := b.sum_sq_norm_inner_right (hA.eigenvectorBasis i)
    have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    simp_rw [norm_inner_symm (hA.eigenvectorBasis i) _]
    rwa [hnorm, one_pow] at h
  rw [hb, one_mul]

/-- **Peierls' trace inequality** (basis form): for Hermitian `A` with `spectrum ℝ A ⊆ I`,
convex `f` on `I`, and any orthonormal basis `(b k)` of `EuclideanSpace 𝕜 m`,
`∑ k, f (RCLike.re ⟪b k, A.toEuclideanLin (b k)⟫_𝕜) ≤ RCLike.re (cfc f A).trace`. -/
theorem IsHermitian.sum_re_inner_le_re_trace_cfc {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) (hspec : spectrum ℝ A ⊆ I)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 m)) :
    ∑ k, f (RCLike.re ⟪b k, A.toEuclideanLin (b k)⟫_𝕜) ≤ RCLike.re (cfc f A).trace := by
  rw [hA.re_trace_cfc_eq_sum_inner f b]
  exact Finset.sum_le_sum fun k _ ↦
    hA.peierls_inequality hspec hf (b.orthonormal.1 k)

/-- **Diagonal Peierls inequality**: summing `f` over the real parts of the diagonal entries of a
Hermitian matrix `A` is bounded above by `RCLike.re (cfc f A).trace`. -/
theorem IsHermitian.sum_re_diag_le_re_trace_cfc {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) (hspec : spectrum ℝ A ⊆ I) :
    ∑ i : m, f (RCLike.re (A i i)) ≤ RCLike.re (cfc f A).trace := by
  have hle := hA.sum_re_inner_le_re_trace_cfc hf hspec (EuclideanSpace.basisFun m 𝕜)
  refine hle.trans_eq' (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 2
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, PiLp.ofLp_single, Matrix.mulVec_single_one,
    Matrix.col_apply]

end Peierls

/-! ### Section 3: Carlen's Theorem 2.10, Density Matrices, Polynomials, and `f'' ≥ 0` -/

section CarlenTraceConvexity

variable {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- **Carlen's Theorem 2.10 (Trace-Function Convexity)**: for any convex function `f : ℝ → ℝ`
on a convex set `I ⊆ ℝ`, the trace spectral functional `A ↦ RCLike.re (cfc f A).trace` is
convex on `{A : Matrix m m 𝕜 | A.IsHermitian ∧ spectrum ℝ A ⊆ I}` (no differentiability of `f`
required). -/
theorem convexOn_re_trace_cfc {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) :
    ConvexOn ℝ {A : Matrix m m 𝕜 | A.IsHermitian ∧ spectrum ℝ A ⊆ I}
      (fun A ↦ RCLike.re (cfc f A).trace) := by
  refine ⟨convex_setOf_isHermitian_spectrum_subset hf.1, ?_⟩
  intro A hA B hB a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hA hB
  rcases hA with ⟨hAh, hAs⟩
  rcases hB with ⟨hBh, hBs⟩
  let C : Matrix m m 𝕜 := a • A + b • B
  have hCh : C.IsHermitian :=
    (hAh.smul (IsSelfAdjoint.all a)).add (hBh.smul (IsSelfAdjoint.all b))
  let e := hCh.eigenvectorBasis
  have hCtr : RCLike.re (cfc f C).trace = ∑ k : m, f (hCh.eigenvalues k) := by
    rw [hCh.trace_cfc, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ RCLike.ofReal_re _
  have hCdiag (k : m) : hCh.eigenvalues k =
      a * RCLike.re ⟪e k, A.toEuclideanLin (e k)⟫_𝕜 +
        b * RCLike.re ⟪e k, B.toEuclideanLin (e k)⟫_𝕜 := by
    have h1 : hCh.eigenvalues k = RCLike.re ⟪e k, C.toEuclideanLin (e k)⟫_𝕜 := by
      rw [hCh.toEuclideanLin_eigenvectorBasis k, inner_smul_right,
        hCh.eigenvectorBasis.inner_eq_one k, mul_one, RCLike.ofReal_re]
    rw [h1]
    simp only [C, map_add, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, inner_add_right, inner_smul_right, RCLike.re_ofReal_mul]
  have hsum_pt : ∑ k : m, f (hCh.eigenvalues k) ≤
      ∑ k : m, (a * f (RCLike.re ⟪e k, A.toEuclideanLin (e k)⟫_𝕜) +
        b * f (RCLike.re ⟪e k, B.toEuclideanLin (e k)⟫_𝕜)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := hCh.eigenvectorBasis.orthonormal.1 k
    rw [hCdiag k]
    exact hf.2 (hAh.re_inner_mem_of_spectrum_subset hf.1 hAs hk)
      (hBh.re_inner_mem_of_spectrum_subset hf.1 hBs hk) ha hb hab
  have hpeA := hAh.sum_re_inner_le_re_trace_cfc hf hAs e
  have hpeB := hBh.sum_re_inner_le_re_trace_cfc hf hBs e
  calc RCLike.re (cfc f C).trace
      = ∑ k : m, f (hCh.eigenvalues k) := hCtr
    _ ≤ ∑ k : m, (a * f (RCLike.re ⟪e k, A.toEuclideanLin (e k)⟫_𝕜) +
          b * f (RCLike.re ⟪e k, B.toEuclideanLin (e k)⟫_𝕜)) := hsum_pt
    _ = a * (∑ k : m, f (RCLike.re ⟪e k, A.toEuclideanLin (e k)⟫_𝕜)) +
          b * (∑ k : m, f (RCLike.re ⟪e k, B.toEuclideanLin (e k)⟫_𝕜)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * RCLike.re (cfc f A).trace + b * RCLike.re (cfc f B).trace := by
        gcongr

/-- Global specialization of Carlen's theorem for convex functions `f : ℝ → ℝ` on all of `ℝ`. -/
theorem convexOn_re_trace_cfc_univ {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ {A : Matrix m m 𝕜 | A.IsHermitian}
      (fun A ↦ RCLike.re (cfc f A).trace) := by
  have h := convexOn_re_trace_cfc (m := m) (𝕜 := 𝕜) hf
  convert h using 1
  ext A
  simp

/-- Real-scalar specialization of Carlen's trace-function convexity theorem. -/
theorem convexOn_trace_cfc_real {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) :
    ConvexOn ℝ {A : Matrix m m ℝ | A.IsHermitian ∧ spectrum ℝ A ⊆ I}
      (fun A ↦ (cfc f A).trace) := by
  simpa only [RCLike.re_to_real] using (convexOn_re_trace_cfc (m := m) (𝕜 := ℝ) hf)

/-- Concave dual of Carlen's theorem: if `f` is concave on `I`, then
`A ↦ RCLike.re (cfc f A).trace` is concave on `{A | A.IsHermitian ∧ spectrum ℝ A ⊆ I}`. -/
theorem concaveOn_re_trace_cfc {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) :
    ConcaveOn ℝ {A : Matrix m m 𝕜 | A.IsHermitian ∧ spectrum ℝ A ⊆ I}
      (fun A ↦ RCLike.re (cfc f A).trace) := by
  refine neg_convexOn_iff.mp ?_
  simpa only [Pi.neg_def, cfc_neg, trace_neg, map_neg] using
    convexOn_re_trace_cfc (m := m) (𝕜 := 𝕜) hf.neg

/-- For a positive semidefinite matrix `ρ` with `RCLike.re ρ.trace ≤ M`, every real eigenvalue
lies in `Set.Icc 0 M`. -/
theorem PosSemidef.spectrum_subset_Icc_of_re_trace_le {ρ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) {M : ℝ} (htr : RCLike.re ρ.trace ≤ M) :
    spectrum ℝ ρ ⊆ Set.Icc 0 M := by
  intro x hx
  rw [hρ.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  refine ⟨hρ.eigenvalues_nonneg i, ?_⟩
  have hsum : ∑ j : m, hρ.1.eigenvalues j = RCLike.re ρ.trace := by
    rw [hρ.1.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (RCLike.ofReal_re _).symm
  exact (Finset.single_le_sum (fun j _ ↦ hρ.eigenvalues_nonneg j) (Finset.mem_univ i)).trans
    (hsum ▸ htr)

/-- Every density matrix has its real spectrum contained in `[0, 1]`. -/
theorem IsDensityMatrix.spectrum_subset_Icc_zero_one {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    spectrum ℝ ρ ⊆ Set.Icc 0 1 :=
  hρ.posSemidef.spectrum_subset_Icc_of_re_trace_le hρ.re_trace.le

/-- **Carlen's theorem on density matrices**: if `f : ℝ → ℝ` is convex on `[0, 1]`, then
`ρ ↦ RCLike.re (cfc f ρ).trace` is convex on `{ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix}`. -/
theorem convexOn_re_trace_cfc_isDensityMatrix {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f) :
    ConvexOn ℝ {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix}
      (fun ρ ↦ RCLike.re (cfc f ρ).trace) :=
  (convexOn_re_trace_cfc hf).subset
    (fun _ hρ ↦ ⟨hρ.isHermitian, hρ.spectrum_subset_Icc_zero_one⟩)
    convex_setOf_isDensityMatrix

/-- Trace of the monomial functional calculus `cfc (· ^ n) A` equals `RCLike.re (A ^ n).trace`
for every Hermitian matrix `A` and natural exponent `n`. -/
theorem re_trace_cfc_pow_eq_re_trace_pow {A : Matrix m m 𝕜} (hA : A.IsHermitian) (n : ℕ) :
    RCLike.re (cfc (fun x : ℝ ↦ x ^ n) A).trace = RCLike.re (A ^ n).trace := by
  rw [cfc_pow_id A n hA.isSelfAdjoint]

/-- Trace of `cfc (fun x ↦ c * x ^ n) A` equals `c * RCLike.re (A ^ n).trace` for Hermitian
`A`, real scalar `c`, and natural exponent `n`. -/
theorem re_trace_cfc_const_mul_pow_eq {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (c : ℝ) (n : ℕ) :
    RCLike.re (cfc (fun x : ℝ ↦ c * x ^ n) A).trace = c * RCLike.re (A ^ n).trace := by
  rw [cfc_const_mul c (fun x : ℝ ↦ x ^ n) A, cfc_pow_id A n hA.isSelfAdjoint,
    trace_smul, RCLike.smul_re]

/-- Trace of the polynomial functional calculus `cfc p.eval A` equals
`RCLike.re (Polynomial.aeval A p).trace` for every Hermitian matrix `A` and `p : ℝ[X]`. -/
theorem re_trace_cfc_polynomial_eq {A : Matrix m m 𝕜} (hA : A.IsHermitian) (p : ℝ[X]) :
    RCLike.re (cfc (fun x : ℝ ↦ p.eval x) A).trace = RCLike.re (Polynomial.aeval A p).trace := by
  rw [cfc_polynomial p A hA.isSelfAdjoint]

/-- Convenient closed-interval second-derivative convexity criterion: if `f` is continuous on
`[a, b]`, twice differentiable on `(a, b)`, and `0 ≤ deriv (deriv f) x` on `(a, b)`, then `f` is
convex on `[a, b]`. -/
theorem convexOn_Icc_of_deriv2_nonneg {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hf' : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf'' : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hf''_nonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ deriv (deriv f) x) :
    ConvexOn ℝ (Set.Icc a b) f :=
  convexOn_of_deriv2_nonneg (convex_Icc a b) hf
    (by rw [interior_Icc]; exact hf')
    (by rw [interior_Icc]; exact hf'')
    (by rw [interior_Icc]; exact hf''_nonneg)

/-- Closed-interval second-derivative convexity criterion via explicit `HasDerivAt` functions
`f'` and `f''` on `(a, b)`. -/
theorem convexOn_Icc_of_hasDerivAt2_nonneg {a b : ℝ} {f f' f'' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioo a b, HasDerivAt f' (f'' x) x)
    (hf''_nonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f'' x) :
    ConvexOn ℝ (Set.Icc a b) f :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hf
    (fun x hx ↦ by rw [interior_Icc] at hx; exact (hf' x hx).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Icc] at hx; exact (hf'' x hx).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Icc] at hx; exact hf''_nonneg x hx)

end CarlenTraceConvexity

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]

private lemma mat2_isSymm {a b d : ℝ} : (mat2 a b b d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_posSemidef {a b d : ℝ} (ha : 0 < a) (hdet : b ^ 2 ≤ a * d) :
    (mat2 a b b d).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr mat2_isSymm) fun x ↦ ?_
  rw [show star x ⬝ᵥ mat2 a b b d *ᵥ x = a * (x 0) ^ 2 + 2 * b * x 0 * x 1 + d * (x 1) ^ 2 by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, mat2, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring]
  have h1 : a * (a * (x 0) ^ 2 + 2 * b * x 0 * x 1 + d * (x 1) ^ 2) =
      (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * (x 1) ^ 2 := by ring
  nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg (x 1))]

/-- The polynomial `f(x) = 2x^2 - x^3/2` has `f''(x) = 4 - 3x ≥ 0` on `[0, 4 / 3]` and is
therefore convex on `Set.Icc 0 b` for every `b ≤ 4 / 3` (in particular on `[0, 1]`). -/
theorem convexOn_cubic_sub_half_cube_Icc {b : ℝ} (hb : b ≤ 4 / 3) :
    ConvexOn ℝ (Set.Icc 0 b) (fun x : ℝ ↦ 2 * x ^ 2 - x ^ 3 / 2) := by
  refine convexOn_Icc_of_hasDerivAt2_nonneg
    (f' := fun x ↦ 4 * x - 3 / 2 * x ^ 2) (f'' := fun x ↦ 4 - 3 * x) (by fun_prop)
    (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun x hx ↦ by linarith [hx.2])
  · convert (((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).sub
      (((hasDerivAt_pow 3 x).div_const (2 : ℝ)))) using 1; ring
  · convert (((hasDerivAt_id' x).const_mul (4 : ℝ)).sub
      ((hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ))) using 1; ring

private lemma trace_cfc_cubic_eval {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian) :
    (cfc (fun x : ℝ ↦ 2 * x ^ 2 - x ^ 3 / 2) A).trace =
      2 * (A ^ 2).trace - (A ^ 3).trace / 2 := by
  have hcont (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ A) := A.finite_real_spectrum.continuousOn g
  have h1 : cfc (fun x : ℝ ↦ 2 * x ^ 2 - x ^ 3 / 2) A =
      (2 : ℝ) • A ^ 2 - (1 / 2 : ℝ) • A ^ 3 := by
    have hs : (fun x : ℝ ↦ 2 * x ^ 2 - x ^ 3 / 2) =
        fun x ↦ (2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * x ^ 3 := by ext x; ring
    rw [hs, cfc_sub (fun x ↦ 2 * x ^ 2) (fun x ↦ (1 / 2 : ℝ) * x ^ 3) A (hcont _) (hcont _),
      cfc_const_mul (2 : ℝ) (· ^ 2) A, cfc_const_mul (1 / 2 : ℝ) (· ^ 3) A,
      cfc_pow_id A 2 hA.isSelfAdjoint, cfc_pow_id A 3 hA.isSelfAdjoint]
  rw [h1, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]; ring

/-- **Non-vacuity witness on `Fin 2`**: explicit non-commuting `2 × 2` density matrices
`ρ₁, ρ₂` (`ρ₁ * ρ₂ ≠ ρ₂ * ρ₁`) realizing strict trace convexity of `Tr(2X^2 - X^3/2)`. -/
theorem trace_convexity_density_witness_fin_two :
    ∃ ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℝ,
      ρ₁.IsDensityMatrix ∧ ρ₂.IsDensityMatrix ∧ ρ₁ * ρ₂ ≠ ρ₂ * ρ₁ ∧
        let f : ℝ → ℝ := fun x ↦ 2 * x ^ 2 - x ^ 3 / 2
        (cfc f ((1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₂)).trace <
          (1 / 2 : ℝ) * (cfc f ρ₁).trace + (1 / 2 : ℝ) * (cfc f ρ₂).trace := by
  let ρ₁ : Matrix (Fin 2) (Fin 2) ℝ := mat2 (1 / 2) (1 / 4) (1 / 4) (1 / 2)
  let ρ₂ : Matrix (Fin 2) (Fin 2) ℝ := mat2 (3 / 4) 0 0 (1 / 4)
  have hρ₁ : ρ₁.IsDensityMatrix := isDensityMatrix_iff.mpr <| by
    refine ⟨mat2_posSemidef (by norm_num) (by norm_num), ?_⟩
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, ρ₁, mat2, Matrix.of_apply]; norm_num
  have hρ₂ : ρ₂.IsDensityMatrix := isDensityMatrix_iff.mpr <| by
    refine ⟨mat2_posSemidef (by norm_num) (by norm_num), ?_⟩
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, ρ₂, mat2, Matrix.of_apply]; norm_num
  have hnc : ρ₁ * ρ₂ ≠ ρ₂ * ρ₁ := by
    intro h
    have h01 := congr_fun₂ h 0 1
    simp [ρ₁, ρ₂, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  refine ⟨ρ₁, ρ₂, hρ₁, hρ₂, hnc, ?_⟩
  dsimp only
  let ρ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₂
  have hρ : ρ.IsDensityMatrix :=
    convex_setOf_isDensityMatrix hρ₁ hρ₂ (by norm_num) (by norm_num) (by norm_num)
  rw [trace_cfc_cubic_eval hρ.isHermitian, trace_cfc_cubic_eval hρ₁.isHermitian,
    trace_cfc_cubic_eval hρ₂.isHermitian]
  have hpow2 (M : Matrix (Fin 2) (Fin 2) ℝ) : (M ^ 2).trace = (M * M).trace := by rw [sq]
  have hpow3 (M : Matrix (Fin 2) (Fin 2) ℝ) : (M ^ 3).trace = (M * M * M).trace := by
    rw [pow_succ', sq, Matrix.mul_assoc]
  rw [hpow2, hpow2, hpow2, hpow3, hpow3, hpow3]
  simp only [ρ, ρ₁, ρ₂, mat2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply]
  norm_num

/-- **Sharpness counterexample on `Fin 2`**: when the spectrum leaves `[0, 4 / 3]`,
`X ↦ (cfc (fun x ↦ 2x^2 - x^3/2) X).trace` fails convexity on positive semidefinite matrices
with spectrum in `[0, 2]`, witnessed by `A = 1` and `B = 2 • 1`. -/
theorem not_convexOn_trace_cfc_cubic_fin_two :
    let f : ℝ → ℝ := fun x ↦ 2 * x ^ 2 - x ^ 3 / 2
    ¬ ConvexOn ℝ {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsHermitian ∧ spectrum ℝ A ⊆ Set.Icc 0 2}
        (fun A ↦ (cfc f A).trace) ∧
      ¬ ConvexOn ℝ {A : Matrix (Fin 2) (Fin 2) ℝ | A.PosSemidef}
        (fun A ↦ (cfc f A).trace) := by
  intro f
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let B : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hA_psd : A.PosSemidef := PosSemidef.one
  have hB_psd : B.PosSemidef := PosSemidef.one.smul (by norm_num)
  have hA_spec : spectrum ℝ A ⊆ Set.Icc 0 2 := by
    rw [show A = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) 1 from (map_one _).symm]
    exact (CFC.spectrum_algebraMap_subset 1).trans (by norm_num [Set.subset_def])
  have hB_spec : spectrum ℝ B ⊆ Set.Icc 0 2 := by
    rw [show B = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) 2 from
      (Algebra.algebraMap_eq_smul_one 2).symm]
    exact (CFC.spectrum_algebraMap_subset 2).trans (by norm_num [Set.subset_def])
  have hcalc (c : ℝ) :
      (cfc f (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace = 2 * f c := by
    rw [← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one,
      trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]; norm_num
  have hstrict : (1 / 2 : ℝ) * (cfc f A).trace + (1 / 2 : ℝ) * (cfc f B).trace <
      (cfc f ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B)).trace := by
    have hmid : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B =
        (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp only [A, B, ← smul_assoc, ← add_smul]; norm_num
    rw [show A = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from (one_smul _ _).symm,
      show B = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl] at *
    rw [hmid, hcalc 1, hcalc 2, hcalc (3 / 2)]
    norm_num [f]
  refine ⟨fun hconv ↦ ?_, fun hconv ↦ ?_⟩
  · have hle := hconv.2 ⟨hA_psd.isHermitian, hA_spec⟩ ⟨hB_psd.isHermitian, hB_spec⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hle
    linarith
  · have hle := hconv.2 hA_psd hB_psd
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hle
    linarith

end Witnesses

end Matrix
