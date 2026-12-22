module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SkewHermitianSpectral
public import PaperLib.LinearAlgebra.Matrix.GeneralizedRayleigh
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Complex and Real Hermitian Generalized Rayleigh Quotients and PSD Trace Bounds

For finite-dimensional Hermitian and positive-definite matrices over an `RCLike` scalar field
`𝕜` (`ℝ` or `ℂ`), this module extends `PaperLib.Analysis.Matrix.HermitianInverse`,
`PaperLib.Analysis.Matrix.SkewHermitianSpectral`, and
`PaperLib.LinearAlgebra.Matrix.GeneralizedRayleigh` with:

1. **Positive-semidefinite trace bounds**: reality of `tr (A * B)`
   (`Matrix.PosSemidef.ofReal_re_trace_mul`), the product-of-traces upper bound
   `Re (tr (A * B)) ≤ Re (tr A) * Re (tr B)`
   (`Matrix.PosSemidef.re_trace_mul_le_trace_mul_trace`), exact zero-product characterization
   `tr (A * B) = 0 ↔ A * B = 0` (`Matrix.PosSemidef.trace_eq_zero_iff_mul_eq_zero`), and strict
   positivity (`Matrix.PosSemidef.re_trace_mul_pos_of_ne_zero`, `Matrix.PosDef.re_trace_pos`).
2. **Hermitian minimum eigenvector attainment**: canonical unit eigenvector
   `Matrix.IsHermitian.minEigenvector` achieving `Matrix.IsHermitian.minEigenvalue` on Euclidean
   space (`Matrix.IsHermitian.exists_eigenvector_minEigenvalue`,
   `Matrix.IsHermitian.toEuclideanLin_minEigenvector`,
   `Matrix.IsHermitian.re_inner_minEigenvector`).
3. **Generalized Hermitian Rayleigh quotient minimization**: for Hermitian `A` and
   positive-definite `R`, the `EuclideanSpace` bridge `Matrix.euclideanGenRayleigh` to
   `PaperLib.Matrix.genRayleigh`, global minimization of `v ↦ Re ⟪v, A v⟫ / Re ⟪v, R v⟫` over
   the unit sphere `Metric.sphere 0 1` and punctured unit ball `{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}` via
   whitening `(CFC.sqrt R)⁻¹ * A * (CFC.sqrt R)⁻¹` (`PaperLib.Matrix.IsHermitian.invSqrtMul`),
   generalized eigenvector characterization `R⁻¹ * A *ᵥ u = λ_min u`, and `Fin 2` positive and
   sharpness witnesses under standard Lean axioms.

## Main declarations

- `Matrix.PosSemidef.ofReal_re_trace_mul`, `Matrix.PosSemidef.re_trace_mul_le_trace_mul_trace`,
  `Matrix.PosSemidef.trace_eq_zero_iff_mul_eq_zero`,
  `Matrix.PosSemidef.re_trace_mul_pos_of_ne_zero`, `Matrix.PosDef.re_trace_pos`.
- `Matrix.IsHermitian.exists_eigenvector_minEigenvalue`, `Matrix.IsHermitian.minEigenvector`,
  `Matrix.IsHermitian.minEigenvector_def`, `Matrix.IsHermitian.norm_minEigenvector`,
  `Matrix.IsHermitian.toEuclideanLin_minEigenvector`, `Matrix.IsHermitian.re_inner_minEigenvector`.
- `Matrix.euclideanGenRayleigh`, `Matrix.euclideanGenRayleigh_def`,
  `Matrix.euclideanGenRayleigh_eq_re_inner`, `Matrix.euclideanGenRayleigh_smul`,
  `Matrix.euclideanGenRayleigh_eq_of_eigenvector`, `Matrix.continuousOn_euclideanGenRayleigh`,
  `Matrix.IsHermitian.minGenRayleigh`, `Matrix.IsHermitian.minGenRayleigh_def`,
  `Matrix.IsHermitian.minGenRayleighVec`, `Matrix.IsHermitian.minGenRayleighVec_def`,
  `Matrix.IsHermitian.norm_minGenRayleighVec`, `Matrix.IsHermitian.minGenRayleighVec_ne_zero`,
  `Matrix.IsHermitian.toEuclideanLin_inv_mul_minGenRayleighVec`,
  `Matrix.IsHermitian.minGenRayleigh_le_euclideanGenRayleigh`,
  `Matrix.IsHermitian.euclideanGenRayleigh_minGenRayleighVec`,
  `Matrix.IsHermitian.isMinOn_sphere_minGenRayleighVec`,
  `Matrix.IsHermitian.isMinOn_puncturedBall_minGenRayleighVec`,
  `Matrix.IsHermitian.isMinOn_sphere_of_eigenvector`,
  `Matrix.IsHermitian.isMinOn_puncturedBall_of_eigenvector`,
  `Matrix.IsHermitian.minGenRayleigh_le_of_eigenvalue`.
- `Matrix.generalizedRayleigh_finTwo_complex_witness`,
  `Matrix.not_bddBelow_euclideanGenRayleigh_sphere_finTwo`.

## Source correspondence

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Theorem 4.2.2 and Section 7.6.

## References

* Placido Mursia, Italo Atzeni, Laura Cottatellucci, David Gesbert, *Enforcing Statistical
  Orthogonality in Massive MIMO Systems via Covariance Shaping*, arXiv:2106.07952 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

private lemma posSemidef_diag_re_nonneg {𝕜 ι : Type*} [RCLike 𝕜] {P : Matrix ι ι 𝕜}
    (hP : P.PosSemidef) (i : ι) : 0 ≤ RCLike.re (P i i) :=
  (RCLike.nonneg_iff.mp (by simpa using hP.diag_nonneg (i := i))).1

section PosSemidefTrace

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- For positive-semidefinite matrices `A` and `B`, `tr (A * B)` is real. -/
theorem PosSemidef.ofReal_re_trace_mul {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((RCLike.re (A * B).trace : ℝ) : 𝕜) = (A * B).trace := by
  classical
  let S : Matrix ι ι 𝕜 := CFC.sqrt B
  have hS_star : Sᴴ = S := (CFC.sqrt_nonneg B).star_eq
  have hP : (S * A * S).PosSemidef := by
    simpa only [hS_star] using hA.conjTranspose_mul_mul_same S
  rw [← hB.trace_sqrt_mul_mul_sqrt A, trace, map_sum, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diag_apply]
  exact RCLike.conj_eq_iff_re.mp
    (by simpa only [starRingEnd_apply] using hP.isHermitian.apply i i)

/-- **Positive-semidefinite trace Cauchy--Schwarz bound**: for `A ≥ 0` and `B ≥ 0`,
`Re (tr (A * B)) ≤ Re (tr A) * Re (tr B)`. -/
theorem PosSemidef.re_trace_mul_le_trace_mul_trace {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    RCLike.re (A * B).trace ≤ RCLike.re A.trace * RCLike.re B.trace := by
  classical
  let U : Matrix ι ι 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι 𝕜)
  let P : Matrix ι ι 𝕜 := Uᴴ * B * U
  have hP : P.PosSemidef := hB.conjTranspose_mul_mul_same U
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hA.isHermitian.eigenvectorUnitary.property
  have hP_trace : RCLike.re P.trace = RCLike.re B.trace := by
    have htr : P.trace = B.trace := by
      rw [show P = Uᴴ * B * U from rfl, trace_mul_cycle, hUU, one_mul]
    rw [htr]
  have hP_diag_le : ∀ i : ι, RCLike.re (P i i) ≤ RCLike.re B.trace := fun i ↦ by
    rw [← hP_trace, trace, map_sum]
    exact Finset.single_le_sum (fun j _ ↦ posSemidef_diag_re_nonneg hP j) (Finset.mem_univ i)
  have hAB : (A * B).trace = ∑ i : ι, (hA.isHermitian.eigenvalues i : 𝕜) * P i i := by
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    change (U * diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * Uᴴ * B).trace =
      ∑ i : ι, (hA.isHermitian.eigenvalues i : 𝕜) * P i i
    have hassoc : U * diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * Uᴴ * B =
        U * (diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * (Uᴴ * B)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, trace_mul_comm U, Matrix.mul_assoc (diagonal _)]
    change (diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * P).trace = _
    simp only [trace, diag_apply, diagonal_mul, Function.comp_apply]
  have hA_trace : RCLike.re A.trace = ∑ i : ι, hA.isHermitian.eigenvalues i := by
    have htr1 := hA.isHermitian.trace_pow_eq_sum_eigenvalues_pow (𝕜 := 𝕜) 1
    simp only [pow_one] at htr1
    rw [htr1, map_sum]; simp_rw [RCLike.ofReal_re]
  rw [hAB, map_sum, hA_trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left (hP_diag_le i) (hA.eigenvalues_nonneg i)

/-- For positive-semidefinite matrices `A` and `B`, `tr (A * B) = 0` iff `A * B = 0`. -/
theorem PosSemidef.trace_eq_zero_iff_mul_eq_zero {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace = 0 ↔ A * B = 0 := by
  rw [← hA.re_trace_mul_eq_zero_iff hB]
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  rw [← hA.ofReal_re_trace_mul hB, h, RCLike.ofReal_zero]

/-- For positive-semidefinite matrices `A` and `B`, `A * B ≠ 0` implies `0 < Re (tr (A * B))`. -/
theorem PosSemidef.re_trace_mul_pos_of_ne_zero {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hne : A * B ≠ 0) :
    0 < RCLike.re (A * B).trace := by
  exact lt_of_le_of_ne (hA.re_trace_mul_nonneg hB) fun heq ↦
    hne ((hA.re_trace_mul_eq_zero_iff hB).mp heq.symm)

/-- On a nonempty index type, a positive-definite matrix has strictly positive real trace. -/
theorem PosDef.re_trace_pos [Nonempty ι] {R : Matrix ι ι 𝕜} (hR : R.PosDef) :
    0 < RCLike.re R.trace := by
  classical
  have hne : (1 : Matrix ι ι 𝕜) * R ≠ 0 := by
    rw [one_mul]; intro hzero; obtain ⟨i⟩ := ‹Nonempty ι›
    have hpos := hR.re_dotProduct_pos (x := Pi.single i (1 : 𝕜)) (by simp)
    simp [hzero] at hpos
  simpa only [one_mul] using PosSemidef.one.re_trace_mul_pos_of_ne_zero hR.posSemidef hne

end PosSemidefTrace

section HermitianRayleigh

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Every Hermitian matrix on a nonempty finite index type admits a unit eigenvector for its
minimum eigenvalue `hB.minEigenvalue`. -/
theorem IsHermitian.exists_eigenvector_minEigenvalue {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) :
    ∃ u : EuclideanSpace 𝕜 ι, ‖u‖ = 1 ∧ B.toEuclideanLin u = (hB.minEigenvalue : 𝕜) • u := by
  obtain ⟨i₀, hi₀⟩ := hB.isLeast_range_eigenvalues_minEigenvalue.1
  refine ⟨hB.eigenvectorBasis i₀, hB.eigenvectorBasis.orthonormal.1 i₀, ?_⟩
  rw [hB.toEuclideanLin_eigenvectorBasis, hi₀]

/-- Chosen unit eigenvector achieving `hB.minEigenvalue`. -/
noncomputable def IsHermitian.minEigenvector {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) :
    EuclideanSpace 𝕜 ι :=
  hB.exists_eigenvector_minEigenvalue.choose

/-- Definitional unfolding of `Matrix.IsHermitian.minEigenvector`. -/
theorem IsHermitian.minEigenvector_def {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) :
    hB.minEigenvector = hB.exists_eigenvector_minEigenvalue.choose := by rfl

/-- `hB.minEigenvector` has Euclidean norm `1`. -/
@[simp]
theorem IsHermitian.norm_minEigenvector {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) :
    ‖hB.minEigenvector‖ = 1 := by
  exact hB.exists_eigenvector_minEigenvalue.choose_spec.1

/-- `hB.minEigenvector` is an eigenvector of `B.toEuclideanLin` with eigenvalue
`hB.minEigenvalue`. -/
theorem IsHermitian.toEuclideanLin_minEigenvector {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) :
    B.toEuclideanLin hB.minEigenvector = (hB.minEigenvalue : 𝕜) • hB.minEigenvector := by
  exact hB.exists_eigenvector_minEigenvalue.choose_spec.2

/-- Evaluation of the Rayleigh quadratic form at `hB.minEigenvector` equals `hB.minEigenvalue`. -/
@[simp]
theorem IsHermitian.re_inner_minEigenvector {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) :
    RCLike.re ⟪hB.minEigenvector, B.toEuclideanLin hB.minEigenvector⟫_𝕜 = hB.minEigenvalue := by
  rw [hB.toEuclideanLin_minEigenvector, inner_smul_right, inner_self_eq_norm_sq_to_K,
    hB.norm_minEigenvector]
  simp

end HermitianRayleigh

section GeneralizedRayleigh

section QuotientDef

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Generalized Rayleigh quotient `Re ⟪v, A v⟫ / Re ⟪v, R v⟫` of matrices `A` and `R` at `v`,
defined directly via `PaperLib.Matrix.genRayleigh A R v.ofLp`. -/
noncomputable def euclideanGenRayleigh (A R : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) : ℝ :=
  PaperLib.Matrix.genRayleigh A R v.ofLp

/-- Definitional unfolding of `Matrix.euclideanGenRayleigh` to `PaperLib.Matrix.genRayleigh`. -/
theorem euclideanGenRayleigh_def (A R : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    euclideanGenRayleigh A R v = PaperLib.Matrix.genRayleigh A R v.ofLp := by rfl

/-- Zero-homogeneity of the generalized Rayleigh quotient under nonzero scalar multiplication. -/
theorem euclideanGenRayleigh_smul (A R : Matrix ι ι 𝕜) {c : 𝕜} (hc : c ≠ 0)
    (v : EuclideanSpace 𝕜 ι) :
    euclideanGenRayleigh A R (c • v) = euclideanGenRayleigh A R v :=
  PaperLib.Matrix.genRayleigh_smul A R v.ofLp hc

private lemma re_inner_posDef_pos [DecidableEq ι] {R : Matrix ι ι 𝕜} (hR : R.PosDef)
    {v : EuclideanSpace 𝕜 ι} (hv : v ≠ 0) : 0 < RCLike.re ⟪v, R.toEuclideanLin v⟫_𝕜 := by
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (PiLp.ext fun i ↦ congrFun h i)
  have heq : ⟪v, R.toEuclideanLin v⟫_𝕜 = star v.ofLp ⬝ᵥ R *ᵥ v.ofLp := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, dotProduct, mulVec]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [heq]; exact hR.re_dotProduct_pos hv'

/-- Inner-product expression `Re ⟪v, A.toEuclideanLin v⟫ / Re ⟪v, R.toEuclideanLin v⟫` for
`Matrix.euclideanGenRayleigh`. -/
theorem euclideanGenRayleigh_eq_re_inner [DecidableEq ι] (A R : Matrix ι ι 𝕜)
    (v : EuclideanSpace 𝕜 ι) :
    euclideanGenRayleigh A R v =
      RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 / RCLike.re ⟪v, R.toEuclideanLin v⟫_𝕜 := by
  have hinner : ∀ M : Matrix ι ι 𝕜,
      ⟪v, M.toEuclideanLin v⟫_𝕜 = star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := fun M ↦ by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, dotProduct, mulVec]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [euclideanGenRayleigh_def, PaperLib.Matrix.genRayleigh_def, hinner A, hinner R]

/-- Continuity of `euclideanGenRayleigh A R` away from `0` when `R` is positive definite. -/
theorem continuousOn_euclideanGenRayleigh (A : Matrix ι ι 𝕜) {R : Matrix ι ι 𝕜} (hR : R.PosDef) :
    ContinuousOn (euclideanGenRayleigh A R) {v : EuclideanSpace 𝕜 ι | v ≠ 0} := by
  classical
  have hfun : euclideanGenRayleigh A R =
      fun v ↦ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 / RCLike.re ⟪v, R.toEuclideanLin v⟫_𝕜 :=
    funext fun v ↦ euclideanGenRayleigh_eq_re_inner A R v
  rw [hfun]
  refine ContinuousOn.div ?_ ?_ fun v hv ↦ (re_inner_posDef_pos hR hv).ne'
  · exact (RCLike.continuous_re.comp
      (continuous_id.inner (toEuclideanCLM (𝕜 := 𝕜) A).continuous)).continuousOn
  · exact (RCLike.continuous_re.comp
      (continuous_id.inner (toEuclideanCLM (𝕜 := 𝕜) R).continuous)).continuousOn

end QuotientDef

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_eq_zero_iff_of_isUnit {M : Matrix ι ι 𝕜} (hM : IsUnit M)
    (v : EuclideanSpace 𝕜 ι) : M.toEuclideanLin v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, map_zero]⟩
  have h1 := congrArg M⁻¹.toEuclideanLin hv; rw [map_zero] at h1
  have hmul : M⁻¹.toEuclideanLin (M.toEuclideanLin v) = (M⁻¹ * M).toEuclideanLin v := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [hmul, nonsing_inv_mul M (hM.map Matrix.detMonoidHom), toEuclideanLin, toLpLin_one,
    LinearMap.id_apply] at h1
  exact h1

/-- Any nonzero eigenvector `u` of `R⁻¹ * A` with real eigenvalue `μ` satisfies
`euclideanGenRayleigh A R u = μ`. -/
theorem euclideanGenRayleigh_eq_of_eigenvector {A R : Matrix ι ι 𝕜}
    (hR : R.PosDef) {u : EuclideanSpace 𝕜 ι} (hu : u ≠ 0) {μ : ℝ}
    (heig : (R⁻¹ * A).toEuclideanLin u = (μ : 𝕜) • u) :
    euclideanGenRayleigh A R u = μ := by
  have hA_u : A.toEuclideanLin u = (μ : 𝕜) • R.toEuclideanLin u := by
    have h1 := congrArg R.toEuclideanLin heig
    have hmul : R.toEuclideanLin ((R⁻¹ * A).toEuclideanLin u) =
        (R * (R⁻¹ * A)).toEuclideanLin u := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, ← Matrix.mul_assoc, mul_nonsing_inv R (hR.isUnit.map Matrix.detMonoidHom),
      one_mul, map_smul] at h1
    exact h1
  have hden_pos : 0 < RCLike.re ⟪u, R.toEuclideanLin u⟫_𝕜 := re_inner_posDef_pos hR hu
  rw [euclideanGenRayleigh_eq_re_inner, hA_u, inner_smul_right, RCLike.mul_re, RCLike.ofReal_re,
    RCLike.ofReal_im, zero_mul, sub_zero]
  exact mul_div_cancel_right₀ μ hden_pos.ne'

section NonemptyGeneralized

variable [Nonempty ι]

/-- Minimum value (smallest generalized eigenvalue) of the generalized Rayleigh quotient of
`(A, R)` for Hermitian `A` and positive-definite `R`, defined via the whitened Hermitian matrix
`PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := R) = (CFC.sqrt R)⁻¹ * A * (CFC.sqrt R)⁻¹`. -/
noncomputable def IsHermitian.minGenRayleigh {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (R : Matrix ι ι 𝕜) : ℝ :=
  (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := R)).minEigenvalue

/-- Definitional unfolding of `Matrix.IsHermitian.minGenRayleigh`. -/
theorem IsHermitian.minGenRayleigh_def {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (R : Matrix ι ι 𝕜) :
    hA.minGenRayleigh R = (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := R)).minEigenvalue := by
  rfl

/-- Canonical unit eigenvector `u★` of `R⁻¹ * A` achieving `hA.minGenRayleigh R`. -/
noncomputable def IsHermitian.minGenRayleighVec {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (R : Matrix ι ι 𝕜) : EuclideanSpace 𝕜 ι :=
  let v₀ := (CFC.sqrt R)⁻¹.toEuclideanLin
    (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := R)).minEigenvector
  ‖v₀‖⁻¹ • v₀

/-- Definitional unfolding of `Matrix.IsHermitian.minGenRayleighVec`. -/
theorem IsHermitian.minGenRayleighVec_def {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (R : Matrix ι ι 𝕜) :
    hA.minGenRayleighVec R =
      let v₀ := (CFC.sqrt R)⁻¹.toEuclideanLin
        (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := R)).minEigenvector
      ‖v₀‖⁻¹ • v₀ := by rfl

/-- **Generalized Rayleigh quotient lower bound**: for Hermitian `A`, positive-definite `R`, and
every nonzero `v`, `hA.minGenRayleigh R ≤ euclideanGenRayleigh A R v`. -/
theorem IsHermitian.minGenRayleigh_le_euclideanGenRayleigh {A R : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hR : R.PosDef) {v : EuclideanSpace 𝕜 ι} (hv : v ≠ 0) :
    hA.minGenRayleigh R ≤ euclideanGenRayleigh A R v := by
  let w : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (CFC.sqrt R *ᵥ v.ofLp)
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (PiLp.ext fun i ↦ congrFun h i)
  have hS_unit : IsUnit (CFC.sqrt R) := hR.isStrictlyPositive.isUnit_cfcSqrt R
  have hw_ne : w ≠ 0 := fun hzero ↦ by
    have hmul : CFC.sqrt R *ᵥ v.ofLp = 0 := funext fun i ↦ congrFun (congrArg WithLp.ofLp hzero) i
    have hv_zero : v.ofLp = 0 := by
      calc
        v.ofLp = 1 *ᵥ v.ofLp := (one_mulVec v.ofLp).symm
        _ = ((CFC.sqrt R)⁻¹ * CFC.sqrt R) *ᵥ v.ofLp := by
          rw [nonsing_inv_mul (CFC.sqrt R) (hS_unit.map Matrix.detMonoidHom)]
        _ = (CFC.sqrt R)⁻¹ *ᵥ (CFC.sqrt R *ᵥ v.ofLp) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, mulVec_zero]
    exact hv' hv_zero
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  rw [euclideanGenRayleigh_def, PaperLib.Matrix.genRayleigh_eq_re_inner_sqrt A hR v.ofLp,
    le_div_iff₀ hw_pos, minGenRayleigh_def]
  exact (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := R)).minEigenvalue_mul_norm_sq_le_re_inner w

/-- `hA.minGenRayleighVec R` has Euclidean norm `1`. -/
@[simp]
theorem IsHermitian.norm_minGenRayleighVec {A R : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hR : R.PosDef) : ‖hA.minGenRayleighVec R‖ = 1 := by
  let w₀ := (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := R)).minEigenvector
  let v₀ := (CFC.sqrt R)⁻¹.toEuclideanLin w₀
  have hT_unit : IsUnit (CFC.sqrt R)⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.2 (hR.isStrictlyPositive.isUnit_cfcSqrt R)
  have hw₀_ne : w₀ ≠ 0 := fun hzero ↦ by
    have hnorm : ‖w₀‖ = 1 :=
      (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := R)).norm_minEigenvector
    rw [hzero, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hv₀_ne : v₀ ≠ 0 :=
    fun hv ↦ hw₀_ne ((toEuclideanLin_eq_zero_iff_of_isUnit hT_unit w₀).mp hv)
  rw [minGenRayleighVec_def]; change ‖‖v₀‖⁻¹ • v₀‖ = 1
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]

/-- `hA.minGenRayleighVec R` is nonzero. -/
theorem IsHermitian.minGenRayleighVec_ne_zero {A R : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hR : R.PosDef) : hA.minGenRayleighVec R ≠ 0 := fun hzero ↦ by
  have hnorm := hA.norm_minGenRayleighVec hR
  rw [hzero, norm_zero] at hnorm; exact zero_ne_one hnorm

/-- `hA.minGenRayleighVec R` is an eigenvector of `R⁻¹ * A` with eigenvalue
`hA.minGenRayleigh R`. -/
theorem IsHermitian.toEuclideanLin_inv_mul_minGenRayleighVec {A R : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hR : R.PosDef) :
    (R⁻¹ * A).toEuclideanLin (hA.minGenRayleighVec R) =
      (hA.minGenRayleigh R : 𝕜) • hA.minGenRayleighVec R := by
  let S : Matrix ι ι 𝕜 := CFC.sqrt R
  let T : Matrix ι ι 𝕜 := S⁻¹
  have hR_inv : R⁻¹ = T * T := by
    rw [← CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg, Matrix.mul_inv_rev]
  let W : Matrix ι ι 𝕜 := T * A * T
  let w₀ := (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := R)).minEigenvector
  let v₀ := T.toEuclideanLin w₀
  have hv₀ : (R⁻¹ * A).toEuclideanLin v₀ = (hA.minGenRayleigh R : 𝕜) • v₀ := by
    have hmul_eq : (R⁻¹ * A) * T = T * W := by
      rw [hR_inv]; dsimp only [W, T, S]; simp only [Matrix.mul_assoc]
    have h1 : (R⁻¹ * A).toEuclideanLin v₀ = ((R⁻¹ * A) * T).toEuclideanLin w₀ := by
      simp only [v₀, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    have h2 : (T * W).toEuclideanLin w₀ = T.toEuclideanLin (W.toEuclideanLin w₀) := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [h1, hmul_eq, h2,
      show W.toEuclideanLin w₀ =
          ((PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := R)).minEigenvalue : 𝕜) • w₀ by
        exact (PaperLib.Matrix.IsHermitian.invSqrtMul hA (B := R)).toEuclideanLin_minEigenvector,
      map_smul, ← minGenRayleigh_def]
  rw [minGenRayleighVec_def]
  change (R⁻¹ * A).toEuclideanLin (‖v₀‖⁻¹ • v₀) = (hA.minGenRayleigh R : 𝕜) • (‖v₀‖⁻¹ • v₀)
  rw [LinearMap.map_smul_of_tower, hv₀, smul_comm (‖v₀‖⁻¹ : ℝ) (hA.minGenRayleigh R : 𝕜) v₀]

/-- `hA.minGenRayleighVec R` achieves `euclideanGenRayleigh A R (hA.minGenRayleighVec R) =
hA.minGenRayleigh R`. -/
@[simp]
theorem IsHermitian.euclideanGenRayleigh_minGenRayleighVec {A R : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hR : R.PosDef) :
    euclideanGenRayleigh A R (hA.minGenRayleighVec R) = hA.minGenRayleigh R :=
  euclideanGenRayleigh_eq_of_eigenvector hR (hA.minGenRayleighVec_ne_zero hR)
    (hA.toEuclideanLin_inv_mul_minGenRayleighVec hR)

/-- **Generalized Rayleigh quotient global optimality on the unit sphere**: `hA.minGenRayleighVec R`
globally minimizes `euclideanGenRayleigh A R` over `Metric.sphere 0 1`. -/
theorem IsHermitian.isMinOn_sphere_minGenRayleighVec {A R : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hR : R.PosDef) :
    IsMinOn (euclideanGenRayleigh A R) (Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1)
      (hA.minGenRayleighVec R) := by
  refine isMinOn_iff.mpr fun v hv ↦ ?_
  rw [hA.euclideanGenRayleigh_minGenRayleighVec hR]
  exact hA.minGenRayleigh_le_euclideanGenRayleigh hR (ne_zero_of_mem_sphere one_ne_zero ⟨v, hv⟩)

/-- **Generalized Rayleigh quotient global optimality on the punctured unit ball**:
`hA.minGenRayleighVec R` globally minimizes `euclideanGenRayleigh A R` over
`{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}`. -/
theorem IsHermitian.isMinOn_puncturedBall_minGenRayleighVec {A R : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hR : R.PosDef) :
    IsMinOn (euclideanGenRayleigh A R)
      {v : EuclideanSpace 𝕜 ι | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} (hA.minGenRayleighVec R) := by
  refine isMinOn_iff.mpr fun v hv ↦ ?_
  rw [hA.euclideanGenRayleigh_minGenRayleighVec hR]
  exact hA.minGenRayleigh_le_euclideanGenRayleigh hR (norm_pos_iff.mp hv.1)

/-- Any unit eigenvector of `R⁻¹ * A` corresponding to `hA.minGenRayleigh R` globally minimizes
`euclideanGenRayleigh A R` on `Metric.sphere 0 1`. -/
theorem IsHermitian.isMinOn_sphere_of_eigenvector {A R : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hR : R.PosDef) {u : EuclideanSpace 𝕜 ι} (hu_norm : ‖u‖ = 1)
    (heig : (R⁻¹ * A).toEuclideanLin u = (hA.minGenRayleigh R : 𝕜) • u) :
    IsMinOn (euclideanGenRayleigh A R) (Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1) u := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  refine isMinOn_iff.mpr fun v hv ↦ ?_
  rw [euclideanGenRayleigh_eq_of_eigenvector hR hu_ne heig]
  exact hA.minGenRayleigh_le_euclideanGenRayleigh hR (ne_zero_of_mem_sphere one_ne_zero ⟨v, hv⟩)

/-- Any unit eigenvector of `R⁻¹ * A` corresponding to `hA.minGenRayleigh R` globally minimizes
`euclideanGenRayleigh A R` on `{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}`. -/
theorem IsHermitian.isMinOn_puncturedBall_of_eigenvector {A R : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hR : R.PosDef) {u : EuclideanSpace 𝕜 ι} (hu_norm : ‖u‖ = 1)
    (heig : (R⁻¹ * A).toEuclideanLin u = (hA.minGenRayleigh R : 𝕜) • u) :
    IsMinOn (euclideanGenRayleigh A R) {v : EuclideanSpace 𝕜 ι | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} u := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  refine isMinOn_iff.mpr fun v hv ↦ ?_
  rw [euclideanGenRayleigh_eq_of_eigenvector hR hu_ne heig]
  exact hA.minGenRayleigh_le_euclideanGenRayleigh hR (norm_pos_iff.mp hv.1)

/-- Every eigenvalue of `R⁻¹ * A` is real and bounded below by `hA.minGenRayleigh R`. -/
theorem IsHermitian.minGenRayleigh_le_of_eigenvalue {A R : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hR : R.PosDef) {μ : 𝕜} {v : EuclideanSpace 𝕜 ι} (hv : v ≠ 0)
    (heig : (R⁻¹ * A).toEuclideanLin v = μ • v) :
    RCLike.im μ = 0 ∧ hA.minGenRayleigh R ≤ RCLike.re μ := by
  have hA_v : A.toEuclideanLin v = μ • R.toEuclideanLin v := by
    have h1 := congrArg R.toEuclideanLin heig
    have hmul : R.toEuclideanLin ((R⁻¹ * A).toEuclideanLin v) =
        (R * (R⁻¹ * A)).toEuclideanLin v := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, ← Matrix.mul_assoc, mul_nonsing_inv R (hR.isUnit.map Matrix.detMonoidHom),
      one_mul, map_smul] at h1
    exact h1
  have hinner_eq : ⟪v, A.toEuclideanLin v⟫_𝕜 = μ * ⟪v, R.toEuclideanLin v⟫_𝕜 := by
    rw [hA_v, inner_smul_right]
  have hA_real : RCLike.im ⟪v, A.toEuclideanLin v⟫_𝕜 = 0 :=
    RCLike.conj_eq_iff_im.mp (by simpa only [inner_conj_symm] using
      (isSymmetric_toEuclideanLin_iff.mpr hA) v v)
  have hR_real : RCLike.im ⟪v, R.toEuclideanLin v⟫_𝕜 = 0 :=
    RCLike.conj_eq_iff_im.mp (by simpa only [inner_conj_symm] using
      (isSymmetric_toEuclideanLin_iff.mpr hR.isHermitian) v v)
  have hR_pos : 0 < RCLike.re ⟪v, R.toEuclideanLin v⟫_𝕜 := re_inner_posDef_pos hR hv
  have him_zero : RCLike.im μ = 0 := by
    have him := congrArg RCLike.im hinner_eq
    rw [hA_real, RCLike.mul_im, hR_real, mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_right hR_pos.ne'
  refine ⟨him_zero, ?_⟩
  have hμ_cast : ((RCLike.re μ : ℝ) : 𝕜) = μ :=
    RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr him_zero)
  have heig' : (R⁻¹ * A).toEuclideanLin v = (RCLike.re μ : 𝕜) • v := by rwa [hμ_cast]
  rw [← euclideanGenRayleigh_eq_of_eigenvector hR hv heig']
  exact hA.minGenRayleigh_le_euclideanGenRayleigh hR hv

end NonemptyGeneralized

end GeneralizedRayleigh

section Witnesses

/-- Non-degenerate `2 × 2` complex Hermitian non-diagonal generalized Rayleigh quotient and PSD
trace Cauchy--Schwarz witness: for `A = Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]` and
`R = Matrix.of ![![2, 1], ![1, 2]]`, `A` is positive semidefinite (hence Hermitian), `R` is
positive definite, `hA.minGenRayleighVec R` is a unit eigenvector minimizing
`euclideanGenRayleigh A R` over `Metric.sphere 0 1` with `hA.minGenRayleigh R ≤ 1 / 2 < 1 =
euclideanGenRayleigh A R e₀`, and `0 ≤ (A * R).trace.re ≤ A.trace.re * R.trace.re`. -/
theorem generalizedRayleigh_finTwo_complex_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]
    let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![1, 2]]
    ∃ (hA : A.IsHermitian) (_ : R.PosDef),
      A.PosSemidef ∧
      ‖hA.minGenRayleighVec R‖ = 1 ∧
      IsMinOn (euclideanGenRayleigh A R) (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
        (hA.minGenRayleighVec R) ∧
      hA.minGenRayleigh R ≤ 1 / 2 ∧
      euclideanGenRayleigh A R (WithLp.toLp 2 ![1, 0]) = 1 ∧
      0 ≤ (A * R).trace.re ∧
      (A * R).trace.re ≤ A.trace.re * R.trace.re := by
  intro A R
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hR : R.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [R], fun x hx ↦ ?_⟩
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> tauto)
    have hpos : 0 < (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 := by
      rcases hx' with h | h
      · have h0 : 0 < Complex.normSq (x 0) := Complex.normSq_pos.mpr h
        rw [Complex.normSq_apply] at h0; nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
      · have h1 : 0 < Complex.normSq (x 1) := Complex.normSq_pos.mpr h
        rw [Complex.normSq_apply] at h1; nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
    have hid : (star x ⬝ᵥ R *ᵥ x).re =
        (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 +
          ((x 0).re + (x 1).re) ^ 2 + ((x 0).im + (x 1).im) ^ 2 := by
      simp [R, dotProduct, mulVec, Fin.sum_univ_two, Complex.mul_re]; ring
    rw [Complex.pos_iff]
    refine ⟨by nlinarith [sq_nonneg ((x 0).re + (x 1).re), sq_nonneg ((x 0).im + (x 1).im)], ?_⟩
    simp [R, dotProduct, mulVec, Fin.sum_univ_two, Complex.mul_im]; ring
  have hA_psd : A.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA, fun x ↦ ?_⟩
    have hid : (star x ⬝ᵥ A *ᵥ x).re =
        (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 +
          ((x 0).re - (x 1).im) ^ 2 + ((x 0).im + (x 1).re) ^ 2 := by
      simp [A, dotProduct, mulVec, Fin.sum_univ_two, Complex.mul_re]; ring
    rw [Complex.nonneg_iff]
    refine ⟨by nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im, sq_nonneg (x 1).re,
      sq_nonneg (x 1).im, sq_nonneg ((x 0).re - (x 1).im), sq_nonneg ((x 0).im + (x 1).re)], ?_⟩
    simp [A, dotProduct, mulVec, Fin.sum_univ_two, Complex.mul_im]; ring
  refine ⟨hA, hR, hA_psd, hA.norm_minGenRayleighVec hR, hA.isMinOn_sphere_minGenRayleighVec hR,
    ?_, ?_, hA_psd.re_trace_mul_nonneg hR.posSemidef,
    hA_psd.re_trace_mul_le_trace_mul_trace hR.posSemidef⟩
  · let v₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
    have hv₁_ne : v₁ ≠ 0 :=
      fun h ↦ one_ne_zero (congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) h)
    have hle := hA.minGenRayleigh_le_euclideanGenRayleigh hR hv₁_ne
    have hq : euclideanGenRayleigh A R v₁ = 1 / 2 := by
      simp [euclideanGenRayleigh_eq_re_inner, v₁, A, R, PiLp.inner_apply, toLpLin_apply,
        Fin.sum_univ_two]
      norm_num
    linarith
  · simp [euclideanGenRayleigh_eq_re_inner, A, R, PiLp.inner_apply, toLpLin_apply,
      Fin.sum_univ_two]

/-- **Sharpness of positive definiteness of `R`**: for the `2 × 2` positive-definite matrix
`A = 1` and the real symmetric invertible indefinite matrix `R = Matrix.of ![![1, 0], ![0, -1]]`
(`R * R = 1`), `euclideanGenRayleigh A R` is unbounded below on `Metric.sphere 0 1` and admits no
global minimizer on `Metric.sphere 0 1`. -/
theorem not_bddBelow_euclideanGenRayleigh_sphere_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    A.PosDef ∧ R.IsHermitian ∧ R * R = 1 ∧
      ¬ BddBelow (euclideanGenRayleigh A R '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ¬ IsMinOn (euclideanGenRayleigh A R)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) u := by
  intro A R
  have hR_herm : R.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  have hR_sq : R * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  have hnot_bdd :
      ¬ BddBelow (euclideanGenRayleigh A R '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [bddBelow_def]; push Not; intro M
    let D : ℝ := max 2 (1 - M)
    have hD_ge2 : 2 ≤ D := le_max_left 2 (1 - M)
    have hD_geM : 1 - M ≤ D := le_max_right 2 (1 - M)
    have hD_pos : 0 < D := by linarith
    let δ : ℝ := D⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr hD_pos
    have hδ_le : δ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hD_ge2
    let a : ℝ := Real.sqrt ((1 - δ) / 2)
    let b : ℝ := Real.sqrt ((1 + δ) / 2)
    have ha_sq : a ^ 2 = (1 - δ) / 2 := Real.sq_sqrt (by linarith)
    have hb_sq : b ^ 2 = (1 + δ) / 2 := Real.sq_sqrt (by linarith)
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
    have hv_sphere : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by
        simp only [v, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, ha_sq, hb_sq]
        ring
      rw [hsum, Real.sqrt_one]
    have hq : euclideanGenRayleigh A R v = -D := by
      have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sphere
      have hnum : RCLike.re ⟪v, A.toEuclideanLin v⟫_ℝ = 1 := by simp [A, hv_norm]
      have hden : RCLike.re ⟪v, R.toEuclideanLin v⟫_ℝ = a ^ 2 - b ^ 2 := by
        simp [R, v, PiLp.inner_apply, toLpLin_apply, Fin.sum_univ_two]; ring
      rw [euclideanGenRayleigh_eq_re_inner, hnum, hden, ha_sq, hb_sq]
      have hsub : (1 - δ) / 2 - (1 + δ) / 2 = -δ := by ring
      rw [hsub, div_neg, one_div, inv_inv]
    refine ⟨euclideanGenRayleigh A R v, ⟨v, hv_sphere, rfl⟩, ?_⟩
    rw [hq]; linarith
  refine ⟨PosDef.one, hR_herm, hR_sq, hnot_bdd, fun u _ hmin ↦ hnot_bdd ?_⟩
  exact ⟨euclideanGenRayleigh A R u, by rintro _ ⟨v, hv, rfl⟩; exact isMinOn_iff.mp hmin v hv⟩

end Witnesses

end Matrix
