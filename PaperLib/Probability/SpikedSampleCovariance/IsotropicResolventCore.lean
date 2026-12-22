/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.CompanionStieltjes
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.AnisotropicResolvent
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedTruncation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Probability.RandomMatrix.QuadraticForm
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.ResolventVariance
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Inertia
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Quotient
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank

/-!
# Isotropic Sample-Covariance Resolvent Core: Definitions, Calculus, and Efron–Stein Variance

This module provides the foundational definitions, trace/Frobenius norm comparisons, deterministic
spectral/Nevanlinna/Sherman–Morrison calculus on `slitRight = ℂ \ ℝ_{≥ 0}`, complex Efron–Stein
`O(‖Θ‖_F² / n)` variance bound, and quadratic fixed-point stability used by
`IsotropicResolventBounds` and `IsotropicResolventEquivalent`.

## Main declarations

* `ProbabilityTheory.isotropicSampleResolvent`, `ProbabilityTheory.isotropicDetScalar`,
  `ProbabilityTheory.isotropicDetScalarDeriv`, `ProbabilityTheory.matrixTraceNorm`,
  `ProbabilityTheory.slitDist`, `ProbabilityTheory.betaBound`.
* `ProbabilityTheory.frobenius_norm_le_matrixTraceNorm`,
  `ProbabilityTheory.norm_trace_le_matrixTraceNorm`,
  `ProbabilityTheory.matrixTraceNorm_vecMulVec`.
* `ProbabilityTheory.hasDerivAt_isotropicDetScalar`,
  `ProbabilityTheory.tendsto_uniform_isotropicDetScalar_on_compact`,
  `ProbabilityTheory.tendsto_uniform_isotropicDetScalarDeriv_on_compact`,
  `ProbabilityTheory.hasDerivAt_trace_mul_isotropicSampleResolvent`,
  `ProbabilityTheory.continuousOn_isotropicSampleResolvent_joint`.
* `ProbabilityTheory.IsPSDResQuad`, `ProbabilityTheory.isPSDResQuad_neg_one_one`,
  `ProbabilityTheory.not_isPSDResQuad_neg_one_neg_one`,
  `ProbabilityTheory.isPSDResQuad_star_dotProduct_inv_sub`,
  `ProbabilityTheory.isotropic_variance_bound`,
  `ProbabilityTheory.sampleCovariance_mul_isotropicSampleResolvent_eq_sum`,
  `ProbabilityTheory.isotropic_fixed_point_stability`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
open scoped NNReal Real

namespace ProbabilityTheory

/-! ### Section 1: Core Definitions, Trace Norm, and Limiting Scalar Continuity -/

section CoreDefinitions

/-- Isotropic sample-covariance resolvent `(n⁻¹ Z Zᵀ - ζ I_p)⁻¹` on `ℂ^{p × p}`. -/
def isotropicSampleResolvent {p n : ℕ} (Z : Matrix (Fin p) (Fin n) ℝ) (ζ : ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  (ofRealMat (Matrix.sampleCovariance Z) - ζ • 1)⁻¹

/-- Definitional formula for `isotropicSampleResolvent`. -/
theorem isotropicSampleResolvent_def {p n : ℕ} (Z : Matrix (Fin p) (Fin n) ℝ) (ζ : ℂ) :
    isotropicSampleResolvent Z ζ = (ofRealMat (Matrix.sampleCovariance Z) - ζ • 1)⁻¹ := by rfl

/-- `isotropicSampleResolvent` agrees with `anisotropicResolvent 1`. -/
theorem isotropicSampleResolvent_eq_anisotropicResolvent {p n : ℕ}
    (Z : Matrix (Fin p) (Fin n) ℝ) (ζ : ℂ) :
    isotropicSampleResolvent Z ζ = anisotropicResolvent 1 Z ζ := by
  simp [isotropicSampleResolvent_def, anisotropicResolvent_def,
    Matrix.anisotropicSampleCovariance_def]

/-- Limiting deterministic equivalent scalar `(-ζ v_κ(ζ) - ζ)⁻¹` for the isotropic resolvent. -/
def isotropicDetScalar (κ : ℝ) (ζ : ℂ) : ℂ :=
  (-ζ * companionMPStieltjes κ ζ - ζ)⁻¹

/-- Definitional formula for `isotropicDetScalar`. -/
theorem isotropicDetScalar_def (κ : ℝ) (ζ : ℂ) :
    isotropicDetScalar κ ζ = (-ζ * companionMPStieltjes κ ζ - ζ)⁻¹ := by rfl

/-- Complex derivative `(v_κ(ζ) + ζ v_κ'(ζ) + 1) / (-ζ v_κ(ζ) - ζ)²` of `isotropicDetScalar κ`. -/
def isotropicDetScalarDeriv (κ : ℝ) (ζ : ℂ) : ℂ :=
  (companionMPStieltjes κ ζ + ζ * deriv (companionMPStieltjes κ) ζ + 1) /
    (-ζ * companionMPStieltjes κ ζ - ζ) ^ 2

/-- Definitional formula for `isotropicDetScalarDeriv`. -/
theorem isotropicDetScalarDeriv_def (κ : ℝ) (ζ : ℂ) :
    isotropicDetScalarDeriv κ ζ =
      (companionMPStieltjes κ ζ + ζ * deriv (companionMPStieltjes κ) ζ + 1) /
        (-ζ * companionMPStieltjes κ ζ - ζ) ^ 2 := by rfl

/-- Complex derivative of `isotropicDetScalar κ` on `slitRight`. -/
theorem hasDerivAt_isotropicDetScalar {κ : ℝ} (hκ : 0 < κ) {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    HasDerivAt (isotropicDetScalar κ) (isotropicDetScalarDeriv κ ζ) ζ :=
  hasDerivAt_inv_neg_mul_companionMPStieltjes_sub hκ hζ

/-- Distance lower bound `max (-ζ.re) |ζ.im|` from `ζ` to `[0, ∞)`. -/
def slitDist (ζ : ℂ) : ℝ := max (-ζ.re) |ζ.im|

/-- Definitional formula for `slitDist`. -/
theorem slitDist_def (ζ : ℂ) : slitDist ζ = max (-ζ.re) |ζ.im| := by rfl

/-- Uniform Sherman–Morrison denominator bound `‖ζ‖ / slitDist ζ` on `slitRight`. -/
def betaBound (ζ : ℂ) : ℝ := ‖ζ‖ / slitDist ζ

/-- Definitional formula for `betaBound`. -/
theorem betaBound_def (ζ : ℂ) : betaBound ζ = ‖ζ‖ / slitDist ζ := by rfl

/-- `slitDist ζ` is strictly positive on `slitRight`. -/
theorem slitDist_pos {ζ : ℂ} (hζ : ζ ∈ slitRight) : 0 < slitDist ζ :=
  (mem_slitRight_iff_lt_or_ne.mp hζ).elim (fun h ↦ lt_max_of_lt_left (neg_pos.mpr h))
    (fun h ↦ lt_max_of_lt_right (abs_pos.mpr h))

/-- `slitDist ζ ≤ ‖(t : ℂ) - ζ‖` for every `t ≥ 0`. -/
theorem slitDist_le_norm_ofReal_sub {t : ℝ} (ht : 0 ≤ t) (ζ : ℂ) :
    slitDist ζ ≤ ‖(t : ℂ) - ζ‖ :=
  max_le ((by linarith : -ζ.re ≤ t - ζ.re).trans
    ((le_abs_self _).trans (by simpa using Complex.abs_re_le_norm ((t : ℂ) - ζ))))
    (by simpa using Complex.abs_im_le_norm ((t : ℂ) - ζ))

/-- `slitDist ζ ≤ ‖ζ‖` for all `ζ : ℂ`. -/
theorem slitDist_le_norm (ζ : ℂ) : slitDist ζ ≤ ‖ζ‖ := by
  simpa using slitDist_le_norm_ofReal_sub le_rfl ζ

/-- `1 ≤ betaBound ζ` on `slitRight`. -/
theorem one_le_betaBound {ζ : ℂ} (hζ : ζ ∈ slitRight) : 1 ≤ betaBound ζ :=
  (one_le_div (slitDist_pos hζ)).mpr (slitDist_le_norm ζ)

/-- Continuity of `slitDist` on `ℂ`. -/
theorem continuous_slitDist : Continuous slitDist :=
  (Complex.continuous_re.neg).max (continuous_abs.comp Complex.continuous_im)

/-- Continuity of `betaBound` on `slitRight`. -/
theorem continuousOn_betaBound : ContinuousOn betaBound slitRight :=
  continuous_norm.continuousOn.div continuous_slitDist.continuousOn fun _ hζ ↦
    (slitDist_pos hζ).ne'

/-- Joint continuity of `isotropicDetScalar` on `(0, ∞) × slitRight`. -/
theorem continuousOn_isotropicDetScalar_joint :
    ContinuousOn (fun q : ℝ × ℂ ↦ isotropicDetScalar q.1 q.2) (Ioi 0 ×ˢ slitRight) :=
  ContinuousOn.inv₀
    (((continuousOn_snd.neg).mul continuousOn_companionMPStieltjes_joint).sub continuousOn_snd)
    fun _ hq ↦ neg_mul_companionMPStieltjes_sub_ne_zero hq.1 hq.2

/-- Joint continuity of `isotropicDetScalarDeriv` on `(0, ∞) × slitRight`. -/
theorem continuousOn_isotropicDetScalarDeriv_joint :
    ContinuousOn (fun q : ℝ × ℂ ↦ isotropicDetScalarDeriv q.1 q.2) (Ioi 0 ×ˢ slitRight) :=
  ((continuousOn_companionMPStieltjes_joint.add
    (continuousOn_snd.mul continuousOn_deriv_companionMPStieltjes_joint)).add
      continuousOn_const).div
    ((((continuousOn_snd.neg).mul continuousOn_companionMPStieltjes_joint).sub
      continuousOn_snd).pow 2)
    fun _ hq ↦ pow_ne_zero 2 (neg_mul_companionMPStieltjes_sub_ne_zero hq.1 hq.2)

private theorem tendsto_uniform_on_compact_joint {f : ℝ → ℂ → ℂ}
    (hf : ContinuousOn (fun q : ℝ × ℂ ↦ f q.1 q.2) (Ioi 0 ×ˢ slitRight))
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ slitRight)
    {ι : Type*} {l : Filter ι} {κs : ι → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hκ_lim : Tendsto κs l (𝓝 κ)) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ ζ ∈ K, ‖f (κs n) ζ - f κ ζ‖ < ε := by
  intro ε hε
  set S : Set (ℝ × ℂ) := Icc (κ / 2) (κ + 1) ×ˢ K
  have hS_sub : S ⊆ Ioi 0 ×ˢ slitRight := fun q hq ↦
    ⟨show (0 : ℝ) < q.1 by linarith [hq.1.1], hK_sub hq.2⟩
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous (hf.mono hS_sub)) ε hε
  have hmem : ∀ᶠ n in l, κs n ∈ Icc (κ / 2) (κ + 1) :=
    (hκ_lim.eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
  filter_upwards [hmem, hκ_lim.eventually (Metric.ball_mem_nhds κ hδ)] with n hmn hdn ζ hζ
  have hdp : dist (κs n, ζ) (κ, ζ) < δ := by rw [Prod.dist_eq, dist_self]; exact max_lt hdn hδ
  simpa [dist_eq_norm] using hclose (κs n, ζ) ⟨hmn, hζ⟩ (κ, ζ) ⟨⟨by linarith, by linarith⟩, hζ⟩ hdp

/-- Uniform convergence of `isotropicDetScalar (κs n)` to `isotropicDetScalar κ` on compact
subsets of `slitRight`. -/
theorem tendsto_uniform_isotropicDetScalar_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ slitRight) {ι : Type*} {l : Filter ι} {κs : ι → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hκ_lim : Tendsto κs l (𝓝 κ)) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ ζ ∈ K, ‖isotropicDetScalar (κs n) ζ - isotropicDetScalar κ ζ‖ < ε :=
  tendsto_uniform_on_compact_joint continuousOn_isotropicDetScalar_joint hK hK_sub hκ hκ_lim

/-- Uniform convergence of `isotropicDetScalarDeriv (κs n)` to `isotropicDetScalarDeriv κ` on
compact subsets of `slitRight`. -/
theorem tendsto_uniform_isotropicDetScalarDeriv_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ slitRight) {ι : Type*} {l : Filter ι} {κs : ι → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hκ_lim : Tendsto κs l (𝓝 κ)) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ ζ ∈ K,
      ‖isotropicDetScalarDeriv (κs n) ζ - isotropicDetScalarDeriv κ ζ‖ < ε :=
  tendsto_uniform_on_compact_joint continuousOn_isotropicDetScalarDeriv_joint hK hK_sub hκ hκ_lim

/-- Matrix nuclear (trace) norm `∑ᵢ σᵢ(M)` induced by TauCeti's canonical
`TauCeti.UnitarilyInvariantSeminorm.nuclear` seminorm on `M.toEuclideanLin`. -/
def matrixTraceNorm {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
    (EuclideanSpace ℂ (Fin p)) (EuclideanSpace ℂ (Fin p)) M.toEuclideanLin

/-- Definitional formula for `matrixTraceNorm`. -/
theorem matrixTraceNorm_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    matrixTraceNorm M =
      TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
        (EuclideanSpace ℂ (Fin p)) (EuclideanSpace ℂ (Fin p)) M.toEuclideanLin := by rfl

/-- `matrixTraceNorm` is nonnegative. -/
theorem matrixTraceNorm_nonneg {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) : 0 ≤ matrixTraceNorm M :=
  apply_nonneg _ _

/-- `matrixTraceNorm` vanishes on `0`. -/
@[simp]
theorem matrixTraceNorm_zero {p : ℕ} : matrixTraceNorm (0 : Matrix (Fin p) (Fin p) ℂ) = 0 := by
  simp [matrixTraceNorm_def]

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm is bounded above by the trace (nuclear) norm: `‖M‖ ≤ matrixTraceNorm M`. -/
theorem frobenius_norm_le_matrixTraceNorm {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    ‖M‖ ≤ matrixTraceNorm M := by
  let e := EuclideanSpace.basisFun (Fin p) ℂ
  have hfrob : ‖M‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
      (EuclideanSpace ℂ (Fin p)) (EuclideanSpace ℂ (Fin p)) M.toEuclideanLin := by
    have h1 := LinearMap.frobenius_norm_toMatrix M.toEuclideanLin e e
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] at h1
    exact h1
  rw [hfrob, matrixTraceNorm_def,
    TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_sqrt_sum_sq_singularValues,
    TauCeti.UnitarilyInvariantSeminorm.nuclear_apply]
  refine Real.sqrt_le_iff.mpr
    ⟨Finsupp.sum_nonneg fun i _ ↦ M.toEuclideanLin.singularValues_nonneg i, ?_⟩
  simp only [Finsupp.sum]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ M.toEuclideanLin.singularValues_nonneg i

/-- The trace modulus is bounded above by the trace (nuclear) norm:
`‖M.trace‖ ≤ matrixTraceNorm M`. -/
theorem norm_trace_le_matrixTraceNorm {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    ‖M.trace‖ ≤ matrixTraceNorm M := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨U, V, hM⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  set σ : Fin p → ℝ := fun i ↦ M.toEuclideanLin.singularValues i
  have htr : M.trace = ∑ i : Fin p, (σ i : ℂ) * ((V * U : Matrix.unitaryGroup (Fin p) ℂ) :
      Matrix (Fin p) (Fin p) ℂ) i i := by
    rw [hM, Matrix.trace_mul_cycle, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Submonoid.coe_mul, mul_comm, σ]
  have hVU_norm : ‖((V * U : Matrix.unitaryGroup (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ)‖ ≤ 1 := by
    have h1 : ‖((V * U : Matrix.unitaryGroup (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ) * 1‖ =
        ‖(1 : Matrix (Fin p) (Fin p) ℂ)‖ := CStarRing.norm_coe_unitary_mul (V * U) 1
    rw [mul_one] at h1
    exact h1.le.trans Matrix.l2_opNorm_one_le
  have hle : ‖M.trace‖ ≤ ∑ i : Fin p, σ i := by
    rw [htr]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, Complex.norm_of_nonneg (M.toEuclideanLin.singularValues_nonneg i)]
    exact mul_le_of_le_one_right (M.toEuclideanLin.singularValues_nonneg i)
      ((Matrix.norm_apply_le_l2_opNorm _ i i).trans hVU_norm)
  refine hle.trans_eq ?_
  rw [matrixTraceNorm_def, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply]
  have hsum := M.toEuclideanLin.sum_fin_singularValues id rfl
  simp only [id_eq] at hsum
  rw [← hsum]
  have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin p)) = p := finrank_euclideanSpace_fin
  exact (Finset.sum_equiv (finCongr hfr.symm) (fun _ ↦ by simp) (fun _ _ ↦ rfl))

/-- For a rank-one matrix `Matrix.vecMulVec u (star v)`, the trace norm equals
`√(∑ i, ‖u i‖²) * √(∑ i, ‖v i‖²)`. -/
theorem matrixTraceNorm_vecMulVec {p : ℕ} (u v : Fin p → ℂ) :
    matrixTraceNorm (Matrix.vecMulVec u (star v)) =
      Real.sqrt (∑ i : Fin p, ‖u i‖ ^ 2) * Real.sqrt (∑ i : Fin p, ‖v i‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  set M : Matrix (Fin p) (Fin p) ℂ := Matrix.vecMulVec u (star v)
  have hfrob_eq : ‖M‖ =
      Real.sqrt (∑ i : Fin p, ‖u i‖ ^ 2) * Real.sqrt (∑ i : Fin p, ‖v i‖ ^ 2) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [M, Matrix.vecMulVec_apply, mul_pow]
  have hge : ‖M‖ ≤ matrixTraceNorm M := frobenius_norm_le_matrixTraceNorm M
  let e := EuclideanSpace.basisFun (Fin p) ℂ
  have hfrob_op : ‖M‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
      (EuclideanSpace ℂ (Fin p)) (EuclideanSpace ℂ (Fin p)) M.toEuclideanLin := by
    have h1 := LinearMap.frobenius_norm_toMatrix M.toEuclideanLin e e
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] at h1
    exact h1
  have hrange : LinearMap.range M.toEuclideanLin ≤ Submodule.span ℂ {WithLp.toLp 2 u} := by
    rintro _ ⟨x, rfl⟩
    have hvec : M.toEuclideanLin x = (star v ⬝ᵥ x.ofLp) • WithLp.toLp 2 u := by
      ext i
      change (M *ᵥ x.ofLp) i = _
      simp [M, vecMulVec_mulVec]
    rw [hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hrank : Module.finrank ℂ (LinearMap.range M.toEuclideanLin) ≤ 1 := by
    refine (Submodule.finrank_mono hrange).trans ?_
    have h1 := finrank_span_le_card (R := ℂ) ({WithLp.toLp 2 u} : Set (EuclideanSpace ℂ (Fin p)))
    simpa using h1
  have hle : matrixTraceNorm M ≤ ‖M‖ := by
    rw [matrixTraceNorm_def, hfrob_op]
    open TauCeti.UnitarilyInvariantSeminorm in
    refine (nuclear_apply_le_sqrt_finrank_range_mul_frobenius_apply M.toEuclideanLin).trans ?_
    have hsqrt1 : Real.sqrt (Module.finrank ℂ (LinearMap.range M.toEuclideanLin) : ℝ) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact_mod_cast hrank
    exact mul_le_of_le_one_left (apply_nonneg _ _) hsqrt1
  exact (le_antisymm hle hge).trans hfrob_eq

end CoreDefinitions

/-! ### Section 2: Deterministic Resolvent Bounds and Calculus on `slitRight` -/

section SlitRightResolvent

/-- Sign conditions satisfied by quadratic forms, traces, expectations, and Stieltjes transforms
of PSD resolvents on `slitRight`. -/
def IsPSDResQuad (ζ q : ℂ) : Prop :=
  (0 < ζ.im → 0 ≤ q.im ∧ 0 ≤ (ζ * q).im) ∧
    (ζ.im < 0 → q.im ≤ 0 ∧ (ζ * q).im ≤ 0) ∧
    (ζ.re < 0 → 0 ≤ q.re ∧ 0 ≤ ζ.im * q.im)

/-- Definitional unfolding of `IsPSDResQuad`. -/
theorem isPSDResQuad_def (ζ q : ℂ) :
    IsPSDResQuad ζ q ↔
      (0 < ζ.im → 0 ≤ q.im ∧ 0 ≤ (ζ * q).im) ∧
        (ζ.im < 0 → q.im ≤ 0 ∧ (ζ * q).im ≤ 0) ∧
        (ζ.re < 0 → 0 ≤ q.re ∧ 0 ≤ ζ.im * q.im) := Iff.rfl

/-- Positive non-vacuity witness: `IsPSDResQuad (-1) 1` holds. -/
theorem isPSDResQuad_neg_one_one : IsPSDResQuad (-1) 1 := by
  simp [IsPSDResQuad]

/-- Negative non-tautology witness: `IsPSDResQuad (-1) (-1)` fails since `Re (-1) < 0`. -/
theorem not_isPSDResQuad_neg_one_neg_one : ¬ IsPSDResQuad (-1) (-1) := by
  intro h
  have hre := (h.2.2 (by simp)).1
  norm_num at hre

private theorem isPSDResQuad_inv_ofReal_sub {t : ℝ} (ht : 0 ≤ t) {ζ : ℂ} :
    IsPSDResQuad ζ ((t : ℂ) - ζ)⁻¹ := by
  have hre : ((t : ℂ) - ζ)⁻¹.re = (t - ζ.re) / Complex.normSq ((t : ℂ) - ζ) := by
    rw [Complex.inv_re]; simp
  have him : ((t : ℂ) - ζ)⁻¹.im = ζ.im / Complex.normSq ((t : ℂ) - ζ) := by
    rw [Complex.inv_im]; simp
  have hmul : (ζ * ((t : ℂ) - ζ)⁻¹).im = t * ζ.im / Complex.normSq ((t : ℂ) - ζ) := by
    rw [Complex.mul_im, hre, him]; ring
  have hnn := Complex.normSq_nonneg ((t : ℂ) - ζ)
  exact ⟨fun hz ↦ ⟨him ▸ div_nonneg hz.le hnn, hmul ▸ div_nonneg (mul_nonneg ht hz.le) hnn⟩,
    fun hz ↦ ⟨him ▸ div_nonpos_of_nonpos_of_nonneg hz.le hnn,
      hmul ▸ div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht hz.le) hnn⟩,
    fun hz ↦ ⟨hre ▸ div_nonneg (by linarith) hnn,
      by rw [him, mul_div_assoc']; exact div_nonneg (mul_self_nonneg _) hnn⟩⟩

/-- Scaling `IsPSDResQuad` by a nonnegative real number preserves the sign conditions. -/
theorem isPSDResQuad_ofReal_mul {c : ℝ} (hc : 0 ≤ c) {ζ q : ℂ} (hq : IsPSDResQuad ζ q) :
    IsPSDResQuad ζ ((c : ℂ) * q) := by
  have hmul : (ζ * ((c : ℂ) * q)).im = c * (ζ * q).im := by
    rw [show ζ * ((c : ℂ) * q) = (c : ℂ) * (ζ * q) by ring]; simp
  exact ⟨fun hz ↦ ⟨by simp [mul_nonneg hc (hq.1 hz).1], hmul ▸ mul_nonneg hc (hq.1 hz).2⟩,
    fun hz ↦ ⟨by simpa using mul_nonpos_of_nonneg_of_nonpos hc (hq.2.1 hz).1,
      hmul ▸ mul_nonpos_of_nonneg_of_nonpos hc (hq.2.1 hz).2⟩,
    fun hz ↦ ⟨by simp [mul_nonneg hc (hq.2.2 hz).1],
      by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
         linarith [mul_nonneg hc (hq.2.2 hz).2]⟩⟩

private theorem isPSDResQuad_sum {ι : Type*} (s : Finset ι) {ζ : ℂ} {f : ι → ℂ}
    (hf : ∀ i ∈ s, IsPSDResQuad ζ (f i)) : IsPSDResQuad ζ (∑ i ∈ s, f i) :=
  ⟨fun hz ↦ ⟨by rw [Complex.im_sum]; exact Finset.sum_nonneg fun i hi ↦ ((hf i hi).1 hz).1,
      by rw [Finset.mul_sum, Complex.im_sum]
         exact Finset.sum_nonneg fun i hi ↦ ((hf i hi).1 hz).2⟩,
    fun hz ↦ ⟨by rw [Complex.im_sum]; exact Finset.sum_nonpos fun i hi ↦ ((hf i hi).2.1 hz).1,
      by rw [Finset.mul_sum, Complex.im_sum]
         exact Finset.sum_nonpos fun i hi ↦ ((hf i hi).2.1 hz).2⟩,
    fun hz ↦ ⟨by rw [Complex.re_sum]; exact Finset.sum_nonneg fun i hi ↦ ((hf i hi).2.2 hz).1,
      by rw [Complex.im_sum, Finset.mul_sum]
         exact Finset.sum_nonneg fun i hi ↦ ((hf i hi).2.2 hz).2⟩⟩

/-- Bochner integration preserves `IsPSDResQuad`. -/
theorem isPSDResQuad_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ζ : ℂ} {f : α → ℂ} (hf_int : Integrable f μ) (hf : ∀ᵐ a ∂μ, IsPSDResQuad ζ (f a)) :
    IsPSDResQuad ζ (∫ a, f a ∂μ) := by
  have hre : (∫ a, f a ∂μ).re = ∫ a, (f a).re ∂μ := (Complex.reCLM.integral_comp_comm hf_int).symm
  have him : (∫ a, f a ∂μ).im = ∫ a, (f a).im ∂μ := (Complex.imCLM.integral_comp_comm hf_int).symm
  have hmul : (ζ * ∫ a, f a ∂μ).im = ∫ a, (ζ * f a).im ∂μ := by
    rw [← integral_const_mul]; exact (Complex.imCLM.integral_comp_comm (hf_int.const_mul ζ)).symm
  exact ⟨fun hz ↦ ⟨him ▸ integral_nonneg_of_ae (hf.mono fun _ h ↦ (h.1 hz).1),
      hmul ▸ integral_nonneg_of_ae (hf.mono fun _ h ↦ (h.1 hz).2)⟩,
    fun hz ↦ ⟨him ▸ integral_nonpos_of_ae (hf.mono fun _ h ↦ (h.2.1 hz).1),
      hmul ▸ integral_nonpos_of_ae (hf.mono fun _ h ↦ (h.2.1 hz).2)⟩,
    fun hz ↦ ⟨hre ▸ integral_nonneg_of_ae (hf.mono fun _ h ↦ (h.2.2 hz).1),
      by rw [him, ← integral_const_mul]
         exact integral_nonneg_of_ae (hf.mono fun _ h ↦ (h.2.2 hz).2)⟩⟩

private theorem slitDist_le_norm_neg_mul_one_add {ζ q : ℂ} (hq : IsPSDResQuad ζ q) :
    slitDist ζ ≤ ‖-ζ * (1 + q)‖ := by
  refine max_le ?_ ?_
  · rcases lt_or_ge ζ.re 0 with hre | hre
    · exact (show -ζ.re ≤ (-ζ * (1 + q)).re by
        rw [neg_mul, Complex.neg_re, mul_add, mul_one, Complex.add_re, Complex.mul_re]
        nlinarith [(hq.2.2 hre).1, (hq.2.2 hre).2]).trans (Complex.re_le_norm _)
    · exact (by linarith : -ζ.re ≤ 0).trans (norm_nonneg _)
  · rcases lt_trichotomy ζ.im 0 with hneg | h0 | hpos
    · rw [abs_of_neg hneg]; exact (show -ζ.im ≤ (-ζ * (1 + q)).im by
        rw [neg_mul, Complex.neg_im, mul_add, mul_one, Complex.add_im]
        linarith [(hq.2.1 hneg).2]).trans (Complex.im_le_norm _)
    · rw [h0, abs_zero]; exact norm_nonneg _
    · rw [abs_of_pos hpos]; exact (show ζ.im ≤ -(-ζ * (1 + q)).im by
        rw [neg_mul, Complex.neg_im, neg_neg, mul_add, mul_one, Complex.add_im]
        linarith [(hq.1 hpos).2]).trans ((neg_le_abs _).trans (Complex.abs_im_le_norm _))

/-- Key invertibility and norm bounds for `(1 + q)⁻¹` and `(1 + q)⁻¹ - ζ` when
`IsPSDResQuad ζ q`. -/
theorem isPSDResQuad_inv_one_add_spec {ζ q : ℂ} (hζ : ζ ∈ slitRight)
    (hq : IsPSDResQuad ζ q) :
    1 + q ≠ 0 ∧ ‖(1 + q)⁻¹‖ ≤ betaBound ζ ∧ slitDist ζ ≤ ‖(1 + q)⁻¹ - ζ‖ := by
  have hd := slitDist_pos hζ
  have hprod := slitDist_le_norm_neg_mul_one_add hq
  rw [neg_mul, norm_neg, norm_mul] at hprod
  have h1q : 1 + q ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, mul_zero] at hprod; linarith
  have hbeta : ‖(1 + q)⁻¹‖ ≤ betaBound ζ := by
    rw [norm_inv, betaBound_def, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr h1q),
      div_mul_eq_mul_div, one_le_div hd]; exact hprod
  refine ⟨h1q, hbeta, max_le ?_ ?_⟩
  · rcases lt_or_ge ζ.re 0 with hre | hre
    · have hb : 0 ≤ ((1 + q)⁻¹).re := Complex.inv_re _ ▸ div_nonneg
        (by rw [Complex.add_re, Complex.one_re]; linarith [(hq.2.2 hre).1])
        (Complex.normSq_nonneg _)
      exact (show -ζ.re ≤ ((1 + q)⁻¹ - ζ).re by rw [Complex.sub_re]; linarith).trans
        (Complex.re_le_norm _)
    · exact (by linarith : -ζ.re ≤ 0).trans (norm_nonneg _)
  · rcases lt_trichotomy ζ.im 0 with hneg | h0 | hpos
    · have hb : 0 ≤ ((1 + q)⁻¹).im := by
        rw [Complex.inv_im, Complex.add_im, Complex.one_im, zero_add]
        exact div_nonneg (neg_nonneg.mpr (hq.2.1 hneg).1) (Complex.normSq_nonneg _)
      rw [abs_of_neg hneg]
      exact (show -ζ.im ≤ ((1 + q)⁻¹ - ζ).im by rw [Complex.sub_im]; linarith).trans
        (Complex.im_le_norm _)
    · rw [h0, abs_zero]; exact norm_nonneg _
    · have hb := (inv_one_add_spec hpos (hq.1 hpos).1 (hq.1 hpos).2).2.2.1
      rw [abs_of_pos hpos]
      exact (show ζ.im ≤ -((1 + q)⁻¹ - ζ).im by rw [Complex.sub_im]; linarith).trans
        ((neg_le_abs _).trans (Complex.abs_im_le_norm _))

private theorem slitDist_div_le_norm_sub_inv_mul {ζ q v : ℂ} (hζ : ζ ∈ slitRight)
    (hq : IsPSDResQuad ζ q) (hv : IsPSDResQuad ζ v) :
    slitDist ζ / ‖ζ * (1 + q)‖ ^ 2 ≤ ‖-(ζ * (1 + q))⁻¹ - (ζ * v)⁻¹‖ := by
  have hnsq : 0 < Complex.normSq (ζ * (1 + q)) := Complex.normSq_pos.mpr
    (mul_ne_zero (ne_zero_of_mem_slitRight hζ) (isPSDResQuad_inv_one_add_spec hζ hq).1)
  rw [← Complex.normSq_eq_norm_sq, slitDist_def, div_le_iff₀ hnsq]
  refine max_le ?_ ?_
  · rw [← div_le_iff₀ hnsq]
    rcases lt_or_ge ζ.re 0 with hre | hre
    · have hw : (-ζ.re) / Complex.normSq (ζ * (1 + q)) ≤ (-(ζ * (1 + q))⁻¹).re := by
        rw [Complex.neg_re, Complex.inv_re, ← neg_div]
        refine div_le_div_of_nonneg_right ?_ hnsq.le
        rw [mul_add, mul_one, Complex.add_re, Complex.mul_re]
        nlinarith [(hq.2.2 hre).1, (hq.2.2 hre).2]
      have hv' : ((ζ * v)⁻¹).re ≤ 0 := Complex.inv_re _ ▸ div_nonpos_of_nonpos_of_nonneg
        (by rw [Complex.mul_re]; nlinarith [(hv.2.2 hre).1, (hv.2.2 hre).2])
        (Complex.normSq_nonneg _)
      exact (show _ ≤ (-(ζ * (1 + q))⁻¹ - (ζ * v)⁻¹).re by rw [Complex.sub_re]; linarith).trans
        (Complex.re_le_norm _)
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hnsq.le).trans (norm_nonneg _)
  · rw [← div_le_iff₀ hnsq]
    rcases lt_trichotomy ζ.im 0 with hneg | h0 | hpos
    · have hw : (-(ζ * (1 + q))⁻¹).im ≤ ζ.im / Complex.normSq (ζ * (1 + q)) := by
        rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_le_div_of_nonneg_right
          (by rw [mul_add, mul_one, Complex.add_im]; linarith [(hq.2.1 hneg).2]) hnsq.le
      have hv' : 0 ≤ ((ζ * v)⁻¹).im := Complex.inv_im _ ▸
        div_nonneg (neg_nonneg.mpr (hv.2.1 hneg).2) (Complex.normSq_nonneg _)
      rw [abs_of_neg hneg]
      exact (show _ ≤ -(-(ζ * (1 + q))⁻¹ - (ζ * v)⁻¹).im by
        rw [Complex.sub_im, neg_div]; linarith).trans
        ((neg_le_abs _).trans (Complex.abs_im_le_norm _))
    · rw [h0, abs_zero, zero_div]; exact norm_nonneg _
    · have hw : ζ.im / Complex.normSq (ζ * (1 + q)) ≤ (-(ζ * (1 + q))⁻¹).im := by
        rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_le_div_of_nonneg_right
          (by rw [mul_add, mul_one, Complex.add_im]; linarith [(hq.1 hpos).2]) hnsq.le
      have hv' : ((ζ * v)⁻¹).im ≤ 0 := Complex.inv_im _ ▸
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hv.1 hpos).2) (Complex.normSq_nonneg _)
      rw [abs_of_pos hpos]; exact (show _ ≤ (-(ζ * (1 + q))⁻¹ - (ζ * v)⁻¹).im by
        rw [Complex.sub_im]; linarith).trans (Complex.im_le_norm _)

private theorem isPSDResQuad_companionMPStieltjes {κ : ℝ} (hκ : 0 < κ) {ζ : ℂ}
    (hζ : ζ ∈ slitRight) :
    IsPSDResQuad ζ (companionMPStieltjes κ ζ) ∧
      ‖isotropicDetScalar κ ζ‖ ≤ (slitDist ζ)⁻¹ := by
  have hμc := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hκ.le
    isCompactNonnegProbMeasure_dirac_one
  have := hμc.isProbabilityMeasure
  have hnot : ζ ∉ algebraMap ℝ ℂ ''
      (generalizedCompanionMPMeasure κ (Measure.dirac 1)).support := by
    rintro ⟨t, ht, rfl⟩
    exact (mem_slitRight_iff.mp hζ) ⟨by simpa using hμc.support_subset_Ici ht, by simp⟩
  have hq : IsPSDResQuad ζ (companionMPStieltjes κ ζ) := by
    rw [companionMPStieltjes_def, resolventTransform_apply]
    exact isPSDResQuad_integral (integrable_resolvent hnot)
      (hμc.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
        simpa [resolvent, Ring.inverse_eq_inv'] using isPSDResQuad_inv_ofReal_sub ht.1 (ζ := ζ))
  refine ⟨hq, ?_⟩
  rw [isotropicDetScalar_def, show -ζ * companionMPStieltjes κ ζ - ζ =
    -ζ * (1 + companionMPStieltjes κ ζ) by ring, norm_inv]
  exact inv_anti₀ (slitDist_pos hζ) (slitDist_le_norm_neg_mul_one_add hq)

/-- For any PSD complex matrix `H` and `ζ ∈ slitRight`, `ζ ∉ spectrum ℂ H` and `IsUnit (H - ζ • 1)`.
-/
theorem notMem_spectrum_and_isUnit_of_posSemidef_slitRight {p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℂ} (hH : H.PosSemidef) {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    ζ ∉ spectrum ℂ H ∧ IsUnit (H - ζ • 1) := by
  have hnot : ζ ∉ spectrum ℂ H := by
    rw [hH.isHermitian.spectrum_eq_image_range]; rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (mem_slitRight_iff.mp hζ) ⟨by simpa using hH.eigenvalues_nonneg i, by simp⟩
  exact ⟨hnot, by simpa [Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff.1 hnot).neg⟩

open scoped Matrix.Norms.L2Operator in
/-- Euclidean operator norm bound `‖(H - ζ • 1)⁻¹‖ ≤ (slitDist ζ)⁻¹` for PSD `H` on `slitRight`. -/
theorem l2_opNorm_inv_sub_smul_one_le_of_posSemidef_slitRight {p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℂ} (hH : H.PosSemidef) {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    ‖(H - ζ • 1)⁻¹‖ ≤ (slitDist ζ)⁻¹ := by
  rw [hH.isHermitian.l2_opNorm_inv_sub_smul_one
    (notMem_spectrum_and_isUnit_of_posSemidef_slitRight hH hζ).1]
  exact (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (slitDist_pos hζ).le)).2 fun i ↦
    (norm_inv _).trans_le <| inv_anti₀ (slitDist_pos hζ)
      (slitDist_le_norm_ofReal_sub (hH.eigenvalues_nonneg i) ζ)

/-- Quadratic forms `star u ⬝ᵥ ((H - ζ • 1)⁻¹ *ᵥ u)` of PSD matrix resolvents on `slitRight`
satisfy `IsPSDResQuad`. -/
theorem isPSDResQuad_star_dotProduct_inv_sub {p : ℕ} {H : Matrix (Fin p) (Fin p) ℂ}
    (hH : H.PosSemidef) {ζ : ℂ} (hζ : ζ ∈ slitRight) (u : Fin p → ℂ) :
    IsPSDResQuad ζ (star u ⬝ᵥ ((H - ζ • 1)⁻¹ *ᵥ u)) := by
  let U : Matrix (Fin p) (Fin p) ℂ := hH.isHermitian.eigenvectorUnitary
  have hexp : star u ⬝ᵥ ((H - ζ • 1)⁻¹ *ᵥ u) =
      ∑ i : Fin p, ((‖(Uᴴ *ᵥ u) i‖ ^ 2 : ℝ) : ℂ) * ((hH.isHermitian.eigenvalues i : ℂ) - ζ)⁻¹ := by
    rw [hH.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
      (notMem_spectrum_and_isUnit_of_posSemidef_slitRight hH hζ).1, Unitary.conjStarAlgAut_apply]
    change star u ⬝ᵥ ((U * Matrix.diagonal _ * Uᴴ) *ᵥ u) = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      show star u ᵥ* U = star (Uᴴ *ᵥ u) by simp [Matrix.star_mulVec]]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change star ((Uᴴ *ᵥ u) i) * (((hH.isHermitian.eigenvalues i : ℂ) - ζ)⁻¹ * (Uᴴ *ᵥ u) i) = _
    rw [show star ((Uᴴ *ᵥ u) i) * (((hH.isHermitian.eigenvalues i : ℂ) - ζ)⁻¹ * (Uᴴ *ᵥ u) i) =
        (star ((Uᴴ *ᵥ u) i) * (Uᴴ *ᵥ u) i) * ((hH.isHermitian.eigenvalues i : ℂ) - ζ)⁻¹ by ring,
      RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  exact hexp ▸ isPSDResQuad_sum Finset.univ fun i _ ↦
    isPSDResQuad_ofReal_mul (sq_nonneg _) (isPSDResQuad_inv_ofReal_sub (hH.eigenvalues_nonneg i))

/-- Trace of a PSD matrix resolvent on `slitRight` satisfies `IsPSDResQuad`. -/
theorem isPSDResQuad_trace_inv_sub {p : ℕ} {H : Matrix (Fin p) (Fin p) ℂ}
    (hH : H.PosSemidef) {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    IsPSDResQuad ζ ((H - ζ • 1)⁻¹).trace := by
  rw [hH.isHermitian.trace_inv_sub_smul_one
    (notMem_spectrum_and_isUnit_of_posSemidef_slitRight hH hζ).1]
  exact isPSDResQuad_sum Finset.univ fun i _ ↦ isPSDResQuad_inv_ofReal_sub (hH.eigenvalues_nonneg i)

/-- Sherman–Morrison rank-one resolvent update on all of `slitRight`. -/
theorem isotropicSampleResolvent_eq_leaveOneOut_sub {p n : ℕ} (Z : Matrix (Fin p) (Fin n) ℝ)
    (j : Fin n) {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    let Rj := isotropicSampleResolvent (zeroColP Z j) ζ
    let w : Fin p → ℂ := fun i ↦ (Z i j : ℂ)
    let β := (1 + ((n : ℂ)⁻¹) * (star w ⬝ᵥ (Rj *ᵥ w)))⁻¹
    1 + ((n : ℂ)⁻¹) * (star w ⬝ᵥ (Rj *ᵥ w)) ≠ 0 ∧
      ‖β‖ ≤ betaBound ζ ∧
      isotropicSampleResolvent Z ζ =
        Rj - (((n : ℂ)⁻¹) * β) • Matrix.vecMulVec (Rj *ᵥ w) (star w ᵥ* Rj) := by
  intro Rj w β
  set H : Matrix (Fin p) (Fin p) ℂ := ofRealMat (Matrix.sampleCovariance (zeroColP Z j))
  have hH : H.PosSemidef := posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance _)
  have hunit : IsUnit (H - ζ • 1) := (notMem_spectrum_and_isUnit_of_posSemidef_slitRight hH hζ).2
  have hq : IsPSDResQuad ζ (((n : ℂ)⁻¹) * (star w ⬝ᵥ (Rj *ᵥ w))) := by
    rw [show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by simp]
    exact isPSDResQuad_ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n))
      (isPSDResQuad_star_dotProduct_inv_sub hH hζ w)
  obtain ⟨hden, hβ_le, _⟩ := isPSDResQuad_inv_one_add_spec hζ hq
  have hsplit : ofRealMat (Matrix.sampleCovariance Z) =
      H + ((n : ℂ)⁻¹) • Matrix.vecMulVec w (star w) := by
    have h1 := ofRealMat_anisotropicSampleCovariance_eq_zeroCol_add (1 : Matrix (Fin p) (Fin p) ℝ)
      Z j
    have hcol : anisotropicColVec (1 : Matrix (Fin p) (Fin p) ℝ) Z j = w := by
      ext i; simp [anisotropicColVec_def, anisotropicColVecReal_def, w]
    simpa [Matrix.anisotropicSampleCovariance_def, hcol, H] using h1
  have hinv := Matrix.inv_add_vecMulVec (H - ζ • 1) hunit (((n : ℂ)⁻¹) • w) (star w)
    (by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      exact isUnit_iff_ne_zero.mpr hden)
  refine ⟨hden, hβ_le, ?_⟩
  rw [isotropicSampleResolvent_def, hsplit, add_sub_right_comm, ← Matrix.smul_vecMulVec, hinv]
  simp only [Rj, isotropicSampleResolvent_def, H, β, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, Ring.inverse_eq_inv', Matrix.smul_vecMulVec, smul_smul]
  congr 2; ring

/-- Derivative of `ζ ↦ (Θ * isotropicSampleResolvent Z ζ).trace` on `slitRight`. -/
theorem hasDerivAt_trace_mul_isotropicSampleResolvent {p n : ℕ} (Z : Matrix (Fin p) (Fin n) ℝ)
    (Θ : Matrix (Fin p) (Fin p) ℂ) {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    HasDerivAt (fun w ↦ (Θ * isotropicSampleResolvent Z w).trace)
      ((Θ * (isotropicSampleResolvent Z ζ) ^ 2).trace) ζ := by
  set H : Matrix (Fin p) (Fin p) ℂ := ofRealMat (Matrix.sampleCovariance Z)
  have hH : H.PosSemidef := posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance Z)
  let U : Matrix (Fin p) (Fin p) ℂ := hH.isHermitian.eigenvectorUnitary
  have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  let c : Fin p → ℂ := fun k ↦ (Uᴴ * Θ * U) k k
  have htr_diag : ∀ d : Fin p → ℂ, (Θ * (U * Matrix.diagonal d * Uᴴ)).trace =
      ∑ k : Fin p, c k * d k := fun d ↦ by
    calc (Θ * (U * Matrix.diagonal d * Uᴴ)).trace
        = ((Θ * U * Matrix.diagonal d) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (Θ * U * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * Θ * U) * Matrix.diagonal d).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ k : Fin p, c k * d k := by
          rw [Matrix.trace]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [c, Matrix.mul_diagonal]
  have htr_eq : ∀ w ∈ slitRight,
      (Θ * isotropicSampleResolvent Z w).trace =
        ∑ k : Fin p, c k * ((hH.isHermitian.eigenvalues k : ℂ) - w)⁻¹ := fun w hw ↦ by
    have hnot := (notMem_spectrum_and_isUnit_of_posSemidef_slitRight hH hw).1
    rw [isotropicSampleResolvent_def,
      hH.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hnot]
    simp only [Unitary.conjStarAlgAut_apply]
    exact htr_diag _
  have htr_sq : (Θ * (isotropicSampleResolvent Z ζ) ^ 2).trace =
      ∑ k : Fin p, c k * ((hH.isHermitian.eigenvalues k : ℂ) - ζ)⁻¹ ^ 2 := by
    have hnot := (notMem_spectrum_and_isUnit_of_posSemidef_slitRight hH hζ).1
    have hsq : (isotropicSampleResolvent Z ζ) ^ 2 =
        U * Matrix.diagonal (fun k : Fin p ↦ ((hH.isHermitian.eigenvalues k : ℂ) - ζ)⁻¹ ^ 2) *
          Uᴴ := by
      rw [sq, isotropicSampleResolvent_def,
        hH.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hnot]
      simp only [Unitary.conjStarAlgAut_apply]
      change (U * Matrix.diagonal (fun k ↦ ((hH.isHermitian.eigenvalues k : ℂ) - ζ)⁻¹) * Uᴴ) *
          (U * Matrix.diagonal (fun k ↦ ((hH.isHermitian.eigenvalues k : ℂ) - ζ)⁻¹) * Uᴴ) = _
      calc U * Matrix.diagonal (fun k ↦ ((hH.isHermitian.eigenvalues k : ℂ) - ζ)⁻¹) * Uᴴ *
              (U * Matrix.diagonal (fun k ↦ ((hH.isHermitian.eigenvalues k : ℂ) - ζ)⁻¹) * Uᴴ)
          = U * Matrix.diagonal (fun k ↦ ((hH.isHermitian.eigenvalues k : ℂ) - ζ)⁻¹) * (Uᴴ * U) *
              Matrix.diagonal (fun k ↦ ((hH.isHermitian.eigenvalues k : ℂ) - ζ)⁻¹) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k ↦ ((hH.isHermitian.eigenvalues k : ℂ) - ζ)⁻¹) *
              Matrix.diagonal (fun k ↦ ((hH.isHermitian.eigenvalues k : ℂ) - ζ)⁻¹)) * Uᴴ := by
            rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext k; rw [sq]
    rw [hsq]
    exact htr_diag _
  have hd_sum : HasDerivAt (fun w ↦ ∑ k : Fin p, c k * ((hH.isHermitian.eigenvalues k : ℂ) - w)⁻¹)
      (∑ k : Fin p, c k * ((hH.isHermitian.eigenvalues k : ℂ) - ζ)⁻¹ ^ 2) ζ := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hne : (hH.isHermitian.eigenvalues k : ℂ) - ζ ≠ 0 := fun h0 ↦ by
      have := slitDist_le_norm_ofReal_sub (hH.eigenvalues_nonneg k) ζ
      rw [h0, norm_zero] at this; linarith [slitDist_pos hζ]
    have h1 : HasDerivAt (fun w ↦ ((hH.isHermitian.eigenvalues k : ℂ) - w)⁻¹)
        (((hH.isHermitian.eigenvalues k : ℂ) - ζ)⁻¹ ^ 2) ζ :=
      ((hasDerivAt_id ζ).const_sub _ |>.inv hne).congr_deriv (by
        simp [inv_pow])
    exact h1.const_mul (c k)
  rw [htr_sq]
  exact hd_sum.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_slitRight.mem_nhds hζ) htr_eq)

/-- Joint continuity of `(Z, ζ) ↦ isotropicSampleResolvent Z ζ` on `Matrix × slitRight`. -/
theorem continuousOn_isotropicSampleResolvent_joint {p n : ℕ} :
    ContinuousOn (fun q : Matrix (Fin p) (Fin n) ℝ × ℂ ↦ isotropicSampleResolvent q.1 q.2)
      (Set.univ ×ˢ slitRight) := by
  let A : Matrix (Fin p) (Fin n) ℝ × ℂ → Matrix (Fin p) (Fin p) ℂ :=
    fun q ↦ ofRealMat (Matrix.sampleCovariance q.1) - q.2 • 1
  have hA_cont : Continuous A := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [A, Matrix.sub_apply, ofRealMat_apply, Matrix.sampleCovariance_apply,
      Matrix.smul_apply, smul_eq_mul, star_trivial]
    refine (Complex.continuous_ofReal.comp <| continuous_const.mul <|
      continuous_finsetSum _ fun l _ ↦ ?_).sub (continuous_snd.mul continuous_const)
    have h1 : Continuous (fun q : Matrix (Fin p) (Fin n) ℝ × ℂ ↦ q.1 i l) :=
      (continuous_apply l).comp ((continuous_apply i).comp continuous_fst)
    have h2 : Continuous (fun q : Matrix (Fin p) (Fin n) ℝ × ℂ ↦ q.1 j l) :=
      (continuous_apply l).comp ((continuous_apply j).comp continuous_fst)
    exact h1.mul h2
  have hdet_ne : ∀ q ∈ Set.univ ×ˢ slitRight, (A q).det ≠ 0 := fun q hq ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (notMem_spectrum_and_isUnit_of_posSemidef_slitRight
        (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance q.1)) hq.2).2).ne_zero
  have heq : ∀ q ∈ Set.univ ×ˢ slitRight,
      isotropicSampleResolvent q.1 q.2 = (A q).det⁻¹ • (A q).adjugate := fun q _ ↦ by
    rw [isotropicSampleResolvent_def, Matrix.inv_def, Ring.inverse_eq_inv']
  refine ContinuousOn.congr (f := fun q ↦ (A q).det⁻¹ • (A q).adjugate) ?_ heq
  have hdet_cont : Continuous (fun q ↦ (A q).det) := by
    simp only [Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ ↦ ?_
    exact continuous_const.smul <| continuous_finsetProd _ fun i _ ↦
      (continuous_apply i).comp ((continuous_apply (σ i)).comp hA_cont)
  have hadj_cont : Continuous (fun q ↦ (A q).adjugate) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ ↦ continuous_const.smul <|
      continuous_finsetProd _ fun k _ ↦ ?_
    by_cases hk : σ k = j
    · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]; exact continuous_const
    · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
      exact (continuous_apply k).comp ((continuous_apply (σ k)).comp hA_cont)
  exact (hdet_cont.continuousOn.inv₀ hdet_ne).smul hadj_cont.continuousOn

end SlitRightResolvent

/-! ### Section 3: Variance, Leave-One-Out Expansion, and Fixed-Point Stability -/

section PointwiseBoundedEquivalent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Left multiplication by `A` scales entrywise squared Frobenius norm by at most `‖A‖_op²`. -/
theorem sum_norm_sq_mul_left_le {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℂ) :
    ∑ i : Fin p, ∑ j : Fin p, ‖(A * B) i j‖ ^ 2 ≤
      (by open scoped Matrix.Norms.L2Operator in exact ‖A‖ ^ 2) *
        ∑ i : Fin p, ∑ j : Fin p, ‖B i j‖ ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  calc ∑ i : Fin p, ∑ j : Fin p, ‖(A * B) i j‖ ^ 2
      = ∑ j : Fin p, ∑ i : Fin p, ‖(A *ᵥ fun k ↦ B k j) i‖ ^ 2 := by rw [Finset.sum_comm]; rfl
    _ ≤ ∑ j : Fin p, ‖A‖ ^ 2 * ∑ k : Fin p, ‖B k j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ sum_norm_mulVec_sq_le A (fun k ↦ B k j)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

/-- Right multiplication by `B` scales entrywise squared Frobenius norm by at most `‖B‖_op²`. -/
theorem sum_norm_sq_mul_right_le {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℂ) :
    ∑ i : Fin p, ∑ j : Fin p, ‖(A * B) i j‖ ^ 2 ≤
      (∑ i : Fin p, ∑ j : Fin p, ‖A i j‖ ^ 2) *
        (by open scoped Matrix.Norms.L2Operator in exact ‖B‖ ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  have hc : ∀ M : Matrix (Fin p) (Fin p) ℂ,
      ∑ i : Fin p, ∑ j : Fin p, ‖Mᴴ i j‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p, ‖M i j‖ ^ 2 := fun M ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [Matrix.conjTranspose_apply]
  have hB : ‖Bᴴ‖ = ‖B‖ := by
    rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]; simp only [LinearEquiv.trans_apply]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint B,
      LinearMap.adjoint_toContinuousLinearMap, ContinuousLinearMap.adjoint.norm_map]
  calc ∑ i : Fin p, ∑ j : Fin p, ‖(A * B) i j‖ ^ 2
      = ∑ i : Fin p, ∑ j : Fin p, ‖(Bᴴ * Aᴴ) i j‖ ^ 2 := by rw [← Matrix.conjTranspose_mul, hc]
    _ ≤ ‖Bᴴ‖ ^ 2 * ∑ i : Fin p, ∑ j : Fin p, ‖Aᴴ i j‖ ^ 2 := sum_norm_sq_mul_left_le Bᴴ Aᴴ
    _ = (∑ i : Fin p, ∑ j : Fin p, ‖A i j‖ ^ 2) * ‖B‖ ^ 2 := by rw [hB, hc, mul_comm]

/-- Cauchy–Schwarz bound `‖(Θ * R).trace‖ ≤ √p * ‖R‖_op * ‖Θ‖_F`. -/
theorem norm_trace_mul_le_sqrt_card_mul {p : ℕ} (Θ R : Matrix (Fin p) (Fin p) ℂ) :
    ‖(Θ * R).trace‖ ≤
      Real.sqrt p * (by open scoped Matrix.Norms.L2Operator in exact ‖R‖) *
        (by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖) := by
  open scoped Matrix.Norms.L2Operator in
  set fΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖
  have hfΘ_nn : 0 ≤ fΘ := by open scoped Matrix.Norms.Frobenius in exact norm_nonneg Θ
  have htri : ‖(Θ * R).trace‖ ≤ ∑ q : Fin p × Fin p, ‖Θ q.1 q.2‖ * ‖R q.2 q.1‖ := by
    rw [Fintype.sum_prod_type (fun q : Fin p × Fin p ↦ ‖Θ q.1 q.2‖ * ‖R q.2 q.1‖), Matrix.trace]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      simpa only [Matrix.diag_apply, Matrix.mul_apply, norm_mul] using
        norm_sum_le Finset.univ (fun j : Fin p ↦ Θ i j * R j i))
  have hsq : ‖(Θ * R).trace‖ ^ 2 ≤ (Real.sqrt p * ‖R‖ * fΘ) ^ 2 := by
    calc ‖(Θ * R).trace‖ ^ 2
        ≤ (∑ q : Fin p × Fin p, ‖Θ q.1 q.2‖ ^ 2) * ∑ q : Fin p × Fin p, ‖R q.2 q.1‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
            (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
      _ ≤ fΘ ^ 2 * ((p : ℝ) * ‖R‖ ^ 2) := by
          have h1 : ∑ q : Fin p × Fin p, ‖Θ q.1 q.2‖ ^ 2 = fΘ ^ 2 := by
            open scoped Matrix.Norms.Frobenius in
            rw [Fintype.sum_prod_type (fun q : Fin p × Fin p ↦ ‖Θ q.1 q.2‖ ^ 2),
              Matrix.frobenius_norm_sq_eq_sum_normSq]; simp_rw [Complex.normSq_eq_norm_sq]
          have h2 : ∑ q : Fin p × Fin p, ‖R q.2 q.1‖ ^ 2 ≤ (p : ℝ) * ‖R‖ ^ 2 := by
            rw [Fintype.sum_prod_type (fun q : Fin p × Fin p ↦ ‖R q.2 q.1‖ ^ 2), Finset.sum_comm]
            simpa [Fintype.card_fin] using sum_norm_sq_le_card_mul_l2_opNorm_sq R
          rw [h1]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (Real.sqrt p * ‖R‖ * fΘ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Second-moment concentration bound for complex quadratic forms `w_jᴴ M w_j - tr M`
when `M` is independent of column `j` and has entrywise squared Frobenius norm `≤ C`. -/
theorem quadform_sub_trace_sq_le_of_sum_iso {p n : ℕ} {K M₄ C : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄) (j : Fin n)
    {M : Ω → Matrix (Fin p) (Fin p) ℂ} (hM_meas : AEMeasurable M P)
    (hMW : IndepFun M (fun ω (i : Fin p) ↦ W ω i j) P)
    (hM4 : 0 ≤ M₄) (hC : 0 ≤ C)
    (hsum : ∀ ω, ∑ i : Fin p, ∑ k : Fin p, ‖M ω i k‖ ^ 2 ≤ C) :
    Integrable (fun ω ↦ ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ
        (M ω *ᵥ fun i ↦ (W ω i j : ℂ)) - (M ω).trace‖ ^ 2) P ∧
      ∫ ω, ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ
          (M ω *ᵥ fun i ↦ (W ω i j : ℂ)) - (M ω).trace‖ ^ 2 ∂P ≤ 2 * M₄ * C := by
  open scoped Matrix.Norms.Frobenius in
  let Xj : Fin p → Ω → ℂ := fun i ω ↦ (W ω i j : ℂ)
  have hX_mem : ∀ i, MemLp (Xj i) 4 P := fun i ↦ MemLp.of_bound
    (Complex.continuous_ofReal.measurable.comp_aemeasurable
      (hW.1.aemeasurable_entry i j)).aestronglyMeasurable K
    (.of_forall fun ω ↦ by simpa [Xj, Complex.norm_real, Real.norm_eq_abs] using hW.2 ω i j)
  have hX_mean : ∀ i, ∫ ω, Xj i ω ∂P = 0 := fun i ↦ by
    have hint : Integrable (fun ω ↦ W ω i j) P := Integrable.of_bound
      (hW.1.aemeasurable_entry i j).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hW.2 ω i j)
    simpa [Xj, hW.1.integral_entry i j] using Complex.ofRealCLM.integral_comp_comm hint
  have hX_var : ∀ i, ∫ ω, ‖Xj i ω‖ ^ 2 ∂P = 1 := fun i ↦ by
    simpa [Xj, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hW.1.integral_sq_entry i j
  have hX_m4 : ∀ i, ∫ ω, ‖Xj i ω‖ ^ 4 ∂P ≤ M₄ := fun i ↦ by
    have hp4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x ↦ by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    simpa [Xj, Complex.norm_real, Real.norm_eq_abs, hp4] using hW.1.integral_pow_four_entry_le i j
  have hMX : IndepFun M (fun ω i ↦ Xj i ω) P := hMW.comp measurable_id
    (measurable_pi_iff.2 fun i ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i))
  have hfrob : ∀ᵐ ω ∂P, ‖M ω‖ ^ 2 ≤ C := .of_forall fun ω ↦ by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp_rw [Complex.normSq_eq_norm_sq]; exact hsum ω
  simpa using And.intro
    (integrable_norm_star_dotProduct_mulVec_sub_trace_sq_of_indepFun hM_meas hMX
      (iIndepFun_col_complex hW.1 j) hX_mem hX_mean hX_var hX_m4 hM4 hC hfrob)
    (integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun hM_meas hMX
      (iIndepFun_col_complex hW.1 j) hX_mem hX_mean hX_var hX_m4 hM4 hC hfrob)

/-- Measurability of `Z ↦ isotropicSampleResolvent Z ζ`. -/
theorem measurable_isotropicSampleResolvent {p n : ℕ} (ζ : ℂ) :
    Measurable (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ isotropicSampleResolvent Z ζ) := by
  simp_rw [isotropicSampleResolvent_eq_anisotropicResolvent]
  exact measurable_anisotropicResolvent 1 ζ

private theorem measurable_matrix_mul {p : ℕ} :
    Measurable (fun q : Matrix (Fin p) (Fin p) ℂ × Matrix (Fin p) (Fin p) ℂ ↦ q.1 * q.2) :=
  Measurable.of_eval_matrix _ fun i k ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun _ _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)

private theorem measurable_matrix_trace {p : ℕ} :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.trace) :=
  Finset.measurable_fun_sum _ fun _ _ ↦ Matrix.measurable_apply

/-- Integrability of `ω ↦ (Θ * isotropicSampleResolvent (W ω) ζ).trace` on `slitRight`. -/
theorem integrable_trace_mul_isotropicSampleResolvent {p n : ℕ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : AEMeasurable W P)
    (Θ : Matrix (Fin p) (Fin p) ℂ) {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    Integrable (fun ω ↦ (Θ * isotropicSampleResolvent (W ω) ζ).trace) P := by
  open scoped Matrix.Norms.L2Operator in
  have hm : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
      (Θ * isotropicSampleResolvent M ζ).trace) :=
    measurable_matrix_trace.comp
      (measurable_matrix_mul.comp (measurable_const.prodMk (measurable_isotropicSampleResolvent ζ)))
  refine Integrable.of_bound (hm.comp_aemeasurable hW).aestronglyMeasurable
    ((p : ℝ) * (‖Θ‖ * (slitDist ζ)⁻¹)) (.of_forall fun ω ↦ ?_)
  have hR := l2_opNorm_inv_sub_smul_one_le_of_posSemidef_slitRight
    (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance (W ω))) hζ
  have htr := Matrix.norm_trace_le_card_mul_l2_opNorm (Θ * isotropicSampleResolvent (W ω) ζ)
  simp only [Fintype.card_fin] at htr
  exact htr.trans (mul_le_mul_of_nonneg_left
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg Θ)))
    (Nat.cast_nonneg p))

/-- Sharp `O(‖Θ‖_F² / n)` complex Efron–Stein variance bound for `tr(Θ R(ζ))` on all of
`slitRight`. -/
theorem isotropic_variance_bound {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (Θ : Matrix (Fin p) (Fin p) ℂ) {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    ∫ ω, ‖(Θ * isotropicSampleResolvent (W ω) ζ).trace -
        ∫ ω', (Θ * isotropicSampleResolvent (W ω') ζ).trace ∂P‖ ^ 2 ∂P ≤
      (4 * M₄ * (betaBound ζ) ^ 2 / ((n : ℝ) * (slitDist ζ) ^ 4)) *
        (1 + (betaBound ζ) ^ 2 * ((p : ℝ) / (n : ℝ)) ^ 2 / (slitDist ζ) ^ 2) *
        (by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖ ^ 2) := by
  by_cases hp : p = 0
  · subst hp
    open scoped Matrix.Norms.Frobenius in
    have hΘ0 : ‖Θ‖ = 0 := sq_eq_zero_iff.mp (by rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp)
    simp [Matrix.trace_eq_zero_of_isEmpty, hΘ0]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : 0 < slitDist ζ := slitDist_pos hζ
  have hM4 : 0 ≤ M₄ := (integral_nonneg fun _ ↦ by positivity).trans
    (hW.1.integral_pow_four_entry_le ⟨0, Nat.pos_of_ne_zero hp⟩ ⟨0, hn⟩)
  set d := slitDist ζ; set B := betaBound ζ
  have hB_nn : 0 ≤ B := zero_le_one.trans (one_le_betaBound hζ)
  set frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖
  have hfrobΘ_sq : ∑ i : Fin p, ∑ k : Fin p, ‖Θ i k‖ ^ 2 = frobΘ ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp_rw [Complex.normSq_eq_norm_sq]
  let Xcol : Fin n → Ω → Fin p → ℝ := fun j ω i ↦ W ω i j
  have hX_meas : ∀ j, AEMeasurable (Xcol j) P := fun j ↦
    aemeasurable_pi_iff.2 fun i ↦ hW.1.aemeasurable_entry i j
  let f : (Fin n → Fin p → ℝ) → ℂ := fun X ↦ (Θ * isotropicSampleResolvent (ofCols X) ζ).trace
  let g : Fin n → (Fin n → Fin p → ℝ) → ℂ := fun j X ↦
    let Rj := isotropicSampleResolvent (zeroColP (ofCols X) j) ζ
    (Θ * Rj).trace - ((n : ℂ)⁻¹) * (1 + ((n : ℂ)⁻¹) * Rj.trace)⁻¹ * (Rj * Θ * Rj).trace
  have hR_m : Measurable (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ isotropicSampleResolvent Z ζ) :=
    measurable_isotropicSampleResolvent ζ
  have hf_m : Measurable f := measurable_matrix_trace.comp
    (measurable_matrix_mul.comp (measurable_const.prodMk (hR_m.comp measurable_ofCols)))
  have hRj_m : ∀ j, Measurable (fun X : Fin n → Fin p → ℝ ↦
      isotropicSampleResolvent (zeroColP (ofCols X) j) ζ) := fun j ↦
    hR_m.comp ((measurable_zeroCol j).comp measurable_ofCols)
  have hg_m : ∀ j, Measurable (g j) := fun j ↦
    (measurable_matrix_trace.comp (measurable_matrix_mul.comp
      (measurable_const.prodMk (hRj_m j)))).sub
      ((measurable_const.mul (measurable_inv.comp (measurable_const.add
        (measurable_const.mul (measurable_matrix_trace.comp (hRj_m j)))))).mul
        (measurable_matrix_trace.comp (measurable_matrix_mul.comp
          ((measurable_matrix_mul.comp ((hRj_m j).prodMk measurable_const)).prodMk (hRj_m j)))))
  have hofCols : ∀ ω, ofCols (fun j ↦ Xcol j ω) = W ω := fun ω ↦ by ext i j; rfl
  have hβ0_spec : ∀ (Z : Matrix (Fin p) (Fin n) ℝ) (j : Fin n),
      let Rj := isotropicSampleResolvent (zeroColP Z j) ζ
      1 + ((n : ℂ)⁻¹) * Rj.trace ≠ 0 ∧ ‖(1 + ((n : ℂ)⁻¹) * Rj.trace)⁻¹‖ ≤ B := fun Z j ↦ by
    intro Rj
    have hq : IsPSDResQuad ζ (((n : ℂ)⁻¹) * Rj.trace) := by
      rw [show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by simp]
      exact isPSDResQuad_ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n))
        (isPSDResQuad_trace_inv_sub
          (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance _)) hζ)
    exact ⟨(isPSDResQuad_inv_one_add_spec hζ hq).1, (isPSDResQuad_inv_one_add_spec hζ hq).2.1⟩
  have htr_op : ∀ (Z : Matrix (Fin p) (Fin n) ℝ),
      ‖(Θ * isotropicSampleResolvent Z ζ).trace‖ ≤
        (p : ℝ) * ((by open scoped Matrix.Norms.L2Operator in exact ‖Θ‖) * d⁻¹) := fun Z ↦ by
    open scoped Matrix.Norms.L2Operator in
    have hR := l2_opNorm_inv_sub_smul_one_le_of_posSemidef_slitRight
      (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance Z)) hζ
    have htr := Matrix.norm_trace_le_card_mul_l2_opNorm (Θ * isotropicSampleResolvent Z ζ)
    simp only [Fintype.card_fin] at htr
    exact htr.trans (mul_le_mul_of_nonneg_left
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg Θ)))
      (Nat.cast_nonneg p))
  have hf_L2 : MemLp (fun ω ↦ f (fun j ↦ Xcol j ω)) 2 P :=
    MemLp.of_bound (hf_m.comp_aemeasurable (aemeasurable_pi_iff.2 hX_meas)).aestronglyMeasurable _
      (.of_forall fun ω ↦ by simpa only [f, hofCols] using htr_op (W ω))
  have hg_L2 : ∀ j, MemLp (fun ω ↦ g j (fun k ↦ Xcol k ω)) 2 P := fun j ↦ by
    open scoped Matrix.Norms.L2Operator in
    refine MemLp.of_bound
      ((hg_m j).comp_aemeasurable (aemeasurable_pi_iff.2 hX_meas)).aestronglyMeasurable
      ((p : ℝ) * (‖Θ‖ * d⁻¹) + (n : ℝ)⁻¹ * B * ((p : ℝ) * (d⁻¹ * ‖Θ‖ * d⁻¹)))
      (.of_forall fun ω ↦ ?_)
    set Rj := isotropicSampleResolvent (zeroColP (W ω) j) ζ
    have hRj : ‖Rj‖ ≤ d⁻¹ := l2_opNorm_inv_sub_smul_one_le_of_posSemidef_slitRight
      (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance _)) hζ
    have h2 : ‖(Rj * Θ * Rj).trace‖ ≤ (p : ℝ) * (d⁻¹ * ‖Θ‖ * d⁻¹) := by
      have hop : ‖Rj * Θ * Rj‖ ≤ d⁻¹ * ‖Θ‖ * d⁻¹ :=
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans (by gcongr)
      have htr := Matrix.norm_trace_le_card_mul_l2_opNorm (Rj * Θ * Rj)
      simp only [Fintype.card_fin] at htr
      exact htr.trans (mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg p))
    change ‖(Θ * isotropicSampleResolvent (zeroColP (ofCols (fun k ↦ Xcol k ω)) j) ζ).trace -
      _‖ ≤ _
    simp only [hofCols]
    refine (norm_sub_le _ _).trans (add_le_add (htr_op _) ?_)
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hβ0_spec (W ω) j).2 (by positivity)) h2
      (norm_nonneg _) (by positivity)
  have hes := integral_norm_sub_integral_sq_le_efronStein hX_meas (iIndepFun_cols hW.1) hf_m hf_L2
    hg_m (fun j X y ↦ by simp only [g, zeroCol_ofCols_update]) hg_L2
  simp_rw [show ∀ ω, f (fun k ↦ Xcol k ω) = (Θ * isotropicSampleResolvent (W ω) ζ).trace from
    fun ω ↦ by simp only [f, hofCols]] at hes
  have hsum_eq : ∑ _j : Fin n, (4 * M₄ * B ^ 2 / ((n : ℝ) ^ 2 * d ^ 4)) *
      (1 + B ^ 2 * ((p : ℝ) / (n : ℝ)) ^ 2 / d ^ 2) * frobΘ ^ 2 =
      (4 * M₄ * B ^ 2 / ((n : ℝ) * d ^ 4)) *
        (1 + B ^ 2 * ((p : ℝ) / (n : ℝ)) ^ 2 / d ^ 2) * frobΘ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne', hd_pos.ne']
  refine hes.trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq hsum_eq)
  let Rj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ isotropicSampleResolvent (zeroColP (W ω) j) ζ
  let Aj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ Rj ω * Θ * Rj ω
  have hAj_fn : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
      isotropicSampleResolvent M ζ * Θ * isotropicSampleResolvent M ζ) :=
    measurable_matrix_mul.comp
      ((measurable_matrix_mul.comp (hR_m.prodMk measurable_const)).prodMk hR_m)
  have hRj_op : ∀ ω, (by open scoped Matrix.Norms.L2Operator in exact ‖Rj ω‖) ≤ d⁻¹ := fun ω ↦
    l2_opNorm_inv_sub_smul_one_le_of_posSemidef_slitRight
      (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance (zeroColP (W ω) j))) hζ
  obtain ⟨hqA_int, hqA_bd⟩ := quadform_sub_trace_sq_le_of_sum_iso (M := Aj) (C := frobΘ ^ 2 / d ^ 4)
    hW j (hAj_fn.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable))
    ((indepFun_zeroCol_col hW.1 j).comp hAj_fn measurable_id) hM4 (by positivity) fun ω ↦ by
      open scoped Matrix.Norms.L2Operator in
      have hR := hRj_op ω
      calc ∑ i : Fin p, ∑ k : Fin p, ‖(Rj ω * Θ * Rj ω) i k‖ ^ 2
          ≤ (‖Rj ω‖ ^ 2 * ∑ i : Fin p, ∑ k : Fin p, ‖Θ i k‖ ^ 2) * ‖Rj ω‖ ^ 2 :=
            (sum_norm_sq_mul_right_le _ _).trans
              (mul_le_mul_of_nonneg_right (sum_norm_sq_mul_left_le _ _) (sq_nonneg _))
        _ ≤ ((d⁻¹) ^ 2 * frobΘ ^ 2) * (d⁻¹) ^ 2 := by rw [hfrobΘ_sq]; gcongr
        _ = frobΘ ^ 2 / d ^ 4 := by field_simp [hd_pos.ne']
  obtain ⟨hqR_int, hqR_bd⟩ := quadform_sub_trace_sq_le_of_sum_iso (M := Rj) (C := (p : ℝ) / d ^ 2)
    hW j (hR_m.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable))
    ((indepFun_zeroCol_col hW.1 j).comp hR_m measurable_id) hM4 (by positivity) fun ω ↦ by
      open scoped Matrix.Norms.L2Operator in
      have hR := hRj_op ω
      have h1 := sum_norm_sq_le_card_mul_l2_opNorm_sq (Rj ω)
      simp only [Fintype.card_fin] at h1
      calc ∑ i : Fin p, ∑ k : Fin p, ‖Rj ω i k‖ ^ 2
          ≤ (p : ℝ) * ‖Rj ω‖ ^ 2 := h1
        _ ≤ (p : ℝ) * (d⁻¹) ^ 2 := by gcongr
        _ = (p : ℝ) / d ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  have hlhs_int : Integrable (fun ω ↦
      ‖(Θ * isotropicSampleResolvent (W ω) ζ).trace - g j (fun k ↦ Xcol k ω)‖ ^ 2) P :=
    have hdL2 : MemLp (fun ω ↦ (Θ * isotropicSampleResolvent (W ω) ζ).trace -
        g j (fun k ↦ Xcol k ω)) 2 P :=
      (hf_L2.sub (hg_L2 j)).ae_eq (.of_forall fun ω ↦ by simp only [Pi.sub_apply, f, hofCols])
    (memLp_two_iff_integrable_sq_norm hdL2.aestronglyMeasurable).1 hdL2
  have hpt : ∀ ω, ‖(Θ * isotropicSampleResolvent (W ω) ζ).trace - g j (fun k ↦ Xcol k ω)‖ ^ 2 ≤
      2 * (n : ℝ)⁻¹ ^ 2 * B ^ 2 *
        ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Aj ω *ᵥ fun i ↦ (W ω i j : ℂ)) - (Aj ω).trace‖ ^ 2 +
      2 * (n : ℝ)⁻¹ ^ 4 * B ^ 4 * ((p : ℝ) * frobΘ ^ 2 / d ^ 4) *
        ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Rj ω *ᵥ fun i ↦ (W ω i j : ℂ)) - (Rj ω).trace‖ ^ 2 := by
    intro ω
    set w : Fin p → ℂ := fun i ↦ (W ω i j : ℂ)
    obtain ⟨hden, hβ_bd, hupd⟩ := isotropicSampleResolvent_eq_leaveOneOut_sub (W ω) j hζ
    set β := (1 + ((n : ℂ)⁻¹) * (star w ⬝ᵥ (Rj ω *ᵥ w)))⁻¹
    set β0 := (1 + ((n : ℂ)⁻¹) * (Rj ω).trace)⁻¹
    obtain ⟨hden0, hβ0_bd⟩ := hβ0_spec (W ω) j
    have htr_diff : (Θ * isotropicSampleResolvent (W ω) ζ).trace - (Θ * Rj ω).trace =
        -((n : ℂ)⁻¹) * β * (star w ⬝ᵥ (Aj ω *ᵥ w)) := by
      rw [hupd, Matrix.mul_sub, Matrix.trace_sub, sub_sub_cancel_left, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
        dotProduct_comm (Θ *ᵥ (Rj ω *ᵥ w)) (star w ᵥ* Rj ω), ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, smul_eq_mul]
      simp only [Aj, Matrix.mul_assoc]; ring
    have hβ_diff : β - β0 = -β * β0 * (((n : ℂ)⁻¹) * (star w ⬝ᵥ (Rj ω *ᵥ w) - (Rj ω).trace)) :=
      mul_right_cancel₀ (mul_ne_zero hden hden0) (by
        have h1 : β * (1 + ((n : ℂ)⁻¹) * (star w ⬝ᵥ (Rj ω *ᵥ w))) = 1 := inv_mul_cancel₀ hden
        have h2 : β0 * (1 + ((n : ℂ)⁻¹) * (Rj ω).trace) = 1 := inv_mul_cancel₀ hden0
        linear_combination ((1 + ((n : ℂ)⁻¹) * (Rj ω).trace) + β0 * (((n : ℂ)⁻¹) *
          (star w ⬝ᵥ (Rj ω *ᵥ w) - (Rj ω).trace)) * (1 + ((n : ℂ)⁻¹) * (Rj ω).trace)) * h1 -
          ((1 + ((n : ℂ)⁻¹) * (star w ⬝ᵥ (Rj ω *ᵥ w))) -
          (((n : ℂ)⁻¹) * (star w ⬝ᵥ (Rj ω *ᵥ w) - (Rj ω).trace))) * h2)
    have hdiff_eq : (Θ * isotropicSampleResolvent (W ω) ζ).trace - g j (fun k ↦ Xcol k ω) =
        -((n : ℂ)⁻¹) * β * (star w ⬝ᵥ (Aj ω *ᵥ w) - (Aj ω).trace) +
        ((n : ℂ)⁻¹) ^ 2 * β * β0 * (Aj ω).trace * (star w ⬝ᵥ (Rj ω *ᵥ w) - (Rj ω).trace) := by
      simp only [g, hofCols]
      linear_combination htr_diff - ((n : ℂ)⁻¹) * (Aj ω).trace * hβ_diff
    have htrA_sq : ‖(Aj ω).trace‖ ^ 2 ≤ (p : ℝ) * frobΘ ^ 2 / d ^ 4 := by
      open scoped Matrix.Norms.L2Operator in
      have htr_eq : (Aj ω).trace = (Θ * (Rj ω * Rj ω)).trace := by
        simp only [Aj]; rw [Matrix.trace_mul_comm (Rj ω * Θ) (Rj ω), ← Matrix.mul_assoc,
          Matrix.trace_mul_comm (Rj ω * Rj ω) Θ]
      have hop : ‖Rj ω * Rj ω‖ ≤ d⁻¹ * d⁻¹ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul (hRj_op ω) (hRj_op ω) (norm_nonneg _) (by positivity))
      have h1 : ‖(Aj ω).trace‖ ≤ Real.sqrt p * (d⁻¹ * d⁻¹) * frobΘ := htr_eq ▸
        (norm_trace_mul_le_sqrt_card_mul Θ (Rj ω * Rj ω)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _))
            (by open scoped Matrix.Norms.Frobenius in exact norm_nonneg Θ))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; field_simp [hd_pos.ne'])
    have h2sq : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
        (by nlinarith [sq_nonneg (‖a‖ - ‖b‖)])
    rw [hdiff_eq]
    refine (h2sq _ _).trans (add_le_add ?_ ?_)
    · simp only [norm_mul, norm_neg, norm_inv, Complex.norm_natCast, mul_pow]
      have : ‖β‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ_bd 2
      calc 2 * ((n : ℝ)⁻¹ ^ 2 * ‖β‖ ^ 2 * ‖star w ⬝ᵥ (Aj ω *ᵥ w) - (Aj ω).trace‖ ^ 2)
          ≤ 2 * ((n : ℝ)⁻¹ ^ 2 * B ^ 2 * ‖star w ⬝ᵥ (Aj ω *ᵥ w) - (Aj ω).trace‖ ^ 2) := by gcongr
        _ = _ := by ring
    · simp only [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, mul_pow]
      have : ‖β‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ_bd 2
      have : ‖β0‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ0_bd 2
      have h4 : ((n : ℝ)⁻¹ ^ 2) ^ 2 = (n : ℝ)⁻¹ ^ 4 := by ring
      rw [h4]
      calc 2 * ((n : ℝ)⁻¹ ^ 4 * ‖β‖ ^ 2 * ‖β0‖ ^ 2 * ‖(Aj ω).trace‖ ^ 2 *
              ‖star w ⬝ᵥ (Rj ω *ᵥ w) - (Rj ω).trace‖ ^ 2)
          ≤ 2 * ((n : ℝ)⁻¹ ^ 4 * B ^ 2 * B ^ 2 * ((p : ℝ) * frobΘ ^ 2 / d ^ 4) *
              ‖star w ⬝ᵥ (Rj ω *ᵥ w) - (Rj ω).trace‖ ^ 2) := by gcongr
        _ = _ := by ring
  calc ∫ ω, ‖(Θ * isotropicSampleResolvent (W ω) ζ).trace - g j (fun k ↦ Xcol k ω)‖ ^ 2 ∂P
      ≤ ∫ ω, (2 * (n : ℝ)⁻¹ ^ 2 * B ^ 2 *
            ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Aj ω *ᵥ fun i ↦ (W ω i j : ℂ)) - (Aj ω).trace‖ ^ 2 +
          2 * (n : ℝ)⁻¹ ^ 4 * B ^ 4 * ((p : ℝ) * frobΘ ^ 2 / d ^ 4) *
            ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Rj ω *ᵥ fun i ↦ (W ω i j : ℂ)) - (Rj ω).trace‖ ^ 2)
          ∂P := integral_mono hlhs_int ((hqA_int.const_mul _).add (hqR_int.const_mul _)) hpt
    _ = 2 * (n : ℝ)⁻¹ ^ 2 * B ^ 2 *
          (∫ ω, ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Aj ω *ᵥ fun i ↦ (W ω i j : ℂ)) -
            (Aj ω).trace‖ ^ 2 ∂P) +
        2 * (n : ℝ)⁻¹ ^ 4 * B ^ 4 * ((p : ℝ) * frobΘ ^ 2 / d ^ 4) *
          (∫ ω, ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Rj ω *ᵥ fun i ↦ (W ω i j : ℂ)) -
            (Rj ω).trace‖ ^ 2 ∂P) := by
        rw [integral_add (hqA_int.const_mul _) (hqR_int.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (n : ℝ)⁻¹ ^ 2 * B ^ 2 * (2 * M₄ * (frobΘ ^ 2 / d ^ 4)) +
        2 * (n : ℝ)⁻¹ ^ 4 * B ^ 4 * ((p : ℝ) * frobΘ ^ 2 / d ^ 4) *
          (2 * M₄ * ((p : ℝ) / d ^ 2)) := by
        gcongr
    _ = _ := by field_simp [hn_pos.ne', hd_pos.ne']; ring

/-- Leave-one-out rank-one sum expansion for `S * R(ζ)` on `slitRight`. -/
theorem sampleCovariance_mul_isotropicSampleResolvent_eq_sum {p n : ℕ}
    (Z : Matrix (Fin p) (Fin n) ℝ) {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    ofRealMat (Matrix.sampleCovariance Z) * isotropicSampleResolvent Z ζ =
      ((n : ℂ)⁻¹) • ∑ j : Fin n,
        let w : Fin p → ℂ := fun i ↦ (Z i j : ℂ)
        let Rj := isotropicSampleResolvent (zeroColP Z j) ζ
        (1 + ((n : ℂ)⁻¹) * (star w ⬝ᵥ (Rj *ᵥ w)))⁻¹ • Matrix.vecMulVec w (star w ᵥ* Rj) := by
  have hS : ofRealMat (Matrix.sampleCovariance Z) =
      ((n : ℂ)⁻¹) • ∑ j : Fin n,
        Matrix.vecMulVec (fun i ↦ (Z i j : ℂ)) (star (fun i ↦ (Z i j : ℂ))) := by
    have h1 := anisotropicSampleCovariance_eq_sum_vecMulVec (1 : Matrix (Fin p) (Fin p) ℝ) Z
    simp only [Matrix.anisotropicSampleCovariance_def, CFC.sqrt_one, Matrix.one_mul,
      Matrix.mul_one, anisotropicColVecReal_def, Matrix.one_mulVec] at h1
    ext i k
    rw [ofRealMat_apply, h1]
    simp [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      RCLike.star_def, smul_eq_mul]
  rw [hS, Matrix.smul_mul, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  set w : Fin p → ℂ := fun i ↦ (Z i j : ℂ)
  set Rj := isotropicSampleResolvent (zeroColP Z j) ζ
  set β := (1 + ((n : ℂ)⁻¹) * (star w ⬝ᵥ (Rj *ᵥ w)))⁻¹
  obtain ⟨hden, _, hupd⟩ := isotropicSampleResolvent_eq_leaveOneOut_sub Z j hζ
  have hβ1 : β * (1 + ((n : ℂ)⁻¹) * (star w ⬝ᵥ (Rj *ᵥ w))) = 1 := inv_mul_cancel₀ hden
  rw [hupd, Matrix.mul_sub, Matrix.mul_smul]
  ext a b
  have h1 : (Matrix.vecMulVec w (star w) * Rj) a b = w a * (star w ᵥ* Rj) b := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have h2 : (Matrix.vecMulVec w (star w) * Matrix.vecMulVec (Rj *ᵥ w) (star w ᵥ* Rj)) a b =
      (star w ⬝ᵥ (Rj *ᵥ w)) * (w a * (star w ᵥ* Rj) b) := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  change (Matrix.vecMulVec w (star w) * Rj) a b -
      ((n : ℂ)⁻¹ * β) * (Matrix.vecMulVec w (star w) *
        Matrix.vecMulVec (Rj *ᵥ w) (star w ᵥ* Rj)) a b =
    β * (w a * (star w ᵥ* Rj) b)
  rw [h1, h2]
  linear_combination -(w a * (star w ᵥ* Rj) b) * hβ1

/-- Exact algebraic fixed-point stability on `slitRight`: if `γ` satisfies `IsPSDResQuad ζ γ`,
`b = (1 + γ)⁻¹`, `d₀ = (b - ζ)⁻¹`, and `ε = γ - κ * d₀`, then
`‖d₀ - isotropicDetScalar κ ζ‖ ≤ ‖ζ‖ * ‖1 + γ‖ * (slitDist ζ)⁻² * ‖ε‖`. -/
theorem isotropic_fixed_point_stability {κ : ℝ} (hκ : 0 < κ) {ζ γ : ℂ}
    (hζ : ζ ∈ slitRight) (hγ : IsPSDResQuad ζ γ) :
    let bn := (1 + γ)⁻¹
    let dn := (bn - ζ)⁻¹
    ‖dn - isotropicDetScalar κ ζ‖ ≤
      ‖ζ‖ * ‖1 + γ‖ * (slitDist ζ)⁻¹ ^ 2 * ‖γ - (κ : ℂ) * dn‖ := by
  intro bn dn
  have hd_pos : 0 < slitDist ζ := slitDist_pos hζ
  have hz0 : ζ ≠ 0 := ne_zero_of_mem_slitRight hζ
  obtain ⟨h1γ, _, hbn_sub⟩ := isPSDResQuad_inv_one_add_spec hζ hγ
  have hbn_ne : bn - ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hbn_sub; linarith
  set v := companionMPStieltjes κ ζ; set D := isotropicDetScalar κ ζ
  obtain ⟨hv_quad, hD_bd⟩ := isPSDResQuad_companionMPStieltjes hκ hζ
  have hzv_ne : -ζ * v - ζ ≠ 0 := neg_mul_companionMPStieltjes_sub_ne_zero hκ hζ
  have hq : ζ * v ^ 2 + (1 - (κ : ℂ) + ζ) * v + 1 = 0 := companionMPStieltjes_quad_eq hκ hζ
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0] at hq; norm_num at hq
  set w : ℂ := -(ζ * (1 + γ))⁻¹
  have hden_lb : slitDist ζ / ‖ζ * (1 + γ)‖ ^ 2 ≤ ‖w - (ζ * v)⁻¹‖ :=
    slitDist_div_le_norm_sub_inv_mul hζ hγ hv_quad
  have hden_ne : w - (ζ * v)⁻¹ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hden_lb
    have := div_pos hd_pos (sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hz0 h1γ)))
    linarith
  have hid : (dn - D) * (w - (ζ * v)⁻¹) = w * D * (γ - (κ : ℂ) * dn) := by
    have hw1 : w * (ζ * (1 + γ)) = -1 := by
      simp only [w, neg_mul]; rw [inv_mul_cancel₀ (mul_ne_zero hz0 h1γ)]
    have hdn1 : dn * (bn - ζ) = 1 := inv_mul_cancel₀ hbn_ne
    have hbn1 : bn * (1 + γ) = 1 := inv_mul_cancel₀ h1γ
    have hD1 : D * (-ζ * v - ζ) = 1 := inv_mul_cancel₀ hzv_ne
    have hzv1 : (ζ * v)⁻¹ * (ζ * v) = 1 := inv_mul_cancel₀ (mul_ne_zero hz0 hv_ne)
    have hdn_w : dn * (-ζ * (1 + w)) = 1 := by
      have : -ζ * (1 + w) = bn - ζ := mul_right_cancel₀ h1γ (by linear_combination -hbn1 - hw1)
      rw [this]; exact hdn1
    have hκD : (κ : ℂ) * D = -(ζ * v)⁻¹ - 1 := mul_right_cancel₀
      (mul_ne_zero hzv_ne (mul_ne_zero hz0 hv_ne)) (by
        linear_combination (κ : ℂ) * (ζ * v) * hD1 + (-ζ * v - ζ) * hzv1 - ζ * hq)
    have hzw_ne : ζ * w ≠ 0 := mul_ne_zero hz0 (by
      simp only [w]; exact neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hz0 h1γ)))
    have hγ_w : γ = -(ζ * w)⁻¹ - 1 := mul_right_cancel₀ hzw_ne (by
      rw [sub_mul, neg_mul, inv_mul_cancel₀ hzw_ne, one_mul]; linear_combination hw1)
    have hz1 : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ hz0
    have hw_dn : w * dn = -ζ⁻¹ - dn := mul_right_cancel₀ hz0 (by
      linear_combination -hdn_w + hz1)
    have hv_D : D * (ζ * v)⁻¹ = -ζ⁻¹ * (ζ * v)⁻¹ - ζ⁻¹ * D := mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero hz0 hv_ne) hzv_ne) (by
        have h1 : D * (ζ * v)⁻¹ * (ζ * v * (-ζ * v - ζ)) = D * (-ζ * v - ζ) := by
          linear_combination D * (-ζ * v - ζ) * hzv1
        have h2 : (-ζ⁻¹ * (ζ * v)⁻¹ - ζ⁻¹ * D) * (ζ * v * (-ζ * v - ζ)) =
            v * (ζ⁻¹ * ζ) + ζ⁻¹ * ζ - (ζ⁻¹ * ζ) * v * (D * (-ζ * v - ζ)) := by
          linear_combination -(ζ⁻¹ * (-ζ * v - ζ)) * hzv1
        rw [h1, h2, hD1, hz1]; ring)
    have hww : w * (ζ * w)⁻¹ = ζ⁻¹ := mul_right_cancel₀ hzw_ne (by
      rw [mul_assoc, inv_mul_cancel₀ hzw_ne, mul_one, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul])
    symm
    rw [hγ_w, show w * D * (-(ζ * w)⁻¹ - 1 - (κ : ℂ) * dn) =
      -(w * (ζ * w)⁻¹) * D - w * D - w * dn * ((κ : ℂ) * D) by ring, hκD, hww]
    linear_combination (ζ * v)⁻¹ * hw_dn - hv_D
  have hnorm_eq : ‖dn - D‖ = ‖w‖ * ‖D‖ * ‖γ - (κ : ℂ) * dn‖ / ‖w - (ζ * v)⁻¹‖ := by
    rw [eq_div_iff (norm_ne_zero_iff.mpr hden_ne), ← norm_mul, hid, norm_mul, norm_mul]
  have hw_c : ‖w‖ * ‖ζ * (1 + γ)‖ ^ 2 = ‖ζ‖ * ‖1 + γ‖ := by
    have hne : ‖ζ * (1 + γ)‖ ≠ 0 := norm_ne_zero_iff.mpr (mul_ne_zero hz0 h1γ)
    rw [show ‖w‖ = ‖ζ * (1 + γ)‖⁻¹ by simp [w], sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
      norm_mul]
  rw [hnorm_eq]
  calc ‖w‖ * ‖D‖ * ‖γ - (κ : ℂ) * dn‖ / ‖w - (ζ * v)⁻¹‖
      ≤ ‖w‖ * ‖D‖ * ‖γ - (κ : ℂ) * dn‖ / (slitDist ζ / ‖ζ * (1 + γ)‖ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity)
          (div_pos hd_pos (sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hz0 h1γ)))) hden_lb
    _ = (‖w‖ * ‖ζ * (1 + γ)‖ ^ 2) * ‖D‖ * (slitDist ζ)⁻¹ * ‖γ - (κ : ℂ) * dn‖ := by
        rw [div_div_eq_mul_div, div_eq_mul_inv]; ring
    _ ≤ (‖ζ‖ * ‖1 + γ‖) * (slitDist ζ)⁻¹ * (slitDist ζ)⁻¹ * ‖γ - (κ : ℂ) * dn‖ := by
        rw [hw_c]; gcongr
    _ = _ := by ring

end PointwiseBoundedEquivalent

end ProbabilityTheory
