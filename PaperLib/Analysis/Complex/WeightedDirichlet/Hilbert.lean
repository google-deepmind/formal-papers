/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedDirichlet.Spaces

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Hilbert Space Structure on Normalized Weighted Dirichlet Spaces

Constructs the Hilbert space structure on `Complex.ZeroWeightedDirichletSpace μ m`
($\widehat{\mathcal{H}}_{\mu, m}(\mathbb{D})$) for nonzero finite positive Borel measures `μ` on
`Metric.sphere (0 : ℂ) 1` and integer order `1 ≤ m` (`[NeZero m]`), establishes interior
pointwise derivative bounds up to order `m`, proves Hilbert completeness via locally uniform
convergence and Fatou's lemma, builds continuous evaluation and Taylor coefficient functionals,
constructs monomials and their `Complex.unitCircleMeasure` orthogonality and Parseval completeness,
constructs bounded finite-rank Taylor partial sum operators, and characterizes the polynomial kernel
and direct-sum splitting of `Complex.WeightedDirichletSpace μ m`.

## Main declarations

* `Complex.instIsProbabilityMeasureUnitCircleMeasure`, `Complex.unitCircleMeasure_sphere_eq_one`,
  `Complex.unitCircleMeasure_real_sphere_eq_one`, `Complex.instFactPosUnitCircleMeasure`,
  `Complex.fact_pos_dirac_sphere`, `Complex.fact_pos_add_left`, `Complex.fact_pos_add_right`,
  `Complex.fact_pos_smul`, `Complex.fact_pos_finset_sum`, `Complex.fact_pos_finset_sum_dirac`.
* `Complex.ZeroWeightedDirichletSpace.innerProductCore`,
  `Complex.ZeroWeightedDirichletSpace.instNormedAddCommGroup`,
  `Complex.ZeroWeightedDirichletSpace.instInnerProductSpace`,
  `Complex.ZeroWeightedDirichletSpace.inner_eq_weightedDirichletSemiInner`,
  `Complex.ZeroWeightedDirichletSpace.norm_sq_eq_weightedDirichletIntegral`,
  `Complex.ZeroWeightedDirichletSpace.norm_eq_sqrt_weightedDirichletIntegral`,
  `Complex.ZeroWeightedDirichletSpace.dist_eq_sqrt_weightedDirichletIntegral`.
* `Complex.ZeroWeightedDirichletSpace.norm_iteratedDeriv_le_of_le_of_mem_ball`,
  `Complex.ZeroWeightedDirichletSpace.norm_apply_le_of_mem_ball`,
  `Complex.ZeroWeightedDirichletSpace.exists_norm_iteratedDeriv_le_on_compact`.
* `Complex.ZeroWeightedDirichletSpace.instCompleteSpace`.
* `Complex.ZeroWeightedDirichletSpace.evalCLM`,
  `Complex.ZeroWeightedDirichletSpace.iteratedDerivEvalCLM`,
  `Complex.ZeroWeightedDirichletSpace.taylorCoeffCLM`,
  `Complex.ZeroWeightedDirichletSpace.hasSum_taylorCoeffCLM_mul_pow`,
  `Complex.ZeroWeightedDirichletSpace.ext_of_taylorCoeffCLM_eq`.
* `Complex.ZeroWeightedDirichletSpace.monomial`,
  `Complex.ZeroWeightedDirichletSpace.norm_monomial_sq`,
  `Complex.ZeroWeightedDirichletSpace.instNontrivial`,
  `Complex.ZeroWeightedDirichletSpace.inner_monomial_unitCircleMeasure`,
  `Complex.ZeroWeightedDirichletSpace.orthonormal_monomial_unitCircleMeasure`,
  `Complex.ZeroWeightedDirichletSpace.partialSumSpace`,
  `Complex.ZeroWeightedDirichletSpace.partialSumCLM`,
  `Complex.ZeroWeightedDirichletSpace.finite_range_partialSumCLM`,
  `Complex.ZeroWeightedDirichletSpace.hasSum_norm_sq_unitCircleMeasure`,
  `Complex.ZeroWeightedDirichletSpace.partialSum_tendsto_unitCircleMeasure`,
  `Complex.ZeroWeightedDirichletSpace.dense_span_monomial_unitCircleMeasure`.
* `Complex.WeightedDirichletSpace.polynomial`,
  `Complex.WeightedDirichletSpace.weightedDirichletIntegral_eq_zero_iff_exists_polynomial`,
  `Complex.WeightedDirichletSpace.polyPart`, `Complex.WeightedDirichletSpace.zeroPart`,
  `Complex.WeightedDirichletSpace.equivProdZero`,
  `Complex.WeightedDirichletSpace.augmentedNormSq`,
  `Complex.WeightedDirichletSpace.fullPartialSum`.

## References

* Li He, Yuanhao Yan, *Polynomial Approximation in Higher-Order Weighted Dirichlet Spaces*,
  arXiv:2510.26133 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Measure Positivity Helpers on `Metric.sphere (0 : ℂ) 1` -/

section MeasurePositivity

/-- `Complex.unitCircleMeasure` is a probability measure on `ℂ`. -/
instance instIsProbabilityMeasureUnitCircleMeasure : IsProbabilityMeasure unitCircleMeasure :=
  isProbabilityMeasure_unitCircleMeasure

/-- `Complex.unitCircleMeasure (Metric.sphere (0 : ℂ) 1) = 1`. -/
theorem unitCircleMeasure_sphere_eq_one : unitCircleMeasure (sphere (0 : ℂ) 1) = 1 := by
  have hcompl : unitCircleMeasure (sphere (0 : ℂ) 1)ᶜ = 0 :=
    ae_iff.mp (by simpa [unitCircleSet_def] using ae_mem_unitCircleSet)
  have hadd := measure_add_measure_compl (μ := unitCircleMeasure) (s := sphere (0 : ℂ) 1)
    isClosed_sphere.measurableSet
  rwa [hcompl, add_zero, measure_univ] at hadd

/-- `Complex.unitCircleMeasure.real (Metric.sphere (0 : ℂ) 1) = 1`. -/
theorem unitCircleMeasure_real_sphere_eq_one : unitCircleMeasure.real (sphere (0 : ℂ) 1) = 1 := by
  rw [Measure.real, unitCircleMeasure_sphere_eq_one, ENNReal.toReal_one]

/-- `Complex.unitCircleMeasure` assigns strictly positive measure to `Metric.sphere (0 : ℂ) 1`. -/
instance instFactPosUnitCircleMeasure : Fact (0 < unitCircleMeasure (sphere (0 : ℂ) 1)) :=
  ⟨by rw [unitCircleMeasure_sphere_eq_one]; exact zero_lt_one⟩

/-- A Dirac mass at `ζ ∈ Metric.sphere (0 : ℂ) 1` assigns positive measure to `sphere 0 1`. -/
theorem fact_pos_dirac_sphere {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    Fact (0 < Measure.dirac ζ (sphere (0 : ℂ) 1)) :=
  ⟨by rw [Measure.dirac_apply' _ isClosed_sphere.measurableSet, indicator_of_mem hζ, Pi.one_apply]
      exact zero_lt_one⟩

/-- A sum of measures with positive left summand on `sphere 0 1` has positive measure on
`sphere 0 1`. -/
theorem fact_pos_add_left {μ ν : Measure ℂ} (hμ : 0 < μ (sphere (0 : ℂ) 1)) :
    Fact (0 < (μ + ν) (sphere (0 : ℂ) 1)) :=
  ⟨lt_of_lt_of_le hμ le_self_add⟩

/-- A sum of measures with positive right summand on `sphere 0 1` has positive measure on
`sphere 0 1`. -/
theorem fact_pos_add_right {μ ν : Measure ℂ} (hν : 0 < ν (sphere (0 : ℂ) 1)) :
    Fact (0 < (μ + ν) (sphere (0 : ℂ) 1)) :=
  ⟨lt_of_lt_of_le hν le_add_self⟩

/-- A positive-coefficient scaling of a measure positive on `sphere 0 1` remains positive on
`sphere 0 1`. -/
theorem fact_pos_smul {c : ℝ≥0∞} (hc : c ≠ 0) {μ : Measure ℂ}
    (hμ : 0 < μ (sphere (0 : ℂ) 1)) : Fact (0 < (c • μ) (sphere (0 : ℂ) 1)) :=
  ⟨by rw [_root_.smul_apply, smul_eq_mul]; exact ENNReal.mul_pos hc hμ.ne'⟩

/-- A finite sum of measures with at least one summand positive on `sphere 0 1` assigns positive
measure to `sphere 0 1`. -/
theorem fact_pos_finset_sum {ι : Type*} {s : Finset ι} {μ : ι → Measure ℂ}
    (hs : ∃ i ∈ s, 0 < μ i (sphere (0 : ℂ) 1)) :
    Fact (0 < (∑ i ∈ s, μ i) (sphere (0 : ℂ) 1)) := by
  classical
  obtain ⟨i, his, hμi⟩ := hs
  refine ⟨?_⟩
  rw [← Finset.add_sum_erase s μ his, add_apply]
  exact lt_of_lt_of_le hμi le_self_add

/-- A finite sum of weighted Dirac masses on `sphere 0 1` with at least one positive weight
assigns positive measure to `sphere 0 1`. -/
theorem fact_pos_finset_sum_dirac {ι : Type*} {s : Finset ι} {c : ι → ℝ≥0∞} {ζ : ι → ℂ}
    (hs : ∃ i ∈ s, c i ≠ 0 ∧ ζ i ∈ sphere (0 : ℂ) 1) :
    Fact (0 < (∑ i ∈ s, c i • Measure.dirac (ζ i)) (sphere (0 : ℂ) 1)) := by
  obtain ⟨i, his, hci, hζi⟩ := hs
  refine fact_pos_finset_sum ⟨i, his, ?_⟩
  rw [_root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ isClosed_sphere.measurableSet, indicator_of_mem hζi, Pi.one_apply,
    mul_one]
  exact pos_iff_ne_zero.mpr hci

end MeasurePositivity

namespace ZeroWeightedDirichletSpace

/-! ### Inner Product Space Structure on `ZeroWeightedDirichletSpace μ m` -/

section InnerProductStructure

variable {μ : Measure ℂ} {m : ℕ}

/-- The `InnerProductSpace.Core ℂ` structure on `ZeroWeightedDirichletSpace μ m` induced by
`WeightedDirichletSpace.weightedDirichletSemiInner μ m`. -/
@[instance_reducible]
def innerProductCore (μ : Measure ℂ) (m : ℕ) [IsFiniteMeasure μ] [NeZero m]
    [Fact (0 < μ (sphere (0 : ℂ) 1))] :
    InnerProductSpace.Core ℂ (ZeroWeightedDirichletSpace μ m) where
  inner f g := WeightedDirichletSpace.weightedDirichletSemiInner μ m f.toSpace g.toSpace
  conj_inner_symm f g :=
    WeightedDirichletSpace.weightedDirichletSemiInner_conj_symm f.toSpace g.toSpace
  re_inner_nonneg f := by
    rw [WeightedDirichletSpace.weightedDirichletSemiInner_self_eq
      (Nat.succ_le_of_lt (NeZero.pos m)) f.toSpace]
    simp [weightedDirichletIntegral_nonneg]
  definite f hf := by
    have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
    rw [WeightedDirichletSpace.weightedDirichletSemiInner_self_eq hm f.toSpace] at hf
    have h0 : weightedDirichletIntegral μ m f.toSpace = 0 := Complex.ofReal_eq_zero.mp hf
    have hge := (WeightedDirichletSpace.weightedDirichletIntegral_eq_zero_iff_diskTaylorCoeff
      hm Fact.out f.toSpace).mp h0
    have hcoeff : ∀ k : ℕ, diskTaylorCoeff f k = diskTaylorCoeff (0 : ℂ → ℂ) k := fun k ↦ by
      rw [diskTaylorCoeff_fun_zero]
      rcases lt_or_ge k m with hk | hk
      · exact f.coeff_eq_zero hk
      · exact hge k hk
    exact ext fun z hz ↦
      ext_of_diskTaylorCoeff_eq f.differentiableOn (differentiableOn_const 0) hcoeff hz
  add_left f₁ f₂ g :=
    WeightedDirichletSpace.weightedDirichletSemiInner_add_left (Nat.succ_le_of_lt (NeZero.pos m))
      f₁.toSpace f₂.toSpace g.toSpace
  smul_left f g c :=
    WeightedDirichletSpace.weightedDirichletSemiInner_smul_left c f.toSpace g.toSpace

/-- `NormedAddCommGroup` structure on `ZeroWeightedDirichletSpace μ m` induced by
`innerProductCore μ m`. -/
instance instNormedAddCommGroup [IsFiniteMeasure μ] [NeZero m]
    [Fact (0 < μ (sphere (0 : ℂ) 1))] : NormedAddCommGroup (ZeroWeightedDirichletSpace μ m) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (ZeroWeightedDirichletSpace μ m) _ _ _
    (innerProductCore μ m)

/-- `InnerProductSpace ℂ` structure on `ZeroWeightedDirichletSpace μ m` induced by
`innerProductCore μ m`. -/
instance instInnerProductSpace [IsFiniteMeasure μ] [NeZero m]
    [Fact (0 < μ (sphere (0 : ℂ) 1))] : InnerProductSpace ℂ (ZeroWeightedDirichletSpace μ m) :=
  InnerProductSpace.ofCore (innerProductCore μ m).toCore

end InnerProductStructure

section InnerProductLemmas

variable {μ : Measure ℂ} {m : ℕ}
variable [IsFiniteMeasure μ] [NeZero m] [Fact (0 < μ (sphere (0 : ℂ) 1))]

/-- The inner product on `ZeroWeightedDirichletSpace μ m` equals
`WeightedDirichletSpace.weightedDirichletSemiInner μ m`. -/
theorem inner_eq_weightedDirichletSemiInner (f g : ZeroWeightedDirichletSpace μ m) :
    inner ℂ f g = WeightedDirichletSpace.weightedDirichletSemiInner μ m f.toSpace g.toSpace := rfl

/-- The diagonal inner product on `ZeroWeightedDirichletSpace μ m` equals
`weightedDirichletIntegral μ m f`. -/
theorem inner_self_eq_weightedDirichletIntegral (f : ZeroWeightedDirichletSpace μ m) :
    inner ℂ f f = (weightedDirichletIntegral μ m f : ℂ) := by
  rw [inner_eq_weightedDirichletSemiInner,
    WeightedDirichletSpace.weightedDirichletSemiInner_self_eq (Nat.succ_le_of_lt (NeZero.pos m))]
  rfl

/-- The squared norm on `ZeroWeightedDirichletSpace μ m` equals
`weightedDirichletIntegral μ m f`. -/
theorem norm_sq_eq_weightedDirichletIntegral (f : ZeroWeightedDirichletSpace μ m) :
    ‖f‖ ^ 2 = weightedDirichletIntegral μ m f := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, inner_self_eq_weightedDirichletIntegral]; simp

/-- The norm on `ZeroWeightedDirichletSpace μ m` equals
`Real.sqrt (weightedDirichletIntegral μ m f)`. -/
theorem norm_eq_sqrt_weightedDirichletIntegral (f : ZeroWeightedDirichletSpace μ m) :
    ‖f‖ = Real.sqrt (weightedDirichletIntegral μ m f) := by
  rw [← norm_sq_eq_weightedDirichletIntegral, Real.sqrt_sq (norm_nonneg f)]

/-- The distance on `ZeroWeightedDirichletSpace μ m` equals
`Real.sqrt (weightedDirichletIntegral μ m (f - g))`. -/
theorem dist_eq_sqrt_weightedDirichletIntegral (f g : ZeroWeightedDirichletSpace μ m) :
    dist f g = Real.sqrt (weightedDirichletIntegral μ m (f - g)) := by
  rw [dist_eq_norm, norm_eq_sqrt_weightedDirichletIntegral]; rfl

end InnerProductLemmas

/-! ### Interior Pointwise Derivative Estimates -/

section InteriorEstimates

variable {μ : Measure ℂ} {m : ℕ}
variable [IsFiniteMeasure μ] [NeZero m] [Fact (0 < μ (sphere (0 : ℂ) 1))]

private lemma real_mul_mem_ball {t : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)

private lemma hasDerivAt_comp_ofReal_mul {g : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hg : HasDerivAt g (deriv g ((t : ℂ) * z)) ((t : ℂ) * z)) :
    HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) * z)) (z * deriv g ((t : ℂ) * z)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
  have hcomp := ((hg.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt).hasDerivAt
  have hval : ((ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv g ((t : ℂ) * z)))).comp
      (ContinuousLinearMap.toSpanSingleton ℝ z)) 1 = z * deriv g ((t : ℂ) * z) := by
    simp
  rwa [hval] at hcomp

private lemma sub_apply_zero_eq_integral_radial {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    g z - g 0 = ∫ t in (0 : ℝ)..1, z * deriv g ((t : ℂ) * z) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) * z)) (z * deriv g ((t : ℂ) * z)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_comp_ofReal_mul
      (hg.differentiableAt (isOpen_ball.mem_nhds (real_mul_mem_ball ht hz))).hasDerivAt
  have hcont : ContinuousOn (fun t : ℝ ↦ z * deriv g ((t : ℂ) * z)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((DifferentiableOn.deriv hg isOpen_ball).continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun t ht ↦ real_mul_mem_ball ht hz)
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm

private lemma norm_iteratedDeriv_sub_le_of_le_of_mem_ball (f : ZeroWeightedDirichletSpace μ m) :
    ∀ k : ℕ, k ≤ m → ∀ z ∈ ball (0 : ℂ) 1,
      ‖iteratedDeriv (m - k) f z‖ ≤
        ‖z‖ ^ k / (k.factorial : ℝ) *
          Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) * ((m : ℝ) + 1) /
            μ.real (sphere (0 : ℂ) 1)) *
          (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) * ‖f‖ := by
  intro k hk
  induction k with
  | zero =>
    intro z hz
    simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    have hbase := WeightedDirichletSpace.norm_iteratedDeriv_le_of_mem_ball
      (Nat.succ_le_of_lt (NeZero.pos m)) Fact.out f.toSpace hz
    have heq : (f.toSpace : ℂ → ℂ) = f := rfl
    rwa [heq, ← norm_eq_sqrt_weightedDirichletIntegral f] at hbase
  | succ k ih =>
    intro z hz
    have hkm : k ≤ m := Nat.le_of_succ_le hk
    set j : ℕ := m - (k + 1)
    have hj_lt : j < m := by omega
    have hj0 : iteratedDeriv j f 0 = 0 := by
      have hc := f.coeff_eq_zero hj_lt
      rw [diskTaylorCoeff_def] at hc
      exact (div_eq_zero_iff.mp hc).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    have hftc : iteratedDeriv j f z =
        ∫ t in (0 : ℝ)..1, z * iteratedDeriv (m - k) f ((t : ℂ) * z) := by
      have hsub := sub_apply_zero_eq_integral_radial
        (differentiableOn_iteratedDeriv f.differentiableOn j) hz
      rw [hj0, sub_zero] at hsub
      simpa only [← iteratedDeriv_succ, show j + 1 = m - k by omega] using hsub
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    let C : ℝ := Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) * ((m : ℝ) + 1) /
      μ.real (sphere (0 : ℂ) 1))
    set M : ℝ := ‖z‖ ^ (k + 1) / (k.factorial : ℝ) * C *
      (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) * ‖f‖
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖z * iteratedDeriv (m - k) f ((t : ℂ) * z)‖ ≤ t ^ k * M := fun t ht ↦ by
      have ht0 : 0 ≤ t := ht.1
      have htz : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball ht hz
      have htz_norm : ‖(t : ℂ) * z‖ = t * ‖z‖ := by rw [norm_mul, Complex.norm_of_nonneg ht0]
      have h1tz_ge : 1 - ‖z‖ ^ 2 ≤ 1 - ‖(t : ℂ) * z‖ ^ 2 := by
        have hle : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
          rw [htz_norm]; exact mul_le_of_le_one_left (norm_nonneg z) ht.2
        nlinarith [norm_nonneg ((t : ℂ) * z), norm_nonneg z]
      have hrpow_le : (1 - ‖(t : ℂ) * z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) ≤
          (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) :=
        Real.rpow_le_rpow_of_nonpos h1z_pos h1tz_ge (neg_nonpos.mpr (by positivity))
      have hih := ih hkm _ htz
      nth_rw 1 [htz_norm] at hih; rw [mul_pow] at hih
      have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
      rw [norm_mul]
      calc ‖z‖ * ‖iteratedDeriv (m - k) f ((t : ℂ) * z)‖
          ≤ ‖z‖ * ((t ^ k * ‖z‖ ^ k) / (k.factorial : ℝ) * C *
              (1 - ‖(t : ℂ) * z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) * ‖f‖) :=
            mul_le_mul_of_nonneg_left hih (norm_nonneg z)
        _ ≤ ‖z‖ * ((t ^ k * ‖z‖ ^ k) / (k.factorial : ℝ) * C *
              (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) * ‖f‖) := by gcongr
        _ = t ^ k * M := by dsimp [M]; rw [pow_succ']; ring
    have hint_norm : IntervalIntegrable (fun t : ℝ ↦ ‖z * iteratedDeriv (m - k) f ((t : ℂ) * z)‖)
        volume 0 1 := by
      have hcont : ContinuousOn (fun t : ℝ ↦ ‖z * iteratedDeriv (m - k) f ((t : ℂ) * z)‖)
          (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact (continuousOn_const.mul ((differentiableOn_iteratedDeriv f.differentiableOn
          (m - k)).continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
          fun t ht ↦ real_mul_mem_ball ht hz)).norm
      exact hcont.intervalIntegrable
    have hint_pow : IntervalIntegrable (fun t : ℝ ↦ t ^ k * M) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by fun_prop)
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_norm hint_pow hpt
    have hnorm_le := (intervalIntegral.norm_integral_le_integral_norm
      (f := fun t : ℝ ↦ z * iteratedDeriv (m - k) f ((t : ℂ) * z)) zero_le_one).trans hmono
    rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero k),
      one_pow, sub_zero, one_div, ← hftc] at hnorm_le
    refine hnorm_le.trans_eq ?_
    dsimp [M, C]
    have hdiv : ‖z‖ ^ (k + 1) / ((k + 1).factorial : ℝ) =
        ((k : ℝ) + 1)⁻¹ * (‖z‖ ^ (k + 1) / (k.factorial : ℝ)) := by
      rw [Nat.factorial_succ k, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [hdiv]; ring

/-- **Weighted Bergman interior pointwise derivative bound** on `ZeroWeightedDirichletSpace μ m`
for `0 ≤ j ≤ m`. -/
theorem norm_iteratedDeriv_le_of_le_of_mem_ball (f : ZeroWeightedDirichletSpace μ m)
    {j : ℕ} (hj : j ≤ m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv j f z‖ ≤
      ‖z‖ ^ (m - j) / ((m - j).factorial : ℝ) *
        Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) * ((m : ℝ) + 1) /
          μ.real (sphere (0 : ℂ) 1)) *
        (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) * ‖f‖ := by
  have h := norm_iteratedDeriv_sub_le_of_le_of_mem_ball f (m - j) (Nat.sub_le m j) z hz
  rwa [Nat.sub_sub_self hj] at h

/-- **Weighted Bergman interior point-evaluation bound** on `ZeroWeightedDirichletSpace μ m`. -/
theorem norm_apply_le_of_mem_ball (f : ZeroWeightedDirichletSpace μ m)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤
      ‖z‖ ^ m * Real.sqrt (4 * ((m : ℝ) + 1) / ((m : ℝ) * μ.real (sphere (0 : ℂ) 1))) *
        (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) * ‖f‖ := by
  have h := norm_iteratedDeriv_le_of_le_of_mem_ball f (Nat.zero_le m) hz
  rw [iteratedDeriv_zero, Nat.sub_zero] at h
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hμ_pos : 0 < μ.real (sphere (0 : ℂ) 1) :=
    ENNReal.toReal_pos (Fact.out : 0 < μ (sphere (0 : ℂ) 1)).ne' (measure_ne_top μ _)
  have hm_fact : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (NeZero.ne m)).symm
  have hpred_pos : (0 : ℝ) < (m - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos (m - 1))
  have hconst : (m.factorial : ℝ)⁻¹ *
      Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) * ((m : ℝ) + 1) /
        μ.real (sphere (0 : ℂ) 1)) =
      Real.sqrt (4 * ((m : ℝ) + 1) / ((m : ℝ) * μ.real (sphere (0 : ℂ) 1))) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hm_fact]
    field_simp [hm_pos.ne', hμ_pos.ne', hpred_pos.ne']
  refine h.trans_eq ?_
  rw [div_eq_mul_inv, mul_assoc (‖z‖ ^ m), hconst]

/-- Uniform pointwise bound on `‖iteratedDeriv j f z‖` (`j ≤ m`) over any compact subset of
`Metric.ball (0 : ℂ) 1`. -/
theorem exists_norm_iteratedDeriv_le_on_compact {j : ℕ} (hj : j ≤ m) {K : Set ℂ}
    (hK : IsCompact K) (hKsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : ZeroWeightedDirichletSpace μ m, ∀ z ∈ K, ‖iteratedDeriv j f z‖ ≤ C * ‖f‖ := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hz₀)
    have h1z₀_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
    let C₀ : ℝ := Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) * ((m : ℝ) + 1) /
      μ.real (sphere (0 : ℂ) 1))
    refine ⟨C₀ * (1 - ‖z₀‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)),
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h1z₀_pos.le _), fun f z hz ↦ ?_⟩
    have hz_le : ‖z‖ ≤ ‖z₀‖ := hmax hz
    have h1z_ge : 1 - ‖z₀‖ ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, norm_nonneg z₀]
    have hrpow : (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) ≤
        (1 - ‖z₀‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) :=
      Real.rpow_le_rpow_of_nonpos h1z₀_pos h1z_ge (neg_nonpos.mpr (by positivity))
    have h1z_nn : 0 ≤ (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) :=
      Real.rpow_nonneg (by nlinarith [mem_ball_zero_iff.mp (hKsub hz), norm_nonneg z]) _
    have hpow : ‖z‖ ^ (m - j) / ((m - j).factorial : ℝ) ≤ 1 := by
      have h1 : ‖z‖ ^ (m - j) ≤ 1 :=
        pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp (hKsub hz)).le
      have h2 : (1 : ℝ) ≤ ((m - j).factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m - j))
      exact div_le_one_of_le₀ (h1.trans h2) (Nat.cast_nonneg _)
    have hpt := norm_iteratedDeriv_le_of_le_of_mem_ball f hj (hKsub hz)
    have hC₀_nn : 0 ≤ C₀ := Real.sqrt_nonneg _
    calc ‖iteratedDeriv j f z‖
        ≤ ‖z‖ ^ (m - j) / ((m - j).factorial : ℝ) * C₀ *
            (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) * ‖f‖ := hpt
      _ ≤ 1 * C₀ * (1 - ‖z₀‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) * ‖f‖ := by gcongr
      _ = C₀ * (1 - ‖z₀‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) * ‖f‖ := by rw [one_mul]
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun _ _ hz ↦ (hne ▸ hz).elim⟩

end InteriorEstimates

/-! ### Hilbert Space Completeness -/

section Completeness

variable {μ : Measure ℂ} {m : ℕ}
variable [IsFiniteMeasure μ] [NeZero m] [Fact (0 < μ (sphere (0 : ℂ) 1))]

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hloc : TendstoLocallyUniformlyOn F g atTop (ball (0 : ℂ) 1))
    (hF : ∀ n : ℕ, DifferentiableOn ℂ (F n) (ball (0 : ℂ) 1)) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv j (F n)) (iteratedDeriv j g)
      atTop (ball (0 : ℂ) 1) := by
  induction j with
  | zero => simpa using hloc
  | succ j ih =>
    simp_rw [iteratedDeriv_succ]
    exact ih.deriv (Eventually.of_forall fun n ↦ differentiableOn_iteratedDeriv (hF n) j)
      isOpen_ball

private lemma measurable_indicator_ball_ofReal_iteratedDeriv_sq {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (k : ℕ) :
    Measurable ((ball (0 : ℂ) 1).indicator
      (fun z ↦ ENNReal.ofReal (‖iteratedDeriv k h z‖ ^ 2))) := by
  have hs : MeasurableSet (ball (0 : ℂ) 1) := isOpen_ball.measurableSet
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have hcont : ContinuousOn (fun z ↦ ENNReal.ofReal (‖iteratedDeriv k h z‖ ^ 2))
        (ball (0 : ℂ) 1) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        ((differentiableOn_iteratedDeriv hh k).continuousOn.norm.pow 2)
    rw [show (ball (0 : ℂ) 1).domRestrict ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal (‖iteratedDeriv k h z‖ ^ 2))) =
        (ball (0 : ℂ) 1).domRestrict (fun z ↦ ENNReal.ofReal (‖iteratedDeriv k h z‖ ^ 2)) from
      funext fun z ↦ indicator_of_mem z.property _]
    exact (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
  · rw [show (ball (0 : ℂ) 1)ᶜ.domRestrict ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal (‖iteratedDeriv k h z‖ ^ 2))) = fun _ ↦ 0 from
      funext fun z ↦ indicator_of_notMem z.property _]
    exact measurable_const

private lemma eWeightedDirichletIntegral_sub_le_of_tendsto {f : ℕ → ZeroWeightedDirichletSpace μ m}
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hder : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun q ↦ iteratedDeriv m (f q) z) atTop (𝓝 (iteratedDeriv m g z)))
    {p : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hbd : ∀ q ≥ p, ‖f q - f p‖ ≤ ε) :
    eWeightedDirichletIntegral μ m (g - f p) ≤ ENNReal.ofReal (ε ^ 2) := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
  let Φ : ℕ → ℂ → ℝ≥0∞ := fun q ↦ (ball (0 : ℂ) 1).indicator
    (fun z ↦ ENNReal.ofReal (‖iteratedDeriv m ((f q : ℂ → ℂ) - (f p : ℂ → ℂ)) z‖ ^ 2))
  let Ψ : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator
    (fun z ↦ ENNReal.ofReal (‖iteratedDeriv m (g - (f p : ℂ → ℂ)) z‖ ^ 2))
  have hΦ_meas : ∀ q : ℕ, Measurable (Φ q) := fun q ↦
    measurable_indicator_ball_ofReal_iteratedDeriv_sq
      ((f q).differentiableOn.sub (f p).differentiableOn) m
  have hlim_pt : ∀ z : ℂ, Tendsto (fun q ↦ Φ q z) atTop (𝓝 (Ψ z)) := fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [Φ, Ψ, indicator_of_mem hz]
      have hd_sub : ∀ q : ℕ, iteratedDeriv m ((f q : ℂ → ℂ) - (f p : ℂ → ℂ)) z =
          iteratedDeriv m (f q) z - iteratedDeriv m (f p) z := fun q ↦
        iteratedDeriv_sub ((f q).analyticOnNhd z hz |>.contDiffAt.of_le le_top)
          ((f p).analyticOnNhd z hz |>.contDiffAt.of_le le_top)
      have hdg_sub : iteratedDeriv m (g - (f p : ℂ → ℂ)) z =
          iteratedDeriv m g z - iteratedDeriv m (f p) z :=
        iteratedDeriv_sub ((hg.analyticAt (isOpen_ball.mem_nhds hz)).contDiffAt.of_le le_top)
          ((f p).analyticOnNhd z hz |>.contDiffAt.of_le le_top)
      simp_rw [hd_sub, hdg_sub]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hder z hz).sub tendsto_const_nhds).norm.pow 2)
    · simp only [Φ, Ψ, indicator_of_notMem hz, tendsto_const_nhds]
  have hfatou := lintegral_liminf_le (μ := weightedDirichletAreaMeasure μ m)
    (u := (atTop : Filter ℕ)) hΦ_meas
  rw [show (fun z ↦ liminf (fun q ↦ Φ q z) atTop) = Ψ from
    funext fun z ↦ (hlim_pt z).liminf_eq] at hfatou
  let c : ℝ≥0∞ := ENNReal.ofReal ((m.factorial * (m - 1).factorial : ℝ)⁻¹)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
  have hsub_le : ∀ q ≥ p, ∫⁻ z, Φ q z ∂weightedDirichletAreaMeasure μ m ≤
      c⁻¹ * ENNReal.ofReal (ε ^ 2) := fun q hqp ↦ by
    have hcongr : ∫⁻ z, Φ q z ∂weightedDirichletAreaMeasure μ m =
        ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m (f q - f p) z‖ ^ 2)
          ∂weightedDirichletAreaMeasure μ m :=
      lintegral_congr_ae ((ae_mem_ball_weightedDirichletAreaMeasure μ m).mono fun z hz ↦ by
        simp only [Φ, indicator_of_mem hz]; rfl)
    have hsq : weightedDirichletIntegral μ m
        ((f q - f p : ZeroWeightedDirichletSpace μ m) : ℂ → ℂ) ≤ ε ^ 2 := by
      rw [← norm_sq_eq_weightedDirichletIntegral]
      exact sq_le_sq' (by linarith [norm_nonneg (f q - f p)]) (hbd q hqp)
    have hc_mul : c * ∫⁻ z, Φ q z ∂weightedDirichletAreaMeasure μ m ≤ ENNReal.ofReal (ε ^ 2) := by
      rw [hcongr, ← eWeightedDirichletIntegral_of_one_le μ hm,
        ← ENNReal.ofReal_toReal (f q - f p).eWeightedDirichletIntegral_ne_top,
        ← weightedDirichletIntegral_def]
      exact ENNReal.ofReal_le_ofReal hsq
    calc ∫⁻ z, Φ q z ∂weightedDirichletAreaMeasure μ m
        = c⁻¹ * (c * ∫⁻ z, Φ q z ∂weightedDirichletAreaMeasure μ m) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ c⁻¹ * ENNReal.ofReal (ε ^ 2) := mul_le_mul_of_nonneg_left hc_mul bot_le
  have hliminf_le := hfatou.trans
    (liminf_le_of_frequently_le (Eventually.frequently (eventually_atTop.mpr ⟨p, hsub_le⟩)))
  have hcongr_g : ∫⁻ z, Ψ z ∂weightedDirichletAreaMeasure μ m =
      ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m (g - (f p : ℂ → ℂ)) z‖ ^ 2)
        ∂weightedDirichletAreaMeasure μ m :=
    lintegral_congr_ae ((ae_mem_ball_weightedDirichletAreaMeasure μ m).mono fun z hz ↦ by
      simp [Ψ, hz])
  rw [eWeightedDirichletIntegral_of_one_le μ hm, ← hcongr_g]
  calc c * ∫⁻ z, Ψ z ∂weightedDirichletAreaMeasure μ m
      ≤ c * (c⁻¹ * ENNReal.ofReal (ε ^ 2)) := mul_le_mul_of_nonneg_left hliminf_le bot_le
    _ = ENNReal.ofReal (ε ^ 2) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc_pos.ne' ENNReal.ofReal_ne_top, one_mul]

/-- `ZeroWeightedDirichletSpace μ m` is a complete inner product space (Hilbert space). -/
instance instCompleteSpace : CompleteSpace (ZeroWeightedDirichletSpace μ m) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hunif : ∀ K : Set ℂ, K ⊆ ball (0 : ℂ) 1 → IsCompact K →
      UniformCauchySeqOn (fun n z ↦ f n z) atTop K := fun K hKsub hK ↦ by
    obtain ⟨C, _, hC⟩ := exists_norm_iteratedDeriv_le_on_compact (μ := μ) (m := m)
      (Nat.zero_le m) hK hKsub
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun p hp q hq z hz ↦ ?_⟩
    have hbound := hC (f p - f q) z hz
    rw [iteratedDeriv_zero, sub_apply, ← dist_eq_norm] at hbound
    calc dist (f p z) (f q z) ≤ C * ‖f p - f q‖ := hbound
      _ ≤ (C + 1) * dist (f p) (f q) := by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN p hp q hq) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hpoint : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := fun z hz ↦
    ((hunif {z} (singleton_subset_iff.mpr hz) isCompact_singleton).cauchySeq
      (mem_singleton z)).tendsto_limUnder
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ f n z) g atTop (ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦
      (hunif K hKsub hK).tendstoUniformlyOn_of_tendsto fun z hz ↦ hpoint z (hKsub hz)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hloc.differentiableOn (Eventually.of_forall fun n ↦ (f n).differentiableOn) isOpen_ball
  have hder_pt : ∀ j : ℕ, ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun n ↦ iteratedDeriv j (f n) z) atTop (𝓝 (iteratedDeriv j g z)) := fun j z hz ↦
    (tendstoLocallyUniformlyOn_iteratedDeriv hloc (fun n ↦ (f n).differentiableOn) j).tendsto_at hz
  have hg_coeff : ∀ ⦃k : ℕ⦄, k < m → diskTaylorCoeff g k = 0 := fun k hk ↦ by
    have h0 : ∀ n : ℕ, iteratedDeriv k (f n) 0 = 0 := fun n ↦ by
      have hc := (f n).coeff_eq_zero hk; rw [diskTaylorCoeff_def] at hc
      exact (div_eq_zero_iff.mp hc).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    have hlim := (hder_pt k 0 (mem_ball_self zero_lt_one)).congr fun n ↦ h0 n
    rw [diskTaylorCoeff_def, tendsto_nhds_unique hlim tendsto_const_nhds, zero_div]
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hf 1 zero_lt_one
  have hsub_fin : eWeightedDirichletIntegral μ m (g - f N₀) ≠ ⊤ :=
    ((eWeightedDirichletIntegral_sub_le_of_tendsto hg_diff (hder_pt m) zero_le_one
      fun q hq ↦ by rw [← dist_eq_norm]; exact (hN₀ q hq N₀ le_rfl).le).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hg_fin : eWeightedDirichletIntegral μ m g ≠ ⊤ := by
    rw [eWeightedDirichletIntegral_congr μ m (fun z _ ↦ by simp :
      Set.EqOn g ((g - (f N₀ : ℂ → ℂ)) + (f N₀ : ℂ → ℂ)) (ball (0 : ℂ) 1))]
    exact WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top
      (hg_diff.sub (f N₀).differentiableOn) (f N₀).differentiableOn hsub_fin
      (f N₀).eWeightedDirichletIntegral_ne_top
  let G : ZeroWeightedDirichletSpace μ m := mkOfDifferentiableOn μ m g hg_diff hg_fin hg_coeff
  refine ⟨G, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨N, fun p hp ↦ ?_⟩
  have hle := eWeightedDirichletIntegral_sub_le_of_tendsto hg_diff (hder_pt m) (half_pos hε).le
    (p := p) fun q hq ↦ by rw [← dist_eq_norm]; exact (hN q (hp.trans hq) p hp).le
  have hcongr :
      eWeightedDirichletIntegral μ m ((G - f p : ZeroWeightedDirichletSpace μ m) : ℂ → ℂ) =
      eWeightedDirichletIntegral μ m (g - (f p : ℂ → ℂ)) :=
    eWeightedDirichletIntegral_congr μ m fun z hz ↦ by
      rw [sub_apply, mkOfDifferentiableOn_apply_of_mem μ m g hg_diff hg_fin hg_coeff hz]; rfl
  have hnorm_sq : ‖G - f p‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [norm_sq_eq_weightedDirichletIntegral, weightedDirichletIntegral_def, hcongr,
      ← ENNReal.toReal_ofReal (sq_nonneg (ε / 2))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hdist : dist (f p) G ≤ ε / 2 := by
    rw [dist_comm, dist_eq_norm]; exact le_of_sq_le_sq hnorm_sq (half_pos hε).le
  linarith

end Completeness

/-! ### Continuous Evaluation and Taylor Coefficient Functionals -/

section Functionals

private lemma nat_add_one_le_three_pow_add_two (k : ℕ) : k + 1 ≤ 3 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc k + 1 + 1 ≤ 3 * (k + 1) := by omega
      _ ≤ 3 * 3 ^ (k + 2) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (k + 3) := by ring

private lemma half_pow_mul_sqrt_le_eight {m : ℕ} (hm : 1 ≤ m) {μℝ : ℝ} (hμ : 0 < μℝ) :
    (1 / 2 : ℝ) ^ m * Real.sqrt (4 * ((m : ℝ) + 1) / ((m : ℝ) * μℝ)) *
        (3 / 4 : ℝ) ^ (-(((m : ℝ) + 2) / 2)) ≤
      8 / Real.sqrt ((m : ℝ) * μℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_sq_le_sq ?_ (by positivity)
  have hrpow_sq : ((3 / 4 : ℝ) ^ (-(((m : ℝ) + 2) / 2))) ^ 2 =
      (4 : ℝ) ^ (m + 2) / (3 : ℝ) ^ (m + 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
      show -(((m : ℝ) + 2) / 2) * (2 : ℕ) = -((m + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, div_pow, inv_div]
  have hLHS_sq : ((1 / 2 : ℝ) ^ m * Real.sqrt (4 * ((m : ℝ) + 1) / ((m : ℝ) * μℝ)) *
        (3 / 4 : ℝ) ^ (-(((m : ℝ) + 2) / 2))) ^ 2 =
      (64 / ((m : ℝ) * μℝ)) * (((m : ℝ) + 1) / (3 : ℝ) ^ (m + 2)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hrpow_sq, one_div, ← pow_mul, inv_pow,
      show (4 : ℝ) ^ (m + 2) = 16 * (2 : ℝ) ^ (m * 2) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (m + 2) = m * 2 + 4 by ring,
          pow_add]; ring]
    field_simp [(by positivity : (2 : ℝ) ^ (m * 2) ≠ 0), hm_pos.ne', hμ.ne']; ring
  have hRHS_sq : (8 / Real.sqrt ((m : ℝ) * μℝ)) ^ 2 = 64 / ((m : ℝ) * μℝ) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hle1 : ((m : ℝ) + 1) / (3 : ℝ) ^ (m + 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast nat_add_one_le_three_pow_add_two m)
  rw [hLHS_sq, hRHS_sq]; exact mul_le_of_le_one_right (by positivity) hle1

variable (μ : Measure ℂ) (m : ℕ)
variable [IsFiniteMeasure μ] [NeZero m] [Fact (0 < μ (sphere (0 : ℂ) 1))]

/-- Bounded point-evaluation functional `f ↦ f z` on `ZeroWeightedDirichletSpace μ m`
for `z ∈ Metric.ball (0 : ℂ) 1`. -/
def evalCLM (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ZeroWeightedDirichletSpace μ m →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    (‖z‖ ^ m * Real.sqrt (4 * ((m : ℝ) + 1) / ((m : ℝ) * μ.real (sphere (0 : ℂ) 1))) *
      (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)))
    (fun f ↦ f.norm_apply_le_of_mem_ball hz)

/-- Bounded `j`-th derivative point-evaluation functional `f ↦ iteratedDeriv j f z`
on `ZeroWeightedDirichletSpace μ m` for `j ≤ m` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
def iteratedDerivEvalCLM (j : ℕ) (hj : j ≤ m) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ZeroWeightedDirichletSpace μ m →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ iteratedDeriv j f z
      map_add' := fun f g ↦ by
        change iteratedDeriv j ((f : ℂ → ℂ) + (g : ℂ → ℂ)) z = _
        rw [iteratedDeriv_add ((f.analyticOnNhd z hz).contDiffAt.of_le le_top)
          ((g.analyticOnNhd z hz).contDiffAt.of_le le_top)]
      map_smul' := fun c f ↦ by
        change iteratedDeriv j (c • (f : ℂ → ℂ)) z = _
        rw [iteratedDeriv_const_smul_field, RingHom.id_apply, smul_eq_mul] }
    (‖z‖ ^ (m - j) / ((m - j).factorial : ℝ) *
      Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) * ((m : ℝ) + 1) /
        μ.real (sphere (0 : ℂ) 1)) *
      (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)))
    (fun f ↦ f.norm_iteratedDeriv_le_of_le_of_mem_ball hj hz)

/-- Bounded `k`-th Taylor coefficient functional `f ↦ diskTaylorCoeff f k` on
`ZeroWeightedDirichletSpace μ m`. -/
def taylorCoeffCLM (k : ℕ) : ZeroWeightedDirichletSpace μ m →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ diskTaylorCoeff f k
      map_add' := fun f g ↦ diskTaylorCoeff_add f.differentiableOn g.differentiableOn k
      map_smul' := fun c f ↦ by
        change diskTaylorCoeff (c • (f : ℂ → ℂ)) k = _
        rw [diskTaylorCoeff_smul, RingHom.id_apply, smul_eq_mul] }
    (2 ^ (k + 3) / Real.sqrt ((m : ℝ) * μ.real (sphere (0 : ℂ) 1)))
    (fun f ↦ by
      have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
      have hμ : 0 < μ.real (sphere (0 : ℂ) 1) :=
        ENNReal.toReal_pos (Fact.out : 0 < μ (sphere (0 : ℂ) 1)).ne' (measure_ne_top μ _)
      let C : ℝ := 8 / Real.sqrt ((m : ℝ) * μ.real (sphere (0 : ℂ) 1))
      have hdiff : DiffContOnCl ℂ (f : ℂ → ℂ) (ball (0 : ℂ) (1 / 2)) :=
        ⟨f.differentiableOn.mono (ball_subset_ball (by norm_num)), f.continuousOn.mono
          (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))⟩
      have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
        (R := 1 / 2) (C := C * ‖f‖) (by norm_num) hdiff fun w hw ↦ by
          have hw_norm : ‖w‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hw
          have hev := f.norm_apply_le_of_mem_ball (by rw [mem_ball_zero_iff, hw_norm]; norm_num)
          rw [hw_norm, show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num] at hev
          exact hev.trans (mul_le_mul_of_nonneg_right
            (half_pow_mul_sqrt_le_eight hm hμ) (norm_nonneg f))
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [diskTaylorCoeff_def, norm_div, Complex.norm_natCast, div_eq_inv_mul]
      have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f 0‖
          ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * (C * ‖f‖) / (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)
        _ = (2 ^ (k + 3) / Real.sqrt ((m : ℝ) * μ.real (sphere (0 : ℂ) 1))) * ‖f‖ := by
            dsimp [C]; rw [one_div, inv_pow, div_inv_eq_mul, pow_add]
            norm_num; field_simp [hfac.ne'])

end Functionals

section FunctionalLemmas

variable {μ : Measure ℂ} {m : ℕ}
variable [IsFiniteMeasure μ] [NeZero m] [Fact (0 < μ (sphere (0 : ℂ) 1))]

@[simp, grind =]
theorem evalCLM_apply (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace μ m) : evalCLM μ m z hz f = f z := rfl

/-- Operator norm bound for `ZeroWeightedDirichletSpace.evalCLM`. -/
theorem norm_evalCLM_le (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖evalCLM μ m z hz‖ ≤
      ‖z‖ ^ m * Real.sqrt (4 * ((m : ℝ) + 1) / ((m : ℝ) * μ.real (sphere (0 : ℂ) 1))) *
        (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) := by
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg z) m) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg h1z _)) _

@[simp, grind =]
theorem iteratedDerivEvalCLM_apply (j : ℕ) (hj : j ≤ m) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace μ m) :
    iteratedDerivEvalCLM μ m j hj z hz f = iteratedDeriv j f z := rfl

/-- Operator norm bound for `ZeroWeightedDirichletSpace.iteratedDerivEvalCLM`. -/
theorem norm_iteratedDerivEvalCLM_le (j : ℕ) (hj : j ≤ m) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDerivEvalCLM μ m j hj z hz‖ ≤
      ‖z‖ ^ (m - j) / ((m - j).factorial : ℝ) *
        Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) * ((m : ℝ) + 1) /
          μ.real (sphere (0 : ℂ) 1)) *
        (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) := by
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (norm_nonneg z) _) (Nat.cast_nonneg _))
      (Real.sqrt_nonneg _)) (Real.rpow_nonneg h1z _)) _

@[simp, grind =]
theorem taylorCoeffCLM_apply (k : ℕ) (f : ZeroWeightedDirichletSpace μ m) :
    taylorCoeffCLM μ m k f = diskTaylorCoeff f k := rfl

/-- Operator norm bound for `ZeroWeightedDirichletSpace.taylorCoeffCLM`. -/
theorem norm_taylorCoeffCLM_le (k : ℕ) :
    ‖taylorCoeffCLM μ m k‖ ≤
      2 ^ (k + 3) / Real.sqrt ((m : ℝ) * μ.real (sphere (0 : ℂ) 1)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Pointwise bound on `‖taylorCoeffCLM μ m k f‖`. -/
theorem norm_taylorCoeffCLM_apply_le (k : ℕ) (f : ZeroWeightedDirichletSpace μ m) :
    ‖taylorCoeffCLM μ m k f‖ ≤
      (2 ^ (k + 3) / Real.sqrt ((m : ℝ) * μ.real (sphere (0 : ℂ) 1))) * ‖f‖ :=
  (taylorCoeffCLM μ m k).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right (norm_taylorCoeffCLM_le k) (norm_nonneg f))

/-- For `k < m`, `taylorCoeffCLM μ m k f = 0`. -/
theorem taylorCoeffCLM_eq_zero_of_lt {k : ℕ} (hk : k < m)
    (f : ZeroWeightedDirichletSpace μ m) : taylorCoeffCLM μ m k f = 0 :=
  f.coeff_eq_zero hk

/-- Every `f : ZeroWeightedDirichletSpace μ m` equals its Taylor series on `ball 0 1`. -/
theorem hasSum_taylorCoeffCLM_mul_pow (f : ZeroWeightedDirichletSpace μ m)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ taylorCoeffCLM μ m k f * z ^ k) (f z) :=
  hasSum_diskTaylorCoeff_mul_pow f.differentiableOn hz

/-- Elements of `ZeroWeightedDirichletSpace μ m` with identical Taylor coefficients agree. -/
theorem ext_of_taylorCoeffCLM_eq {f g : ZeroWeightedDirichletSpace μ m}
    (h : ∀ k : ℕ, taylorCoeffCLM μ m k f = taylorCoeffCLM μ m k g) : f = g :=
  ext fun z hz ↦ (f.hasSum_taylorCoeffCLM_mul_pow hz).unique
    (by simpa [h] using g.hasSum_taylorCoeffCLM_mul_pow hz)

end FunctionalLemmas

/-! ### Monomials, Orthogonality, and Taylor Partial Sums -/

section Monomials

variable (μ : Measure ℂ) (m : ℕ) [IsFiniteMeasure μ] [NeZero m]

/-- The monomial `z ↦ z ^ k` (`m ≤ k`) in `ZeroWeightedDirichletSpace μ m`. -/
def monomial (k : ℕ) (hk : m ≤ k) : ZeroWeightedDirichletSpace μ m :=
  mkOfDifferentiableOn μ m (fun z ↦ z ^ k) (differentiableOn_pow k)
    (by
      rw [eWeightedDirichletIntegral_pow μ (Nat.succ_le_of_lt (NeZero.pos m)) k]
      exact ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top)
    (fun j hj ↦ by rw [diskTaylorCoeff_pow, ite_eq_right_iff.mpr fun h ↦ by omega])

/-- Definitional expansion of `ZeroWeightedDirichletSpace.monomial`. -/
theorem monomial_def (k : ℕ) (hk : m ≤ k) (z : ℂ) :
    monomial μ m k hk z = (ball (0 : ℂ) 1).indicator (fun w ↦ w ^ k) z := rfl

@[simp, grind =]
theorem monomial_apply_of_mem (k : ℕ) (hk : m ≤ k) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial μ m k hk z = z ^ k :=
  mkOfDifferentiableOn_apply_of_mem μ m _ _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `ZeroWeightedDirichletSpace.monomial` vanishes. -/
@[grind =]
theorem monomial_apply_of_notMem (k : ℕ) (hk : m ≤ k) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomial μ m k hk z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem μ m _ _ _ _ hz

/-- `ZeroWeightedDirichletSpace μ m` is nontrivial (witnessed by `monomial μ m m le_rfl ≠ 0`). -/
instance instNontrivial : Nontrivial (ZeroWeightedDirichletSpace μ m) :=
  ⟨⟨monomial μ m m le_rfl, 0, fun h ↦ by
    have hpt := DFunLike.congr_fun h (1 / 2 : ℂ)
    have hmem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    rw [monomial_apply_of_mem μ m m le_rfl hmem, zero_apply] at hpt
    exact pow_ne_zero m (by norm_num) hpt⟩⟩

end Monomials

section MonomialNorms

variable {μ : Measure ℂ} {m : ℕ}
variable [IsFiniteMeasure μ] [NeZero m] [Fact (0 < μ (sphere (0 : ℂ) 1))]

/-- Taylor coefficients of `ZeroWeightedDirichletSpace.monomial`. -/
theorem taylorCoeffCLM_monomial (j k : ℕ) (hk : m ≤ k) :
    taylorCoeffCLM μ m j (monomial μ m k hk) = if j = k then 1 else 0 := by
  have hev : (monomial μ m k hk : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ k) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun _ hz ↦
      monomial_apply_of_mem μ m k hk hz
  rw [taylorCoeffCLM_apply, diskTaylorCoeff_def, hev.iteratedDeriv_eq j, ← diskTaylorCoeff_def,
    diskTaylorCoeff_pow]

/-- Exact squared norm of `monomial μ m k hk`:
`‖monomial μ m k hk‖ ^ 2 = μ.real (sphere (0 : ℂ) 1) * Nat.choose k m`. -/
theorem norm_monomial_sq (k : ℕ) (hk : m ≤ k) :
    ‖monomial μ m k hk‖ ^ 2 = μ.real (sphere (0 : ℂ) 1) * (Nat.choose k m : ℝ) := by
  rw [norm_sq_eq_weightedDirichletIntegral,
    weightedDirichletIntegral_congr μ m (fun _ hz ↦ monomial_apply_of_mem μ m k hk hz),
    weightedDirichletIntegral_pow μ (Nat.succ_le_of_lt (NeZero.pos m)) k]
  simp [hk]

/-- Exact norm of `monomial μ m k hk`:
`‖monomial μ m k hk‖ = Real.sqrt (μ.real (sphere (0 : ℂ) 1) * Nat.choose k m)`. -/
theorem norm_monomial (k : ℕ) (hk : m ≤ k) :
    ‖monomial μ m k hk‖ = Real.sqrt (μ.real (sphere (0 : ℂ) 1) * (Nat.choose k m : ℝ)) := by
  rw [← norm_monomial_sq k hk, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_monomial_add_smul_unitCircleMeasure_sq {j k : ℕ} (hj : m ≤ j) (hk : m ≤ k)
    (hjk : j ≠ k) (c : ℂ) :
    ‖monomial unitCircleMeasure m j hj + c • monomial unitCircleMeasure m k hk‖ ^ 2 =
      (Nat.choose j m : ℝ) + ‖c‖ ^ 2 * (Nat.choose k m : ℝ) := by
  let f := monomial unitCircleMeasure m j hj + c • monomial unitCircleMeasure m k hk
  have hcoeff : ∀ n : ℕ, diskTaylorCoeff f n =
      if n = j then 1 else if n = k then c else 0 := fun n ↦ by
    have hev : (f : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] ((fun z : ℂ ↦ z ^ j) + (c • fun z : ℂ ↦ z ^ k)) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun z hz ↦ by
        simp [f, hz]
    rw [diskTaylorCoeff_def, hev.iteratedDeriv_eq n, ← diskTaylorCoeff_def,
      diskTaylorCoeff_add (differentiableOn_pow j) ((differentiableOn_pow k).const_smul c),
      diskTaylorCoeff_smul, diskTaylorCoeff_pow, diskTaylorCoeff_pow]
    by_cases hnj : n = j <;> by_cases hnk : n = k <;> simp [hnj, hnk, hjk, hjk.symm]
  have hsum : HasSum (fun n : ℕ ↦ (Nat.choose (n + m) m : ℝ) * ‖diskTaylorCoeff f (n + m)‖ ^ 2)
      (‖f‖ ^ 2) := by
    rw [norm_sq_eq_weightedDirichletIntegral]
    exact hasSum_weightedDirichletIntegral_unitCircleMeasure f.differentiableOn
      f.eWeightedDirichletIntegral_ne_top
  have hterm : (fun n : ℕ ↦ (Nat.choose (n + m) m : ℝ) * ‖diskTaylorCoeff f (n + m)‖ ^ 2) =
      fun n : ℕ ↦ (if n = j - m then (Nat.choose j m : ℝ) else 0) +
        (if n = k - m then ‖c‖ ^ 2 * (Nat.choose k m : ℝ) else 0) := by
    ext n; rw [hcoeff (n + m)]
    have hne : j - m ≠ k - m := by omega
    by_cases hnj : n + m = j <;> by_cases hnk : n + m = k
    · exact False.elim (hjk (hnj.symm.trans hnk))
    · simp [show n = j - m by omega, hne, Nat.sub_add_cancel hj]
    · simp [show n = k - m by omega, hne.symm, Nat.sub_add_cancel hk, hjk.symm, mul_comm]
    · simp [hnj, hnk, show n ≠ j - m by omega, show n ≠ k - m by omega]
  have hhas : HasSum
      (fun n : ℕ ↦ (Nat.choose (n + m) m : ℝ) * ‖diskTaylorCoeff f (n + m)‖ ^ 2)
      ((Nat.choose j m : ℝ) + ‖c‖ ^ 2 * (Nat.choose k m : ℝ)) := by
    rw [hterm]
    exact (hasSum_ite_eq (j - m) (Nat.choose j m : ℝ)).add
      (hasSum_ite_eq (k - m) (‖c‖ ^ 2 * (Nat.choose k m : ℝ)))
  exact hsum.unique hhas

/-- Orthogonal inner product of monomials under `Complex.unitCircleMeasure`:
`inner ℂ (monomial unitCircleMeasure m j hj) (monomial unitCircleMeasure m k hk) =
  if j = k then (Nat.choose k m : ℂ) else 0`. -/
theorem inner_monomial_unitCircleMeasure (j k : ℕ) (hj : m ≤ j) (hk : m ≤ k) :
    inner ℂ (monomial unitCircleMeasure m j hj) (monomial unitCircleMeasure m k hk) =
      if j = k then (Nat.choose k m : ℂ) else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, inner_self_eq_weightedDirichletIntegral,
      ← norm_sq_eq_weightedDirichletIntegral, norm_monomial_sq (μ := unitCircleMeasure) j hj,
      unitCircleMeasure_real_sphere_eq_one, one_mul]
    norm_cast
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    let x := monomial unitCircleMeasure m j hj; let y := monomial unitCircleMeasure m k hk
    have h1 := norm_monomial_add_smul_unitCircleMeasure_sq hj hk hjk (1 : ℂ)
    have hI := norm_monomial_add_smul_unitCircleMeasure_sq hj hk hjk Complex.I
    have hx2 : ‖x‖ ^ 2 = (Nat.choose j m : ℝ) := by
      rw [norm_monomial_sq, unitCircleMeasure_real_sphere_eq_one, one_mul]
    have hy2 : ‖y‖ ^ 2 = (Nat.choose k m : ℝ) := by
      rw [norm_monomial_sq, unitCircleMeasure_real_sphere_eq_one, one_mul]
    have hre : (inner ℂ x y).re = 0 := by
      have hn := norm_add_sq (𝕜 := ℂ) x y
      change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (inner ℂ x y).re + ‖y‖ ^ 2 at hn
      simp only [one_smul, norm_one, one_pow, one_mul] at h1
      change ‖x + y‖ ^ 2 = (Nat.choose j m : ℝ) + (Nat.choose k m : ℝ) at h1
      linarith [h1, hx2, hy2, hn]
    have him : (inner ℂ x y).im = 0 := by
      have hn := norm_add_sq (𝕜 := ℂ) x (Complex.I • y)
      change ‖x + Complex.I • y‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * (inner ℂ x (Complex.I • y)).re + ‖Complex.I • y‖ ^ 2 at hn
      rw [norm_smul, Complex.norm_I, one_mul, inner_smul_right, Complex.I_mul_re] at hn
      simp only [Complex.norm_I, one_pow, one_mul] at hI
      change ‖x + Complex.I • y‖ ^ 2 = (Nat.choose j m : ℝ) + (Nat.choose k m : ℝ) at hI
      linarith [hI, hx2, hy2, hn]
    exact Complex.ext hre him

/-- The normalized monomials `C(k + m, m)^{-1/2} • monomial unitCircleMeasure m (k + m)` form an
orthonormal set in `ZeroWeightedDirichletSpace unitCircleMeasure m`. -/
theorem orthonormal_monomial_unitCircleMeasure :
    Orthonormal ℂ (fun k : ℕ ↦
      (((Real.sqrt (Nat.choose (k + m) m : ℝ))⁻¹ : ℝ) : ℂ) •
        monomial unitCircleMeasure m (k + m) (Nat.le_add_left m k)) := by
  rw [orthonormal_iff_ite]; intro j k
  rw [inner_smul_left, inner_smul_right, inner_monomial_unitCircleMeasure, Complex.conj_ofReal]
  by_cases hjk : j = k
  · subst hjk
    have hch : (0 : ℝ) < Nat.choose (j + m) m :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left m j))
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1; rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hch.le, inv_mul_cancel₀ hch.ne']
  · have hne : j + m ≠ k + m := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
      mul_zero, mul_zero]

end MonomialNorms

section PartialSums

variable (μ : Measure ℂ) (m n : ℕ) [IsFiniteMeasure μ] [NeZero m]

/-- The shifted Taylor partial sum `f ↦ S_{m, n} f` as a `ℂ`-linear endomorphism of
`ZeroWeightedDirichletSpace μ m`. -/
def partialSumSpace :
    ZeroWeightedDirichletSpace μ m →ₗ[ℂ] ZeroWeightedDirichletSpace μ m where
  toFun f := ∑ j ∈ Finset.range (n + 1),
    diskTaylorCoeff f (m + j) • monomial μ m (m + j) (Nat.le_add_right m j)
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← add_smul, ← diskTaylorCoeff_add f.differentiableOn g.differentiableOn]; rfl
  map_smul' c f := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← diskTaylorCoeff_smul]; rfl

variable {μ m n}

/-- Definitional expansion of `ZeroWeightedDirichletSpace.partialSumSpace`. -/
theorem partialSumSpace_def (f : ZeroWeightedDirichletSpace μ m) :
    partialSumSpace μ m n f = ∑ j ∈ Finset.range (n + 1),
      diskTaylorCoeff f (m + j) • monomial μ m (m + j) (Nat.le_add_right m j) := rfl

private lemma partialSumSpace_apply_eval (f : ZeroWeightedDirichletSpace μ m) (z : ℂ) :
    partialSumSpace μ m n f z = ∑ j ∈ Finset.range (n + 1),
      diskTaylorCoeff f (m + j) * monomial μ m (m + j) (Nat.le_add_right m j) z := by
  rw [partialSumSpace_def]
  induction Finset.range (n + 1) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply, ih]

@[simp, grind =]
theorem partialSumSpace_apply_of_mem (f : ZeroWeightedDirichletSpace μ m)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    partialSumSpace μ m n f z = partialSum m n f z := by
  rw [partialSumSpace_apply_eval, partialSum_def, ← Finset.Ico_succ_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one, show m + n + 1 - m = n + 1 by omega]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [monomial_apply_of_mem μ m (m + j) (Nat.le_add_right m j) hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `ZeroWeightedDirichletSpace.partialSumSpace` vanishes. -/
@[grind =]
theorem partialSumSpace_apply_of_notMem (f : ZeroWeightedDirichletSpace μ m)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    partialSumSpace μ m n f z = 0 := by
  rw [partialSumSpace_apply_eval]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [monomial_apply_of_notMem μ m (m + j) (Nat.le_add_right m j) hz, mul_zero]

/-- Taylor coefficients of `partialSumSpace μ m n f`. -/
theorem diskTaylorCoeff_partialSumSpace (f : ZeroWeightedDirichletSpace μ m) (k : ℕ) :
    diskTaylorCoeff (partialSumSpace μ m n f) k =
      if m ≤ k ∧ k ≤ m + n then diskTaylorCoeff f k else 0 := by
  have hev : (partialSumSpace μ m n f : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] partialSum m n f :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun _ hz ↦
      partialSumSpace_apply_of_mem f hz
  rw [diskTaylorCoeff_def, hev.iteratedDeriv_eq k, ← diskTaylorCoeff_def,
    diskTaylorCoeff_partialSum]

section PartialSumBounded

variable (μ m n) [Fact (0 < μ (sphere (0 : ℂ) 1))]

/-- The bounded finite-rank Taylor partial sum operator `S_{m, n}` on
`ZeroWeightedDirichletSpace μ m`. -/
def partialSumCLM :
    ZeroWeightedDirichletSpace μ m →L[ℂ] ZeroWeightedDirichletSpace μ m :=
  LinearMap.mkContinuous (partialSumSpace μ m n)
    (∑ k ∈ Finset.Icc m (m + n), 2 ^ (k + 3) * Real.sqrt ((Nat.choose k m : ℝ) / (m : ℝ)))
    (fun f ↦ by
      have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
      have hμ : 0 < μ.real (sphere (0 : ℂ) 1) :=
        ENNReal.toReal_pos (Fact.out : 0 < μ (sphere (0 : ℂ) 1)).ne' (measure_ne_top μ _)
      rw [partialSumSpace_def]
      calc ‖∑ j ∈ Finset.range (n + 1),
              diskTaylorCoeff f (m + j) • monomial μ m (m + j) (Nat.le_add_right m j)‖
          ≤ ∑ j ∈ Finset.range (n + 1),
              ‖taylorCoeffCLM μ m (m + j) f‖ *
                ‖monomial μ m (m + j) (Nat.le_add_right m j)‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_smul, taylorCoeffCLM_apply])
        _ ≤ ∑ j ∈ Finset.range (n + 1),
              (2 ^ (m + j + 3) * Real.sqrt ((Nat.choose (m + j) m : ℝ) / (m : ℝ))) * ‖f‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hcoeff := norm_taylorCoeffCLM_apply_le (m + j) f
            rw [norm_monomial (m + j) (Nat.le_add_right m j)]
            have hdiv : Real.sqrt (μ.real (sphere (0 : ℂ) 1) * (Nat.choose (m + j) m : ℝ)) /
                Real.sqrt ((m : ℝ) * μ.real (sphere (0 : ℂ) 1)) =
                Real.sqrt ((Nat.choose (m + j) m : ℝ) / (m : ℝ)) := by
              rw [← Real.sqrt_div (by positivity), mul_comm (m : ℝ), mul_div_mul_left _ _ hμ.ne']
            calc ‖taylorCoeffCLM μ m (m + j) f‖ *
                  Real.sqrt (μ.real (sphere (0 : ℂ) 1) * (Nat.choose (m + j) m : ℝ))
                ≤ (2 ^ (m + j + 3) / Real.sqrt ((m : ℝ) * μ.real (sphere (0 : ℂ) 1)) * ‖f‖) *
                    Real.sqrt (μ.real (sphere (0 : ℂ) 1) * (Nat.choose (m + j) m : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
              _ = (2 ^ (m + j + 3) * Real.sqrt ((Nat.choose (m + j) m : ℝ) / (m : ℝ))) * ‖f‖ := by
                  rw [← hdiv]; ring
        _ = (∑ k ∈ Finset.Icc m (m + n),
              2 ^ (k + 3) * Real.sqrt ((Nat.choose k m : ℝ) / (m : ℝ))) * ‖f‖ := by
            rw [← Finset.sum_mul, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
              Order.succ_eq_add_one, show m + n + 1 - m = n + 1 by omega])

variable {μ m n}

@[simp, grind =]
theorem partialSumCLM_apply (f : ZeroWeightedDirichletSpace μ m) :
    partialSumCLM μ m n f = partialSumSpace μ m n f := rfl

/-- Operator norm bound for `ZeroWeightedDirichletSpace.partialSumCLM`. -/
theorem norm_partialSumCLM_le :
    ‖partialSumCLM μ m n‖ ≤
      ∑ k ∈ Finset.Icc m (m + n), 2 ^ (k + 3) * Real.sqrt ((Nat.choose k m : ℝ) / (m : ℝ)) :=
  LinearMap.mkContinuous_norm_le _
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (Real.sqrt_nonneg _)) _

/-- `ZeroWeightedDirichletSpace.partialSumCLM` has finite-dimensional range (finite rank). -/
theorem finite_range_partialSumCLM :
    Module.Finite ℂ (LinearMap.range (partialSumCLM μ m n).toLinearMap) := by
  let S : Set (ZeroWeightedDirichletSpace μ m) :=
    Set.range fun j : Fin (n + 1) ↦ monomial μ m (m + j) (Nat.le_add_right m j)
  have hle : LinearMap.range (partialSumCLM μ m n).toLinearMap ≤ Submodule.span ℂ S := by
    rintro _ ⟨f, rfl⟩
    change partialSumSpace μ m n f ∈ Submodule.span ℂ S
    rw [partialSumSpace_def]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩)
  have := Module.Finite.span_of_finite ℂ (Set.finite_range
    fun j : Fin (n + 1) ↦ monomial μ m (m + j) (Nat.le_add_right m j))
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end PartialSumBounded

end PartialSums

section UnitCircleCompleteness

variable {m : ℕ} [NeZero m]

/-- Parseval `HasSum` identity for `‖f‖ ^ 2` on `ZeroWeightedDirichletSpace unitCircleMeasure m`. -/
theorem hasSum_norm_sq_unitCircleMeasure (f : ZeroWeightedDirichletSpace unitCircleMeasure m) :
    HasSum (fun k : ℕ ↦
        (Nat.choose (k + m) m : ℝ) * ‖taylorCoeffCLM unitCircleMeasure m (k + m) f‖ ^ 2)
      (‖f‖ ^ 2) := by
  rw [norm_sq_eq_weightedDirichletIntegral]
  exact hasSum_weightedDirichletIntegral_unitCircleMeasure f.differentiableOn
    f.eWeightedDirichletIntegral_ne_top

/-- Norm convergence of the shifted Taylor partial sums `S_{m, n} f → f` in
`ZeroWeightedDirichletSpace unitCircleMeasure m`. -/
theorem partialSum_tendsto_unitCircleMeasure (f : ZeroWeightedDirichletSpace unitCircleMeasure m) :
    Tendsto (fun n ↦ ‖partialSumSpace unitCircleMeasure m n f - f‖) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun k ↦
    (Nat.choose (k + m) m : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2
  have hsum : HasSum u (‖f‖ ^ 2) := hasSum_norm_sq_unitCircleMeasure f
  have hnorm_sq : ∀ n : ℕ, ‖partialSumSpace unitCircleMeasure m n f - f‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ k ∈ Finset.range (n + 1), u k := fun n ↦ by
    let g := partialSumSpace unitCircleMeasure m n f - f
    have hcoeff : ∀ k : ℕ, diskTaylorCoeff g k =
        if m + n < k then -diskTaylorCoeff f k else 0 := fun k ↦ by
      rw [show (g : ℂ → ℂ) = (partialSumSpace unitCircleMeasure m n f : ℂ → ℂ) - (f : ℂ → ℂ) from
          rfl,
        diskTaylorCoeff_sub (partialSumSpace unitCircleMeasure m n f).differentiableOn
          f.differentiableOn, diskTaylorCoeff_partialSumSpace]
      by_cases hmk : m ≤ k
      · by_cases hkn : k ≤ m + n
        · simp [hmk, hkn, show ¬(m + n < k) by omega]
        · simp [hmk, hkn, show m + n < k by omega]
      · have hk_lt : k < m := lt_of_not_ge hmk
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hmk), f.coeff_eq_zero hk_lt, sub_zero,
          ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hsum_g : HasSum (fun k : ℕ ↦
        (Nat.choose (k + m) m : ℝ) * ‖diskTaylorCoeff g (k + m)‖ ^ 2) (‖g‖ ^ 2) := by
      rw [norm_sq_eq_weightedDirichletIntegral]
      exact hasSum_weightedDirichletIntegral_unitCircleMeasure g.differentiableOn
        g.eWeightedDirichletIntegral_ne_top
    have hsplit := (hsum_g.summable.sum_add_tsum_nat_add (n + 1)).symm
    rw [hsum_g.tsum_eq] at hsplit
    have hhead : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose (k + m) m : ℝ) * ‖diskTaylorCoeff g (k + m)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [hcoeff (k + m), ite_eq_right_iff.mpr (fun h ↦ by omega), norm_zero, sq, mul_zero,
          mul_zero]
    have htail : (∑' k : ℕ, (Nat.choose (k + (n + 1) + m) m : ℝ) *
          ‖diskTaylorCoeff g (k + (n + 1) + m)‖ ^ 2) =
        ∑' k : ℕ, u (k + (n + 1)) := tsum_congr fun k ↦ by
      rw [hcoeff (k + (n + 1) + m), ite_eq_left_iff.mpr (fun h ↦ by omega), norm_neg]
    have hsplit_u := hsum.summable.sum_add_tsum_nat_add (n + 1)
    rw [hsum.tsum_eq] at hsplit_u
    linarith [hsplit, hhead, htail, hsplit_u]
  have hsum_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), u k) atTop (𝓝 (‖f‖ ^ 2)) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsq_lim : Tendsto (fun n ↦ ‖partialSumSpace unitCircleMeasure m n f - f‖ ^ 2)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub hsum_lim
    rw [sub_self] at h
    exact h.congr fun n ↦ (hnorm_sq n).symm
  have hsqrt := ((Real.continuous_sqrt.tendsto 0).comp hsq_lim).congr fun n ↦
    Real.sqrt_sq (norm_nonneg _)
  rwa [Real.sqrt_zero] at hsqrt

/-- Norm convergence `partialSumCLM unitCircleMeasure m n f → f` in
`ZeroWeightedDirichletSpace unitCircleMeasure m`. -/
theorem partialSumCLM_tendsto_unitCircleMeasure
    (f : ZeroWeightedDirichletSpace unitCircleMeasure m) :
    Tendsto (fun n ↦ partialSumCLM unitCircleMeasure m n f) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp (partialSum_tendsto_unitCircleMeasure f)) ε hε] with n hn
  simpa [dist_eq_norm] using hn

/-- Inner product formula against a monomial under `Complex.unitCircleMeasure`:
`inner ℂ (monomial unitCircleMeasure m k hk) f = C(k, m) * a_k(f)`. -/
theorem inner_monomial_unitCircleMeasure_eq (k : ℕ) (hk : m ≤ k)
    (f : ZeroWeightedDirichletSpace unitCircleMeasure m) :
    inner ℂ (monomial unitCircleMeasure m k hk) f =
      (Nat.choose k m : ℂ) * taylorCoeffCLM unitCircleMeasure m k f := by
  let e := monomial unitCircleMeasure m k hk
  have hlim : Tendsto (fun n ↦ inner ℂ e (partialSumSpace unitCircleMeasure m n f))
      atTop (𝓝 (inner ℂ e f)) :=
    ((innerSL ℂ e).continuous.tendsto f).comp (by
      simpa using partialSumCLM_tendsto_unitCircleMeasure f)
  have hev : ∀ n ≥ k - m, inner ℂ e (partialSumSpace unitCircleMeasure m n f) =
      (Nat.choose k m : ℂ) * taylorCoeffCLM unitCircleMeasure m k f := fun n hn ↦ by
    rw [partialSumSpace_def, inner_sum]
    have hterm : ∀ j : ℕ, inner ℂ e (diskTaylorCoeff f (m + j) •
        monomial unitCircleMeasure m (m + j) (Nat.le_add_right m j)) =
        if j = k - m then (Nat.choose k m : ℂ) * taylorCoeffCLM unitCircleMeasure m k f else 0 := by
      intro j; rw [inner_smul_right, inner_monomial_unitCircleMeasure]
      by_cases hj : j = k - m
      · have hmk : m + j = k := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmk.symm h,
          ite_eq_left_iff.mpr fun h ↦ absurd hj h, taylorCoeffCLM_apply, hmk, mul_comm]
      · have hne : k ≠ m + j := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj, mul_zero]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k - m < n + 1) h
  exact tendsto_nhds_unique hlim (tendsto_atTop_of_eventually_const hev)

/-- Monomials `{z^k : k ≥ m}` span a dense subspace of
`ZeroWeightedDirichletSpace unitCircleMeasure m`. -/
theorem dense_span_monomial_unitCircleMeasure :
    Dense (Submodule.span ℂ (Set.range fun k : ℕ ↦
      monomial unitCircleMeasure m (m + k) (Nat.le_add_right m k)) :
        Set (ZeroWeightedDirichletSpace unitCircleMeasure m)) := by
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (partialSumCLM_tendsto_unitCircleMeasure f) ε hε)
  refine ⟨partialSumSpace unitCircleMeasure m n f, hn n le_rfl, ?_⟩
  rw [SetLike.mem_coe, partialSumSpace_def]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end UnitCircleCompleteness

end ZeroWeightedDirichletSpace

/-! ### Full-Space Polynomial Kernel, Decomposition, and Partial Sums -/

namespace WeightedDirichletSpace

section FullSpaceDecomposition

private lemma eWeightedDirichletIntegral_polynomial_eq_zero (μ : Measure ℂ) {m : ℕ}
    (hm : 1 ≤ m) (c : Fin m → ℂ) :
    eWeightedDirichletIntegral μ m (fun z : ℂ ↦ ∑ k : Fin m, c k * z ^ (k : ℕ)) = 0 := by
  rw [eWeightedDirichletIntegral_of_one_le μ hm]
  have hder : ∀ z : ℂ,
      iteratedDeriv m (fun w : ℂ ↦ ∑ k : Fin m, c k * w ^ (k : ℕ)) z = 0 := fun z ↦ by
    rw [iteratedDeriv_fun_sum (f := fun (k : Fin m) (w : ℂ) ↦ c k * w ^ (k : ℕ)) fun k _ ↦
      (((differentiable_pow (k : ℕ)).const_mul _).contDiff.of_le le_top).contDiffAt]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    change iteratedDeriv m (c k • fun w : ℂ ↦ w ^ (k : ℕ)) z = 0
    rw [iteratedDeriv_const_smul_field, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr k.isLt]
    simp
  simp [hder]

variable (μ : Measure ℂ) (m : ℕ) [NeZero m]

/-- Construct the polynomial element `z ↦ ∑ k : Fin m, c k * z ^ k` in
`WeightedDirichletSpace μ m`. -/
def polynomial (c : Fin m → ℂ) : WeightedDirichletSpace μ m :=
  mkOfDifferentiableOn μ m (fun z : ℂ ↦ ∑ k : Fin m, c k * z ^ (k : ℕ))
    (DifferentiableOn.fun_sum fun k _ ↦
      (differentiableOn_const _).mul (differentiableOn_pow k.val))
    (by
      rw [eWeightedDirichletIntegral_polynomial_eq_zero μ (Nat.succ_le_of_lt (NeZero.pos m))]
      exact ENNReal.zero_ne_top)

/-- Definitional expansion of `WeightedDirichletSpace.polynomial`. -/
theorem polynomial_def (c : Fin m → ℂ) (z : ℂ) :
    polynomial μ m c z =
      (ball (0 : ℂ) 1).indicator (fun w : ℂ ↦ ∑ k : Fin m, c k * w ^ (k : ℕ)) z := rfl

@[simp, grind =]
theorem polynomial_apply_of_mem (c : Fin m → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    polynomial μ m c z = ∑ k : Fin m, c k * z ^ (k : ℕ) :=
  mkOfDifferentiableOn_apply_of_mem μ m _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `WeightedDirichletSpace.polynomial` vanishes. -/
@[grind =]
theorem polynomial_apply_of_notMem (c : Fin m → ℂ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    polynomial μ m c z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem μ m _ _ _ hz

/-- Taylor coefficients of `WeightedDirichletSpace.polynomial`. -/
@[simp]
theorem diskTaylorCoeff_polynomial (c : Fin m → ℂ) (j : ℕ) :
    diskTaylorCoeff (polynomial μ m c) j = if h : j < m then c ⟨j, h⟩ else 0 := by
  have hev : (polynomial μ m c : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
      ∑ k : Fin m, fun w : ℂ ↦ c k * w ^ (k : ℕ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun z hz ↦ by
      simp [hz]
  rw [diskTaylorCoeff_def, hev.iteratedDeriv_eq j, ← diskTaylorCoeff_def,
    diskTaylorCoeff_finset_sum Finset.univ (f := fun (k : Fin m) w ↦ c k * w ^ k.val)
      (fun k _ ↦ by fun_prop)]
  have hterm : ∀ k : Fin m, diskTaylorCoeff (fun w : ℂ ↦ c k * w ^ (k : ℕ)) j =
      if (k : ℕ) = j then c k else 0 := fun k ↦ by
    change diskTaylorCoeff (c k • fun w : ℂ ↦ w ^ (k : ℕ)) j = _
    rw [diskTaylorCoeff_smul, diskTaylorCoeff_pow]
    by_cases hkj : (k : ℕ) = j <;> simp [hkj, Ne.symm]
  simp_rw [hterm]
  by_cases hj : j < m
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne
    · simp
  · simp only [hj, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ k.isLt) hj

/-- Polynomials of degree at most `m - 1` have zero weighted Dirichlet integral. -/
@[simp]
theorem weightedDirichletIntegral_polynomial_eq_zero (c : Fin m → ℂ) :
    weightedDirichletIntegral μ m (polynomial μ m c) = 0 := by
  rw [weightedDirichletIntegral_def,
    eWeightedDirichletIntegral_congr μ m (fun _ hz ↦ polynomial_apply_of_mem μ m c hz),
    eWeightedDirichletIntegral_polynomial_eq_zero μ (Nat.succ_le_of_lt (NeZero.pos m)),
    ENNReal.toReal_zero]

/-- Kernel characterization: `weightedDirichletIntegral μ m f = 0` iff `f` agrees on `ball 0 1`
with a polynomial of degree at most `m - 1`. -/
theorem weightedDirichletIntegral_eq_zero_iff_exists_polynomial [IsFiniteMeasure μ]
    [Fact (0 < μ (sphere (0 : ℂ) 1))] (f : WeightedDirichletSpace μ m) :
    weightedDirichletIntegral μ m f = 0 ↔ ∃ c : Fin m → ℂ, f = polynomial μ m c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
    have hge := (weightedDirichletIntegral_eq_zero_iff_diskTaylorCoeff hm Fact.out f).mp h0
    refine ⟨fun k ↦ diskTaylorCoeff f k, ext fun z hz ↦ ?_⟩
    refine ext_of_diskTaylorCoeff_eq f.differentiableOn (polynomial μ m _).differentiableOn
      (fun j ↦ ?_) hz
    rw [diskTaylorCoeff_polynomial]
    split_ifs with hj
    · rfl
    · exact hge j (Nat.le_of_not_lt hj)
  · rw [hc]; exact weightedDirichletIntegral_polynomial_eq_zero μ m c

/-- Projection of `f : WeightedDirichletSpace μ m` onto its Taylor polynomial of degree `< m`. -/
def polyPart : WeightedDirichletSpace μ m →ₗ[ℂ] WeightedDirichletSpace μ m where
  toFun f := polynomial μ m (fun k ↦ diskTaylorCoeff f k)
  map_add' f g := ext fun z hz ↦ by
    have heq : ((f + g : WeightedDirichletSpace μ m) : ℂ → ℂ) = (f : ℂ → ℂ) + (g : ℂ → ℂ) := rfl
    simp only [add_apply, polynomial_apply_of_mem _ _ _ hz]; rw [heq]
    simp_rw [diskTaylorCoeff_add f.differentiableOn g.differentiableOn, add_mul,
      Finset.sum_add_distrib]
  map_smul' c f := ext fun z hz ↦ by
    have heq : ((c • f : WeightedDirichletSpace μ m) : ℂ → ℂ) = c • (f : ℂ → ℂ) := rfl
    simp only [RingHom.id_apply, smul_apply, polynomial_apply_of_mem _ _ _ hz]
    rw [heq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [diskTaylorCoeff_smul]; ring

/-- Definitional expansion of `WeightedDirichletSpace.polyPart`. -/
theorem polyPart_def (f : WeightedDirichletSpace μ m) :
    polyPart μ m f = polynomial μ m (fun k ↦ diskTaylorCoeff f k) := rfl

/-- Projection of `f : WeightedDirichletSpace μ m` onto `ZeroWeightedDirichletSpace μ m`. -/
def zeroPart : WeightedDirichletSpace μ m →ₗ[ℂ] ZeroWeightedDirichletSpace μ m where
  toFun f := ⟨f - polyPart μ m f, fun k hk ↦ by
    have heq : ((f - polyPart μ m f : WeightedDirichletSpace μ m) : ℂ → ℂ) =
        (f : ℂ → ℂ) - (polyPart μ m f : ℂ → ℂ) := rfl
    rw [heq, diskTaylorCoeff_sub f.differentiableOn (polyPart μ m f).differentiableOn,
      polyPart_def, diskTaylorCoeff_polynomial]
    simp only [hk, ↓reduceDIte, sub_self]⟩
  map_add' f g := by ext z _; simp [map_add]; ring
  map_smul' c f := by ext z _; simp [map_smul]; ring

/-- Definitional expansion of `WeightedDirichletSpace.zeroPart`. -/
theorem zeroPart_def (f : WeightedDirichletSpace μ m) :
    (zeroPart μ m f).toSpace = f - polyPart μ m f := rfl

/-- Direct-sum decomposition `f = polyPart μ m f + (zeroPart μ m f).toSpace`. -/
theorem eq_polyPart_add_zeroPart (f : WeightedDirichletSpace μ m) :
    f = polyPart μ m f + (zeroPart μ m f).toSpace := by ext z _; simp [zeroPart_def]

/-- Canonical `ℂ`-linear isomorphism
`WeightedDirichletSpace μ m ≃ₗ[ℂ] (Fin m → ℂ) × ZeroWeightedDirichletSpace μ m`. -/
def equivProdZero :
    WeightedDirichletSpace μ m ≃ₗ[ℂ] (Fin m → ℂ) × ZeroWeightedDirichletSpace μ m where
  toFun f := (fun k ↦ diskTaylorCoeff f k, zeroPart μ m f)
  invFun p := polynomial μ m p.1 + p.2.toSpace
  map_add' f g := Prod.ext (funext fun k ↦ by
      have heq : ((f + g : WeightedDirichletSpace μ m) : ℂ → ℂ) = (f : ℂ → ℂ) + (g : ℂ → ℂ) := rfl
      dsimp only; rw [heq, diskTaylorCoeff_add f.differentiableOn g.differentiableOn]; rfl)
    (map_add (zeroPart μ m) f g)
  map_smul' c f := Prod.ext (funext fun k ↦ by
      have heq : ((c • f : WeightedDirichletSpace μ m) : ℂ → ℂ) = c • (f : ℂ → ℂ) := rfl
      dsimp only; rw [heq, diskTaylorCoeff_smul]; rfl)
    (map_smul (zeroPart μ m) c f)
  left_inv f := (eq_polyPart_add_zeroPart μ m f).symm
  right_inv p := by
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · have heq : ((polynomial μ m p.1 + p.2.toSpace : WeightedDirichletSpace μ m) : ℂ → ℂ) =
          (polynomial μ m p.1 : ℂ → ℂ) + (p.2.toSpace : ℂ → ℂ) := rfl
      dsimp only; rw [heq, diskTaylorCoeff_add (polynomial μ m p.1).differentiableOn
        p.2.toSpace.differentiableOn, diskTaylorCoeff_polynomial]
      simp [k.isLt, show diskTaylorCoeff p.2.toSpace k = 0 from p.2.coeff_eq_zero k.isLt]
    · have hpoly : zeroPart μ m (polynomial μ m p.1) = 0 := by
        apply ZeroWeightedDirichletSpace.toWeightedDirichletSpace_injective
        ext w hw; simp_rw [ZeroWeightedDirichletSpace.toWeightedDirichletSpace_apply]
        rw [zeroPart_def, sub_apply, polyPart_def, ZeroWeightedDirichletSpace.toSpace_zero,
          zero_apply]
        simp [hw, diskTaylorCoeff_polynomial]
      have hzero_poly : polyPart μ m p.2.toSpace = 0 := by
        ext w hw; simp only [polyPart_def, polynomial_apply_of_mem _ _ _ hw, zero_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [show diskTaylorCoeff p.2.toSpace k = 0 from p.2.coeff_eq_zero k.isLt, zero_mul]
      dsimp only; rw [map_add, hpoly, zero_add]; ext z _
      rw [← ZeroWeightedDirichletSpace.toSpace_apply, zeroPart_def, hzero_poly, sub_zero]; rfl

end FullSpaceDecomposition

/-- The squared augmented Hilbert norm `∑_{k < m} |a_k(f)|^2 + D_{μ, m}(f)` on
`WeightedDirichletSpace μ m`. -/
def augmentedNormSq (μ : Measure ℂ) (m : ℕ) (f : WeightedDirichletSpace μ m) : ℝ :=
  (∑ k : Fin m, ‖diskTaylorCoeff f k‖ ^ 2) + weightedDirichletIntegral μ m f

/-- Definitional expansion of `WeightedDirichletSpace.augmentedNormSq`. -/
theorem augmentedNormSq_def (μ : Measure ℂ) (m : ℕ) (f : WeightedDirichletSpace μ m) :
    augmentedNormSq μ m f =
      (∑ k : Fin m, ‖diskTaylorCoeff f k‖ ^ 2) + weightedDirichletIntegral μ m f := rfl

section FullSpaceNormAndPartialSums

variable (μ : Measure ℂ) (m : ℕ) [NeZero m]

/-- `augmentedNormSq μ m f` splits orthogonally as
`∑_{k < m} |a_k(f)|^2 + ‖zeroPart μ m f‖ ^ 2`. -/
theorem augmentedNormSq_eq_polyPart_add_zeroPart [IsFiniteMeasure μ]
    [Fact (0 < μ (sphere (0 : ℂ) 1))] (f : WeightedDirichletSpace μ m) :
    augmentedNormSq μ m f =
      (∑ k : Fin m, ‖diskTaylorCoeff f k‖ ^ 2) + ‖zeroPart μ m f‖ ^ 2 := by
  rw [augmentedNormSq_def, ZeroWeightedDirichletSpace.norm_sq_eq_weightedDirichletIntegral]
  congr 1; have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
  conv_lhs => rw [eq_polyPart_add_zeroPart μ m f]
  have hrhs : (weightedDirichletIntegral μ m (zeroPart μ m f) : ℂ) =
      weightedDirichletSemiInner μ m (zeroPart μ m f).toSpace (zeroPart μ m f).toSpace :=
    (weightedDirichletSemiInner_self_eq hm (zeroPart μ m f).toSpace).symm
  rw [← Complex.ofReal_inj, ← weightedDirichletSemiInner_self_eq hm, hrhs]
  have hp : weightedDirichletSemiInner μ m (polyPart μ m f) (polyPart μ m f) = 0 := by
    rw [weightedDirichletSemiInner_self_eq hm, polyPart_def]
    exact_mod_cast weightedDirichletIntegral_polynomial_eq_zero μ m _
  have h1 : weightedDirichletSemiInner μ m (zeroPart μ m f).toSpace (polyPart μ m f) = 0 := by
    have hcs := norm_weightedDirichletSemiInner_le hm (zeroPart μ m f).toSpace (polyPart μ m f)
    rw [polyPart_def, weightedDirichletIntegral_polynomial_eq_zero, Real.sqrt_zero, mul_zero] at hcs
    exact norm_eq_zero.mp (le_antisymm hcs (norm_nonneg _))
  have h2 : weightedDirichletSemiInner μ m (polyPart μ m f) (zeroPart μ m f).toSpace = 0 := by
    rw [← weightedDirichletSemiInner_conj_symm (polyPart μ m f) (zeroPart μ m f).toSpace, h1,
      map_zero]
  rw [weightedDirichletSemiInner_add_left hm, weightedDirichletSemiInner_add_right hm,
    weightedDirichletSemiInner_add_right hm]
  simp only [hp, h1, h2, zero_add, add_zero]

/-- Full Taylor partial sum operator `S_N` on `WeightedDirichletSpace μ m`. -/
def fullPartialSum [IsFiniteMeasure μ] (N : ℕ) :
    WeightedDirichletSpace μ m →ₗ[ℂ] WeightedDirichletSpace μ m where
  toFun f := polynomial μ m (fun k ↦ if (k : ℕ) ≤ N then diskTaylorCoeff f k else 0) +
    if m ≤ N then
      (ZeroWeightedDirichletSpace.partialSumSpace μ m (N - m) (zeroPart μ m f)).toSpace
    else 0
  map_add' f g := by
    have hpoly : polynomial μ m (fun k ↦ if (k : ℕ) ≤ N then diskTaylorCoeff (f + g) k else 0) =
        polynomial μ m (fun k ↦ if (k : ℕ) ≤ N then diskTaylorCoeff f k else 0) +
        polynomial μ m (fun k ↦ if (k : ℕ) ≤ N then diskTaylorCoeff g k else 0) := by
      ext z hz; simp only [add_apply, polynomial_apply_of_mem _ _ _ hz, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [diskTaylorCoeff_add f.differentiableOn g.differentiableOn]; split_ifs <;> ring
    change polynomial μ m (fun k ↦ if (k : ℕ) ≤ N then diskTaylorCoeff (f + g) k else 0) + _ = _
    rw [hpoly]; split_ifs
    · simp only [map_add, ZeroWeightedDirichletSpace.toSpace_add]; abel
    · simp
  map_smul' c f := by
    have hpoly : polynomial μ m (fun k ↦ if (k : ℕ) ≤ N then diskTaylorCoeff (c • f) k else 0) =
        c • polynomial μ m (fun k ↦ if (k : ℕ) ≤ N then diskTaylorCoeff f k else 0) := by
      ext z hz; simp only [smul_apply, polynomial_apply_of_mem _ _ _ hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [diskTaylorCoeff_smul]; split_ifs <;> ring
    change polynomial μ m (fun k ↦ if (k : ℕ) ≤ N then diskTaylorCoeff (c • f) k else 0) + _ = _
    rw [hpoly, RingHom.id_apply]; split_ifs
    · simp [map_smul]
    · simp

/-- Definitional expansion of `WeightedDirichletSpace.fullPartialSum`. -/
theorem fullPartialSum_def [IsFiniteMeasure μ] (N : ℕ) (f : WeightedDirichletSpace μ m) :
    fullPartialSum μ m N f =
      polynomial μ m (fun k ↦ if (k : ℕ) ≤ N then diskTaylorCoeff f k else 0) +
        if m ≤ N then
          (ZeroWeightedDirichletSpace.partialSumSpace μ m (N - m) (zeroPart μ m f)).toSpace
        else 0 := rfl

end FullSpaceNormAndPartialSums

end WeightedDirichletSpace

end Complex
