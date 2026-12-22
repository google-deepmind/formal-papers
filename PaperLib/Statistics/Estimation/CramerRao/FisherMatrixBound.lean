module

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parametric Fisher Information Matrix, Multivariate Cramér–Rao, and van Trees Bounds

Dominated parametric estimation theory under standard Lean axioms:

1. **Dominated parametric models and score vectors** (`paramMeasure`, `scoreVec`), including the
   zero-mean score identity (`integral_scoreVec_eq_zero`, `integral_scoreVec_eq_zero_of_dominated`).
2. **Fisher information matrix and structural identities** (`fisherInfoMat`, `scoreOp`), bridged
   to `InformationTheory.fisherMatrix`, with `PosSemidef`, `PosDef` characterization, Bartlett's
   second-derivative identity (`fisherInfoMat_eq_neg_integral_hessian`), exact product and i.i.d.
   additivity (`fisherInfoMat_prod`, `fisherInfoMat_pi_iid`), and data-processing Loewner
   contraction with equality (`fisherInfoMat_map_le_loewner`, `fisherInfoMat_map_eq_iff`).
3. **Multivariate Loewner Cramér–Rao and scalar specialization** (`covMat`, `cramer_rao_loewner`,
   `cramer_rao_loewner_unbiased`, `scalarScore`, `scalarFisherInfo`, `cramer_rao_scalar`,
   `cramer_rao_scalar_eq_iff`, `cramer_rao_scalar_eq_of_expFamily`).
4. **Regularity-light scalar van Trees Bayesian bound** (`priorFisherInfo`,
   `van_trees_bayes_bound`, `van_trees_bayes_bound_mul`).
5. **Non-vacuity witnesses**: 2-parameter Bernoulli product attaining multivariate Cramér–Rao
   equality and Bartlett's identity, and scalar Bernoulli with quartic prior on `[1/4, 3/4]`.

## References

* Mingyao Cui, Qunsong Zeng, Minze Chen, Zhanwei Wang, Tianqi Mao, et al., *Rydberg Atomic
  Receivers for Multi-Band Communications and Sensing*, arXiv:2505.24168 (2025) (source licensed
  under CC0 1.0).
-/

public section

namespace Statistics.Estim

open MeasureTheory Filter Topology Matrix
open scoped ENNReal NNReal RealInnerProductSpace Interval

/-! ### Section 1: Parametric Dominated Models and Score Vector -/

section ParametricModel

variable {Ω Θ : Type*} [MeasurableSpace Ω]

/-- Parametric measure with density `p θ` relative to a dominating measure `ν`, defined by
`ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x))`. -/
noncomputable def paramMeasure (ν : Measure Ω) (p : Θ → Ω → ℝ) (θ : Θ) : Measure Ω :=
  ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x))

/-- Definitional equation for `paramMeasure`. -/
theorem paramMeasure_def (ν : Measure Ω) (p : Θ → Ω → ℝ) (θ : Θ) :
    paramMeasure ν p θ = ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) := by rfl

/-- If `p θ` is a.e. nonnegative, integrable, and integrates to `1` under `ν`, then
`paramMeasure ν p θ` is a probability measure. -/
theorem isProbabilityMeasure_paramMeasure {ν : Measure Ω} {p : Θ → Ω → ℝ} {θ : Θ}
    (hp_nonneg : ∀ᵐ x ∂ν, 0 ≤ p θ x) (hp_int : Integrable (p θ) ν)
    (hp_one : ∫ x, p θ x ∂ν = 1) :
    IsProbabilityMeasure (paramMeasure ν p θ) := by
  refine ⟨?_⟩
  rw [paramMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_int hp_nonneg, hp_one, ENNReal.ofReal_one]

/-- Expectation under `paramMeasure ν p θ` reduces to a density-weighted integral under `ν`. -/
theorem integral_paramMeasure {ν : Measure Ω} {p : Θ → Ω → ℝ} {θ : Θ}
    (hp_meas : AEMeasurable (p θ) ν) (hp_nonneg : ∀ᵐ x ∂ν, 0 ≤ p θ x) (f : Ω → ℝ) :
    ∫ x, f x ∂(paramMeasure ν p θ) = ∫ x, p θ x * f x ∂ν := by
  rw [paramMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hp_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hp_nonneg] with x hx
  simp [ENNReal.toReal_ofReal hx]

/-- Integrability under `paramMeasure ν p θ` is equivalent to integrability of `p θ · * f ·`
under `ν`. -/
theorem integrable_paramMeasure_iff {ν : Measure Ω} {p : Θ → Ω → ℝ} {θ : Θ}
    (hp_meas : AEMeasurable (p θ) ν) (hp_nonneg : ∀ᵐ x ∂ν, 0 ≤ p θ x) {f : Ω → ℝ} :
    Integrable f (paramMeasure ν p θ) ↔ Integrable (fun x ↦ p θ x * f x) ν := by
  rw [paramMeasure_def, integrable_withDensity_iff_integrable_smul₀' hp_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [hp_nonneg] with x hx
  simp [ENNReal.toReal_ofReal hx]

/-- Almost-everywhere properties under `ν` transfer to `paramMeasure ν p θ`. -/
theorem ae_paramMeasure_of_ae {ν : Measure Ω} {p : Θ → Ω → ℝ} {θ : Θ} {P : Ω → Prop}
    (h : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂(paramMeasure ν p θ), P x :=
  (withDensity_absolutelyContinuous ν _).ae_le h

end ParametricModel

section ScoreVector

variable {Ω ι : Type*} [DecidableEq ι]

/-- Coordinate score vector of a parametric density family `p : (ι → ℝ) → Ω → ℝ` at parameter
`θ` and observation `x`: the `i`-th entry is the directional Fréchet derivative of
`t ↦ Real.log (p t x)` along `Pi.single i 1`. -/
noncomputable def scoreVec (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) (x : Ω) : ι → ℝ :=
  fun i ↦ fderiv ℝ (fun t ↦ Real.log (p t x)) θ (Pi.single i 1)

/-- Definitional equation for `scoreVec`. -/
theorem scoreVec_def (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) (x : Ω) :
    scoreVec p θ x = fun i ↦ fderiv ℝ (fun t ↦ Real.log (p t x)) θ (Pi.single i 1) := by rfl

@[simp]
theorem scoreVec_apply (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) (x : Ω) (i : ι) :
    scoreVec p θ x i = fderiv ℝ (fun t ↦ Real.log (p t x)) θ (Pi.single i 1) := by rfl

/-- When `t ↦ p t x` is differentiable at `θ` with `0 < p θ x`, the `i`-th score coordinate equals
the ratio of the `i`-th partial derivative of `p` to `p θ x`. -/
theorem scoreVec_eq_fderiv_div [Finite ι] {p : (ι → ℝ) → Ω → ℝ} {θ : ι → ℝ} {x : Ω} (i : ι)
    (hp : DifferentiableAt ℝ (fun t ↦ p t x) θ) (hpos : 0 < p θ x) :
    scoreVec p θ x i = fderiv ℝ (fun t ↦ p t x) θ (Pi.single i 1) / p θ x := by
  let _ := Fintype.ofFinite ι
  have hlog : HasFDerivAt (fun t ↦ Real.log (p t x))
      ((p θ x)⁻¹ • fderiv ℝ (fun t ↦ p t x) θ) θ := hp.hasFDerivAt.log hpos.ne'
  rw [scoreVec_apply, hlog.fderiv]
  simp [div_eq_inv_mul]

/-- The dot product of any direction `v : ι → ℝ` with `scoreVec p θ x` equals the Fréchet
derivative of `t ↦ Real.log (p t x)` evaluated at `v`. -/
theorem dotProduct_scoreVec_eq_fderiv_log [Fintype ι]
    (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) (x : Ω) (v : ι → ℝ) :
    v ⬝ᵥ scoreVec p θ x = fderiv ℝ (fun t ↦ Real.log (p t x)) θ v := by
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp [dotProduct, scoreVec_apply, smul_eq_mul]

/-- Additivity of the score vector under product densities. -/
theorem scoreVec_prod_apply [Finite ι] {Ω₁ Ω₂ : Type*}
    {p₁ : (ι → ℝ) → Ω₁ → ℝ} {p₂ : (ι → ℝ) → Ω₂ → ℝ}
    {θ : ι → ℝ} {x : Ω₁} {y : Ω₂} (i : ι)
    (hp₁ : DifferentiableAt ℝ (fun t ↦ p₁ t x) θ)
    (hp₂ : DifferentiableAt ℝ (fun t ↦ p₂ t y) θ)
    (hpos₁ : 0 < p₁ θ x) (hpos₂ : 0 < p₂ θ y) :
    scoreVec (fun t z ↦ p₁ t z.1 * p₂ t z.2) θ (x, y) i =
      scoreVec p₁ θ x i + scoreVec p₂ θ y i := by
  let _ := Fintype.ofFinite ι
  have hmul : HasFDerivAt (fun t ↦ p₁ t x * p₂ t y)
      (p₁ θ x • fderiv ℝ (fun t ↦ p₂ t y) θ + p₂ θ y • fderiv ℝ (fun t ↦ p₁ t x) θ) θ :=
    hp₁.hasFDerivAt.fun_mul hp₂.hasFDerivAt
  rw [scoreVec_eq_fderiv_div i hmul.differentiableAt (mul_pos hpos₁ hpos₂), hmul.fderiv,
    scoreVec_eq_fderiv_div i hp₁ hpos₁, scoreVec_eq_fderiv_div i hp₂ hpos₂]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  field_simp [hpos₁.ne', hpos₂.ne']
  ring

/-- Zero-mean score identity from differentiation under the integral sign along `Pi.single i 1`. -/
theorem integral_scoreVec_eq_zero [Finite ι] [MeasurableSpace Ω] {ν : Measure Ω}
    {p : (ι → ℝ) → Ω → ℝ} {θ : ι → ℝ} (i : ι)
    (hp_meas : AEMeasurable (p θ) ν) (hp_pos : ∀ᵐ x ∂ν, 0 < p θ x)
    (hp_diff : ∀ᵐ x ∂ν, DifferentiableAt ℝ (fun u ↦ p u x) θ)
    (hconst : ∀ᶠ t in 𝓝 (0 : ℝ), ∫ x, p (θ + t • Pi.single i 1) x ∂ν = 1)
    (hdiff : HasDerivAt (fun t : ℝ ↦ ∫ x, p (θ + t • Pi.single i 1) x ∂ν)
      (∫ x, fderiv ℝ (fun u ↦ p u x) θ (Pi.single i 1) ∂ν) 0) :
    ∫ x, scoreVec p θ x i ∂(paramMeasure ν p θ) = 0 := by
  have h0 : ∫ x, fderiv ℝ (fun u ↦ p u x) θ (Pi.single i 1) ∂ν = 0 :=
    hdiff.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst)
  rw [integral_paramMeasure hp_meas (hp_pos.mono fun _ h ↦ h.le), ← h0]
  refine integral_congr_ae ?_
  filter_upwards [hp_pos, hp_diff] with x hpos hdx
  rw [scoreVec_eq_fderiv_div i hdx hpos, mul_div_cancel₀ _ hpos.ne']

/-- Dominated-convergence criterion for the zero-mean score identity, deriving differentiation
under the integral sign from an integrable dominating bound on partial derivatives. -/
theorem integral_scoreVec_eq_zero_of_dominated [Finite ι] [MeasurableSpace Ω] {ν : Measure Ω}
    {p : (ι → ℝ) → Ω → ℝ} {θ : ι → ℝ} (i : ι) {s : Set ℝ} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ))
    (hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun x ↦ p (θ + t • Pi.single i 1) x) ν)
    (hF_int : Integrable (p θ) ν)
    (hF'_meas : AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun u ↦ p u x) θ (Pi.single i 1)) ν)
    (hbound : ∀ᵐ x ∂ν, ∀ t ∈ s,
      ‖fderiv ℝ (fun u ↦ p u x) (θ + t • Pi.single i 1) (Pi.single i 1)‖ ≤ bound x)
    (hbound_int : Integrable bound ν)
    (hF_diff : ∀ᵐ x ∂ν, ∀ t ∈ s, DifferentiableAt ℝ (fun u ↦ p u x) (θ + t • Pi.single i 1))
    (hp_pos : ∀ᵐ x ∂ν, 0 < p θ x)
    (hconst : ∀ᶠ t in 𝓝 (0 : ℝ), ∫ x, p (θ + t • Pi.single i 1) x ∂ν = 1) :
    ∫ x, scoreVec p θ x i ∂(paramMeasure ν p θ) = 0 := by
  let _ := Fintype.ofFinite ι
  have hderiv : ∀ᵐ x ∂ν, ∀ t ∈ s,
      HasDerivAt (fun r : ℝ ↦ p (θ + r • Pi.single i 1) x)
        (fderiv ℝ (fun u ↦ p u x) (θ + t • Pi.single i 1) (Pi.single i 1)) t := by
    filter_upwards [hF_diff] with x hx t ht
    have hline : HasDerivAt (fun r : ℝ ↦ θ + r • Pi.single i (1 : ℝ)) (Pi.single i 1) t := by
      simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add θ
    exact (hx t ht).hasFDerivAt.comp_hasDerivAt t hline
  have hdiff_raw := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (by simpa using hF_int) (by simpa using hF'_meas) hbound hbound_int hderiv
  exact integral_scoreVec_eq_zero i hF_int.aestronglyMeasurable.aemeasurable hp_pos
    (by filter_upwards [hF_diff] with x hx; simpa using hx 0 (mem_of_mem_nhds hs))
    hconst (by simpa using hdiff_raw.2)

end ScoreVector

/-! ### Section 2: Fisher Information Matrix and Structural Identities -/

section FisherInfoMatrix

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]

/-- Parametric Fisher information matrix `I(θ)ᵢⱼ = ∫ scoreVec p θ x i * scoreVec p θ x j ∂μ`. -/
noncomputable def fisherInfoMat (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ x, scoreVec p θ x i * scoreVec p θ x j ∂μ

/-- Definitional equation for `fisherInfoMat`. -/
theorem fisherInfoMat_def (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) :
    fisherInfoMat μ p θ =
      Matrix.of fun i j ↦ ∫ x, scoreVec p θ x i * scoreVec p θ x j ∂μ := by rfl

@[simp]
theorem fisherInfoMat_apply (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) (i j : ι) :
    fisherInfoMat μ p θ i j = ∫ x, scoreVec p θ x i * scoreVec p θ x j ∂μ := by rfl

/-- The Fisher information matrix equals its own transpose. -/
theorem fisherInfoMat_transpose (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) :
    (fisherInfoMat μ p θ)ᵀ = fisherInfoMat μ p θ := by
  ext i j; simp only [transpose_apply, fisherInfoMat_apply, mul_comm]

/-- The Fisher information matrix is symmetric. -/
theorem isSymm_fisherInfoMat (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) :
    (fisherInfoMat μ p θ).IsSymm := fisherInfoMat_transpose μ p θ

/-- The Fisher information matrix is Hermitian (as a real symmetric matrix). -/
theorem isHermitian_fisherInfoMat (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) :
    (fisherInfoMat μ p θ).IsHermitian := isSymm_fisherInfoMat μ p θ

/-- Continuous linear score operator `(ι → ℝ) →L[ℝ] Lp ℝ 2 μ` lifting `scoreVec p θ` when every
score coordinate belongs to `L²(μ)`. -/
noncomputable def scoreOp [Fintype ι] (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ)
    (hmem : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ) :
    (ι → ℝ) →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∑ i : ι, v i • (hmem i).toLp (fun x ↦ scoreVec p θ x i)
      map_add' := fun v w ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [Finset.smul_sum, smul_smul] }

/-- Evaluation formula for `scoreOp`. -/
@[simp]
theorem scoreOp_apply [Fintype ι] (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ)
    (hmem : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ) (v : ι → ℝ) :
    scoreOp μ p θ hmem v = ∑ i : ι, v i • (hmem i).toLp (fun x ↦ scoreVec p θ x i) := by rfl

/-- Evaluation of `scoreOp` on a standard basis vector `Pi.single i 1`. -/
theorem scoreOp_single [Fintype ι] (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ)
    (hmem : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ) (i : ι) :
    scoreOp μ p θ hmem (Pi.single i 1) = (hmem i).toLp (fun x ↦ scoreVec p θ x i) := by
  rw [scoreOp_apply]; simp [Pi.single_apply]

omit [DecidableEq ι] in
private theorem memLp_dotProduct [Fintype ι] {μ : Measure Ω} {f : Ω → ι → ℝ}
    (hf : ∀ i : ι, MemLp (fun x ↦ f x i) 2 μ) (v : ι → ℝ) :
    MemLp (fun x ↦ v ⬝ᵥ f x) 2 μ := by
  classical
  have : ∀ s : Finset ι, MemLp (fun x ↦ ∑ i ∈ s, v i * f x i) 2 μ := fun s ↦
    Finset.induction_on s (by simp) fun a s ha ih ↦ by
      simp_rw [Finset.sum_insert ha]; exact ((hf a).const_mul (v a)).add ih
  simpa [dotProduct] using this Finset.univ

private theorem scoreOp_ae_eq [Fintype ι] (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ)
    (hmem : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ) (v : ι → ℝ) :
    (scoreOp μ p θ hmem v) =ᵐ[μ] fun x ↦ v ⬝ᵥ scoreVec p θ x := by
  have hsum : ∀ s : Finset ι,
      ((∑ i ∈ s, v i • (hmem i).toLp (fun x ↦ scoreVec p θ x i) : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
        fun x ↦ ∑ i ∈ s, v i * scoreVec p θ x i := fun s ↦ by
    refine Finset.induction_on s ?_ fun a s ha ih ↦ ?_
    · filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      simpa only [Finset.sum_empty, Pi.zero_apply] using hx
    · rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (v a • (hmem a).toLp (fun x ↦ scoreVec p θ x a))
          (∑ i ∈ s, v i • (hmem i).toLp (fun x ↦ scoreVec p θ x i)),
        Lp.coeFn_smul (v a) ((hmem a).toLp (fun x ↦ scoreVec p θ x a)),
        (hmem a).coeFn_toLp, ih] with x hx1 hx2 hx3 hx4
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, hx3, hx4, smul_eq_mul, Finset.sum_insert ha]
  simpa [scoreOp_apply, dotProduct] using hsum Finset.univ

/-- Bridge between the concrete parametric `fisherInfoMat` and the abstract operator-theoretic
`InformationTheory.fisherMatrix` of `scoreOp`. -/
theorem fisherInfoMat_eq_fisherMatrix [Fintype ι] (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ)
    (hmem : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ) :
    fisherInfoMat μ p θ = InformationTheory.fisherMatrix (scoreOp μ p θ hmem) := by
  ext i j
  rw [fisherInfoMat_apply, InformationTheory.fisherMatrix_apply_eq_integral,
    scoreOp_single, scoreOp_single]
  refine integral_congr_ae ?_
  filter_upwards [(hmem i).coeFn_toLp, (hmem j).coeFn_toLp] with x hi hj; rw [hi, hj]

/-- The Fisher information matrix is positive semidefinite whenever every score coordinate is
square-integrable. -/
theorem posSemidef_fisherInfoMat [Finite ι] {μ : Measure Ω} {p : (ι → ℝ) → Ω → ℝ} {θ : ι → ℝ}
    (hmem : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ) :
    (fisherInfoMat μ p θ).PosSemidef := by
  let _ := Fintype.ofFinite ι
  rw [fisherInfoMat_eq_fisherMatrix μ p θ hmem]
  exact InformationTheory.posSemidef_fisherMatrix (scoreOp μ p θ hmem)

/-- Quadratic form of the Fisher information matrix:
`v ⬝ᵥ (fisherInfoMat μ p θ *ᵥ v) = ∫ x, (v ⬝ᵥ scoreVec p θ x) ^ 2 ∂μ`. -/
theorem dotProduct_mulVec_fisherInfoMat_self [Fintype ι]
    {μ : Measure Ω} {p : (ι → ℝ) → Ω → ℝ} {θ : ι → ℝ}
    (hmem : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ) (v : ι → ℝ) :
    v ⬝ᵥ (fisherInfoMat μ p θ *ᵥ v) = ∫ x, (v ⬝ᵥ scoreVec p θ x) ^ 2 ∂μ := by
  rw [fisherInfoMat_eq_fisherMatrix μ p θ hmem,
    InformationTheory.dotProduct_mulVec_fisherMatrix_self]
  have hnorm : ‖scoreOp μ p θ hmem v‖ ^ 2 = ∫ x, ((scoreOp μ p θ hmem v) x) ^ 2 ∂μ := by
    simpa [RCLike.inner_apply, real_inner_self_eq_norm_sq, sq] using
      L2.inner_def (𝕜 := ℝ) (scoreOp μ p θ hmem v) (scoreOp μ p θ hmem v)
  rw [hnorm]
  exact integral_congr_ae ((scoreOp_ae_eq μ p θ hmem v).mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Positive definiteness characterization: `fisherInfoMat μ p θ` is positive definite if and only
if the score coordinates are `μ`-a.e. linearly independent. -/
theorem posDef_fisherInfoMat_iff [Fintype ι] {μ : Measure Ω} {p : (ι → ℝ) → Ω → ℝ} {θ : ι → ℝ}
    (hmem : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ) :
    (fisherInfoMat μ p θ).PosDef ↔
      ∀ v : ι → ℝ, (∀ᵐ x ∂μ, v ⬝ᵥ scoreVec p θ x = 0) → v = 0 := by
  rw [fisherInfoMat_eq_fisherMatrix μ p θ hmem,
    InformationTheory.posDef_fisherMatrix_iff_injective, injective_iff_map_eq_zero]
  refine ⟨fun hinj v hv ↦ hinj v (Lp.ext ?_), fun h v hv ↦ h v ?_⟩
  · filter_upwards [scoreOp_ae_eq μ p θ hmem v, hv, Lp.coeFn_zero ℝ 2 μ] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  · filter_upwards [scoreOp_ae_eq μ p θ hmem v, Lp.coeFn_zero ℝ 2 μ] with x h1 h3
    rw [← h1, hv, h3]; rfl

/-- Bartlett's second-derivative identity: under differentiation under the integral sign of the
zero-mean score identity `∫ x, p t x * scoreVec p t x i ∂ν = 0`, the Fisher information matrix
equals minus the expected Hessian of the log-likelihood. -/
theorem fisherInfoMat_eq_neg_integral_hessian [Finite ι] {ν : Measure Ω} {p : (ι → ℝ) → Ω → ℝ}
    {θ : ι → ℝ} (i j : ι)
    (hp_meas : AEMeasurable (p θ) ν) (hp_pos : ∀ᵐ x ∂ν, 0 < p θ x)
    (hp_diff : ∀ᵐ x ∂ν, DifferentiableAt ℝ (fun u ↦ p u x) θ)
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∫ x, p (θ + t • Pi.single j 1) x * scoreVec p (θ + t • Pi.single j 1) x i ∂ν = 0)
    (hdiff : HasDerivAt
      (fun t : ℝ ↦
        ∫ x, p (θ + t • Pi.single j 1) x * scoreVec p (θ + t • Pi.single j 1) x i ∂ν)
      (∫ x, (fderiv ℝ (fun u ↦ p u x) θ (Pi.single j 1) * scoreVec p θ x i +
        p θ x * fderiv ℝ (fun u ↦ scoreVec p u x i) θ (Pi.single j 1)) ∂ν) 0)
    (hint₁ : Integrable (fun x ↦ scoreVec p θ x i * scoreVec p θ x j) (paramMeasure ν p θ))
    (hint₂ : Integrable
      (fun x ↦ fderiv ℝ (fun u ↦ scoreVec p u x i) θ (Pi.single j 1)) (paramMeasure ν p θ)) :
    fisherInfoMat (paramMeasure ν p θ) p θ i j =
      -∫ x, fderiv ℝ (fun u ↦ scoreVec p u x i) θ (Pi.single j 1) ∂(paramMeasure ν p θ) := by
  have hp_nn : ∀ᵐ x ∂ν, 0 ≤ p θ x := hp_pos.mono fun _ h ↦ h.le
  have h0 : ∫ x, (fderiv ℝ (fun u ↦ p u x) θ (Pi.single j 1) * scoreVec p θ x i +
        p θ x * fderiv ℝ (fun u ↦ scoreVec p u x i) θ (Pi.single j 1)) ∂ν = 0 :=
    hdiff.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  have hrew : ∫ x, (fderiv ℝ (fun u ↦ p u x) θ (Pi.single j 1) * scoreVec p θ x i +
        p θ x * fderiv ℝ (fun u ↦ scoreVec p u x i) θ (Pi.single j 1)) ∂ν =
      ∫ x, (p θ x * (scoreVec p θ x i * scoreVec p θ x j) +
        p θ x * fderiv ℝ (fun u ↦ scoreVec p u x i) θ (Pi.single j 1)) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hp_pos, hp_diff] with x hpos hdx
    rw [scoreVec_eq_fderiv_div j hdx hpos]; field_simp [hpos.ne']
  rw [hrew, integral_add ((integrable_paramMeasure_iff hp_meas hp_nn).mp hint₁)
      ((integrable_paramMeasure_iff hp_meas hp_nn).mp hint₂),
    ← integral_paramMeasure hp_meas hp_nn, ← integral_paramMeasure hp_meas hp_nn] at h0
  rw [fisherInfoMat_apply]; linarith

/-- Exact additivity of the Fisher information matrix for independent observations with product
density `p₁ θ z.1 * p₂ θ z.2`. -/
theorem fisherInfoMat_prod [Finite ι] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {p₁ : (ι → ℝ) → Ω₁ → ℝ} {p₂ : (ι → ℝ) → Ω₂ → ℝ} {θ : ι → ℝ}
    (hp₁ : ∀ᵐ x ∂μ₁, DifferentiableAt ℝ (fun t ↦ p₁ t x) θ ∧ 0 < p₁ θ x)
    (hp₂ : ∀ᵐ y ∂μ₂, DifferentiableAt ℝ (fun t ↦ p₂ t y) θ ∧ 0 < p₂ θ y)
    (hmem₁ : ∀ i : ι, MemLp (fun x ↦ scoreVec p₁ θ x i) 2 μ₁)
    (hmem₂ : ∀ i : ι, MemLp (fun y ↦ scoreVec p₂ θ y i) 2 μ₂)
    (hzero₁ : ∀ i : ι, ∫ x, scoreVec p₁ θ x i ∂μ₁ = 0)
    (hzero₂ : ∀ i : ι, ∫ y, scoreVec p₂ θ y i ∂μ₂ = 0) :
    fisherInfoMat (μ₁.prod μ₂) (fun t z ↦ p₁ t z.1 * p₂ t z.2) θ =
      fisherInfoMat μ₁ p₁ θ + fisherInfoMat μ₂ p₂ θ := by
  ext i j; simp only [fisherInfoMat_apply, Matrix.add_apply]
  have hi11 : Integrable (fun z : Ω₁ × Ω₂ ↦
      (scoreVec p₁ θ z.1 i * scoreVec p₁ θ z.1 j) * 1) (μ₁.prod μ₂) :=
    ((hmem₁ i).integrable_mul (hmem₁ j)).mul_prod (integrable_const (1 : ℝ))
  have hi12 : Integrable (fun z : Ω₁ × Ω₂ ↦
      scoreVec p₁ θ z.1 i * scoreVec p₂ θ z.2 j) (μ₁.prod μ₂) :=
    ((hmem₁ i).integrable one_le_two).mul_prod ((hmem₂ j).integrable one_le_two)
  have hi21 : Integrable (fun z : Ω₁ × Ω₂ ↦
      scoreVec p₁ θ z.1 j * scoreVec p₂ θ z.2 i) (μ₁.prod μ₂) :=
    ((hmem₁ j).integrable one_le_two).mul_prod ((hmem₂ i).integrable one_le_two)
  have hi22 : Integrable (fun z : Ω₁ × Ω₂ ↦
      1 * (scoreVec p₂ θ z.2 i * scoreVec p₂ θ z.2 j)) (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).mul_prod ((hmem₂ i).integrable_mul (hmem₂ j))
  have hcongr : ∫ z, scoreVec (fun t w ↦ p₁ t w.1 * p₂ t w.2) θ z i *
        scoreVec (fun t w ↦ p₁ t w.1 * p₂ t w.2) θ z j ∂(μ₁.prod μ₂) =
      ∫ z, ((((scoreVec p₁ θ z.1 i * scoreVec p₁ θ z.1 j) * 1 +
          scoreVec p₁ θ z.1 i * scoreVec p₂ θ z.2 j) +
        scoreVec p₁ θ z.1 j * scoreVec p₂ θ z.2 i) +
        1 * (scoreVec p₂ θ z.2 i * scoreVec p₂ θ z.2 j)) ∂(μ₁.prod μ₂) := by
    refine integral_congr_ae ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂)).ae hp₁,
      (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂)).ae hp₂]
      with ⟨x, y⟩ ⟨hd1, hp1⟩ ⟨hd2, hp2⟩
    rw [scoreVec_prod_apply i hd1 hd2 hp1 hp2, scoreVec_prod_apply j hd1 hd2 hp1 hp2]; ring
  rw [hcongr, integral_add (by exact (hi11.add hi12).add hi21) hi22,
    integral_add (by exact hi11.add hi12) hi21, integral_add hi11 hi12,
    integral_prod_mul (fun x ↦ scoreVec p₁ θ x i * scoreVec p₁ θ x j) (fun _ ↦ (1 : ℝ)),
    integral_prod_mul (fun x ↦ scoreVec p₁ θ x i) (fun y ↦ scoreVec p₂ θ y j),
    integral_prod_mul (fun x ↦ scoreVec p₁ θ x j) (fun y ↦ scoreVec p₂ θ y i),
    integral_prod_mul (fun _ ↦ (1 : ℝ)) (fun y ↦ scoreVec p₂ θ y i * scoreVec p₂ θ y j),
    hzero₁ i, hzero₂ j, hzero₁ j, hzero₂ i]
  simp

omit [MeasurableSpace Ω] in
private theorem scoreVec_finset_prod_apply [Finite ι] {κ : Type*} (s : Finset κ)
    {p : (ι → ℝ) → Ω → ℝ} {θ : ι → ℝ} {z : κ → Ω} (i : ι)
    (hp : ∀ k ∈ s, DifferentiableAt ℝ (fun t ↦ p t (z k)) θ ∧ 0 < p θ (z k)) :
    DifferentiableAt ℝ (fun t ↦ ∏ k ∈ s, p t (z k)) θ ∧
      scoreVec (fun t (w : κ → Ω) ↦ ∏ k ∈ s, p t (w k)) θ z i =
        ∑ k ∈ s, scoreVec p θ (z k) i := by
  classical
  let _ := Fintype.ofFinite ι
  induction s using Finset.induction_on with
  | empty => exact ⟨differentiableAt_const _, by simp [scoreVec_apply]⟩
  | insert a s ha ih =>
    have ha_p := hp a (Finset.mem_insert_self a s)
    have hs_p := fun k hk ↦ hp k (Finset.mem_insert_of_mem hk)
    obtain ⟨hprod_diff, hprod_eq⟩ := ih hs_p
    have hmul_eq : (fun t ↦ ∏ k ∈ insert a s, p t (z k)) =
        fun t ↦ p t (z a) * ∏ k ∈ s, p t (z k) := funext fun _ ↦ Finset.prod_insert ha
    refine ⟨by rw [hmul_eq]; exact ha_p.1.fun_mul hprod_diff, ?_⟩
    have hstep : scoreVec (fun t (w : κ → Ω) ↦ ∏ k ∈ insert a s, p t (w k)) θ z i =
        scoreVec (fun t (w : Ω × (κ → Ω)) ↦ p t w.1 * ∏ k ∈ s, p t (w.2 k)) θ (z a, z) i := by
      simp only [scoreVec_apply, Finset.prod_insert ha]
    rw [hstep, scoreVec_prod_apply (p₁ := p) (p₂ := fun t (w : κ → Ω) ↦ ∏ k ∈ s, p t (w k))
      i ha_p.1 hprod_diff ha_p.2 (Finset.prod_pos fun k hk ↦ (hs_p k hk).2),
      Finset.sum_insert ha, hprod_eq]

/-- Exact linear scaling of the Fisher information matrix for `n` i.i.d. observations:
`fisherInfoMat (Measure.pi fun _ : κ ↦ μ) (fun t z ↦ ∏ k, p t (z k)) θ =
  (Fintype.card κ : ℝ) • fisherInfoMat μ p θ`. -/
theorem fisherInfoMat_pi_iid [Finite ι] {κ : Type*} [Fintype κ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : (ι → ℝ) → Ω → ℝ} {θ : ι → ℝ}
    (hp : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun t ↦ p t x) θ ∧ 0 < p θ x)
    (hmem : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ)
    (hzero : ∀ i : ι, ∫ x, scoreVec p θ x i ∂μ = 0) :
    fisherInfoMat (Measure.pi fun _ : κ ↦ μ) (fun t z ↦ ∏ k : κ, p t (z k)) θ =
      (Fintype.card κ : ℝ) • fisherInfoMat μ p θ := by
  classical
  let μpi : Measure (κ → Ω) := Measure.pi fun _ : κ ↦ μ
  ext i j; simp only [fisherInfoMat_apply, Matrix.smul_apply, smul_eq_mul]
  have hae_all : ∀ᵐ z ∂μpi, ∀ k : κ, DifferentiableAt ℝ (fun t ↦ p t (z k)) θ ∧ 0 < p θ (z k) :=
    ae_all_iff.mpr fun k ↦ (measurePreserving_eval (fun _ : κ ↦ μ) k).quasiMeasurePreserving.ae hp
  have hcongr : ∫ z, scoreVec (fun t w ↦ ∏ k : κ, p t (w k)) θ z i *
        scoreVec (fun t w ↦ ∏ k : κ, p t (w k)) θ z j ∂μpi =
      ∫ z, ∑ k : κ, ∑ l : κ, scoreVec p θ (z k) i * scoreVec p θ (z l) j ∂μpi := by
    refine integral_congr_ae (hae_all.mono fun z hz ↦ ?_)
    dsimp only
    rw [(scoreVec_finset_prod_apply Finset.univ i (fun k _ ↦ hz k)).2,
      (scoreVec_finset_prod_apply Finset.univ j (fun k _ ↦ hz k)).2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  have hint_pair : ∀ k l : κ,
      Integrable (fun z : κ → Ω ↦ scoreVec p θ (z k) i * scoreVec p θ (z l) j) μpi := fun k l ↦
    ((hmem i).comp_measurePreserving (measurePreserving_eval (fun _ : κ ↦ μ) k)).integrable_mul
      ((hmem j).comp_measurePreserving (measurePreserving_eval (fun _ : κ ↦ μ) l))
  rw [hcongr, integral_finsetSum Finset.univ (fun k _ ↦ integrable_finsetSum _ fun l _ ↦
    hint_pair k l)]
  have hterm : ∀ k : κ, ∫ z, (∑ l : κ, scoreVec p θ (z k) i * scoreVec p θ (z l) j) ∂μpi =
      ∫ x, scoreVec p θ x i * scoreVec p θ x j ∂μ := fun k ↦ by
    rw [integral_finsetSum Finset.univ (fun l _ ↦ hint_pair k l), Finset.sum_eq_single k]
    · have hmp := measurePreserving_eval (fun _ : κ ↦ μ) k
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (f := fun x ↦ scoreVec p θ x i * scoreVec p θ x j)
        (by rw [hmp.map_eq]; exact (hmem i).aestronglyMeasurable.mul (hmem j).aestronglyMeasurable)]
    · intro l _ hlk
      let f : κ → Ω → ℝ := fun m x ↦
        if m = k then scoreVec p θ x i else if m = l then scoreVec p θ x j else 1
      have hprod_eq : (fun z : κ → Ω ↦ scoreVec p θ (z k) i * scoreVec p θ (z l) j) =
          fun z ↦ ∏ m : κ, f m (z m) := funext fun z ↦ by
        rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ f m (z m)) (Finset.mem_univ k),
          ← Finset.mul_prod_erase (Finset.univ.erase k) (fun m ↦ f m (z m))
            (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩),
          Finset.prod_eq_one fun m hm ↦ by
            simp only [Finset.mem_erase] at hm; simp [f, hm.1, hm.2.1], mul_one]
        simp [f, hlk]
      rw [hprod_eq, integral_fintype_prod_eq_prod f]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp only [f, ↓reduceIte]; exact hzero i)
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  simp_rw [hterm]; simp [Finset.sum_const, nsmul_eq_mul]

private theorem fisherInfoMat_map_pythagoras [Fintype ι] {𝒴 : Type*} [MeasurableSpace 𝒴]
    {μ : Measure Ω} {T : Ω → 𝒴} (hT : AEMeasurable T μ)
    {p : (ι → ℝ) → Ω → ℝ} {q : (ι → ℝ) → 𝒴 → ℝ} {θ : ι → ℝ}
    (hmem_p : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ)
    (hmem_q : ∀ i : ι, MemLp (fun y ↦ scoreVec q θ y i) 2 (μ.map T))
    (hproj : ∀ (i : ι) (f : 𝒴 → ℝ), MemLp f 2 (μ.map T) →
      ∫ x, f (T x) * scoreVec p θ x i ∂μ = ∫ y, f y * scoreVec q θ y i ∂(μ.map T))
    (v : ι → ℝ) :
    v ⬝ᵥ ((fisherInfoMat μ p θ - fisherInfoMat (μ.map T) q θ) *ᵥ v) =
      ∫ x, (v ⬝ᵥ scoreVec p θ x - v ⬝ᵥ scoreVec q θ (T x)) ^ 2 ∂μ := by
  let sp : Ω → ℝ := fun x ↦ v ⬝ᵥ scoreVec p θ x
  let sqy : 𝒴 → ℝ := fun y ↦ v ⬝ᵥ scoreVec q θ y
  have hlp_p : MemLp sp 2 μ := memLp_dotProduct hmem_p v
  have hlp_q : MemLp sqy 2 (μ.map T) := memLp_dotProduct hmem_q v
  have hlp_qT : MemLp (fun x ↦ sqy (T x)) 2 μ := hlp_q.comp_of_map hT
  have hint_p : ∀ i : ι, Integrable (fun x ↦ v i * (sqy (T x) * scoreVec p θ x i)) μ :=
    fun i ↦ (hlp_qT.integrable_mul (hmem_p i)).const_mul (v i)
  have hint_q : ∀ i : ι, Integrable (fun y ↦ v i * (sqy y * scoreVec q θ y i)) (μ.map T) :=
    fun i ↦ (hlp_q.integrable_mul (hmem_q i)).const_mul (v i)
  have hcross : ∫ x, sqy (T x) * sp x ∂μ = ∫ y, (sqy y) ^ 2 ∂(μ.map T) := by
    calc ∫ x, sqy (T x) * sp x ∂μ
        = ∫ x, ∑ i : ι, v i * (sqy (T x) * scoreVec p θ x i) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            simp only [sp, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = ∑ i : ι, v i * ∫ x, sqy (T x) * scoreVec p θ x i ∂μ := by
          rw [integral_finsetSum Finset.univ fun i _ ↦ hint_p i]
          exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
      _ = ∑ i : ι, v i * ∫ y, sqy y * scoreVec q θ y i ∂(μ.map T) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hproj i sqy hlp_q]
      _ = ∫ y, (sqy y) ^ 2 ∂(μ.map T) := by
          simp_rw [← integral_const_mul]
          rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_q i]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp only [sq, sqy, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmap_sq : ∫ x, (sqy (T x)) ^ 2 ∂μ = ∫ y, (sqy y) ^ 2 ∂(μ.map T) :=
    (integral_map hT (f := fun y ↦ (sqy y) ^ 2) (hlp_q.aestronglyMeasurable.pow 2)).symm
  have hp2 : Integrable (fun x ↦ (sp x) ^ 2) μ := hlp_p.integrable_sq
  have hqp : Integrable (fun x ↦ 2 * (sqy (T x) * sp x)) μ :=
    (hlp_qT.integrable_mul hlp_p).const_mul 2
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_mulVec_fisherInfoMat_self hmem_p v,
    dotProduct_mulVec_fisherInfoMat_self hmem_q v]
  change ∫ x, (sp x) ^ 2 ∂μ - ∫ y, (sqy y) ^ 2 ∂(μ.map T) = ∫ x, (sp x - sqy (T x)) ^ 2 ∂μ
  rw [show (fun x ↦ (sp x - sqy (T x)) ^ 2) =
      fun x ↦ ((sp x) ^ 2 - 2 * (sqy (T x) * sp x)) + (sqy (T x)) ^ 2 from funext fun _ ↦ by ring,
    integral_add (by exact hp2.sub hqp) hlp_qT.integrable_sq, integral_sub hp2 hqp,
    integral_const_mul, hcross, hmap_sq]; ring

/-- Data-processing Loewner contraction: pushing forward by a measurable statistic `T : Ω → 𝒴`
whose induced model `q` satisfies the score projection identity never increases the Fisher
information matrix in the Loewner order. -/
theorem fisherInfoMat_map_le_loewner [Finite ι] {𝒴 : Type*} [MeasurableSpace 𝒴]
    {μ : Measure Ω} {T : Ω → 𝒴} (hT : AEMeasurable T μ)
    {p : (ι → ℝ) → Ω → ℝ} {q : (ι → ℝ) → 𝒴 → ℝ} {θ : ι → ℝ}
    (hmem_p : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ)
    (hmem_q : ∀ i : ι, MemLp (fun y ↦ scoreVec q θ y i) 2 (μ.map T))
    (hproj : ∀ (i : ι) (f : 𝒴 → ℝ), MemLp f 2 (μ.map T) →
      ∫ x, f (T x) * scoreVec p θ x i ∂μ = ∫ y, f y * scoreVec q θ y i ∂(μ.map T)) :
    (fisherInfoMat μ p θ - fisherInfoMat (μ.map T) q θ).PosSemidef := by
  let _ := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_fisherInfoMat μ p θ).sub (isHermitian_fisherInfoMat (μ.map T) q θ),
    fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [fisherInfoMat_map_pythagoras hT hmem_p hmem_q hproj v]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Equality characterization in the data-processing Loewner contraction: no Fisher information
is lost under `T` if and only if every coordinate of the original score agrees `μ`-a.e. with
the pushed-forward score composed with `T`. -/
theorem fisherInfoMat_map_eq_iff [Finite ι] {𝒴 : Type*} [MeasurableSpace 𝒴]
    {μ : Measure Ω} {T : Ω → 𝒴} (hT : AEMeasurable T μ)
    {p : (ι → ℝ) → Ω → ℝ} {q : (ι → ℝ) → 𝒴 → ℝ} {θ : ι → ℝ}
    (hmem_p : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ)
    (hmem_q : ∀ i : ι, MemLp (fun y ↦ scoreVec q θ y i) 2 (μ.map T))
    (hproj : ∀ (i : ι) (f : 𝒴 → ℝ), MemLp f 2 (μ.map T) →
      ∫ x, f (T x) * scoreVec p θ x i ∂μ = ∫ y, f y * scoreVec q θ y i ∂(μ.map T)) :
    fisherInfoMat μ p θ = fisherInfoMat (μ.map T) q θ ↔
      ∀ i : ι, (fun x ↦ scoreVec p θ x i) =ᵐ[μ] (fun x ↦ scoreVec q θ (T x) i) := by
  let _ := Fintype.ofFinite ι
  constructor
  · intro heq i
    have hpyth := fisherInfoMat_map_pythagoras hT hmem_p hmem_q hproj (Pi.single i (1 : ℝ))
    rw [heq, sub_self, Matrix.zero_mulVec, dotProduct_zero] at hpyth
    have hzero : ∫ x, (scoreVec p θ x i - scoreVec q θ (T x) i) ^ 2 ∂μ = 0 := by
      simpa [dotProduct, Pi.single_apply] using hpyth.symm
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((hmem_p i).sub ((hmem_q i).comp_of_map hT)).integrable_sq).mp hzero
    filter_upwards [hae] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro hae
    ext i j
    simp only [fisherInfoMat_apply]
    rw [integral_map hT (f := fun y ↦ scoreVec q θ y i * scoreVec q θ y j)
      ((hmem_q i).aestronglyMeasurable.mul (hmem_q j).aestronglyMeasurable)]
    refine integral_congr_ae ?_
    filter_upwards [hae i, hae j] with x hi hj; rw [hi, hj]

end FisherInfoMatrix

/-! ### Section 3: Multivariate Loewner Cramér–Rao Bound and Scalar Specialization -/

section MultivariateCramerRao

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- Covariance matrix of a vector-valued statistic `T : Ω → κ → ℝ` under `μ`. -/
noncomputable def covMat (μ : Measure Ω) (T : Ω → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun a b ↦ ∫ x, (T x a - ∫ y, T y a ∂μ) * (T x b - ∫ y, T y b ∂μ) ∂μ

/-- Definitional equation for `covMat`. -/
theorem covMat_def (μ : Measure Ω) (T : Ω → κ → ℝ) :
    covMat μ T =
      Matrix.of fun a b ↦ ∫ x, (T x a - ∫ y, T y a ∂μ) * (T x b - ∫ y, T y b ∂μ) ∂μ := by rfl

@[simp]
theorem covMat_apply (μ : Measure Ω) (T : Ω → κ → ℝ) (a b : κ) :
    covMat μ T a b = ∫ x, (T x a - ∫ y, T y a ∂μ) * (T x b - ∫ y, T y b ∂μ) ∂μ := by rfl

/-- The covariance matrix equals its own transpose. -/
theorem covMat_transpose (μ : Measure Ω) (T : Ω → κ → ℝ) : (covMat μ T)ᵀ = covMat μ T := by
  ext a b; simp only [transpose_apply, covMat_apply, mul_comm]

/-- The covariance matrix is symmetric. -/
theorem isSymm_covMat (μ : Measure Ω) (T : Ω → κ → ℝ) : (covMat μ T).IsSymm := covMat_transpose μ T

/-- The covariance matrix is Hermitian (as a real symmetric matrix). -/
theorem isHermitian_covMat (μ : Measure Ω) (T : Ω → κ → ℝ) : (covMat μ T).IsHermitian :=
  isSymm_covMat μ T

private theorem dotProduct_integral_mul_eq [Fintype κ] [Fintype ι] {μ : Measure Ω}
    {f : Ω → κ → ℝ} {g : Ω → ι → ℝ} (hf : ∀ a, MemLp (fun x ↦ f x a) 2 μ)
    (hg : ∀ i, MemLp (fun x ↦ g x i) 2 μ) (w : κ → ℝ) (v : ι → ℝ) :
    ∑ a : κ, ∑ i : ι, w a * (v i * ∫ x, f x a * g x i ∂μ) =
      ∫ x, (w ⬝ᵥ f x) * (v ⬝ᵥ g x) ∂μ := by
  have hint : ∀ a i, Integrable (fun x ↦ (w a * f x a) * (v i * g x i)) μ := fun a i ↦
    ((hf a).const_mul (w a)).integrable_mul ((hg i).const_mul (v i))
  rw [show ∑ a : κ, ∑ i : ι, w a * (v i * ∫ x, f x a * g x i ∂μ) =
        ∑ a : κ, ∑ i : ι, ∫ x, (w a * f x a) * (v i * g x i) ∂μ from
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]
  simp_rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint _ i)]
  rw [← integral_finsetSum Finset.univ (fun a _ ↦ integrable_finsetSum _ fun i _ ↦ hint a i)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]

/-- Quadratic form of the covariance matrix. -/
theorem dotProduct_mulVec_covMat_self [Fintype κ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω → κ → ℝ} (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 μ) (w : κ → ℝ) :
    w ⬝ᵥ (covMat μ T *ᵥ w) = ∫ x, (w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) ^ 2 ∂μ := by
  have hmc : ∀ a : κ, MemLp (fun x ↦ T x a - ∫ y, T y a ∂μ) 2 μ :=
    fun a ↦ (hT a).sub (memLp_const _)
  rw [show w ⬝ᵥ (covMat μ T *ᵥ w) = ∑ a : κ, ∑ b : κ,
        w a * (w b * ∫ x, (T x a - ∫ y, T y a ∂μ) * (T x b - ∫ y, T y b ∂μ) ∂μ) by
      simp only [dotProduct, mulVec, covMat_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    dotProduct_integral_mul_eq hmc hmc w w]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq, dotProduct, Pi.sub_apply])

/-- The covariance matrix of a square-integrable vector statistic is positive semidefinite. -/
theorem posSemidef_covMat [Finite κ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω → κ → ℝ} (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 μ) :
    (covMat μ T).PosSemidef := by
  let _ := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨isHermitian_covMat μ T, fun w ↦ by
    simp only [star_trivial]; rw [dotProduct_mulVec_covMat_self hT w]
    exact integral_nonneg fun _ ↦ sq_nonneg _⟩

/-- Differentiating the mean function `g θ a = ∫ x, T x a * p θ x ∂ν` under the integral sign
yields the covariance between `T · a` and the `i`-th score coordinate. -/
theorem cov_scoreVec_eq_fderiv_mean [Finite ι] [DecidableEq ι]
    {ν : Measure Ω} {p : (ι → ℝ) → Ω → ℝ} {θ : ι → ℝ} {T : Ω → κ → ℝ} (a : κ) (i : ι)
    (hp_meas : AEMeasurable (p θ) ν) (hp_pos : ∀ᵐ x ∂ν, 0 < p θ x)
    (hp_diff : ∀ᵐ x ∂ν, DifferentiableAt ℝ (fun u ↦ p u x) θ)
    (hzero_score : ∫ x, scoreVec p θ x i ∂(paramMeasure ν p θ) = 0)
    (hg_diff : DifferentiableAt ℝ (fun u ↦ ∫ x, T x a * p u x ∂ν) θ)
    (hdiff_g : HasDerivAt (fun t : ℝ ↦ ∫ x, T x a * p (θ + t • Pi.single i 1) x ∂ν)
      (∫ x, T x a * fderiv ℝ (fun u ↦ p u x) θ (Pi.single i 1) ∂ν) 0)
    (hint₁ : Integrable (fun x ↦ T x a * scoreVec p θ x i) (paramMeasure ν p θ))
    (hint₂ : Integrable (fun x ↦ scoreVec p θ x i) (paramMeasure ν p θ)) :
    fderiv ℝ (fun u ↦ ∫ x, T x a * p u x ∂ν) θ (Pi.single i 1) =
      ∫ x, (T x a - ∫ y, T y a * p θ y ∂ν) * scoreVec p θ x i ∂(paramMeasure ν p θ) := by
  let _ := Fintype.ofFinite ι
  have hp_nn : ∀ᵐ x ∂ν, 0 ≤ p θ x := hp_pos.mono fun _ h ↦ h.le
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add θ
  have hg_at0 : HasFDerivAt (fun u ↦ ∫ x, T x a * p u x ∂ν)
      (fderiv ℝ (fun u ↦ ∫ x, T x a * p u x ∂ν) θ) (θ + (0 : ℝ) • Pi.single i 1) := by
    simpa using hg_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ ∫ x, T x a * p (θ + t • Pi.single i 1) x ∂ν)
      (fderiv ℝ (fun u ↦ ∫ x, T x a * p u x ∂ν) θ (Pi.single i 1)) 0 := by
    simpa [Function.comp_def] using hg_at0.comp_hasDerivAt (0 : ℝ) hline
  rw [hcomp.unique hdiff_g]
  have hsub : ∫ x, (T x a - ∫ y, T y a * p θ y ∂ν) * scoreVec p θ x i ∂(paramMeasure ν p θ) =
      ∫ x, T x a * scoreVec p θ x i ∂(paramMeasure ν p θ) := by
    rw [show (fun x ↦ (T x a - ∫ y, T y a * p θ y ∂ν) * scoreVec p θ x i) =
        fun x ↦ T x a * scoreVec p θ x i - (∫ y, T y a * p θ y ∂ν) * scoreVec p θ x i from
      funext fun _ ↦ by ring,
      integral_sub hint₁ (hint₂.const_mul _), integral_const_mul, hzero_score, mul_zero, sub_zero]
  rw [hsub, integral_paramMeasure hp_meas hp_nn]
  refine integral_congr_ae ?_
  filter_upwards [hp_pos, hp_diff] with x hpos hdx
  rw [scoreVec_eq_fderiv_div i hdx hpos]; field_simp [hpos.ne']

/-- Multivariate Loewner-order Cramér–Rao bound: when `fisherInfoMat μ p θ` is positive definite,
every coordinate of `T` and `scoreVec p θ` belongs to `L²(μ)`, and `J` is the estimator-score
cross-covariance matrix, one has `covMat μ T - J * (fisherInfoMat μ p θ)⁻¹ * Jᵀ ≽ 0`. -/
theorem cramer_rao_loewner [Fintype ι] [DecidableEq ι] [Finite κ]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : (ι → ℝ) → Ω → ℝ} {θ : ι → ℝ} {T : Ω → κ → ℝ} {J : Matrix κ ι ℝ}
    (hI : (fisherInfoMat μ p θ).PosDef)
    (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 μ)
    (hS : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ)
    (hJ : ∀ a i, J a i = ∫ x, (T x a - ∫ y, T y a ∂μ) * scoreVec p θ x i ∂μ) :
    (covMat μ T - J * (fisherInfoMat μ p θ)⁻¹ * Jᵀ).PosSemidef := by
  let _ := Fintype.ofFinite κ
  let S := scoreOp μ p θ hS
  have hI_eq : fisherInfoMat μ p θ = InformationTheory.fisherMatrix S :=
    fisherInfoMat_eq_fisherMatrix μ p θ hS
  have hcov : ∀ (v : ι → ℝ) (w : κ → ℝ),
      w ⬝ᵥ (J *ᵥ v) = ∫ x, (w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) * (S v) x ∂μ := by
    intro v w
    have hmc : ∀ a : κ, MemLp (fun x ↦ T x a - ∫ y, T y a ∂μ) 2 μ :=
      fun a ↦ (hT a).sub (memLp_const _)
    have h1 : w ⬝ᵥ (J *ᵥ v) =
        ∑ a : κ, ∑ i : ι, w a * (v i * ∫ x, (T x a - ∫ y, T y a ∂μ) * scoreVec p θ x i ∂μ) := by
      simp only [dotProduct, mulVec, hJ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, dotProduct_integral_mul_eq hmc hS w v]
    refine integral_congr_ae ?_
    filter_upwards [scoreOp_ae_eq μ p θ hS v] with x hx
    rw [hx]; simp [dotProduct, Pi.sub_apply]
  have hsym_rhs : (J * (fisherInfoMat μ p θ)⁻¹ * Jᵀ).IsHermitian := by
    change (J * (fisherInfoMat μ p θ)⁻¹ * Jᵀ)ᵀ = J * (fisherInfoMat μ p θ)⁻¹ * Jᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, fisherInfoMat_transpose, Matrix.mul_assoc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_covMat μ T).sub hsym_rhs, fun w ↦ ?_⟩
  simp only [star_trivial]
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, dotProduct_mulVec_covMat_self hT w, hI_eq]
  exact InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral (hI_eq ▸ hI) hT hcov w

/-- Unbiased multivariate Loewner-order Cramér–Rao bound: when `κ = ι` and the estimator-score
cross-covariance is the identity matrix, `covMat μ T - (fisherInfoMat μ p θ)⁻¹ ≽ 0`. -/
theorem cramer_rao_loewner_unbiased [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : (ι → ℝ) → Ω → ℝ} {θ : ι → ℝ} {T : Ω → ι → ℝ}
    (hI : (fisherInfoMat μ p θ).PosDef)
    (hT : ∀ a : ι, MemLp (fun x ↦ T x a) 2 μ)
    (hS : ∀ i : ι, MemLp (fun x ↦ scoreVec p θ x i) 2 μ)
    (hunb : ∀ a i, (1 : Matrix ι ι ℝ) a i =
      ∫ x, (T x a - ∫ y, T y a ∂μ) * scoreVec p θ x i ∂μ) :
    (covMat μ T - (fisherInfoMat μ p θ)⁻¹).PosSemidef := by
  simpa using cramer_rao_loewner (J := (1 : Matrix ι ι ℝ)) hI hT hS hunb

end MultivariateCramerRao

section ScalarCramerRao

/-- Scalar score function `∂/∂θ log p(θ, x)`. -/
noncomputable def scalarScore {Ω : Type*} (p : ℝ → Ω → ℝ) (θ : ℝ) (x : Ω) : ℝ :=
  deriv (fun t ↦ Real.log (p t x)) θ

/-- Definitional equation for `scalarScore`. -/
theorem scalarScore_def {Ω : Type*} (p : ℝ → Ω → ℝ) (θ : ℝ) (x : Ω) :
    scalarScore p θ x = deriv (fun t ↦ Real.log (p t x)) θ := by rfl

/-- Ratio formula for `scalarScore` when `t ↦ p t x` is differentiable at `θ` and `0 < p θ x`. -/
theorem scalarScore_eq_deriv_div {Ω : Type*} {p : ℝ → Ω → ℝ} {θ : ℝ} {x : Ω}
    (hp : DifferentiableAt ℝ (fun t ↦ p t x) θ) (hpos : 0 < p θ x) :
    scalarScore p θ x = deriv (fun t ↦ p t x) θ / p θ x := by
  rw [scalarScore_def, (hp.hasDerivAt.log hpos.ne').deriv]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Scalar Fisher information `I(θ) = ∫ (scalarScore p θ x) ^ 2 ∂μ`. -/
noncomputable def scalarFisherInfo (μ : Measure Ω) (p : ℝ → Ω → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, scalarScore p θ x ^ 2 ∂μ

/-- Definitional equation for `scalarFisherInfo`. -/
theorem scalarFisherInfo_def (μ : Measure Ω) (p : ℝ → Ω → ℝ) (θ : ℝ) :
    scalarFisherInfo μ p θ = ∫ x, scalarScore p θ x ^ 2 ∂μ := by rfl

/-- Scalar Fisher information is always nonnegative. -/
theorem scalarFisherInfo_nonneg (μ : Measure Ω) (p : ℝ → Ω → ℝ) (θ : ℝ) :
    0 ≤ scalarFisherInfo μ p θ := integral_nonneg fun _ ↦ sq_nonneg _

private theorem integral_sub_mul_scalarScore_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ → Ω → ℝ} {θ g' : ℝ} {T : Ω → ℝ}
    (hT : MemLp T 2 μ) (hS : MemLp (scalarScore p θ) 2 μ)
    (hg' : g' = ∫ x, (T x - ∫ y, T y ∂μ) * scalarScore p θ x ∂μ) (c : ℝ) :
    ∫ x, ((T x - ∫ y, T y ∂μ) - c * scalarScore p θ x) ^ 2 ∂μ =
      ProbabilityTheory.variance T μ - 2 * c * g' + c ^ 2 * scalarFisherInfo μ p θ := by
  have hTc := hT.sub (memLp_const (∫ y, T y ∂μ))
  have h1 : Integrable (fun x ↦ (T x - ∫ y, T y ∂μ) ^ 2) μ := hTc.integrable_sq
  have h2 : Integrable (fun x ↦ (2 * c) * ((T x - ∫ y, T y ∂μ) * scalarScore p θ x)) μ :=
    (hTc.integrable_mul hS).const_mul (2 * c)
  rw [show (fun x ↦ ((T x - ∫ y, T y ∂μ) - c * scalarScore p θ x) ^ 2) =
      fun x ↦ ((T x - ∫ y, T y ∂μ) ^ 2 -
        (2 * c) * ((T x - ∫ y, T y ∂μ) * scalarScore p θ x)) + c ^ 2 * scalarScore p θ x ^ 2 from
      funext fun _ ↦ by ring,
    integral_add (by exact h1.sub h2) (hS.integrable_sq.const_mul _), integral_sub h1 h2,
    integral_const_mul, integral_const_mul,
    ← ProbabilityTheory.variance_eq_integral hT.aestronglyMeasurable.aemeasurable, ← hg',
    ← scalarFisherInfo_def]

/-- Division-free scalar Cramér–Rao inequality:
`g' ^ 2 ≤ ProbabilityTheory.variance T μ * scalarFisherInfo μ p θ`. -/
theorem cramer_rao_scalar_mul {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ → Ω → ℝ} {θ g' : ℝ} {T : Ω → ℝ}
    (hT : MemLp T 2 μ) (hS : MemLp (scalarScore p θ) 2 μ)
    (hg' : g' = ∫ x, (T x - ∫ y, T y ∂μ) * scalarScore p θ x ∂μ) :
    g' ^ 2 ≤ ProbabilityTheory.variance T μ * scalarFisherInfo μ p θ := by
  have hquad : ∀ c : ℝ,
      0 ≤ ProbabilityTheory.variance T μ - 2 * c * g' + c ^ 2 * scalarFisherInfo μ p θ :=
    fun c ↦ integral_sub_mul_scalarScore_sq hT hS hg' c ▸ integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hI : scalarFisherInfo μ p θ = 0
  · have hg0 : g' = 0 := by_contra fun hne ↦ by
      have hbad := hquad ((ProbabilityTheory.variance T μ + 1) / (2 * g'))
      have hs : 2 * ((ProbabilityTheory.variance T μ + 1) / (2 * g')) * g' =
          ProbabilityTheory.variance T μ + 1 := by field_simp [hne]
      rw [hI, mul_zero, add_zero, hs] at hbad; linarith
    simp [hg0, hI]
  · have hIpos := lt_of_le_of_ne (scalarFisherInfo_nonneg μ p θ) (Ne.symm hI)
    have hnn := hquad (g' / scalarFisherInfo μ p θ)
    rw [show ProbabilityTheory.variance T μ - 2 * (g' / scalarFisherInfo μ p θ) * g' +
          (g' / scalarFisherInfo μ p θ) ^ 2 * scalarFisherInfo μ p θ =
        (ProbabilityTheory.variance T μ * scalarFisherInfo μ p θ - g' ^ 2) /
          scalarFisherInfo μ p θ by field_simp [hIpos.ne']; ring, div_nonneg_iff] at hnn
    rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Scalar Cramér–Rao lower bound:
`g' ^ 2 / scalarFisherInfo μ p θ ≤ ProbabilityTheory.variance T μ`. -/
theorem cramer_rao_scalar {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ → Ω → ℝ} {θ g' : ℝ} {T : Ω → ℝ}
    (hT : MemLp T 2 μ) (hS : MemLp (scalarScore p θ) 2 μ)
    (hI : 0 < scalarFisherInfo μ p θ)
    (hg' : g' = ∫ x, (T x - ∫ y, T y ∂μ) * scalarScore p θ x ∂μ) :
    g' ^ 2 / scalarFisherInfo μ p θ ≤ ProbabilityTheory.variance T μ :=
  (div_le_iff₀ hI).mpr (cramer_rao_scalar_mul hT hS hg')

/-- Exact equality characterization in the scalar Cramér–Rao bound: the variance equals
`g' ^ 2 / scalarFisherInfo μ p θ` if and only if the centered estimator is `μ`-a.e. a scalar
multiple of the score function. -/
theorem cramer_rao_scalar_eq_iff {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ → Ω → ℝ} {θ g' : ℝ} {T : Ω → ℝ}
    (hT : MemLp T 2 μ) (hS : MemLp (scalarScore p θ) 2 μ)
    (hI : 0 < scalarFisherInfo μ p θ)
    (hg' : g' = ∫ x, (T x - ∫ y, T y ∂μ) * scalarScore p θ x ∂μ) :
    ProbabilityTheory.variance T μ = g' ^ 2 / scalarFisherInfo μ p θ ↔
      ∀ᵐ x ∂μ, T x - ∫ y, T y ∂μ = (g' / scalarFisherInfo μ p θ) * scalarScore p θ x := by
  set c : ℝ := g' / scalarFisherInfo μ p θ
  have hdiff_lp : MemLp (fun x ↦ (T x - ∫ y, T y ∂μ) - c * scalarScore p θ x) 2 μ :=
    (hT.sub (memLp_const _)).sub (hS.const_mul c)
  have hident : ∫ x, ((T x - ∫ y, T y ∂μ) - c * scalarScore p θ x) ^ 2 ∂μ =
      ProbabilityTheory.variance T μ - g' ^ 2 / scalarFisherInfo μ p θ := by
    rw [integral_sub_mul_scalarScore_sq hT hS hg' c]; dsimp [c]; field_simp [hI.ne']; ring
  rw [← sub_eq_zero, ← hident,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiff_lp.integrable_sq]
  constructor
  · intro hae; filter_upwards [hae] with x hx; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro hae; filter_upwards [hae] with x hx; simp [hx]

/-- Exact Cramér–Rao attainment for a canonical 1-parameter exponential family
`p θ x = h x * Real.exp (θ * T x - A θ)`: the score equals `T x - E[T]`, the scalar Fisher
information equals `variance T μ`, and the Cramér–Rao ratio equals `variance T μ`. -/
theorem cramer_rao_scalar_eq_of_expFamily {μ : Measure Ω}
    {h T : Ω → ℝ} {A : ℝ → ℝ} {θ : ℝ}
    (hh : ∀ x, 0 < h x) (hT : MemLp T 2 μ)
    (hA : HasDerivAt A (∫ y, T y ∂μ) θ)
    (hA' : HasDerivAt (deriv A) (ProbabilityTheory.variance T μ) θ)
    (hvar : 0 < ProbabilityTheory.variance T μ) :
    (∀ x, scalarScore (fun t y ↦ h y * Real.exp (t * T y - A t)) θ x = T x - ∫ y, T y ∂μ) ∧
    scalarFisherInfo μ (fun t y ↦ h y * Real.exp (t * T y - A t)) θ =
      ProbabilityTheory.variance T μ ∧
    (deriv (deriv A) θ) ^ 2 /
      scalarFisherInfo μ (fun t y ↦ h y * Real.exp (t * T y - A t)) θ =
      ProbabilityTheory.variance T μ := by
  have hscore : ∀ x,
      scalarScore (fun t y ↦ h y * Real.exp (t * T y - A t)) θ x = T x - ∫ y, T y ∂μ := by
    intro x
    have hlog : (fun t ↦ Real.log (h x * Real.exp (t * T x - A t))) =
        fun t ↦ Real.log (h x) + (t * T x - A t) :=
      funext fun t ↦ by rw [Real.log_mul (hh x).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [scalarScore_def, hlog]
    have h1 : HasDerivAt (fun t : ℝ ↦ t * T x - A t) (T x - ∫ y, T y ∂μ) θ := by
      simpa using ((hasDerivAt_id θ).mul_const (T x)).fun_sub hA
    exact (by simpa using (hasDerivAt_const θ (Real.log (h x))).fun_add h1 :
      HasDerivAt (fun t ↦ Real.log (h x) + (t * T x - A t)) (T x - ∫ y, T y ∂μ) θ).deriv
  have hI : scalarFisherInfo μ (fun t y ↦ h y * Real.exp (t * T y - A t)) θ =
      ProbabilityTheory.variance T μ := by
    rw [scalarFisherInfo_def,
      ProbabilityTheory.variance_eq_integral hT.aestronglyMeasurable.aemeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [hscore x]
  refine ⟨hscore, hI, ?_⟩
  rw [hI, hA'.deriv, sq, mul_div_cancel_right₀ _ hvar.ne']

end ScalarCramerRao

/-! ### Section 4: Regularity-Light Scalar van Trees Bayesian Cramér–Rao Bound -/

section VanTrees

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Prior Fisher information of a scalar prior density `π` over `[a, b]`:
`∫ θ in a..b, (deriv π θ) ^ 2 / π θ`. -/
noncomputable def priorFisherInfo (a b : ℝ) (π : ℝ → ℝ) : ℝ :=
  ∫ θ in a..b, (deriv π θ) ^ 2 / π θ

/-- Definitional equation for `priorFisherInfo`. -/
theorem priorFisherInfo_def (a b : ℝ) (π : ℝ → ℝ) :
    priorFisherInfo a b π = ∫ θ in a..b, (deriv π θ) ^ 2 / π θ := by rfl

/-- Prior Fisher information is nonnegative when `a ≤ b` and `0 ≤ π` on `Ioc a b`. -/
theorem priorFisherInfo_nonneg {a b : ℝ} {π : ℝ → ℝ} (hab : a ≤ b)
    (hπ : ∀ θ ∈ Set.Ioc a b, 0 ≤ π θ) :
    0 ≤ priorFisherInfo a b π := by
  rw [priorFisherInfo_def, intervalIntegral.integral_of_le hab]
  exact setIntegral_nonneg measurableSet_Ioc fun θ hθ ↦ div_nonneg (sq_nonneg _) (hπ θ hθ)

private theorem van_trees_total_info_nonneg {ν : Measure Ω} {a b : ℝ} (hab : a < b)
    {π : ℝ → ℝ} {p : ℝ → Ω → ℝ} (hπ_pos : ∀ θ ∈ Set.Ioo a b, 0 < π θ) :
    0 ≤ (∫ θ in a..b, scalarFisherInfo (paramMeasure ν p θ) p θ * π θ) +
      priorFisherInfo a b π := by
  have hne_b : ∀ᵐ θ ∂volume, θ ≠ b := by simp [ae_iff]
  rw [priorFisherInfo_def, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le]
  refine add_nonneg (setIntegral_nonneg_ae measurableSet_Ioc (hne_b.mono fun θ hne hmem ↦
      mul_nonneg (scalarFisherInfo_nonneg _ _ _) (hπ_pos θ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).le))
    (setIntegral_nonneg_ae measurableSet_Ioc (hne_b.mono fun θ hne hmem ↦
      div_nonneg (sq_nonneg _) (hπ_pos θ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).le))

private theorem van_trees_pointwise_quad {ν : Measure Ω} {θ c : ℝ}
    {π : ℝ → ℝ} {p : ℝ → Ω → ℝ} {T : Ω → ℝ} (hπθ : 0 < π θ)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun t ↦ p t x) θ)
    (hp_pos : ∀ᵐ x ∂ν, 0 < p θ x) (hp_meas : AEMeasurable (p θ) ν)
    (hp_int : Integrable (p θ) ν) (hp_one : ∫ x, p θ x ∂ν = 1)
    (hscore_zero : ∫ x, scalarScore p θ x ∂(paramMeasure ν p θ) = 0)
    (hT_lp : MemLp (fun x ↦ T x - θ) 2 (paramMeasure ν p θ))
    (hS_lp : MemLp (scalarScore p θ) 2 (paramMeasure ν p θ)) :
    0 ≤ (∫ x, (T x - θ) ^ 2 ∂(paramMeasure ν p θ)) * π θ -
      2 * c * (∫ x, (T x - θ) *
        (deriv (fun t ↦ p t x) θ * π θ + p θ x * deriv π θ) ∂ν) +
      c ^ 2 * (scalarFisherInfo (paramMeasure ν p θ) p θ * π θ + (deriv π θ) ^ 2 / π θ) := by
  have _ := isProbabilityMeasure_paramMeasure (hp_pos.mono fun _ h ↦ h.le) hp_int hp_one
  let ψ : Ω → ℝ := fun x ↦ scalarScore p θ x + deriv π θ / π θ
  have hψ_lp : MemLp ψ 2 (paramMeasure ν p θ) := hS_lp.add (memLp_const _)
  have hnonneg : 0 ≤ (∫ x, ((T x - θ) - c * ψ x) ^ 2 ∂(paramMeasure ν p θ)) * π θ :=
    mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hπθ.le
  have h1 : Integrable (fun x ↦ (T x - θ) ^ 2) (paramMeasure ν p θ) := hT_lp.integrable_sq
  have h2 : Integrable (fun x ↦ (2 * c) * ((T x - θ) * ψ x)) (paramMeasure ν p θ) :=
    (hT_lp.integrable_mul hψ_lp).const_mul (2 * c)
  have hexp : ∫ x, ((T x - θ) - c * ψ x) ^ 2 ∂(paramMeasure ν p θ) =
      ∫ x, (T x - θ) ^ 2 ∂(paramMeasure ν p θ) -
        2 * c * ∫ x, (T x - θ) * ψ x ∂(paramMeasure ν p θ) +
        c ^ 2 * ∫ x, ψ x ^ 2 ∂(paramMeasure ν p θ) := by
    rw [show (fun x ↦ ((T x - θ) - c * ψ x) ^ 2) =
        fun x ↦ ((T x - θ) ^ 2 - (2 * c) * ((T x - θ) * ψ x)) + c ^ 2 * ψ x ^ 2 from
      funext fun _ ↦ by ring,
      integral_add (by exact h1.sub h2) (hψ_lp.integrable_sq.const_mul _),
      integral_sub h1 h2, integral_const_mul, integral_const_mul]
  have hcross : (∫ x, (T x - θ) * ψ x ∂(paramMeasure ν p θ)) * π θ =
      ∫ x, (T x - θ) * (deriv (fun t ↦ p t x) θ * π θ + p θ x * deriv π θ) ∂ν := by
    rw [integral_paramMeasure hp_meas (hp_pos.mono fun _ h ↦ h.le), ← integral_mul_const]
    refine integral_congr_ae (hp_pos.mono fun x hpx ↦ ?_)
    dsimp [ψ]; rw [scalarScore_eq_deriv_div (hp_diff x) hpx]; field_simp [hpx.ne', hπθ.ne']
  have hψ_sq : (∫ x, ψ x ^ 2 ∂(paramMeasure ν p θ)) * π θ =
      scalarFisherInfo (paramMeasure ν p θ) p θ * π θ + (deriv π θ) ^ 2 / π θ := by
    have hs2 : Integrable (fun x ↦ scalarScore p θ x ^ 2) (paramMeasure ν p θ) :=
      hS_lp.integrable_sq
    have hs1 : Integrable (fun x ↦ (2 * (deriv π θ / π θ)) * scalarScore p θ x)
        (paramMeasure ν p θ) := (hS_lp.integrable one_le_two).const_mul _
    rw [show (fun x ↦ ψ x ^ 2) = fun x ↦ (scalarScore p θ x ^ 2 +
          (2 * (deriv π θ / π θ)) * scalarScore p θ x) + (deriv π θ / π θ) ^ 2 from
        funext fun _ ↦ by dsimp [ψ]; ring,
      integral_add (by exact hs2.add hs1) (integrable_const _), integral_add hs2 hs1,
      integral_const_mul, hscore_zero, mul_zero, add_zero, integral_const, probReal_univ,
      one_smul, ← scalarFisherInfo_def]
    field_simp [hπθ.ne']
  rw [hexp, show ∀ u v w : ℝ, (u - 2 * c * v + c ^ 2 * w) * π θ =
    u * π θ - 2 * c * (v * π θ) + c ^ 2 * (w * π θ) from fun _ _ _ ↦ by ring,
    hcross, hψ_sq] at hnonneg
  exact hnonneg

section VanTreesBounds

variable {ν : Measure Ω} [SFinite ν] {a b : ℝ} (hab : a < b)
  {π : ℝ → ℝ} {p : ℝ → Ω → ℝ} {T : Ω → ℝ}
  (hπ_a : π a = 0) (hπ_b : π b = 0) (hπ_pos : ∀ θ ∈ Set.Ioo a b, 0 < π θ)
  (hπ_one : ∫ θ in a..b, π θ = 1) (hπ_diff : ∀ θ ∈ Set.Icc a b, DifferentiableAt ℝ π θ)
  (hp_diff : ∀ x, ∀ θ ∈ Set.Icc a b, DifferentiableAt ℝ (fun t ↦ p t x) θ)
  (hp_pos : ∀ θ ∈ Set.Ioo a b, ∀ᵐ x ∂ν, 0 < p θ x)
  (hp_meas : ∀ θ ∈ Set.Ioo a b, AEMeasurable (p θ) ν)
  (hp_int : ∀ θ ∈ Set.Ioo a b, Integrable (p θ) ν)
  (hp_one : ∀ θ ∈ Set.Ioo a b, ∫ x, p θ x ∂ν = 1)
  (hscore_zero : ∀ θ ∈ Set.Ioo a b, ∫ x, scalarScore p θ x ∂(paramMeasure ν p θ) = 0)
  (hT_lp : ∀ θ ∈ Set.Ioo a b, MemLp (fun x ↦ T x - θ) 2 (paramMeasure ν p θ))
  (hS_lp : ∀ θ ∈ Set.Ioo a b, MemLp (scalarScore p θ) 2 (paramMeasure ν p θ))
  (hibp_int : ∀ x, IntervalIntegrable
    (fun θ ↦ deriv (fun t ↦ p t x) θ * π θ + p θ x * deriv π θ) volume a b)
  (hfub_one : Integrable (Function.uncurry fun θ x ↦ p θ x * π θ)
    ((volume.restrict (Set.Ioc a b)).prod ν))
  (hfub_cross : Integrable (Function.uncurry fun θ x ↦
    (T x - θ) * (deriv (fun t ↦ p t x) θ * π θ + p θ x * deriv π θ))
    ((volume.restrict (Set.Ioc a b)).prod ν))
  (hR_int : IntervalIntegrable
    (fun θ ↦ (∫ x, (T x - θ) ^ 2 ∂(paramMeasure ν p θ)) * π θ) volume a b)
  (hI_int : IntervalIntegrable
    (fun θ ↦ scalarFisherInfo (paramMeasure ν p θ) p θ * π θ) volume a b)
  (hJ_int : IntervalIntegrable (fun θ ↦ (deriv π θ) ^ 2 / π θ) volume a b)

include hab hπ_a hπ_b hπ_pos hπ_one hπ_diff hp_diff hp_pos hp_meas hp_int hp_one hscore_zero
  hT_lp hS_lp hibp_int hfub_one hfub_cross hR_int hI_int hJ_int

/-- Division-free scalar van Trees (Bayesian Cramér–Rao) inequality:
`1 ≤ (∫ θ in a..b, (∫ x, (T x - θ)^2 ∂P_θ) * π θ) * (∫ θ in a..b, I(θ) * π θ + I(π))`. -/
theorem van_trees_bayes_bound_mul :
    1 ≤ (∫ θ in a..b, (∫ x, (T x - θ) ^ 2 ∂(paramMeasure ν p θ)) * π θ) *
      ((∫ θ in a..b, scalarFisherInfo (paramMeasure ν p θ) p θ * π θ) +
        priorFisherInfo a b π) := by
  set R : ℝ := ∫ θ in a..b, (∫ x, (T x - θ) ^ 2 ∂(paramMeasure ν p θ)) * π θ
  set B : ℝ := (∫ θ in a..b, scalarFisherInfo (paramMeasure ν p θ) p θ * π θ) +
    priorFisherInfo a b π
  have hIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have hne_b : ∀ᵐ θ ∂volume, θ ≠ b := by simp [ae_iff]
  have hibp : ∀ x : Ω,
      ∫ θ in a..b, (T x - θ) * (deriv (fun t ↦ p t x) θ * π θ + p θ x * deriv π θ) =
        ∫ θ in a..b, p θ x * π θ := fun x ↦ by
    have hres := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun θ _ ↦ by simpa using (hasDerivAt_const θ (T x)).fun_sub (hasDerivAt_id θ))
      (fun θ hθ ↦ (hp_diff x θ (hIcc ▸ hθ)).hasDerivAt.fun_mul (hπ_diff θ (hIcc ▸ hθ)).hasDerivAt)
      intervalIntegrable_const (hibp_int x)
    simpa only [hπ_a, hπ_b, mul_zero, sub_zero, neg_one_mul, intervalIntegral.integral_neg,
      sub_neg_eq_add, zero_add] using hres
  have hcross_eq_one :
      ∫ θ in a..b, ∫ x, (T x - θ) *
        (deriv (fun t ↦ p t x) θ * π θ + p θ x * deriv π θ) ∂ν = 1 := by
    have h1 : ∫ θ in a..b, ∫ x, (T x - θ) *
          (deriv (fun t ↦ p t x) θ * π θ + p θ x * deriv π θ) ∂ν =
        ∫ x, (∫ θ in a..b, p θ x * π θ) ∂ν := by
      simp_rw [← hibp, intervalIntegral.integral_of_le hab.le]
      exact integral_integral_swap hfub_cross
    rw [h1, show ∫ x, (∫ θ in a..b, p θ x * π θ) ∂ν = ∫ θ in a..b, ∫ x, p θ x * π θ ∂ν by
        simp_rw [intervalIntegral.integral_of_le hab.le]
        exact (integral_integral_swap hfub_one).symm,
      ← hπ_one, intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
    refine setIntegral_congr_ae measurableSet_Ioc (hne_b.mono fun θ hne hmem ↦ ?_)
    rw [integral_mul_const, hp_one θ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩, one_mul]
  have hcross_int : IntervalIntegrable (fun θ ↦ ∫ x, (T x - θ) *
      (deriv (fun t ↦ p t x) θ * π θ + p θ x * deriv π θ) ∂ν) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]; exact hfub_cross.integral_prod_left
  have hquad : ∀ c : ℝ, 0 ≤ R - 2 * c + c ^ 2 * B := fun c ↦ by
    have hcomb : 0 ≤ ∫ θ in a..b, ((∫ x, (T x - θ) ^ 2 ∂(paramMeasure ν p θ)) * π θ -
        2 * c * (∫ x, (T x - θ) *
          (deriv (fun t ↦ p t x) θ * π θ + p θ x * deriv π θ) ∂ν) +
        c ^ 2 * (scalarFisherInfo (paramMeasure ν p θ) p θ * π θ + (deriv π θ) ^ 2 / π θ)) := by
      rw [intervalIntegral.integral_of_le hab.le]
      refine setIntegral_nonneg_ae measurableSet_Ioc (hne_b.mono fun θ hne hmem ↦ ?_)
      have hθ : θ ∈ Set.Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
      exact van_trees_pointwise_quad (hπ_pos θ hθ)
        (fun x ↦ hp_diff x θ (Set.Ioo_subset_Icc_self hθ))
        (hp_pos θ hθ) (hp_meas θ hθ) (hp_int θ hθ) (hp_one θ hθ)
        (hscore_zero θ hθ) (hT_lp θ hθ) (hS_lp θ hθ)
    rw [intervalIntegral.integral_add (hR_int.sub (hcross_int.const_mul _))
          ((hI_int.add hJ_int).const_mul _),
      intervalIntegral.integral_sub hR_int (hcross_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hI_int hJ_int, hcross_eq_one, mul_one] at hcomb
    exact hcomb
  by_cases hB0 : B = 0
  · have hbad := hquad ((R + 1) / 2); rw [hB0, mul_zero, add_zero] at hbad; linarith
  · have hBpos : 0 < B := lt_of_le_of_ne (van_trees_total_info_nonneg hab hπ_pos) (Ne.symm hB0)
    have hopt := hquad (1 / B)
    rw [show R - 2 * (1 / B) + (1 / B) ^ 2 * B = (R * B - 1) / B by
      field_simp [hBpos.ne']; ring, div_nonneg_iff] at hopt
    rcases hopt with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Scalar van Trees (Bayesian Cramér–Rao) lower bound on Bayes mean-squared error:
`1 / (∫ θ in a..b, I(θ) * π θ + I(π)) ≤ ∫ θ in a..b, (∫ x, (T x - θ)^2 ∂P_θ) * π θ`. -/
theorem van_trees_bayes_bound :
    1 / ((∫ θ in a..b, scalarFisherInfo (paramMeasure ν p θ) p θ * π θ) +
      priorFisherInfo a b π) ≤
      ∫ θ in a..b, (∫ x, (T x - θ) ^ 2 ∂(paramMeasure ν p θ)) * π θ := by
  have hmul := van_trees_bayes_bound_mul hab hπ_a hπ_b hπ_pos hπ_one hπ_diff hp_diff hp_pos
    hp_meas hp_int hp_one hscore_zero hT_lp hS_lp hibp_int hfub_one hfub_cross hR_int hI_int hJ_int
  have hBpos : 0 < (∫ θ in a..b, scalarFisherInfo (paramMeasure ν p θ) p θ * π θ) +
      priorFisherInfo a b π :=
    lt_of_le_of_ne (van_trees_total_info_nonneg (ν := ν) (p := p) hab hπ_pos) fun h0 ↦ by
      rw [← h0, mul_zero] at hmul; linarith
  exact (div_le_iff₀ hBpos).mpr hmul

end VanTreesBounds

end VanTrees

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

private def bern1 (t : ℝ) (b : Bool) : ℝ := if b then t else 1 - t

private def bernProd (θ : Fin 2 → ℝ) (z : Bool × Bool) : ℝ := bern1 (θ 0) z.1 * bern1 (θ 1) z.2

private def bernEst (z : Bool × Bool) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (if z.1 then 1 else 0) else (if z.2 then 1 else 0)

private theorem integral_count_bool (f : Bool → ℝ) :
    ∫ b, f b ∂Measure.count = f false + f true := by
  rw [integral_fintype Integrable.of_finite]; simp [Measure.real_def, add_comm]

private theorem integral_count_bool_prod (f : Bool × Bool → ℝ) :
    ∫ z, f z ∂Measure.count =
      f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    Fintype.sum_prod_type, Fintype.sum_bool]; ring

private theorem bern1_hasDerivAt (t : ℝ) (b : Bool) :
    HasDerivAt (fun u ↦ bern1 u b) (if b then 1 else -1) t := by
  cases b
  · simpa [bern1] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
  · simpa [bern1] using hasDerivAt_id' t

private theorem bern1_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (b : Bool) : 0 < bern1 t b := by
  cases b <;> simp [bern1] <;> linarith

private theorem scalarScore_bern1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (b : Bool) :
    scalarScore bern1 t b = (if b then 1 else -1) / bern1 t b := by
  rw [scalarScore_eq_deriv_div (bern1_hasDerivAt t b).differentiableAt (bern1_pos ht0 ht1 b),
    (bern1_hasDerivAt t b).deriv]

private theorem integral_param_bern1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (f : Bool → ℝ) :
    ∫ b, f b ∂(paramMeasure Measure.count bern1 t) = (1 - t) * f false + t * f true := by
  rw [integral_paramMeasure Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun b ↦ (bern1_pos ht0 ht1 b).le), integral_count_bool]; simp [bern1]

private theorem bern1_proj_hasFDerivAt (θ : Fin 2 → ℝ) (i : Fin 2) (b : Bool) :
    HasFDerivAt (fun t : Fin 2 → ℝ ↦ bern1 (t i) b)
      ((if b then (1 : ℝ) else -1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) θ := by
  convert (bern1_hasDerivAt (θ i) b).comp_hasFDerivAt θ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt using 1; ext v; simp

private theorem bernProd_hasFDerivAt (θ : Fin 2 → ℝ) (z : Bool × Bool) :
    HasFDerivAt (fun t : Fin 2 → ℝ ↦ bernProd t z)
      (bern1 (θ 0) z.1 • ((if z.2 then (1 : ℝ) else -1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) +
       bern1 (θ 1) z.2 • ((if z.1 then (1 : ℝ) else -1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))) θ :=
  (bern1_proj_hasFDerivAt θ 0 z.1).fun_mul (bern1_proj_hasFDerivAt θ 1 z.2)

private theorem scoreVec_bernProd {θ : Fin 2 → ℝ} (h0 : 0 < θ 0) (h0' : θ 0 < 1)
    (h1 : 0 < θ 1) (h1' : θ 1 < 1) (z : Bool × Bool) (i : Fin 2) :
    scoreVec bernProd θ z i =
      if i = 0 then (if z.1 then (1 : ℝ) else -1) / bern1 (θ 0) z.1
      else (if z.2 then (1 : ℝ) else -1) / bern1 (θ 1) z.2 := by
  have hd := bernProd_hasFDerivAt θ z
  rw [scoreVec_eq_fderiv_div i hd.differentiableAt
    (mul_pos (bern1_pos h0 h0' z.1) (bern1_pos h1 h1' z.2)), hd.fderiv]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide,
      show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_zero, zero_add,
      add_zero, mul_one, bernProd]
  · field_simp [(bern1_pos h1 h1' z.2).ne']
  · field_simp [(bern1_pos h0 h0' z.1).ne']

private theorem bernProd_half_pos (z : Bool × Bool) : 0 < bernProd (fun _ ↦ (1 / 2 : ℝ)) z :=
  mul_pos (bern1_pos (by norm_num) (by norm_num) z.1) (bern1_pos (by norm_num) (by norm_num) z.2)

private theorem integral_param_bernProd_half (f : Bool × Bool → ℝ) :
    ∫ z, f z ∂(paramMeasure Measure.count bernProd (fun _ ↦ (1 / 2 : ℝ))) =
      (1 / 4 : ℝ) * (f (false, false) + f (false, true) + f (true, false) + f (true, true)) := by
  rw [integral_paramMeasure Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun z ↦ (bernProd_half_pos z).le), integral_count_bool_prod]
  simp only [bernProd, bern1, Bool.false_eq_true, ↓reduceIte]; ring

private theorem bernProd_half_fisherInfoMat :
    fisherInfoMat (paramMeasure Measure.count bernProd (fun _ ↦ (1 / 2 : ℝ)))
      bernProd (fun _ ↦ (1 / 2 : ℝ)) = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let θ₀ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  ext i j; rw [fisherInfoMat_apply, integral_param_bernProd_half]
  simp_rw [show (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = θ₀ from rfl,
    scoreVec_bernProd (θ := θ₀) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  fin_cases i <;> fin_cases j <;> simp [bern1, θ₀] <;> norm_num

/-- Non-vacuity witness for multivariate Cramér–Rao and Bartlett's identity: for an independent
2-parameter Bernoulli product on `Bool × Bool` at `θ = (1/2, 1/2)`, the Fisher information matrix
is `4 • 1` (positive definite), Bartlett's second-derivative identity holds, and the indicator
estimator `T (b₁, b₂) = (1_{b₁}, 1_{b₂})` attains exact multivariate Cramér–Rao equality
`covMat μ T - (fisherInfoMat μ p θ)⁻¹ = 0`. -/
theorem exists_multivariate_cramer_rao_attainment_boolProd :
    ∃ (p : (Fin 2 → ℝ) → Bool × Bool → ℝ) (θ : Fin 2 → ℝ) (T : Bool × Bool → Fin 2 → ℝ),
      IsProbabilityMeasure (paramMeasure Measure.count p θ) ∧
      (fisherInfoMat (paramMeasure Measure.count p θ) p θ).PosDef ∧
      fisherInfoMat (paramMeasure Measure.count p θ) p θ =
        (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ i j, fisherInfoMat (paramMeasure Measure.count p θ) p θ i j =
        -∫ z, fderiv ℝ (fun u ↦ scoreVec p u z i) θ (Pi.single j 1)
          ∂(paramMeasure Measure.count p θ)) ∧
      covMat (paramMeasure Measure.count p θ) T -
        (fisherInfoMat (paramMeasure Measure.count p θ) p θ)⁻¹ = 0 := by
  let θ₀ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hprob : IsProbabilityMeasure (paramMeasure Measure.count bernProd θ₀) :=
    isProbabilityMeasure_paramMeasure (Eventually.of_forall fun z ↦ (bernProd_half_pos z).le)
      Integrable.of_finite (by rw [integral_count_bool_prod]; norm_num [bernProd, bern1, θ₀])
  refine ⟨bernProd, θ₀, bernEst, hprob,
    bernProd_half_fisherInfoMat ▸ Matrix.PosDef.smul Matrix.PosDef.one (by norm_num),
    bernProd_half_fisherInfoMat, ?_, ?_⟩
  · intro i j
    have hnear : ∀ᶠ u in 𝓝 θ₀, 0 < u 0 ∧ u 0 < 1 ∧ 0 < u 1 ∧ u 1 < 1 := by
      have hcoord : ∀ k : Fin 2, ∀ᶠ u in 𝓝 θ₀, u k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
        ((continuous_apply k).continuousAt (x := θ₀)).eventually
          (Ioo_mem_nhds (by norm_num [θ₀]) (by norm_num [θ₀]))
      filter_upwards [hcoord 0, hcoord 1] with u h0 h1 using ⟨h0.1, h0.2, h1.1, h1.2⟩
    have hscore_diff : ∀ z : Bool × Bool, DifferentiableAt ℝ (fun u ↦ scoreVec bernProd u z i) θ₀ :=
      fun z ↦ by
        have hpart : ∀ (k : Fin 2) (b : Bool), DifferentiableAt ℝ
            (fun u : Fin 2 → ℝ ↦ (if b then (1 : ℝ) else -1) * (bern1 (u k) b)⁻¹) θ₀ := fun k b ↦
          ((bern1_proj_hasFDerivAt θ₀ k b).differentiableAt.inv
            (bern1_pos (t := θ₀ k) (by norm_num [θ₀]) (by norm_num [θ₀]) b).ne').const_mul _
        fin_cases i
        · exact (hpart 0 z.1).congr_of_eventuallyEq (hnear.mono fun u ⟨a, b, c, d⟩ ↦ by
            change scoreVec bernProd u z 0 = _
            rw [scoreVec_bernProd a b c d z 0]; simp [div_eq_mul_inv])
        · exact (hpart 1 z.2).congr_of_eventuallyEq (hnear.mono fun u ⟨a, b, c, d⟩ ↦ by
            change scoreVec bernProd u z 1 = _
            rw [scoreVec_bernProd a b c d z 1]; simp [div_eq_mul_inv])
    let line : ℝ → Fin 2 → ℝ := fun t ↦ θ₀ + t • Pi.single j 1
    have hline0 : line 0 = θ₀ := by simp [line]
    have hzero : ∀ᶠ t in 𝓝 (0 : ℝ),
        ∫ z, bernProd (line t) z * scoreVec bernProd (line t) z i ∂Measure.count = 0 := by
      have hlc : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
      filter_upwards [hlc.continuousAt.eventually (hline0.symm ▸ hnear)] with t ⟨a, b, c, d⟩
      rw [integral_count_bool_prod]; simp_rw [scoreVec_bernProd a b c d]
      fin_cases i <;> simp [bernProd, bern1] <;>
        field_simp [a.ne', (sub_pos.mpr b).ne', c.ne', (sub_pos.mpr d).ne'] <;> ring
    have hdiff : HasDerivAt
        (fun t : ℝ ↦ ∫ z, bernProd (line t) z * scoreVec bernProd (line t) z i ∂Measure.count)
        (∫ z, (fderiv ℝ (fun u ↦ bernProd u z) θ₀ (Pi.single j 1) * scoreVec bernProd θ₀ z i +
          bernProd θ₀ z * fderiv ℝ (fun u ↦ scoreVec bernProd u z i) θ₀ (Pi.single j 1))
          ∂Measure.count) 0 := by
      have hline : HasDerivAt line (Pi.single j 1) 0 := by
        simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add θ₀
      have hcomp : ∀ (F : (Fin 2 → ℝ) → ℝ), DifferentiableAt ℝ F θ₀ →
          HasDerivAt (fun t ↦ F (line t)) (fderiv ℝ F θ₀ (Pi.single j 1)) 0 := fun F hF ↦ by
        simpa [Function.comp_def, line] using
          ((hline0.symm ▸ hF.hasFDerivAt : HasFDerivAt F _ (line 0)).comp_hasDerivAt (0 : ℝ) hline)
      have hterm : ∀ z : Bool × Bool,
          HasDerivAt (fun t : ℝ ↦ bernProd (line t) z * scoreVec bernProd (line t) z i)
            (fderiv ℝ (fun u ↦ bernProd u z) θ₀ (Pi.single j 1) * scoreVec bernProd θ₀ z i +
              bernProd θ₀ z * fderiv ℝ (fun u ↦ scoreVec bernProd u z i) θ₀ (Pi.single j 1)) 0 :=
        fun z ↦ by simpa [line] using
          (hcomp _ (bernProd_hasFDerivAt θ₀ z).differentiableAt).fun_mul (hcomp _ (hscore_diff z))
      simp_rw [integral_count_bool_prod]
      exact (((hterm (false, false)).fun_add (hterm (false, true))).fun_add
        (hterm (true, false))).fun_add (hterm (true, true))
    exact fisherInfoMat_eq_neg_integral_hessian i j Measurable.of_discrete.aemeasurable
      (Eventually.of_forall bernProd_half_pos)
      (Eventually.of_forall fun z ↦ (bernProd_hasFDerivAt θ₀ z).differentiableAt)
      hzero hdiff Integrable.of_finite Integrable.of_finite
  · have hI_inv : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := Matrix.inv_eq_right_inv (by simp)
    have hmean : ∀ a : Fin 2,
        ∫ z, bernEst z a ∂(paramMeasure Measure.count bernProd θ₀) = 1 / 2 := fun a ↦ by
      rw [integral_param_bernProd_half]; fin_cases a <;> simp [bernEst] <;> norm_num
    have hcov : covMat (paramMeasure Measure.count bernProd θ₀) bernEst =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext a b; rw [covMat_apply, hmean a, hmean b, integral_param_bernProd_half]
      fin_cases a <;> fin_cases b <;> simp [bernEst] <;> norm_num
    rw [bernProd_half_fisherInfoMat, hI_inv, hcov, sub_self]

private noncomputable def quarticPrior (θ : ℝ) : ℝ := 960 * (θ - 1 / 4) ^ 2 * (3 / 4 - θ) ^ 2

private theorem quarticPrior_hasDerivAt (θ : ℝ) :
    HasDerivAt quarticPrior (1920 * (θ - 1 / 4) * (3 / 4 - θ) * (1 - 2 * θ)) θ := by
  have ha : HasDerivAt (fun t : ℝ ↦ t - 1 / 4) 1 θ := (hasDerivAt_id θ).sub_const (1 / 4 : ℝ)
  have hb : HasDerivAt (fun t : ℝ ↦ 3 / 4 - t) (-1) θ := by
    simpa using (hasDerivAt_id θ).const_sub (3 / 4 : ℝ)
  change HasDerivAt (fun t ↦ 960 * (t - 1 / 4) ^ 2 * (3 / 4 - t) ^ 2) _ θ
  convert ((ha.fun_pow 2).const_mul 960).fun_mul (hb.fun_pow 2) using 1; ring

private theorem integral_quarticPrior : ∫ θ in (1 / 4 : ℝ)..(3 / 4 : ℝ), quarticPrior θ = 1 := by
  let F : ℝ → ℝ := fun θ ↦ 960 * ((θ - 1 / 2) / 256 - (θ - 1 / 2) ^ 3 / 24 + (θ - 1 / 2) ^ 5 / 5)
  have hF : ∀ θ ∈ Set.uIcc (1 / 4 : ℝ) (3 / 4 : ℝ), HasDerivAt F (quarticPrior θ) θ := fun θ _ ↦ by
    have hu : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 θ := (hasDerivAt_id θ).sub_const (1 / 2 : ℝ)
    convert (((hu.div_const 256).fun_sub ((hu.fun_pow 3).div_const 24)).fun_add
      ((hu.fun_pow 5).div_const 5)).const_mul 960 using 1; unfold quarticPrior; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by unfold quarticPrior; fun_prop : Continuous quarticPrior).intervalIntegrable _ _)]
  dsimp [F]; norm_num

private theorem priorFisherInfo_quarticPrior_ae :
    ∀ᵐ θ ∂volume.restrict (Set.uIoc (1 / 4 : ℝ) (3 / 4 : ℝ)),
      (deriv quarticPrior θ) ^ 2 / quarticPrior θ = 15360 * (θ - 1 / 2) ^ 2 := by
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ θ ∂volume, θ ≠ (3 / 4 : ℝ) by simp [ae_iff]),
    ae_restrict_mem measurableSet_uIoc] with θ hne hmem
  rw [Set.uIoc_of_le (by norm_num)] at hmem
  have hq : quarticPrior θ ≠ 0 := by
    unfold quarticPrior; have : 0 < θ - 1 / 4 := by linarith [hmem.1]
    have : 0 < 3 / 4 - θ := by linarith [lt_of_le_of_ne hmem.2 hne]
    positivity
  rw [(quarticPrior_hasDerivAt θ).deriv, div_eq_iff hq]; unfold quarticPrior; ring

private theorem priorFisherInfo_quarticPrior :
    priorFisherInfo (1 / 4) (3 / 4) quarticPrior = 160 := by
  rw [priorFisherInfo_def,
    intervalIntegral.integral_congr_ae_restrict priorFisherInfo_quarticPrior_ae]
  have hG : ∀ θ ∈ Set.uIcc (1 / 4 : ℝ) (3 / 4 : ℝ),
      HasDerivAt (fun t : ℝ ↦ 5120 * (t - 1 / 2) ^ 3) (15360 * (θ - 1 / 2) ^ 2) θ := fun θ _ ↦ by
    have hu : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 θ := (hasDerivAt_id' θ).sub_const (1 / 2 : ℝ)
    convert (hu.fun_pow 3).const_mul 5120 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((by fun_prop : Continuous fun θ : ℝ ↦ 15360 * (θ - 1 / 2) ^ 2).intervalIntegrable _ _)]
  norm_num

private theorem integrable_Ioc_count_bool {g : ℝ → Bool → ℝ}
    (hg : ∀ b, Continuous (fun θ ↦ g θ b)) :
    Integrable (Function.uncurry g)
      ((volume.restrict (Set.Ioc (1 / 4 : ℝ) (3 / 4 : ℝ))).prod Measure.count) := by
  have hcont : Continuous (Function.uncurry g) := continuous_iff_continuousAt.mpr fun ⟨θ, b⟩ ↦ by
    refine ContinuousAt.congr_of_eventuallyEq (f := fun p : ℝ × Bool ↦ g p.1 b)
      ((hg b).continuousAt.comp continuous_fst.continuousAt) ?_
    filter_upwards [prod_mem_nhds Filter.univ_mem (show ({b} : Set Bool) ∈ 𝓝 b by
      simp [nhds_discrete])] with ⟨θ', b'⟩ ⟨_, hb'⟩
    have hb : b' = b := Set.mem_singleton_iff.mp hb'
    simp [Function.uncurry, hb]
  rw [integrable_prod_iff hcont.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, ?_⟩
  have hci : Continuous (fun θ : ℝ ↦ ∫ b, ‖g θ b‖ ∂Measure.count) := by
    rw [show (fun θ : ℝ ↦ ∫ b, ‖g θ b‖ ∂Measure.count) = fun θ ↦ ‖g θ false‖ + ‖g θ true‖ from
      funext fun θ ↦ integral_count_bool _]
    exact (hg false).norm.add (hg true).norm
  exact hci.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

/-- Non-vacuity witness for `van_trees_bayes_bound`: on the scalar Bernoulli model on `Bool`
over `[1/4, 3/4]` with the quartic prior `π θ = 960 * (θ - 1/4)^2 * (3/4 - θ)^2`, every
hypothesis of `van_trees_bayes_bound` holds, `priorFisherInfo (1/4) (3/4) π = 160 > 0`, and
every estimator `T : Bool → ℝ` obeys the explicit Bayes MSE lower bound. -/
theorem exists_van_trees_bernoulli_quartic_witness :
    ∃ (π : ℝ → ℝ) (p : ℝ → Bool → ℝ),
      π (1 / 4) = 0 ∧ π (3 / 4) = 0 ∧
      (∫ θ in (1 / 4 : ℝ)..(3 / 4 : ℝ), π θ = 1) ∧
      priorFisherInfo (1 / 4) (3 / 4) π = 160 ∧
      0 < priorFisherInfo (1 / 4) (3 / 4) π ∧
      ∀ T : Bool → ℝ,
        1 / ((∫ θ in (1 / 4 : ℝ)..(3 / 4 : ℝ),
          scalarFisherInfo (paramMeasure Measure.count p θ) p θ * π θ) +
            priorFisherInfo (1 / 4) (3 / 4) π) ≤
        ∫ θ in (1 / 4 : ℝ)..(3 / 4 : ℝ),
          (∫ x, (T x - θ) ^ 2 ∂(paramMeasure Measure.count p θ)) * π θ := by
  refine ⟨quarticPrior, bern1, by norm_num [quarticPrior], by norm_num [quarticPrior],
    integral_quarticPrior, priorFisherInfo_quarticPrior,
    by rw [priorFisherInfo_quarticPrior]; norm_num, fun T ↦ ?_⟩
  have hab : (1 / 4 : ℝ) < 3 / 4 := by norm_num
  have hπ_pos : ∀ θ ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4 : ℝ), 0 < quarticPrior θ := fun θ ⟨h1, h2⟩ ↦ by
    unfold quarticPrior; have : 0 < θ - 1 / 4 := by linarith
    have : 0 < 3 / 4 - θ := by linarith
    positivity
  have hp_one : ∀ θ ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4 : ℝ), ∫ b, bern1 θ b ∂Measure.count = 1 :=
    fun θ _ ↦ by rw [integral_count_bool]; simp [bern1]
  have hscore_zero : ∀ θ ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4 : ℝ),
      ∫ b, scalarScore bern1 θ b ∂(paramMeasure Measure.count bern1 θ) = 0 := fun θ ⟨h1, h2⟩ ↦ by
    rw [integral_param_bern1 (by linarith) (by linarith),
      scalarScore_bern1 (by linarith) (by linarith) false,
      scalarScore_bern1 (by linarith) (by linarith) true]
    simp only [bern1, Bool.false_eq_true, ↓reduceIte]
    field_simp [show θ ≠ 0 by linarith, show (1 : ℝ) - θ ≠ 0 by linarith]; ring
  have hmem_fin : ∀ θ ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4 : ℝ), ∀ f : Bool → ℝ,
      MemLp f 2 (paramMeasure Measure.count bern1 θ) := fun θ ⟨h1, h2⟩ f ↦ by
    have := isProbabilityMeasure_paramMeasure
      (Eventually.of_forall fun b ↦ (bern1_pos (by linarith) (by linarith) b).le)
      Integrable.of_finite (hp_one θ ⟨h1, h2⟩)
    exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
      (max |f false| |f true|) (Eventually.of_forall fun b ↦ by cases b <;> simp [Real.norm_eq_abs])
  have hderiv_cont : ∀ b : Bool, Continuous fun θ : ℝ ↦
      (if b then (1 : ℝ) else -1) * quarticPrior θ +
        bern1 θ b * (1920 * (θ - 1 / 4) * (3 / 4 - θ) * (1 - 2 * θ)) := fun b ↦ by
    cases b <;> simp only [bern1, quarticPrior, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hderiv_eq : ∀ θ b, deriv (fun t ↦ bern1 t b) θ * quarticPrior θ +
      bern1 θ b * deriv quarticPrior θ = (if b then (1 : ℝ) else -1) * quarticPrior θ +
        bern1 θ b * (1920 * (θ - 1 / 4) * (3 / 4 - θ) * (1 - 2 * θ)) := fun θ b ↦ by
    rw [(bern1_hasDerivAt θ b).deriv, (quarticPrior_hasDerivAt θ).deriv]
  have hR_int : IntervalIntegrable
      (fun θ ↦ (∫ b, (T b - θ) ^ 2 ∂(paramMeasure Measure.count bern1 θ)) * quarticPrior θ)
      volume (1 / 4) (3 / 4) := by
    refine ((by unfold quarticPrior; fun_prop : ContinuousOn (fun θ : ℝ ↦
        ((1 - θ) * (T false - θ) ^ 2 + θ * (T true - θ) ^ 2) * quarticPrior θ)
        (Set.Icc (1 / 4) (3 / 4))).intervalIntegrable_of_Icc hab.le).congr fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le hab.le] at hθ
    rw [integral_param_bern1 (by linarith [hθ.1]) (by linarith [hθ.2])]
  have hI_int : IntervalIntegrable
      (fun θ ↦ scalarFisherInfo (paramMeasure Measure.count bern1 θ) bern1 θ * quarticPrior θ)
      volume (1 / 4) (3 / 4) := by
    have hcont : ContinuousOn (fun θ : ℝ ↦ ((1 - θ)⁻¹ + θ⁻¹) * quarticPrior θ)
        (Set.Icc (1 / 4) (3 / 4)) :=
      (((continuousOn_const.sub continuousOn_id).inv₀ fun θ hθ ↦
          show (1 : ℝ) - θ ≠ 0 by linarith [hθ.2]).add
        (continuousOn_id.inv₀ fun θ hθ ↦ show θ ≠ 0 by linarith [hθ.1])).mul
        (by unfold quarticPrior; fun_prop)
    refine (hcont.intervalIntegrable_of_Icc hab.le).congr fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le hab.le] at hθ
    rw [scalarFisherInfo_def, integral_param_bern1 (by linarith [hθ.1]) (by linarith [hθ.2]),
      scalarScore_bern1 (by linarith [hθ.1]) (by linarith [hθ.2]) false,
      scalarScore_bern1 (by linarith [hθ.1]) (by linarith [hθ.2]) true]
    simp only [bern1, Bool.false_eq_true, ↓reduceIte]
    have ha : θ ≠ 0 := by linarith [hθ.1]
    have hb : (1 : ℝ) - θ ≠ 0 := by linarith [hθ.2]
    field_simp [ha, hb]
  exact van_trees_bayes_bound hab (by norm_num [quarticPrior]) (by norm_num [quarticPrior])
    hπ_pos integral_quarticPrior (fun θ _ ↦ (quarticPrior_hasDerivAt θ).differentiableAt)
    (fun b θ _ ↦ (bern1_hasDerivAt θ b).differentiableAt)
    (fun θ ⟨h1, h2⟩ ↦ Eventually.of_forall fun b ↦ bern1_pos (by linarith) (by linarith) b)
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable) (fun _ _ ↦ Integrable.of_finite) hp_one
    hscore_zero (fun θ hθ ↦ hmem_fin θ hθ _) (fun θ hθ ↦ hmem_fin θ hθ _)
    (fun b ↦ by simp_rw [hderiv_eq]; exact (hderiv_cont b).intervalIntegrable _ _)
    (integrable_Ioc_count_bool fun b ↦ by
      cases b <;> simp only [bern1, quarticPrior, Bool.false_eq_true, ↓reduceIte] <;> fun_prop)
    (by simp_rw [hderiv_eq]; exact integrable_Ioc_count_bool fun b ↦
      (continuous_const.sub continuous_id).mul (hderiv_cont b))
    hR_int hI_int
    (((by fun_prop : Continuous fun θ : ℝ ↦ 15360 * (θ - 1 / 2) ^ 2).intervalIntegrable
        (1 / 4) (3 / 4)).congr_ae (priorFisherInfo_quarticPrior_ae.mono fun _ h ↦ h.symm))

end Witnesses

end Statistics.Estim
