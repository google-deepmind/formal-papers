module

public import PaperLib.Probability.LogSobolev.Tensorization
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Subspace Logarithmic Sobolev Inequalities and Conditional Inheritance

This module extends `MeasureTheory.Measure.LogSobolevInequality` with density/log-gradient
interfaces, exact `WithLp 2` coordinate marginalization, the orthogonal-splitting **subspace
logarithmic Sobolev inequality**, joint-to-conditional/marginal inheritance, and Euclidean
orthogonal-matrix splitting coordinates:

1. **Log-gradient density form of LSI**: for any strictly positive smooth test density `h` on a
   measure satisfying `LogSobolevInequality μ C`,
   `μ.entropy h ≤ (C / 2) * ∫ h ‖D(log ∘ h)‖² dμ`, with matching `∫ h log h dμ` and
   `h = exp ∘ ψ` exponential forms.
2. **Exact `WithLp 2` marginalization**: pushing a measure on `WithLp 2 (E₁ × E₂)` forward along
   `WithLp.fstL 2 ℝ E₁ E₂` or `WithLp.sndL 2 ℝ E₁ E₂` preserves `LogSobolevInequality` with the
   exact same constant `C : ℝ` (without sign restriction on `C`).
3. **Subspace logarithmic Sobolev inequality (`SubspaceLogSobolevInequality`)**: a Borel
   probability measure `μ` on a separable Hilbert space `E` satisfies
   `SubspaceLogSobolevInequality μ C` if for every orthogonal splitting
   `Φ : E ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)`, the regular conditional distribution of `(Φ z).fst` given
   `(Φ z).snd` satisfies `LogSobolevInequality` with constant `C` almost everywhere; it implies
   global `LogSobolevInequality μ C` and is invariant under linear isometry equivalences across
   arbitrary universe levels.
4. **Joint-to-conditional and marginal inheritance**: if `(X, Y)` on `WithLp 2 (E_X × E_Y)`
   satisfies `SubspaceLogSobolevInequality μ C`, then for every orthogonal splitting
   `Ψ : E_Y ≃ₗᵢ[ℝ] WithLp 2 (E_Ys × E_Yperp)`, the conditional law of `X` given `(Ψ Y).fst`
   satisfies `LogSobolevInequality C` almost everywhere, and both marginals `μ.map fstL` and
   `μ.map sndL` inherit `SubspaceLogSobolevInequality C`.
5. **Euclidean orthogonal matrix splitting**: given `W₁ : Matrix ι κ₁ ℝ` and `W₂ : Matrix ι κ₂ ℝ`
   with orthonormal columns spanning orthogonal complements (`W₁ᵀ * W₁ = 1`, `W₂ᵀ * W₂ = 1`,
   `W₁ᵀ * W₂ = 0`, `W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1`), `EuclideanSpace.matrixOrthogonalSplitEquiv`
   packages `z ↦ (W₁ᵀ z, W₂ᵀ z)` as an orthogonal splitting equivalence.

## Main declarations (in `MeasureTheory.Measure` unless noted)

* `LogSobolevInequality.entropy_le_half_mul_integral_mul_norm_fderiv_log_sq`,
  `LogSobolevInequality.integral_mul_log_le_half_mul_integral_mul_norm_fderiv_log_sq`:
  log-gradient density forms of `LogSobolevInequality`.
* `LogSobolevInequality.entropy_exp_le_half_mul_integral_exp_mul_norm_fderiv_sq`,
  `LogSobolevInequality.integral_exp_mul_le_half_mul_integral_exp_mul_norm_fderiv_sq`:
  exponential density forms of `LogSobolevInequality`.
* `LogSobolevInequality.map_withLp_fstL`,
  `LogSobolevInequality.map_withLp_sndL`: exact `WithLp 2` marginalization.
* `SubspaceLogSobolevInequality`,
  `SubspaceLogSobolevInequality_def`,
  `SubspaceLogSobolevInequality.apply`,
  `SubspaceLogSobolevInequality.mono`,
  `SubspaceLogSobolevInequality.ae_condDistrib`,
  `SubspaceLogSobolevInequality.logSobolevInequality_div_measure_univ`,
  `SubspaceLogSobolevInequality.logSobolevInequality`,
  `SubspaceLogSobolevInequality.map_linearIsometryEquiv`,
  `subspaceLogSobolevInequality_map_linearIsometryEquiv_iff`,
  `SubspaceLogSobolevInequality.ae_condDistrib_left_given_splitting_right`,
  `SubspaceLogSobolevInequality.map_fst`,
  `SubspaceLogSobolevInequality.map_snd`: subspace LSI API and inheritance.
* `EuclideanSpace.matrixOrthogonalSplitEquiv`,
  `SubspaceLogSobolevInequality.ae_condDistrib_transpose_mul`,
  `SubspaceLogSobolevInequality.ae_condDistrib_left_given_transpose_mul_right`:
  Euclidean orthogonal matrix splitting corollaries.

## References

* Arne Bouillon, Oliver R. A. Dunbar, *Likelihood-informed dimension reduction across tempered
  Bayesian posteriors*, arXiv:2605.21717 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace

namespace MeasureTheory.Measure

/-! ### Log-gradient and exponential density forms of LSI -/

section LogGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Log-gradient density form of the logarithmic Sobolev inequality (entropy bound)**: if `μ`
satisfies `LogSobolevInequality μ C` and `h : E → ℝ` is smooth, everywhere strictly positive, and
has integrable `h`, `h * log h`, and `h * ‖fderiv ℝ (log ∘ h)‖²`, then
`μ.entropy h ≤ (C / 2) * ∫ x, h x * ‖fderiv ℝ (fun y ↦ Real.log (h y)) x‖ ^ 2 ∂μ`. -/
theorem LogSobolevInequality.entropy_le_half_mul_integral_mul_norm_fderiv_log_sq
    {μ : Measure E} {C : ℝ} (hLSI : μ.LogSobolevInequality C) {h : E → ℝ}
    (hh : ContDiff ℝ ∞ h) (hh_pos : ∀ x, 0 < h x)
    (hh_int : Integrable h μ) (hh_log_int : Integrable (fun x ↦ h x * Real.log (h x)) μ)
    (hh_grad : Integrable (fun x ↦ h x * ‖fderiv ℝ (fun y ↦ Real.log (h y)) x‖ ^ 2) μ) :
    μ.entropy h ≤ (C / 2) * ∫ x, h x * ‖fderiv ℝ (fun y ↦ Real.log (h y)) x‖ ^ 2 ∂μ := by
  let f : E → ℝ := fun x ↦ √(h x)
  have hf_contDiff : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    exact (Real.contDiffAt_sqrt (hh_pos x).ne').comp x hh.contDiffAt
  have hf_sq : (fun x ↦ f x ^ 2) = h := funext fun x ↦ Real.sq_sqrt (hh_pos x).le
  have hf_sq_pt (x : E) : f x ^ 2 = h x := Real.sq_sqrt (hh_pos x).le
  have hlog_deriv (x : E) :
      fderiv ℝ (fun y ↦ Real.log (h y)) x = (h x)⁻¹ • fderiv ℝ h x :=
    ((hh.differentiable (by simp) x).hasFDerivAt.log (hh_pos x).ne').fderiv
  have hf_deriv (x : E) : fderiv ℝ f x = (2 * √(h x))⁻¹ • fderiv ℝ h x := by
    have hdh := (hh.differentiable (by simp) x).hasFDerivAt
    have hsqrt : HasDerivAt Real.sqrt (2 * √(h x))⁻¹ (h x) := by
      simpa only [one_div] using Real.hasDerivAt_sqrt (hh_pos x).ne'
    exact (HasDerivAt.comp_hasFDerivAt x hsqrt hdh).fderiv
  have hnorm_sq (x : E) :
      ‖fderiv ℝ f x‖ ^ 2 = (1 / 4 : ℝ) * (h x * ‖fderiv ℝ (fun y ↦ Real.log (h y)) x‖ ^ 2) := by
    have hne : h x ≠ 0 := (hh_pos x).ne'
    have hsq_pos : 0 < √(h x) := Real.sqrt_pos.mpr (hh_pos x)
    have hinv1 : (0 : ℝ) ≤ (2 * √(h x))⁻¹ := inv_nonneg.mpr (by positivity)
    have hinv2 : (0 : ℝ) ≤ (h x)⁻¹ := inv_nonneg.mpr (hh_pos x).le
    rw [hf_deriv x, hlog_deriv x, norm_smul, norm_smul, Real.norm_of_nonneg hinv1,
      Real.norm_of_nonneg hinv2, mul_pow, mul_pow, inv_pow, inv_pow, mul_pow,
      Real.sq_sqrt (hh_pos x).le]
    field_simp [hne, hsq_pos.ne']
    ring
  have hdf_memLp : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact (hf_contDiff.continuous_fderiv (by simp)).norm.aestronglyMeasurable
    · simp_rw [hnorm_sq]
      exact hh_grad.const_mul (1 / 4 : ℝ)
  have hf2_int : Integrable (fun x ↦ f x ^ 2) μ := by simpa only [hf_sq] using hh_int
  have hf2log_int : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ := by
    simpa only [hf_sq_pt] using hh_log_int
  have hlsi := hLSI.apply f hf_contDiff hdf_memLp hf2_int hf2log_int
  rw [hf_sq] at hlsi
  calc μ.entropy h ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := hlsi
    _ = 2 * C * ∫ x, (1 / 4 : ℝ) * (h x * ‖fderiv ℝ (fun y ↦ Real.log (h y)) x‖ ^ 2) ∂μ := by
        simp_rw [hnorm_sq]
    _ = (C / 2) * ∫ x, h x * ‖fderiv ℝ (fun y ↦ Real.log (h y)) x‖ ^ 2 ∂μ := by
        rw [integral_const_mul]; ring

/-- **Log-gradient density form of LSI (unit-mean form)**: when `∫ x, h x ∂μ = 1`,
the functional entropy reduces to `∫ x, h x * Real.log (h x) ∂μ`. -/
theorem LogSobolevInequality.integral_mul_log_le_half_mul_integral_mul_norm_fderiv_log_sq
    {μ : Measure E} {C : ℝ} (hLSI : μ.LogSobolevInequality C)
    {h : E → ℝ} (hh : ContDiff ℝ ∞ h) (hh_pos : ∀ x, 0 < h x)
    (hh_int : Integrable h μ) (hh_log_int : Integrable (fun x ↦ h x * Real.log (h x)) μ)
    (hh_grad : Integrable (fun x ↦ h x * ‖fderiv ℝ (fun y ↦ Real.log (h y)) x‖ ^ 2) μ)
    (hh_one : ∫ x, h x ∂μ = 1) :
    ∫ x, h x * Real.log (h x) ∂μ ≤
      (C / 2) * ∫ x, h x * ‖fderiv ℝ (fun y ↦ Real.log (h y)) x‖ ^ 2 ∂μ := by
  have hbound :=
    hLSI.entropy_le_half_mul_integral_mul_norm_fderiv_log_sq hh hh_pos hh_int hh_log_int hh_grad
  simpa only [Measure.entropy_def, hh_one, Real.log_one, mul_zero, sub_zero] using hbound

/-- **Exponential density form of LSI (entropy bound)**: for smooth `ψ : E → ℝ` with
`h = exp ∘ ψ`, `μ.entropy (fun x ↦ exp (ψ x)) ≤ (C / 2) * ∫ x, exp (ψ x) * ‖fderiv ℝ ψ x‖² dμ`. -/
theorem LogSobolevInequality.entropy_exp_le_half_mul_integral_exp_mul_norm_fderiv_sq
    {μ : Measure E} {C : ℝ} (hLSI : μ.LogSobolevInequality C) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (h_int : Integrable (fun x ↦ Real.exp (ψ x)) μ)
    (h_log_int : Integrable (fun x ↦ Real.exp (ψ x) * ψ x) μ)
    (h_grad : Integrable (fun x ↦ Real.exp (ψ x) * ‖fderiv ℝ ψ x‖ ^ 2) μ) :
    μ.entropy (fun x ↦ Real.exp (ψ x)) ≤
      (C / 2) * ∫ x, Real.exp (ψ x) * ‖fderiv ℝ ψ x‖ ^ 2 ∂μ := by
  have hlog_eq : (fun y ↦ Real.log (Real.exp (ψ y))) = ψ := funext fun y ↦ Real.log_exp (ψ y)
  have hh_log_int : Integrable (fun x ↦ Real.exp (ψ x) * Real.log (Real.exp (ψ x))) μ := by
    simpa only [Real.log_exp] using h_log_int
  have hh_grad :
      Integrable (fun x ↦ Real.exp (ψ x) * ‖fderiv ℝ (fun y ↦ Real.log (Real.exp (ψ y))) x‖ ^ 2)
        μ := by
    simpa only [hlog_eq] using h_grad
  have hres := hLSI.entropy_le_half_mul_integral_mul_norm_fderiv_log_sq (Real.contDiff_exp.comp hψ)
    (fun x ↦ Real.exp_pos (ψ x)) h_int hh_log_int hh_grad
  simpa only [Function.comp_def, hlog_eq] using hres

/-- **Exponential density form of LSI (unit-mean form)**: when `∫ x, exp (ψ x) ∂μ = 1`,
`∫ x, exp (ψ x) * ψ x ∂μ ≤ (C / 2) * ∫ x, exp (ψ x) * ‖fderiv ℝ ψ x‖² dμ`.
-/
theorem LogSobolevInequality.integral_exp_mul_le_half_mul_integral_exp_mul_norm_fderiv_sq
    {μ : Measure E} {C : ℝ} (hLSI : μ.LogSobolevInequality C)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h_int : Integrable (fun x ↦ Real.exp (ψ x)) μ)
    (h_log_int : Integrable (fun x ↦ Real.exp (ψ x) * ψ x) μ)
    (h_grad : Integrable (fun x ↦ Real.exp (ψ x) * ‖fderiv ℝ ψ x‖ ^ 2) μ)
    (h_one : ∫ x, Real.exp (ψ x) ∂μ = 1) :
    ∫ x, Real.exp (ψ x) * ψ x ∂μ ≤
      (C / 2) * ∫ x, Real.exp (ψ x) * ‖fderiv ℝ ψ x‖ ^ 2 ∂μ := by
  have hbound :=
    hLSI.entropy_exp_le_half_mul_integral_exp_mul_norm_fderiv_sq hψ h_int h_log_int h_grad
  simp_rw [Measure.entropy_def, h_one, Real.log_one, mul_zero, sub_zero, Real.log_exp] at hbound
  exact hbound

end LogGradient

/-! ### Exact `WithLp 2` marginalization of `LogSobolevInequality` -/

section WithLpMarginal

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
  [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]

omit [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
  [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂] in
private lemma norm_fderiv_comp_withLp_fstL (f : E₁ → ℝ) (hf : Differentiable ℝ f)
    (p : WithLp 2 (E₁ × E₂)) :
    ‖fderiv ℝ (fun z : WithLp 2 (E₁ × E₂) ↦ f (WithLp.fstL 2 ℝ E₁ E₂ z)) p‖ =
      ‖fderiv ℝ f (WithLp.fstL 2 ℝ E₁ E₂ p)‖ := by
  let q := WithLp.fstL 2 ℝ E₁ E₂
  have hderiv : fderiv ℝ (fun z ↦ f (q z)) p = (fderiv ℝ f (q p)).comp q :=
    ((hf (q p)).hasFDerivAt.comp p q.hasFDerivAt).fderiv
  rw [hderiv]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ f (q p))) fun w ↦ ?_
    refine ((fderiv ℝ f (q p)).le_opNorm (q w)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [WithLp.prod_norm_eq_of_L2]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ((fderiv ℝ f (q p)).comp q))
        fun v ↦ ?_
    let w : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (v, (0 : E₂))
    have hnorm : ‖w‖ = ‖v‖ := by simp [w]
    have hle := ((fderiv ℝ f (q p)).comp q).le_opNorm w
    have hqw : q w = v := by simp [q, w]
    rw [ContinuousLinearMap.comp_apply, hqw, hnorm] at hle
    exact hle

omit [SecondCountableTopology E₁] in
/-- **Exact `WithLp 2` first-coordinate marginalization**: if a measure `μ` on the Hilbert direct
sum `WithLp 2 (E₁ × E₂)` satisfies `LogSobolevInequality μ C`, then its marginal along
`WithLp.fstL 2 ℝ E₁ E₂` satisfies `LogSobolevInequality` with the same constant `C`. -/
theorem LogSobolevInequality.map_withLp_fstL {μ : Measure (WithLp 2 (E₁ × E₂))} {C : ℝ}
    (h : μ.LogSobolevInequality C) :
    (μ.map (WithLp.fstL 2 ℝ E₁ E₂)).LogSobolevInequality C := by
  let q := WithLp.fstL 2 ℝ E₁ E₂
  have hqm : Measurable q := q.continuous.measurable
  rw [LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  have hd : MemLp (fun z : WithLp 2 (E₁ × E₂) ↦ ‖fderiv ℝ (fun w ↦ f (q w)) z‖) 2 μ := by
    have hae : MemLp (fun z ↦ ‖fderiv ℝ f (q z)‖) 2 μ := hdf.comp_of_map hqm.aemeasurable
    dsimp only [q]
    simp_rw [norm_fderiv_comp_withLp_fstL f (hf.differentiable (by simp))]
    exact hae
  have hcomp2 : Integrable (fun z : WithLp 2 (E₁ × E₂) ↦ f (q z) ^ 2) μ :=
    (integrable_map_measure hf2.aestronglyMeasurable hqm.aemeasurable).mp hf2
  have hcomp2log :
      Integrable (fun z : WithLp 2 (E₁ × E₂) ↦ f (q z) ^ 2 * Real.log (f (q z) ^ 2)) μ :=
    (integrable_map_measure hf2log.aestronglyMeasurable hqm.aemeasurable).mp hf2log
  have hlsi := h.apply (fun z ↦ f (q z)) (hf.comp q.contDiff) hd hcomp2 hcomp2log
  have hent :
      (μ.map q).entropy (fun y ↦ f y ^ 2) = μ.entropy (fun z ↦ f (q z) ^ 2) :=
    Measure.entropy_map_of_aestronglyMeasurable hqm.aemeasurable hf2.aestronglyMeasurable
      hf2log.aestronglyMeasurable
  have henergy :
      (∫ z, ‖fderiv ℝ (fun w ↦ f (q w)) z‖ ^ 2 ∂μ) =
        ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂μ.map q := by
    dsimp only [q]
    simp_rw [norm_fderiv_comp_withLp_fstL f (hf.differentiable (by simp))]
    exact (integral_map hqm.aemeasurable hdf.integrable_sq.aestronglyMeasurable).symm
  rwa [← hent, henergy] at hlsi

/-- **Exact `WithLp 2` second-coordinate marginalization**: if a measure `μ` on the Hilbert direct
sum `WithLp 2 (E₁ × E₂)` satisfies `LogSobolevInequality μ C`, then its marginal along
`WithLp.sndL 2 ℝ E₁ E₂` satisfies `LogSobolevInequality` with the same constant `C`. -/
theorem LogSobolevInequality.map_withLp_sndL {μ : Measure (WithLp 2 (E₁ × E₂))} {C : ℝ}
    (h : μ.LogSobolevInequality C) :
    (μ.map (WithLp.sndL 2 ℝ E₁ E₂)).LogSobolevInequality C := by
  let sw : WithLp 2 (E₁ × E₂) ≃ₗᵢ[ℝ] WithLp 2 (E₂ × E₁) :=
    LinearIsometryEquiv.withLpProdComm 2 ℝ E₁ E₂
  rw [show μ.map (WithLp.sndL 2 ℝ E₁ E₂) = (μ.map sw).map (WithLp.fstL 2 ℝ E₂ E₁) by
    rw [Measure.map_map (WithLp.fstL 2 ℝ E₂ E₁).continuous.measurable sw.continuous.measurable]
    rfl]
  exact (h.map_linearIsometryEquiv sw).map_withLp_fstL

end WithLpMarginal

/-! ### Subspace logarithmic Sobolev inequality -/

section SubspaceLSI

universe u v w

/-- **Subspace logarithmic Sobolev inequality**: a finite measure `μ` on a real inner product
space `E` satisfies `SubspaceLogSobolevInequality μ C` if for every orthogonal splitting
`Φ : E ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)` into separable Borel Hilbert spaces, the conditional distribution
of `(Φ Z).fst` given `(Φ Z).snd` satisfies `LogSobolevInequality` with constant `C` for
`(μ.map (fun z ↦ (Φ z).snd))`-almost every conditioning point. -/
def SubspaceLogSobolevInequality {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (C : ℝ) : Prop :=
  ∀ (E₁ E₂ : Type u)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
    (Φ : E ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)),
    ∀ᵐ z₂ ∂(μ.map fun z ↦ (Φ z).snd),
      (condDistrib (fun z ↦ (Φ z).fst) (fun z ↦ (Φ z).snd) μ z₂).LogSobolevInequality C

/-- Unfolding characterization of `SubspaceLogSobolevInequality`. -/
theorem SubspaceLogSobolevInequality_def {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (C : ℝ) :
    SubspaceLogSobolevInequality μ C ↔
      ∀ (E₁ E₂ : Type u)
        [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
        [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
        [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
        [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
        (Φ : E ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)),
        ∀ᵐ z₂ ∂(μ.map fun z ↦ (Φ z).snd),
          (condDistrib (fun z ↦ (Φ z).fst) (fun z ↦ (Φ z).snd) μ z₂).LogSobolevInequality C :=
  Iff.rfl

/-- Apply `SubspaceLogSobolevInequality` to a same-universe orthogonal splitting
`Φ : E ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)`. -/
theorem SubspaceLogSobolevInequality.apply {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {C : ℝ} (h : μ.SubspaceLogSobolevInequality C)
    {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
    (Φ : E ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)) :
    ∀ᵐ z₂ ∂(μ.map fun z ↦ (Φ z).snd),
      (condDistrib (fun z ↦ (Φ z).fst) (fun z ↦ (Φ z).snd) μ z₂).LogSobolevInequality C :=
  h E₁ E₂ Φ

/-- Monotonicity of `SubspaceLogSobolevInequality` in the constant `C`. -/
theorem SubspaceLogSobolevInequality.mono {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {C C' : ℝ}
    (h : μ.SubspaceLogSobolevInequality C) (hC : C ≤ C') :
    μ.SubspaceLogSobolevInequality C' := by
  intro E₁ E₂ _ _ _ _ _ _ _ _ _ _ _ _ Φ
  exact (h E₁ E₂ Φ).mono fun _ hz ↦ hz.mono hC

private lemma condDistrib_comp_left {E E₁ E₂ F₁ : Type*}
    [MeasurableSpace E]
    [MeasurableSpace E₁] [StandardBorelSpace E₁] [Nonempty E₁]
    [MeasurableSpace E₂]
    [MeasurableSpace F₁] [StandardBorelSpace F₁] [Nonempty F₁]
    (μ : Measure E) [IsFiniteMeasure μ]
    (Z₁ : E → E₁) (Z₂ : E → E₂) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (q : E₁ → F₁) (hq : Measurable q) :
    ∀ᵐ z₂ ∂(μ.map Z₂),
      condDistrib (q ∘ Z₁) Z₂ μ z₂ = (condDistrib Z₁ Z₂ μ z₂).map q := by
  let κ : Kernel E₂ F₁ := (condDistrib Z₁ Z₂ μ).map q
  have hcomp : μ.map (fun z ↦ (Z₂ z, q (Z₁ z))) = μ.map Z₂ ⊗ₘ κ := by
    have hprod : μ.map (fun z ↦ (Z₂ z, Z₁ z)) = μ.map Z₂ ⊗ₘ condDistrib Z₁ Z₂ μ :=
      (compProd_map_condDistrib hZ₂.aemeasurable hZ₁.aemeasurable).symm
    have hmap1 : μ.map (fun z ↦ (Z₂ z, q (Z₁ z))) =
        (μ.map (fun z ↦ (Z₂ z, Z₁ z))).map (Prod.map id q) := by
      rw [Measure.map_map (measurable_id.prodMap hq) (hZ₂.prodMk hZ₁)]
      rfl
    rw [hmap1, hprod]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap hq) hs,
      Measure.compProd_apply ((measurable_id.prodMap hq) hs), Measure.compProd_apply hs]
    refine lintegral_congr fun z₂ ↦ ?_
    dsimp only [κ]
    rw [Kernel.map_apply _ hq, Measure.map_apply hq (measurable_prodMk_left hs)]
    rfl
  have hae := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hZ₂ (hq.comp hZ₁) hcomp
  filter_upwards [hae] with z₂ hz₂
  rw [hz₂]
  dsimp only [κ]
  rw [Kernel.map_apply _ hq]

private lemma condDistrib_map_eq {E F E₁ E₂ : Type*}
    [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace E₁] [StandardBorelSpace E₁] [Nonempty E₁]
    [MeasurableSpace E₂]
    (μ : Measure E) [IsFiniteMeasure μ] (p : E → F) (hp : Measurable p)
    (Z₁ : F → E₁) (Z₂ : F → E₂) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) :
    ∀ᵐ z₂ ∂(μ.map (Z₂ ∘ p)),
      condDistrib Z₁ Z₂ (μ.map p) z₂ = condDistrib (Z₁ ∘ p) (Z₂ ∘ p) μ z₂ := by
  have hprod : (μ.map p).map (fun x ↦ (Z₂ x, Z₁ x)) =
      (μ.map p).map Z₂ ⊗ₘ condDistrib (Z₁ ∘ p) (Z₂ ∘ p) μ := by
    rw [Measure.map_map (hZ₂.prodMk hZ₁) hp, Measure.map_map hZ₂ hp]
    exact (compProd_map_condDistrib (hZ₂.comp hp).aemeasurable
      (hZ₁.comp hp).aemeasurable).symm
  have hae := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hZ₂ hZ₁ hprod
  rwa [Measure.map_map hZ₂ hp] at hae

private lemma condDistrib_comp_linearIsometryEquiv {E E₁ E₂ F₁ F₂ : Type*}
    [MeasurableSpace E]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
    [MeasurableSpace F₁] [BorelSpace F₁] [SecondCountableTopology F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
    [MeasurableSpace F₂] [BorelSpace F₂]
    (μ : Measure E) [IsFiniteMeasure μ]
    (Z₁ : E → E₁) (Z₂ : E → E₂) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (e₁ : E₁ ≃ₗᵢ[ℝ] F₁) (e₂ : E₂ ≃ₗᵢ[ℝ] F₂) :
    ∀ᵐ w₂ ∂(μ.map (e₂ ∘ Z₂)),
      condDistrib (e₁ ∘ Z₁) (e₂ ∘ Z₂) μ w₂ =
        (condDistrib Z₁ Z₂ μ (e₂.symm w₂)).map e₁ := by
  have he₁ : Measurable e₁ := e₁.continuous.measurable
  have he₂ : Measurable e₂ := e₂.continuous.measurable
  have he₂s : Measurable e₂.symm := e₂.symm.continuous.measurable
  let κ : Kernel E₂ F₁ := (condDistrib Z₁ Z₂ μ).map e₁
  let κ' : Kernel F₂ F₁ := κ.comap e₂.symm he₂s
  have hcomp : μ.map (fun z ↦ (e₂ (Z₂ z), e₁ (Z₁ z))) =
      μ.map (e₂ ∘ Z₂) ⊗ₘ κ' := by
    have hprod : μ.map (fun z ↦ (Z₂ z, Z₁ z)) = μ.map Z₂ ⊗ₘ condDistrib Z₁ Z₂ μ :=
      (compProd_map_condDistrib hZ₂.aemeasurable hZ₁.aemeasurable).symm
    have hmap1 : μ.map (fun z ↦ (e₂ (Z₂ z), e₁ (Z₁ z))) =
        (μ.map (fun z ↦ (Z₂ z, Z₁ z))).map (Prod.map e₂ e₁) := by
      rw [Measure.map_map (he₂.prodMap he₁) (hZ₂.prodMk hZ₁)]
      rfl
    have hmap2 : μ.map (e₂ ∘ Z₂) = (μ.map Z₂).map e₂ :=
      (Measure.map_map he₂ hZ₂).symm
    rw [hmap1, hprod, hmap2]
    ext s hs
    rw [Measure.map_apply (he₂.prodMap he₁) hs,
      Measure.compProd_apply ((he₂.prodMap he₁) hs),
      Measure.compProd_apply hs,
      lintegral_map (f := fun w₂ ↦ κ' w₂ (Prod.mk w₂ ⁻¹' s))
        (Kernel.measurable_kernel_prodMk_left hs) he₂]
    refine lintegral_congr fun z₂ ↦ ?_
    rw [Kernel.comap_apply, e₂.symm_apply_apply]
    dsimp only [κ]
    rw [Kernel.map_apply _ he₁, Measure.map_apply he₁ (measurable_prodMk_left hs)]
    rfl
  have hae := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (he₂.comp hZ₂) (he₁.comp hZ₁) hcomp
  filter_upwards [hae] with w₂ hw₂
  rw [hw₂, Kernel.comap_apply]
  dsimp only [κ]
  rw [Kernel.map_apply _ he₁]

private lemma ae_map_push_null {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} (e : α ≃ᵐ β) {P : α → Prop} (hP : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ y ∂(ν.map e), P (e.symm y) := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  refine ae_iff.mpr (measure_mono_null (t := e.symm ⁻¹' N) (fun y hy ↦ hN_sub hy) ?_)
  rw [Measure.map_apply e.measurable (hN_meas.preimage e.symm.measurable)]
  convert hN_zero using 2
  ext x
  simp

/-- **Universe-polymorphic subspace LSI evaluation**: `SubspaceLogSobolevInequality μ C` implies
almost-everywhere conditional `LogSobolevInequality C` for every orthogonal splitting
`Φ : E ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)`, regardless of the universe levels of `E₁` and `E₂`. -/
theorem SubspaceLogSobolevInequality.ae_condDistrib {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] {C : ℝ}
    (h : μ.SubspaceLogSobolevInequality C)
    {E₁ : Type v} {E₂ : Type w}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (Φ : E ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)) :
    ∀ᵐ z₂ ∂(μ.map fun z ↦ (Φ z).snd),
      (condDistrib (fun z ↦ (Φ z).fst) (fun z ↦ (Φ z).snd) μ z₂).LogSobolevInequality C := by
  let p₂ : E →L[ℝ] E₂ :=
    (WithLp.sndL 2 ℝ E₁ E₂).comp Φ.toContinuousLinearEquiv.toContinuousLinearMap
  let K : Submodule ℝ E := LinearMap.ker p₂.toLinearMap
  have hKclosed : IsClosed (K : Set E) := by
    change IsClosed (p₂ ⁻¹' {(0 : E₂)})
    exact isClosed_singleton.preimage p₂.continuous
  have : CompleteSpace ↥K := hKclosed.isComplete.completeSpace_coe
  have : K.HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_completeSpace).mpr inferInstance
  have hK_mem (x : E) : x ∈ K ↔ (Φ x).snd = 0 := Iff.rfl
  have hKo_mem (x : E) : x ∈ Kᗮ ↔ (Φ x).fst = 0 := by
    constructor
    · intro hx
      have hperp : ∀ y : E₁, ⟪(Φ x).fst, y⟫_ℝ = 0 := fun y ↦ by
        let w : E := Φ.symm (WithLp.toLp 2 (y, (0 : E₂)))
        have hwK : w ∈ K := by simp [w, hK_mem]
        have h0 := (Submodule.mem_orthogonal K x).mp hx w hwK
        have hinner : ⟪Φ w, Φ x⟫_ℝ = ⟪w, x⟫_ℝ := Φ.inner_map_map w x
        rw [WithLp.prod_inner_apply] at hinner
        simpa [w, real_inner_comm] using hinner.trans h0
      by_contra hne
      have hself := hperp (Φ x).fst
      rw [real_inner_self_eq_norm_sq] at hself
      exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp hself))
    · intro hx w hw
      have h0 : (Φ w).snd = 0 := (hK_mem w).mp hw
      rw [← Φ.inner_map_map w x, WithLp.prod_inner_apply]
      change ⟪(Φ w).fst, (Φ x).fst⟫_ℝ + ⟪(Φ w).snd, (Φ x).snd⟫_ℝ = 0
      rw [hx, h0]
      simp
  let e₁ : ↥K ≃ₗᵢ[ℝ] E₁ :=
    { toFun := fun x ↦ (Φ x.val).fst
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp
      invFun := fun y ↦ ⟨Φ.symm (WithLp.toLp 2 (y, 0)), by simp [hK_mem]⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have h0 : (Φ x.val).snd = 0 := (hK_mem x.val).mp x.property
        have hpair : WithLp.toLp 2 ((Φ x.val).fst, (0 : E₂)) = Φ x.val := by
          apply WithLp.ofLp_injective 2
          ext <;> simp [h0]
        simp [hpair]
      right_inv := fun y ↦ by simp
      norm_map' := fun x ↦ by
        have h0 : (Φ x.val).snd = 0 := (hK_mem x.val).mp x.property
        change ‖(Φ x.val).fst‖ = ‖x.val‖
        rw [← Φ.norm_map x.val, WithLp.prod_norm_eq_of_L2, h0, norm_zero, zero_pow two_ne_zero,
          add_zero, Real.sqrt_sq (norm_nonneg _)] }
  let e₂ : ↥Kᗮ ≃ₗᵢ[ℝ] E₂ :=
    { toFun := fun x ↦ (Φ x.val).snd
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp
      invFun := fun y ↦ ⟨Φ.symm (WithLp.toLp 2 (0, y)), (hKo_mem _).mpr (by simp)⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have h0 : (Φ x.val).fst = 0 := (hKo_mem x.val).mp x.property
        have hpair : WithLp.toLp 2 ((0 : E₁), (Φ x.val).snd) = Φ x.val := by
          apply WithLp.ofLp_injective 2
          ext <;> simp [h0]
        simp [hpair]
      right_inv := fun y ↦ by simp
      norm_map' := fun x ↦ by
        have h0 : (Φ x.val).fst = 0 := (hKo_mem x.val).mp x.property
        change ‖(Φ x.val).snd‖ = ‖x.val‖
        rw [← Φ.norm_map x.val, WithLp.prod_norm_eq_of_L2, h0, norm_zero, zero_pow two_ne_zero,
          zero_add, Real.sqrt_sq (norm_nonneg _)] }
  have hK_ortho_closed : IsClosed (Kᗮ : Set E) := K.isClosed_orthogonal
  have : CompleteSpace ↥Kᗮ := hK_ortho_closed.isComplete.completeSpace_coe
  have hΨ_sub := h.apply K.orthogonalDecomposition
  have hZ₁_eq : (fun z ↦ (Φ z).fst) = e₁ ∘ (fun z ↦ (K.orthogonalDecomposition z).fst) := by
    ext z
    have h0 : (Φ (Kᗮ.orthogonalProjectionOnto z : E)).fst = 0 :=
      (hKo_mem _).mp (Kᗮ.orthogonalProjectionOnto z).property
    have hsum : (K.orthogonalProjectionOnto z : E) + (Kᗮ.orthogonalProjectionOnto z : E) = z := by
      simp
    dsimp [e₁]
    rw [Submodule.fst_orthogonalDecomposition_apply]
    calc (Φ z).fst = (Φ ((K.orthogonalProjectionOnto z : E) +
            (Kᗮ.orthogonalProjectionOnto z : E))).fst := by rw [hsum]
      _ = (Φ (K.orthogonalProjectionOnto z : E)).fst +
            (Φ (Kᗮ.orthogonalProjectionOnto z : E)).fst := by simp
      _ = (Φ (K.orthogonalProjectionOnto z : E)).fst := by rw [h0, add_zero]
  have hZ₂_eq : (fun z ↦ (Φ z).snd) = e₂ ∘ (fun z ↦ (K.orthogonalDecomposition z).snd) := by
    ext z
    have h0 : (Φ (K.orthogonalProjectionOnto z : E)).snd = 0 :=
      (hK_mem _).mp (K.orthogonalProjectionOnto z).property
    have hsum : (K.orthogonalProjectionOnto z : E) + (Kᗮ.orthogonalProjectionOnto z : E) = z := by
      simp
    dsimp [e₂]
    rw [Submodule.snd_orthogonalDecomposition_apply]
    calc (Φ z).snd = (Φ ((K.orthogonalProjectionOnto z : E) +
            (Kᗮ.orthogonalProjectionOnto z : E))).snd := by rw [hsum]
      _ = (Φ (K.orthogonalProjectionOnto z : E)).snd +
            (Φ (Kᗮ.orthogonalProjectionOnto z : E)).snd := by simp
      _ = (Φ (Kᗮ.orthogonalProjectionOnto z : E)).snd := by rw [h0, zero_add]
  have hZ₂_m : Measurable (fun z ↦ (K.orthogonalDecomposition z).snd) :=
    ((WithLp.sndL 2 ℝ ↥K ↥Kᗮ).comp
      K.orthogonalDecomposition.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable
  have hZ₁_m : Measurable (fun z ↦ (K.orthogonalDecomposition z).fst) :=
    ((WithLp.fstL 2 ℝ ↥K ↥Kᗮ).comp
      K.orthogonalDecomposition.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable
  have hcd := condDistrib_comp_linearIsometryEquiv μ
    (fun z ↦ (K.orthogonalDecomposition z).fst)
    (fun z ↦ (K.orthogonalDecomposition z).snd)
    hZ₁_m hZ₂_m e₁ e₂
  have hpush : ∀ᵐ w₂ ∂(μ.map (e₂ ∘ fun z ↦ (K.orthogonalDecomposition z).snd)),
      (condDistrib (fun z ↦ (K.orthogonalDecomposition z).fst)
        (fun z ↦ (K.orthogonalDecomposition z).snd) μ (e₂.symm w₂)).LogSobolevInequality C := by
    rw [← Measure.map_map e₂.continuous.measurable hZ₂_m]
    exact ae_map_push_null e₂.toHomeomorph.toMeasurableEquiv hΨ_sub
  rw [hZ₁_eq, hZ₂_eq]
  filter_upwards [hcd, hpush] with w₂ hw₂_eq hw₂_lsi
  rw [hw₂_eq]
  exact hw₂_lsi.map_linearIsometryEquiv e₁

/-- **Subspace LSI implies global LSI for normalized finite measures**: if `μ` is nonzero and
finite and satisfies `SubspaceLogSobolevInequality μ C`, then `(μ univ)⁻¹ • μ` satisfies
`LogSobolevInequality C`. -/
theorem SubspaceLogSobolevInequality.logSobolevInequality_div_measure_univ {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ0 : μ ≠ 0) {C : ℝ}
    (h : μ.SubspaceLogSobolevInequality C) : ((μ Set.univ)⁻¹ • μ).LogSobolevInequality C := by
  let Φ : E ≃ₗᵢ[ℝ] WithLp 2 (E × EuclideanSpace ℝ (Fin 0)) :=
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      invFun := fun p ↦ p.fst
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        ext <;> simp
      map_smul' := fun r x ↦ by
        apply WithLp.ofLp_injective 2
        ext <;> simp
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2
        ext <;> simp [Subsingleton.elim p.snd 0]
      norm_map' := fun x ↦ by
        change ‖WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin 0)))‖ = ‖x‖
        rw [WithLp.prod_norm_eq_of_L2]
        simp [Real.sqrt_sq (norm_nonneg _)] }
  have hae := h.ae_condDistrib Φ
  let Z₁ : E → E := fun z ↦ (Φ z).fst
  let Z₂ : E → EuclideanSpace ℝ (Fin 0) := fun z ↦ (Φ z).snd
  have hZ₁ : Z₁ = id := rfl
  have hZ₂ : Z₂ = fun _ ↦ 0 := funext fun _ ↦ rfl
  have hZ₁_m : Measurable Z₁ := measurable_id
  have hZ₂_m : Measurable Z₂ := measurable_const
  have hmap_ne : (μ.map Z₂) {(0 : EuclideanSpace ℝ (Fin 0))} ≠ 0 := by
    rw [Measure.map_apply hZ₂_m (measurableSet_singleton _), hZ₂]
    simp [hμ0]
  have h0_lsi : (condDistrib Z₁ Z₂ μ 0).LogSobolevInequality C := by
    by_contra hnot
    exact hmap_ne (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp hae))
  have hcd_eq : condDistrib Z₁ Z₂ μ 0 = (μ Set.univ)⁻¹ • μ := by
    ext s hs
    rw [condDistrib_apply_of_ne_zero hZ₂_m hZ₁_m 0 hmap_ne s, smul_apply, smul_eq_mul,
      Measure.map_apply hZ₂_m (measurableSet_singleton _),
      Measure.map_apply (hZ₂_m.prodMk hZ₁_m) ((measurableSet_singleton 0).prod hs)]
    have hp1 : Z₂ ⁻¹' {0} = Set.univ := by ext z; simp [hZ₂]
    have hp2 : (fun a ↦ (Z₂ a, Z₁ a)) ⁻¹' ({0} ×ˢ s) = s := by ext z; simp [hZ₁, hZ₂, Z₁]
    rw [hp1, hp2]
  rwa [← hcd_eq]

/-- **Subspace LSI implies global LSI**: for any probability measure `μ`,
`SubspaceLogSobolevInequality μ C` implies `LogSobolevInequality μ C`. -/
theorem SubspaceLogSobolevInequality.logSobolevInequality {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
    (h : μ.SubspaceLogSobolevInequality C) : μ.LogSobolevInequality C := by
  simpa using h.logSobolevInequality_div_measure_univ (IsProbabilityMeasure.ne_zero μ)

/-- **Transport covariance**: pushing a measure forward along a linear isometry equivalence
`e : E ≃ₗᵢ[ℝ] F` (even across distinct universes) preserves `SubspaceLogSobolevInequality`. -/
theorem SubspaceLogSobolevInequality.map_linearIsometryEquiv {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} [IsFiniteMeasure μ] {C : ℝ} (h : μ.SubspaceLogSobolevInequality C)
    (e : E ≃ₗᵢ[ℝ] F) : (μ.map e).SubspaceLogSobolevInequality C := by
  intro F₁ F₂ _ _ _ _ _ _ _ _ _ _ _ _ Φ
  have hae := h.ae_condDistrib (e.trans Φ)
  have h1 : (fun z ↦ ((e.trans Φ) z).fst) = (fun w ↦ (Φ w).fst) ∘ e := rfl
  have h2 : (fun z ↦ ((e.trans Φ) z).snd) = (fun w ↦ (Φ w).snd) ∘ e := rfl
  have hΦ₂ : Measurable (fun w ↦ (Φ w).snd) :=
    ((WithLp.sndL 2 ℝ F₁ F₂).comp
      Φ.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable
  have hΦ₁ : Measurable (fun w ↦ (Φ w).fst) :=
    ((WithLp.fstL 2 ℝ F₁ F₂).comp
      Φ.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable
  have hmap : (μ.map e).map (fun w ↦ (Φ w).snd) = μ.map (fun z ↦ ((e.trans Φ) z).snd) :=
    Measure.map_map hΦ₂ e.continuous.measurable
  have hcd := condDistrib_map_eq μ e e.continuous.measurable
    (fun w ↦ (Φ w).fst) (fun w ↦ (Φ w).snd) hΦ₁ hΦ₂
  rw [hmap]
  rw [h1, h2] at hae
  filter_upwards [hcd, hae] with z₂ hcd_eq hlsi
  rwa [hcd_eq]

/-- Pushing forward along a linear isometry equivalence preserves `SubspaceLogSobolevInequality`
equivalently. -/
theorem subspaceLogSobolevInequality_map_linearIsometryEquiv_iff {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure E) [IsFiniteMeasure μ] (C : ℝ) (e : E ≃ₗᵢ[ℝ] F) :
    (μ.map e).SubspaceLogSobolevInequality C ↔ μ.SubspaceLogSobolevInequality C := by
  constructor
  · intro h
    have hback := h.map_linearIsometryEquiv e.symm
    have hm : (μ.map e).map e.symm = μ := by
      rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
      simp
    convert hback
    exact hm.symm
  · intro h
    exact h.map_linearIsometryEquiv e

private def jointRightSplitEquiv {E_X E_Y E_Ys E_Yperp : Type*}
    [NormedAddCommGroup E_X] [InnerProductSpace ℝ E_X]
    [NormedAddCommGroup E_Y] [InnerProductSpace ℝ E_Y]
    [NormedAddCommGroup E_Ys] [InnerProductSpace ℝ E_Ys]
    [NormedAddCommGroup E_Yperp] [InnerProductSpace ℝ E_Yperp]
    (Ψ : E_Y ≃ₗᵢ[ℝ] WithLp 2 (E_Ys × E_Yperp)) :
    WithLp 2 (E_X × E_Y) ≃ₗᵢ[ℝ] WithLp 2 (WithLp 2 (E_X × E_Yperp) × E_Ys) where
  toFun z := WithLp.toLp 2 (WithLp.toLp 2 (z.fst, (Ψ z.snd).snd), (Ψ z.snd).fst)
  invFun w := WithLp.toLp 2 (w.fst.fst, Ψ.symm (WithLp.toLp 2 (w.snd, w.fst.snd)))
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) ?_ <;> simp
  map_smul' r x := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) ?_ <;> simp
  left_inv z := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl ?_
    have hpair : WithLp.toLp 2 ((Ψ z.snd).fst, (Ψ z.snd).snd) = Ψ z.snd := by
      apply WithLp.ofLp_injective 2
      rfl
    change Ψ.symm (WithLp.toLp 2 ((Ψ z.snd).fst, (Ψ z.snd).snd)) = z.snd
    rw [hpair, Ψ.symm_apply_apply]
  right_inv w := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) ?_
    · refine Prod.ext rfl ?_
      change (Ψ (Ψ.symm (WithLp.toLp 2 (w.snd, w.fst.snd)))).snd = w.fst.snd
      simp
    · change (Ψ (Ψ.symm (WithLp.toLp 2 (w.snd, w.fst.snd)))).fst = w.snd
      simp
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖WithLp.toLp 2 (WithLp.toLp 2 (z.fst, (Ψ z.snd).snd), (Ψ z.snd).fst)‖ ^ 2 = ‖z‖ ^ 2
    have hfst : (WithLp.toLp 2 (WithLp.toLp 2 (z.fst, (Ψ z.snd).snd), (Ψ z.snd).fst)).fst =
        WithLp.toLp 2 (z.fst, (Ψ z.snd).snd) := rfl
    have hsnd : (WithLp.toLp 2 (WithLp.toLp 2 (z.fst, (Ψ z.snd).snd), (Ψ z.snd).fst)).snd =
        (Ψ z.snd).fst := rfl
    rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      hfst, hsnd, WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hΨ : ‖(Ψ z.snd).fst‖ ^ 2 + ‖(Ψ z.snd).snd‖ ^ 2 = ‖z.snd‖ ^ 2 := by
      have hn := congrArg (· ^ 2) (WithLp.prod_norm_eq_of_L2 (Ψ z.snd))
      rw [Ψ.norm_map, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hn
      exact hn.symm
    have ha : (WithLp.toLp 2 (z.fst, (Ψ z.snd).snd)).fst = z.fst := rfl
    have hb : (WithLp.toLp 2 (z.fst, (Ψ z.snd).snd)).snd = (Ψ z.snd).snd := rfl
    rw [ha, hb]
    linarith

/-- **Joint-to-conditional subspace LSI inheritance**: if `(X, Y)` on `WithLp 2 (E_X × E_Y)`
satisfies `SubspaceLogSobolevInequality μ C`, then for every orthogonal splitting
`Ψ : E_Y ≃ₗᵢ[ℝ] WithLp 2 (E_Ys × E_Yperp)`, the regular conditional distribution of `X` given
`(Ψ Y).fst` satisfies `LogSobolevInequality C` almost everywhere. -/
theorem SubspaceLogSobolevInequality.ae_condDistrib_left_given_splitting_right
    {E_X : Type u} {E_Y : Type v} {E_Ys : Type w} {E_Yperp : Type*}
    [NormedAddCommGroup E_X] [InnerProductSpace ℝ E_X] [CompleteSpace E_X]
    [MeasurableSpace E_X] [BorelSpace E_X] [SecondCountableTopology E_X]
    [NormedAddCommGroup E_Y] [InnerProductSpace ℝ E_Y] [CompleteSpace E_Y]
    [MeasurableSpace E_Y] [BorelSpace E_Y] [SecondCountableTopology E_Y]
    [NormedAddCommGroup E_Ys] [InnerProductSpace ℝ E_Ys]
    [MeasurableSpace E_Ys] [BorelSpace E_Ys]
    [NormedAddCommGroup E_Yperp] [InnerProductSpace ℝ E_Yperp] [CompleteSpace E_Yperp]
    [MeasurableSpace E_Yperp] [BorelSpace E_Yperp] [SecondCountableTopology E_Yperp]
    {μ : Measure (WithLp 2 (E_X × E_Y))} [IsFiniteMeasure μ] {C : ℝ}
    (h : μ.SubspaceLogSobolevInequality C)
    (Ψ : E_Y ≃ₗᵢ[ℝ] WithLp 2 (E_Ys × E_Yperp)) :
    ∀ᵐ y_s ∂(μ.map fun z ↦ (Ψ z.snd).fst),
      (condDistrib (fun z ↦ z.fst) (fun z ↦ (Ψ z.snd).fst) μ y_s).LogSobolevInequality C := by
  let Φ := jointRightSplitEquiv (E_X := E_X) Ψ
  have hae := h.ae_condDistrib Φ
  let Z₁ : WithLp 2 (E_X × E_Y) → WithLp 2 (E_X × E_Yperp) := fun z ↦ (Φ z).fst
  let Z₂ : WithLp 2 (E_X × E_Y) → E_Ys := fun z ↦ (Φ z).snd
  let q := WithLp.fstL 2 ℝ E_X E_Yperp
  have hZ₁_m : Measurable Z₁ :=
    ((WithLp.fstL 2 ℝ (WithLp 2 (E_X × E_Yperp)) E_Ys).comp
      Φ.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable
  have hZ₂_m : Measurable Z₂ :=
    ((WithLp.sndL 2 ℝ (WithLp 2 (E_X × E_Yperp)) E_Ys).comp
      Φ.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable
  have hcd := condDistrib_comp_left μ Z₁ Z₂ hZ₁_m hZ₂_m q q.continuous.measurable
  have hqZ₁ : (q ∘ Z₁) = fun z ↦ z.fst := by
    ext z
    rfl
  rw [hqZ₁] at hcd
  have hcd' : ∀ᵐ y_s ∂(μ.map fun z ↦ (Ψ z.snd).fst),
      condDistrib (fun z ↦ z.fst) (fun z ↦ (Ψ z.snd).fst) μ y_s =
        (condDistrib Z₁ Z₂ μ y_s).map q := hcd
  have hae' : ∀ᵐ y_s ∂(μ.map fun z ↦ (Ψ z.snd).fst),
      (condDistrib Z₁ Z₂ μ y_s).LogSobolevInequality C := hae
  filter_upwards [hcd', hae'] with y_s hy_eq hy_lsi
  rw [hy_eq]
  exact hy_lsi.map_withLp_fstL

private def jointLeftSplitEquiv {E_X E_Y E₁ E₂ : Type*}
    [NormedAddCommGroup E_X] [InnerProductSpace ℝ E_X]
    [NormedAddCommGroup E_Y] [InnerProductSpace ℝ E_Y]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (Ψ : E_X ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)) :
    WithLp 2 (E_X × E_Y) ≃ₗᵢ[ℝ] WithLp 2 (WithLp 2 (E₁ × E_Y) × E₂) where
  toFun z := WithLp.toLp 2 (WithLp.toLp 2 ((Ψ z.fst).fst, z.snd), (Ψ z.fst).snd)
  invFun w := WithLp.toLp 2 (Ψ.symm (WithLp.toLp 2 (w.fst.fst, w.snd)), w.fst.snd)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) ?_ <;> simp
  map_smul' r x := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) ?_ <;> simp
  left_inv z := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    have hpair : WithLp.toLp 2 ((Ψ z.fst).fst, (Ψ z.fst).snd) = Ψ z.fst := by
      apply WithLp.ofLp_injective 2
      rfl
    change Ψ.symm (WithLp.toLp 2 ((Ψ z.fst).fst, (Ψ z.fst).snd)) = z.fst
    rw [hpair, Ψ.symm_apply_apply]
  right_inv w := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) ?_
    · refine Prod.ext ?_ rfl
      change (Ψ (Ψ.symm (WithLp.toLp 2 (w.fst.fst, w.snd)))).fst = w.fst.fst
      simp
    · change (Ψ (Ψ.symm (WithLp.toLp 2 (w.fst.fst, w.snd)))).snd = w.snd
      simp
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖WithLp.toLp 2 (WithLp.toLp 2 ((Ψ z.fst).fst, z.snd), (Ψ z.fst).snd)‖ ^ 2 = ‖z‖ ^ 2
    have hfst : (WithLp.toLp 2 (WithLp.toLp 2 ((Ψ z.fst).fst, z.snd), (Ψ z.fst).snd)).fst =
        WithLp.toLp 2 ((Ψ z.fst).fst, z.snd) := rfl
    have hsnd : (WithLp.toLp 2 (WithLp.toLp 2 ((Ψ z.fst).fst, z.snd), (Ψ z.fst).snd)).snd =
        (Ψ z.fst).snd := rfl
    rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      hfst, hsnd, WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hΨ : ‖(Ψ z.fst).fst‖ ^ 2 + ‖(Ψ z.fst).snd‖ ^ 2 = ‖z.fst‖ ^ 2 := by
      have hn := congrArg (· ^ 2) (WithLp.prod_norm_eq_of_L2 (Ψ z.fst))
      rw [Ψ.norm_map, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hn
      exact hn.symm
    have ha : (WithLp.toLp 2 ((Ψ z.fst).fst, z.snd)).fst = (Ψ z.fst).fst := rfl
    have hb : (WithLp.toLp 2 ((Ψ z.fst).fst, z.snd)).snd = z.snd := rfl
    rw [ha, hb]
    linarith

/-- **First-marginal inheritance (`ass:joint → ass:prior`)**: if `(X, Y)` on
`WithLp 2 (E_X × E_Y)` satisfies `SubspaceLogSobolevInequality μ C`, then the marginal
`μ.map (WithLp.fstL 2 ℝ E_X E_Y)` satisfies `SubspaceLogSobolevInequality` with constant `C`. -/
theorem SubspaceLogSobolevInequality.map_fst {E_X : Type u} {E_Y : Type v}
    [NormedAddCommGroup E_X] [InnerProductSpace ℝ E_X] [CompleteSpace E_X]
    [MeasurableSpace E_X] [BorelSpace E_X] [SecondCountableTopology E_X]
    [NormedAddCommGroup E_Y] [InnerProductSpace ℝ E_Y] [CompleteSpace E_Y]
    [MeasurableSpace E_Y] [BorelSpace E_Y] [SecondCountableTopology E_Y]
    {μ : Measure (WithLp 2 (E_X × E_Y))} [IsFiniteMeasure μ] {C : ℝ}
    (h : μ.SubspaceLogSobolevInequality C) :
    (μ.map (WithLp.fstL 2 ℝ E_X E_Y)).SubspaceLogSobolevInequality C := by
  intro E₁ E₂ _ _ _ _ _ _ _ _ _ _ _ _ Ψ
  let pX := WithLp.fstL 2 ℝ E_X E_Y
  let Φ := jointLeftSplitEquiv (E_Y := E_Y) Ψ
  have hae := h.ae_condDistrib Φ
  let Z₁ : WithLp 2 (E_X × E_Y) → WithLp 2 (E₁ × E_Y) := fun z ↦ (Φ z).fst
  let Z₂ : WithLp 2 (E_X × E_Y) → E₂ := fun z ↦ (Φ z).snd
  let q := WithLp.fstL 2 ℝ E₁ E_Y
  have hpX_m : Measurable pX := pX.continuous.measurable
  have hΨ₁_m : Measurable (fun x ↦ (Ψ x).fst) :=
    ((WithLp.fstL 2 ℝ E₁ E₂).comp
      Ψ.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable
  have hΨ₂_m : Measurable (fun x ↦ (Ψ x).snd) :=
    ((WithLp.sndL 2 ℝ E₁ E₂).comp
      Ψ.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable
  have hZ₁_m : Measurable Z₁ :=
    ((WithLp.fstL 2 ℝ (WithLp 2 (E₁ × E_Y)) E₂).comp
      Φ.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable
  have hZ₂_m : Measurable Z₂ :=
    ((WithLp.sndL 2 ℝ (WithLp 2 (E₁ × E_Y)) E₂).comp
      Φ.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable
  have hcd_map := condDistrib_map_eq μ pX hpX_m (fun x ↦ (Ψ x).fst) (fun x ↦ (Ψ x).snd)
    hΨ₁_m hΨ₂_m
  have hcd_left := condDistrib_comp_left μ Z₁ Z₂ hZ₁_m hZ₂_m q q.continuous.measurable
  have h1 : q ∘ Z₁ = (fun x ↦ (Ψ x).fst) ∘ pX := rfl
  rw [Measure.map_map hΨ₂_m hpX_m]
  have hae' : ∀ᵐ z₂ ∂(μ.map ((fun x ↦ (Ψ x).snd) ∘ pX)),
      (condDistrib Z₁ Z₂ μ z₂).LogSobolevInequality C := hae
  have hcd_left' : ∀ᵐ z₂ ∂(μ.map ((fun x ↦ (Ψ x).snd) ∘ pX)),
      condDistrib ((fun x ↦ (Ψ x).fst) ∘ pX) ((fun x ↦ (Ψ x).snd) ∘ pX) μ z₂ =
        (condDistrib Z₁ Z₂ μ z₂).map q := by
    rw [← h1]
    exact hcd_left
  filter_upwards [hcd_map, hcd_left', hae'] with z₂ hmap_eq hleft_eq hlsi
  rw [hmap_eq, hleft_eq]
  exact hlsi.map_withLp_fstL

/-- **Second-marginal inheritance**: if `(X, Y)` on `WithLp 2 (E_X × E_Y)` satisfies
`SubspaceLogSobolevInequality μ C`, then the marginal `μ.map (WithLp.sndL 2 ℝ E_X E_Y)` satisfies
`SubspaceLogSobolevInequality` with constant `C`. -/
theorem SubspaceLogSobolevInequality.map_snd {E_X : Type u} {E_Y : Type v}
    [NormedAddCommGroup E_X] [InnerProductSpace ℝ E_X] [CompleteSpace E_X]
    [MeasurableSpace E_X] [BorelSpace E_X] [SecondCountableTopology E_X]
    [NormedAddCommGroup E_Y] [InnerProductSpace ℝ E_Y] [CompleteSpace E_Y]
    [MeasurableSpace E_Y] [BorelSpace E_Y] [SecondCountableTopology E_Y]
    {μ : Measure (WithLp 2 (E_X × E_Y))} [IsFiniteMeasure μ] {C : ℝ}
    (h : μ.SubspaceLogSobolevInequality C) :
    (μ.map (WithLp.sndL 2 ℝ E_X E_Y)).SubspaceLogSobolevInequality C := by
  let sw : WithLp 2 (E_X × E_Y) ≃ₗᵢ[ℝ] WithLp 2 (E_Y × E_X) :=
    LinearIsometryEquiv.withLpProdComm 2 ℝ E_X E_Y
  have hm : μ.map (WithLp.sndL 2 ℝ E_X E_Y) = (μ.map sw).map (WithLp.fstL 2 ℝ E_Y E_X) := by
    rw [Measure.map_map (WithLp.fstL 2 ℝ E_Y E_X).continuous.measurable sw.continuous.measurable]
    rfl
  have hres := (h.map_linearIsometryEquiv sw).map_fst
  convert hres

end SubspaceLSI

end MeasureTheory.Measure

section MatrixSplitting

open MeasureTheory ProbabilityTheory Real

private lemma toEuclideanLin_mul {m n o : Type*}
    [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]
    (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin :=
  Matrix.toLpLin_mul_same (p := 2) A B

/-- **Euclidean orthogonal matrix splitting**: given `W₁ : Matrix ι κ₁ ℝ` and
`W₂ : Matrix ι κ₂ ℝ` whose columns are orthonormal and form an orthogonal decomposition
(`W₁ᵀ * W₁ = 1`, `W₂ᵀ * W₂ = 1`, `W₁ᵀ * W₂ = 0`, `W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1`), the map
`z ↦ (W₁ᵀ z, W₂ᵀ z)` is a linear isometry equivalence
`EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ κ₁ × EuclideanSpace ℝ κ₂)`. -/
noncomputable def EuclideanSpace.matrixOrthogonalSplitEquiv
    {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (W₁ : Matrix ι κ₁ ℝ) (W₂ : Matrix ι κ₂ ℝ)
    (h11 : W₁ᵀ * W₁ = 1) (h22 : W₂ᵀ * W₂ = 1)
    (h12 : W₁ᵀ * W₂ = 0) (hsum : W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ κ₁ × EuclideanSpace ℝ κ₂) where
  toFun z := WithLp.toLp 2 (W₁ᵀ.toEuclideanLin z, W₂ᵀ.toEuclideanLin z)
  invFun p := W₁.toEuclideanLin p.fst + W₂.toEuclideanLin p.snd
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  map_smul' r x := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  left_inv z := by
    change W₁.toEuclideanLin (W₁ᵀ.toEuclideanLin z) +
        W₂.toEuclideanLin (W₂ᵀ.toEuclideanLin z) = z
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← toEuclideanLin_mul,
      ← toEuclideanLin_mul, ← LinearMap.add_apply, ← map_add Matrix.toEuclideanLin, hsum]
    simp
  right_inv p := by
    have h21 : W₂ᵀ * W₁ = 0 := by
      have ht := congrArg Matrix.transpose h12
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using ht
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change W₁ᵀ.toEuclideanLin (W₁.toEuclideanLin p.fst + W₂.toEuclideanLin p.snd) = p.fst
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← toEuclideanLin_mul, ← toEuclideanLin_mul, h11, h12]
      simp
    · change W₂ᵀ.toEuclideanLin (W₁.toEuclideanLin p.fst + W₂.toEuclideanLin p.snd) = p.snd
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← toEuclideanLin_mul, ← toEuclideanLin_mul, h21, h22]
      simp
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖WithLp.toLp 2 (W₁ᵀ.toEuclideanLin z, W₂ᵀ.toEuclideanLin z)‖ ^ 2 = ‖z‖ ^ 2
    rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have ha : (WithLp.toLp 2 (W₁ᵀ.toEuclideanLin z, W₂ᵀ.toEuclideanLin z)).fst =
        W₁ᵀ.toEuclideanLin z := rfl
    have hb : (WithLp.toLp 2 (W₁ᵀ.toEuclideanLin z, W₂ᵀ.toEuclideanLin z)).snd =
        W₂ᵀ.toEuclideanLin z := rfl
    rw [ha, hb]
    have hi1 : ‖W₁ᵀ.toEuclideanLin z‖ ^ 2 = ⟪z, (W₁ * W₁ᵀ).toEuclideanLin z⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.inner_toEuclideanLin_toEuclideanLin (W₁ᵀ) (1 : Matrix κ₁ κ₁ ℝ) z
    have hi2 : ‖W₂ᵀ.toEuclideanLin z‖ ^ 2 = ⟪z, (W₂ * W₂ᵀ).toEuclideanLin z⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.inner_toEuclideanLin_toEuclideanLin (W₂ᵀ) (1 : Matrix κ₂ κ₂ ℝ) z
    rw [hi1, hi2, ← inner_add_right, ← LinearMap.add_apply,
      ← map_add Matrix.toEuclideanLin, hsum]
    simp

namespace MeasureTheory.Measure

/-- **Subspace LSI along Euclidean orthogonal matrix splitting `[W₁, W₂]`**: if `μ` on
`EuclideanSpace ℝ ι` satisfies `SubspaceLogSobolevInequality μ C`, then for any orthogonal
splitting matrices `W₁, W₂`, the conditional distribution of `W₁ᵀ z` given `W₂ᵀ z` satisfies
`LogSobolevInequality C` almost everywhere. -/
theorem SubspaceLogSobolevInequality.ae_condDistrib_transpose_mul
    {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] {C : ℝ}
    (h : μ.SubspaceLogSobolevInequality C)
    (W₁ : Matrix ι κ₁ ℝ) (W₂ : Matrix ι κ₂ ℝ)
    (h11 : W₁ᵀ * W₁ = 1) (h22 : W₂ᵀ * W₂ = 1)
    (h12 : W₁ᵀ * W₂ = 0) (hsum : W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1) :
    ∀ᵐ z₂ ∂(μ.map W₂ᵀ.toEuclideanLin),
      (condDistrib W₁ᵀ.toEuclideanLin W₂ᵀ.toEuclideanLin μ z₂).LogSobolevInequality C :=
  h.ae_condDistrib (EuclideanSpace.matrixOrthogonalSplitEquiv W₁ W₂ h11 h22 h12 hsum)

/-- **Joint-to-conditional subspace LSI along matrix splitting `[V₁, V₂]`**: if `μ` on
`WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ν)` satisfies `SubspaceLogSobolevInequality μ C`,
then for any orthogonal splitting `V₁ : Matrix ν κ₁ ℝ`, `V₂ : Matrix ν κ₂ ℝ`, the conditional
distribution of `X` given `V₁ᵀ Y` satisfies `LogSobolevInequality C` almost everywhere. -/
theorem SubspaceLogSobolevInequality.ae_condDistrib_left_given_transpose_mul_right
    {ι ν κ₁ κ₂ : Type*} [Fintype ι]
    [Fintype ν] [DecidableEq ν] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {μ : Measure (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ν))} [IsFiniteMeasure μ]
    {C : ℝ} (h : μ.SubspaceLogSobolevInequality C)
    (V₁ : Matrix ν κ₁ ℝ) (V₂ : Matrix ν κ₂ ℝ)
    (h11 : V₁ᵀ * V₁ = 1) (h22 : V₂ᵀ * V₂ = 1)
    (h12 : V₁ᵀ * V₂ = 0) (hsum : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1) :
    ∀ᵐ y_s ∂(μ.map fun z ↦ V₁ᵀ.toEuclideanLin z.snd),
      (condDistrib (fun z ↦ z.fst) (fun z ↦ V₁ᵀ.toEuclideanLin z.snd) μ
        y_s).LogSobolevInequality C :=
  h.ae_condDistrib_left_given_splitting_right
    (EuclideanSpace.matrixOrthogonalSplitEquiv V₁ V₂ h11 h22 h12 hsum)

end MeasureTheory.Measure

end MatrixSplitting
