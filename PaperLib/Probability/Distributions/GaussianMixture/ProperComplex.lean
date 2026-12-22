/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Finite Mixtures of Proper Complex Gaussian Laws and Conjugate Posteriors

Continuity, global upper bounds, cocompact decay, and shifted `ℓ₂`-norm moments for single proper
complex Gaussian densities on `ι → ℂ`; finite proper complex Gaussian mixture measures and
densities parameterized by `Convexity.StdSimplex ℝ≥0 κ`; and Hermitian precision-addition,
pointwise Gaussian product, convolution, and conditional expectation identities for conjugate
proper complex Gaussian models.

## Main declarations

* `ProbabilityTheory.continuous_properComplexGaussianPDFReal`,
  `ProbabilityTheory.properComplexGaussianPDFReal_le`,
  `ProbabilityTheory.bddAbove_range_properComplexGaussianPDFReal`,
  `ProbabilityTheory.tendsto_properComplexGaussianPDFReal_cocompact`,
  `ProbabilityTheory.integrable_norm_toLp_mul_properComplexGaussianPDFReal_sub`.
* `ProbabilityTheory.properComplexGaussianMixtureMeasure`,
  `ProbabilityTheory.properComplexGaussianMixturePDFReal`,
  `ProbabilityTheory.properComplexGaussianMixturePDF`,
  `ProbabilityTheory.properComplexGaussianMixtureMeasure_eq_withDensity`,
  `ProbabilityTheory.integrable_properComplexGaussianMixturePDFReal`,
  `ProbabilityTheory.integral_properComplexGaussianMixturePDFReal_eq_one`,
  `ProbabilityTheory.tendsto_properComplexGaussianMixturePDFReal_cocompact`.
* `ProbabilityTheory.properComplexGaussianPosteriorCov`,
  `ProbabilityTheory.properComplexGaussianPosteriorMean`,
  `ProbabilityTheory.properComplexGaussianPosteriorCov_eq_inv_add_inv`,
  `ProbabilityTheory.posDef_properComplexGaussianPosteriorCov`,
  `ProbabilityTheory.inv_properComplexGaussianPosteriorCov`.
* `ProbabilityTheory.properComplexGaussianPDFReal_zero_sub_mul_eq`,
  `ProbabilityTheory.integral_properComplexGaussianPDFReal_zero_sub_mul`,
  `ProbabilityTheory.integrable_properComplexGaussianPDFReal_zero_sub_mul_smul`,
  `ProbabilityTheory.integral_properComplexGaussianPDFReal_condMean_eq`.

## References

* Michael Koller, Benedikt Fesl, Nurettin Turan, Wolfgang Utschick, *An Asymptotically Optimal
  Approximation of the Conditional Mean Channel Estimator based on Gaussian Mixture Models*,
  arXiv:2111.11064 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Convexity Filter MeasureTheory Real TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Private finite-sum helpers -/

private theorem integrable_sum_finset {α β E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset β) {f : β → α → E} (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun a ↦ ∑ b ∈ s, f b a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b₀ s hb₀ ih =>
    simp_rw [Finset.sum_insert hb₀]
    exact (hf b₀ (Finset.mem_insert_self b₀ s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem integral_sum_finset {α β E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset β) {f : β → α → E}
    (hf : ∀ b ∈ s, Integrable (f b) μ) :
    ∫ a, (∑ b ∈ s, f b a) ∂μ = ∑ b ∈ s, ∫ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b₀ s hb₀ ih =>
    have hb := hf b₀ (Finset.mem_insert_self b₀ s)
    have hs : ∀ b ∈ s, Integrable (f b) μ := fun b h ↦ hf b (Finset.mem_insert_of_mem h)
    simp_rw [Finset.sum_insert hb₀]
    rw [integral_add hb (integrable_sum_finset s hs), ih hs]

private theorem tendsto_sum_finset_zero {α β : Type*} {l : Filter α} (s : Finset β)
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ b ∈ s, f b a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b₀ s hb₀ ih =>
    simp_rw [Finset.sum_insert hb₀]
    simpa using (hf b₀ (Finset.mem_insert_self b₀ s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem measure_sum_finset_apply {α β : Type*} [MeasurableSpace α] (s : Finset β)
    (ν : β → Measure α) (A : Set α) : (∑ b ∈ s, ν b) A = ∑ b ∈ s, ν b A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b₀ s hb₀ ih => simp [Finset.sum_insert hb₀, ih]

/-! ### Single proper complex Gaussian continuity, boundedness, decay, and shifted moments -/

section SingleComponent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem continuous_re_star_dotProduct_mulVec (m : ι → ℂ) (A : Matrix ι ι ℂ) :
    Continuous fun z : ι → ℂ ↦ (star (z - m) ⬝ᵥ A *ᵥ (z - m)).re := by
  have heq : (fun z : ι → ℂ ↦ (star (z - m) ⬝ᵥ A *ᵥ (z - m)).re) =
      fun z ↦ (∑ i, star (z i - m i) * ∑ j, A i j * (z j - m j)).re := by
    ext z; simp [dotProduct, Matrix.mulVec]
  rw [heq]; fun_prop

/-- The real probability density of a proper complex Gaussian is continuous on `ι → ℂ` for every
mean `m` and covariance matrix parameter `C`. -/
theorem continuous_properComplexGaussianPDFReal (m : ι → ℂ) (C : Matrix ι ι ℂ) :
    Continuous (properComplexGaussianPDFReal m C) := by
  by_cases hC : C.PosDef
  · have heq : properComplexGaussianPDFReal m C =
        fun z ↦ Real.exp (-(star (z - m) ⬝ᵥ C⁻¹ *ᵥ (z - m)).re) /
          (π ^ Fintype.card ι * C.det.re) :=
      funext fun z ↦ properComplexGaussianPDFReal_of_posDef m z hC
    rw [heq]
    exact ((Real.continuous_exp.comp
      (continuous_re_star_dotProduct_mulVec m C⁻¹).neg)).div_const _
  · have heq : properComplexGaussianPDFReal m C = fun _ ↦ 0 :=
      funext fun z ↦ properComplexGaussianPDFReal_of_not_posDef m z hC
    rw [heq]; exact continuous_const

/-- Pointwise upper bound on `properComplexGaussianPDFReal m C` at positive-definite covariance. -/
theorem properComplexGaussianPDFReal_le_of_posDef (m z : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosDef) :
    properComplexGaussianPDFReal m C z ≤ (π ^ Fintype.card ι * C.det.re)⁻¹ := by
  rw [properComplexGaussianPDFReal_of_posDef m z hC, div_eq_mul_inv]
  have hd : 0 < C.det.re := (Complex.pos_iff.mp hC.det_pos).1
  have hq : 0 ≤ (star (z - m) ⬝ᵥ C⁻¹ *ᵥ (z - m)).re :=
    hC.inv.posSemidef.re_dotProduct_nonneg (z - m)
  have hexp : Real.exp (-(star (z - m) ⬝ᵥ C⁻¹ *ᵥ (z - m)).re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [inv_pos.mpr (mul_pos (pow_pos Real.pi_pos (Fintype.card ι)) hd)]

/-- Every proper complex Gaussian density attains its global maximum at its mean parameter `m`. -/
theorem properComplexGaussianPDFReal_le (m : ι → ℂ) (C : Matrix ι ι ℂ) (z : ι → ℂ) :
    properComplexGaussianPDFReal m C z ≤ properComplexGaussianPDFReal m C m := by
  by_cases hC : C.PosDef
  · have hm : properComplexGaussianPDFReal m C m = (π ^ Fintype.card ι * C.det.re)⁻¹ := by
      simp [properComplexGaussianPDFReal_of_posDef m m hC]
    rw [hm]
    exact properComplexGaussianPDFReal_le_of_posDef m z hC
  · simp [properComplexGaussianPDFReal_of_not_posDef _ _ hC]

/-- The range of `properComplexGaussianPDFReal m C` is bounded above for all parameters `m, C`. -/
theorem bddAbove_range_properComplexGaussianPDFReal (m : ι → ℂ) (C : Matrix ι ι ℂ) :
    BddAbove (Set.range (properComplexGaussianPDFReal m C)) :=
  ⟨properComplexGaussianPDFReal m C m,
    Set.forall_mem_range.mpr (properComplexGaussianPDFReal_le m C)⟩

omit [DecidableEq ι] in
private theorem exists_pos_mul_norm_sq_le_re_dotProduct [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ι → ℂ, c * ‖w‖ ^ 2 ≤ (star w ⬝ᵥ A *ᵥ w).re := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let K : Set (ι → ℂ) := Metric.sphere (0 : ι → ℂ) 1
  have hK_ne : K.Nonempty := ⟨Pi.single i₀ 1, by simp [K, Pi.norm_single]⟩
  let q : (ι → ℂ) → ℝ := fun w ↦ (star w ⬝ᵥ A *ᵥ w).re
  have hq_cont : Continuous q := by simpa [q] using continuous_re_star_dotProduct_mulVec 0 A
  obtain ⟨u₀, hu₀K, hu₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn hK_ne hq_cont.continuousOn
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0; have : ‖u₀‖ = 1 := by simpa [K] using hu₀K
    simp [h0] at this
  refine ⟨q u₀, hA.re_dotProduct_pos hu₀_ne, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · simp [hw, q]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u : ι → ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have huK : u ∈ K := by simp [K, u, norm_smul, inv_mul_cancel₀ hw_pos.ne']
    have hmin : q u₀ ≤ q u := hu₀_min huK
    have hqu : q u = ‖w‖⁻¹ ^ 2 * q w := by
      simp only [q, u, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      rw [← mul_assoc, ← Complex.ofReal_mul, sq, Complex.re_ofReal_mul]
    rw [hqu] at hmin
    calc q u₀ * ‖w‖ ^ 2
      _ ≤ ‖w‖⁻¹ ^ 2 * q w * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖w‖)
      _ = q w * (‖w‖⁻¹ * ‖w‖) ^ 2 := by ring
      _ = q w := by rw [inv_mul_cancel₀ hw_pos.ne', one_pow, mul_one]

/-- Every proper complex Gaussian density vanishes along the cocompact filter on `ι → ℂ`. -/
theorem tendsto_properComplexGaussianPDFReal_cocompact (m : ι → ℂ) (C : Matrix ι ι ℂ) :
    Tendsto (properComplexGaussianPDFReal m C) (cocompact (ι → ℂ)) (𝓝 0) := by
  by_cases hC : C.PosDef
  · by_cases hι : IsEmpty ι
    · have : CompactSpace (ι → ℂ) := inferInstance
      rw [Filter.cocompact_eq_bot]; exact tendsto_bot
    · have : Nonempty ι := not_isEmpty_iff.mp hι
      obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_sq_le_re_dotProduct hC.inv
      have hnorm_sub : Tendsto (fun z : ι → ℂ ↦ ‖z - m‖) (cocompact (ι → ℂ)) atTop :=
        tendsto_atTop_mono (fun z ↦ norm_sub_norm_le z m)
          (Filter.Tendsto.atTop_add tendsto_norm_cocompact_atTop tendsto_const_nhds)
      have hsq : Tendsto (fun z : ι → ℂ ↦ ‖z - m‖ ^ 2) (cocompact (ι → ℂ)) atTop :=
        (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm_sub
      have hquad : Tendsto (fun z : ι → ℂ ↦ (star (z - m) ⬝ᵥ C⁻¹ *ᵥ (z - m)).re)
          (cocompact (ι → ℂ)) atTop :=
        tendsto_atTop_mono (fun z ↦ hc_le (z - m)) (Filter.Tendsto.const_mul_atTop hc_pos hsq)
      have hexp : Tendsto (fun z : ι → ℂ ↦ Real.exp (-(star (z - m) ⬝ᵥ C⁻¹ *ᵥ (z - m)).re))
          (cocompact (ι → ℂ)) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hquad)
      have heq : properComplexGaussianPDFReal m C =
          fun z ↦ Real.exp (-(star (z - m) ⬝ᵥ C⁻¹ *ᵥ (z - m)).re) /
            (π ^ Fintype.card ι * C.det.re) :=
        funext fun z ↦ properComplexGaussianPDFReal_of_posDef m z hC
      rw [heq]; simpa using hexp.div_const (π ^ Fintype.card ι * C.det.re)
  · have heq : properComplexGaussianPDFReal m C = fun _ ↦ 0 :=
      funext fun z ↦ properComplexGaussianPDFReal_of_not_posDef m z hC
    rw [heq]; exact tendsto_const_nhds

omit [DecidableEq ι] in
private theorem norm_toLp_two_le_sum (z : ι → ℂ) : ‖WithLp.toLp 2 z‖ ≤ ∑ i : ι, ‖z i‖ := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ norm_nonneg (z i),
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (z i)⟩

/-- For every mean `m`, shift `y`, and covariance matrix `C`, the Euclidean norm `‖h‖₂` weighted
by the reflected density `properComplexGaussianPDFReal m C (y - h)` is Lebesgue integrable on
`ι → ℂ`. -/
theorem integrable_norm_toLp_mul_properComplexGaussianPDFReal_sub (m y : ι → ℂ)
    (C : Matrix ι ι ℂ) :
    Integrable (fun h : ι → ℂ ↦ ‖WithLp.toLp 2 h‖ * properComplexGaussianPDFReal m C (y - h))
      volume := by
  by_cases hC : C.PosDef
  · have hsub : Integrable
        (fun z : ι → ℂ ↦ ‖WithLp.toLp 2 (y - z)‖ * properComplexGaussianPDFReal m C z) volume := by
      have hcoord : ∀ i : ι,
          Integrable (fun z : ι → ℂ ↦ ‖z i‖ * properComplexGaussianPDFReal m C z) volume := by
        intro i
        have hi : Integrable (fun z : ι → ℂ ↦ ‖z i‖) (properComplexGaussianMeasure m C) :=
          ((memLp_apply_properComplexGaussianMeasure m C i 1 ENNReal.one_ne_top).integrable
            le_rfl).norm
        rw [properComplexGaussianMeasure_eq_withDensity m hC, properComplexGaussianPDF_eq_ofReal,
          TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
            (measurable_properComplexGaussianPDFReal m C).aemeasurable
            (Filter.Eventually.of_forall (properComplexGaussianPDFReal_nonneg m C))] at hi
        simpa [smul_eq_mul, mul_comm] using hi
      have hdom : Integrable
          (fun z : ι → ℂ ↦ ‖WithLp.toLp 2 y‖ * properComplexGaussianPDFReal m C z +
            ∑ i : ι, ‖z i‖ * properComplexGaussianPDFReal m C z) volume :=
        ((integrable_properComplexGaussianPDFReal m C).const_mul _).add
          (integrable_sum_finset Finset.univ fun i _ ↦ hcoord i)
      have hcont_norm : Continuous fun z : ι → ℂ ↦ ‖WithLp.toLp 2 (y - z)‖ :=
        continuous_norm.comp ((PiLp.continuousLinearEquiv 2 ℂ fun _ : ι ↦ ℂ).symm.continuous.comp
          (continuous_const.sub continuous_id))
      refine hdom.mono'
        ((hcont_norm.mul (continuous_properComplexGaussianPDFReal m C)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z ↦ ?_)
      have hnn := properComplexGaussianPDFReal_nonneg m C z
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hnn)]
      have htri : ‖WithLp.toLp 2 (y - z)‖ ≤ ‖WithLp.toLp 2 y‖ + ∑ i : ι, ‖z i‖ := by
        have h1 : ‖WithLp.toLp 2 (y - z)‖ ≤ ‖WithLp.toLp 2 y‖ + ‖WithLp.toLp 2 z‖ := by
          simpa only [WithLp.toLp_sub] using norm_sub_le (WithLp.toLp 2 y) (WithLp.toLp 2 z)
        linarith [norm_toLp_two_le_sum z]
      calc ‖WithLp.toLp 2 (y - z)‖ * properComplexGaussianPDFReal m C z
        _ ≤ (‖WithLp.toLp 2 y‖ + ∑ i : ι, ‖z i‖) * properComplexGaussianPDFReal m C z :=
          mul_le_mul_of_nonneg_right htri hnn
        _ = ‖WithLp.toLp 2 y‖ * properComplexGaussianPDFReal m C z +
              ∑ i : ι, ‖z i‖ * properComplexGaussianPDFReal m C z := by
          rw [add_mul, Finset.sum_mul]
    simpa only [sub_sub_cancel] using hsub.comp_sub_left y
  · have heq : (fun h : ι → ℂ ↦ ‖WithLp.toLp 2 h‖ * properComplexGaussianPDFReal m C (y - h)) =
        fun _ ↦ 0 := by ext h; simp [properComplexGaussianPDFReal_of_not_posDef m (y - h) hC]
    rw [heq]; exact integrable_zero _ _ _

end SingleComponent

/-! ### Finite proper complex Gaussian mixtures and Lebesgue densities -/

section Mixture

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- The finite mixture of proper complex Gaussian laws `CN(m k, C k)` on `ι → ℂ` with simplex
weights `p : StdSimplex ℝ≥0 κ`. -/
def properComplexGaussianMixtureMeasure (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) : Measure (ι → ℂ) :=
  finiteMixtureMeasure p fun k ↦ properComplexGaussianMeasure (m k) (C k)

/-- The proper complex Gaussian mixture measure as its defining weighted sum of component laws. -/
theorem properComplexGaussianMixtureMeasure_def (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) :
    properComplexGaussianMixtureMeasure p m C =
      ∑ k, (p.weights k : ℝ≥0∞) • properComplexGaussianMeasure (m k) (C k) :=
  finiteMixtureMeasure_def p _

/-- Every proper complex Gaussian mixture is a probability measure on `ι → ℂ`. -/
instance isProbabilityMeasure_properComplexGaussianMixtureMeasure (p : StdSimplex ℝ≥0 κ)
    (m : κ → ι → ℂ) (C : κ → Matrix ι ι ℂ) :
    IsProbabilityMeasure (properComplexGaussianMixtureMeasure p m C) :=
  isProbabilityMeasure_finiteMixtureMeasure

/-- Pushing `properComplexGaussianMixtureMeasure` forward along `complexToRealEuclidean ι` yields
the corresponding `multivariateGaussianMixtureMeasure` in split real-imaginary coordinates. -/
theorem map_complexToRealEuclidean_properComplexGaussianMixtureMeasure (p : StdSimplex ℝ≥0 κ)
    (m : κ → ι → ℂ) (C : κ → Matrix ι ι ℂ) :
    (properComplexGaussianMixtureMeasure p m C).map (complexToRealEuclidean ι) =
      multivariateGaussianMixtureMeasure p (fun k ↦ complexToRealEuclidean ι (m k))
        (fun k ↦ complexGaussianRealCovariance (C k)) := by
  rw [properComplexGaussianMixtureMeasure_def, multivariateGaussianMixtureMeasure_def]
  have hm : Measurable (complexToRealEuclidean ι) :=
    (complexToRealEuclidean ι).continuous.measurable
  ext s hs
  rw [Measure.map_apply hm hs, measure_sum_finset_apply, measure_sum_finset_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_apply,
    ← map_complexToRealEuclidean_properComplexGaussianMeasure (m k) (C k), Measure.map_apply hm hs]

/-- The real-valued density of the absolutely continuous part of a proper complex Gaussian
mixture: the weighted sum of `properComplexGaussianPDFReal (m k) (C k) z` over all components
(components without positive-definite covariance vanish automatically). -/
def properComplexGaussianMixturePDFReal (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) (z : ι → ℂ) : ℝ :=
  ∑ k, (p.weights k : ℝ) * properComplexGaussianPDFReal (m k) (C k) z

/-- Unapplied function definition of `properComplexGaussianMixturePDFReal`. -/
theorem properComplexGaussianMixturePDFReal_def (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) :
    properComplexGaussianMixturePDFReal p m C =
      fun z ↦ ∑ k, (p.weights k : ℝ) * properComplexGaussianPDFReal (m k) (C k) z := by
  rfl

/-- Pointwise evaluation of `properComplexGaussianMixturePDFReal`. -/
@[simp]
theorem properComplexGaussianMixturePDFReal_apply (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) (z : ι → ℂ) :
    properComplexGaussianMixturePDFReal p m C z =
      ∑ k, (p.weights k : ℝ) * properComplexGaussianPDFReal (m k) (C k) z := by
  rfl

/-- The `ℝ≥0∞`-valued Lebesgue density of the absolutely continuous part of a proper complex
Gaussian mixture. -/
def properComplexGaussianMixturePDF (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) (z : ι → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (properComplexGaussianMixturePDFReal p m C z)

/-- Unapplied function definition of `properComplexGaussianMixturePDF`. -/
theorem properComplexGaussianMixturePDF_def (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) :
    properComplexGaussianMixturePDF p m C =
      fun z ↦ ENNReal.ofReal (properComplexGaussianMixturePDFReal p m C z) := by
  rfl

/-- Pointwise evaluation of `properComplexGaussianMixturePDF`. -/
@[simp]
theorem properComplexGaussianMixturePDF_apply (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) (z : ι → ℂ) :
    properComplexGaussianMixturePDF p m C z =
      ENNReal.ofReal (properComplexGaussianMixturePDFReal p m C z) := by
  rfl

/-- `properComplexGaussianMixturePDFReal` agrees pointwise with
`multivariateGaussianMixturePDFReal` in split real-imaginary coordinates. -/
theorem properComplexGaussianMixturePDFReal_eq_multivariateGaussianMixturePDFReal
    (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ) (C : κ → Matrix ι ι ℂ) (z : ι → ℂ) :
    properComplexGaussianMixturePDFReal p m C z =
      multivariateGaussianMixturePDFReal p (fun k ↦ complexToRealEuclidean ι (m k))
        (fun k ↦ complexGaussianRealCovariance (C k)) (complexToRealEuclidean ι z) := by
  classical
  rw [properComplexGaussianMixturePDFReal_apply, multivariateGaussianMixturePDFReal_def,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [posDef_complexGaussianRealCovariance_iff]
  split_ifs with hk
  · rw [properComplexGaussianPDFReal_eq_multivariateGaussianPDFReal (m k) z hk]
  · simp [properComplexGaussianPDFReal_of_not_posDef (m k) z hk]

/-- The real-valued proper complex Gaussian mixture density is everywhere nonnegative. -/
theorem properComplexGaussianMixturePDFReal_nonneg (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) (z : ι → ℂ) :
    0 ≤ properComplexGaussianMixturePDFReal p m C z :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (properComplexGaussianPDFReal_nonneg (m k) (C k) z)

/-- The proper complex Gaussian mixture density is strictly positive everywhere whenever at least
one component with positive weight has positive-definite covariance. -/
theorem properComplexGaussianMixturePDFReal_pos {p : StdSimplex ℝ≥0 κ} {m : κ → ι → ℂ}
    {C : κ → Matrix ι ι ℂ} (h : ∃ k, 0 < p.weights k ∧ (C k).PosDef) (z : ι → ℂ) :
    0 < properComplexGaussianMixturePDFReal p m C z := by
  obtain ⟨k, hwk, hCk⟩ := h
  rw [properComplexGaussianMixturePDFReal_apply]
  exact Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (NNReal.coe_nonneg _) (properComplexGaussianPDFReal_nonneg (m j) (C j) z))
    ⟨k, Finset.mem_univ k,
      mul_pos (by exact_mod_cast hwk) (properComplexGaussianPDFReal_pos (m k) z hCk)⟩

/-- `properComplexGaussianMixturePDFReal` is continuous on `ι → ℂ`. -/
@[fun_prop]
theorem continuous_properComplexGaussianMixturePDFReal (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) :
    Continuous (properComplexGaussianMixturePDFReal p m C) := by
  rw [properComplexGaussianMixturePDFReal_def]
  have hterm : ∀ k : κ,
      Continuous fun z ↦ (p.weights k : ℝ) * properComplexGaussianPDFReal (m k) (C k) z :=
    fun k ↦ continuous_const.mul (continuous_properComplexGaussianPDFReal (m k) (C k))
  classical
  change Continuous fun z ↦ ∑ k ∈ (Finset.univ : Finset κ), _
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (hterm k).add ih

/-- `properComplexGaussianMixturePDFReal` is measurable on `ι → ℂ`. -/
@[fun_prop]
theorem measurable_properComplexGaussianMixturePDFReal (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) :
    Measurable (properComplexGaussianMixturePDFReal p m C) :=
  (continuous_properComplexGaussianMixturePDFReal p m C).measurable

/-- `properComplexGaussianMixturePDF` is measurable on `ι → ℂ`. -/
@[fun_prop]
theorem measurable_properComplexGaussianMixturePDF (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) :
    Measurable (properComplexGaussianMixturePDF p m C) :=
  (measurable_properComplexGaussianMixturePDFReal p m C).ennreal_ofReal

/-- The range of `properComplexGaussianMixturePDFReal p m C` is bounded above. -/
theorem bddAbove_range_properComplexGaussianMixturePDFReal (p : StdSimplex ℝ≥0 κ)
    (m : κ → ι → ℂ) (C : κ → Matrix ι ι ℂ) :
    BddAbove (Set.range (properComplexGaussianMixturePDFReal p m C)) := by
  refine ⟨∑ k, (p.weights k : ℝ) * properComplexGaussianPDFReal (m k) (C k) (m k), ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [properComplexGaussianMixturePDFReal_apply]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (properComplexGaussianPDFReal_le (m k) (C k) z) (NNReal.coe_nonneg _)

/-- Every proper complex Gaussian mixture density vanishes along the cocompact filter on `ι → ℂ`. -/
theorem tendsto_properComplexGaussianMixturePDFReal_cocompact (p : StdSimplex ℝ≥0 κ)
    (m : κ → ι → ℂ) (C : κ → Matrix ι ι ℂ) :
    Tendsto (properComplexGaussianMixturePDFReal p m C) (cocompact (ι → ℂ)) (𝓝 0) := by
  rw [properComplexGaussianMixturePDFReal_def]
  refine tendsto_sum_finset_zero Finset.univ fun k _ ↦ ?_
  simpa using (tendsto_properComplexGaussianPDFReal_cocompact (m k) (C k)).const_mul
    (p.weights k : ℝ)

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
private theorem weights_eq_zero_of_not_posDef {p : StdSimplex ℝ≥0 κ} {C : κ → Matrix ι ι ℂ}
    (hC : ∀ k, 0 < p.weights k → (C k).PosDef) {k : κ} (hk : ¬ (C k).PosDef) :
    p.weights k = 0 :=
  nonpos_iff_eq_zero.mp (not_lt.mp fun hw ↦ hk (hC k hw))

/-- When every positive-weight component has positive-definite covariance, the proper complex
Gaussian mixture law has Lebesgue density `properComplexGaussianMixturePDF p m C`. -/
theorem properComplexGaussianMixtureMeasure_eq_withDensity {p : StdSimplex ℝ≥0 κ}
    {m : κ → ι → ℂ} {C : κ → Matrix ι ι ℂ} (hC : ∀ k, 0 < p.weights k → (C k).PosDef) :
    properComplexGaussianMixtureMeasure p m C =
      volume.withDensity (properComplexGaussianMixturePDF p m C) := by
  have hpdf : properComplexGaussianMixturePDF p m C =
      fun z ↦ ∑ k, (p.weights k : ℝ≥0∞) * properComplexGaussianPDF (m k) (C k) z := by
    ext z
    rw [properComplexGaussianMixturePDF_apply, properComplexGaussianMixturePDFReal_apply,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (NNReal.coe_nonneg _) (properComplexGaussianPDFReal_nonneg (m k) (C k) z)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      properComplexGaussianPDF_eq_ofReal]
  have hsum := withDensity_tsum (μ := (volume : Measure (ι → ℂ)))
    (f := fun k z ↦ (p.weights k : ℝ≥0∞) * properComplexGaussianPDF (m k) (C k) z)
    (fun k ↦ measurable_const.mul (measurable_properComplexGaussianPDF (m k) (C k)))
  simp only [tsum_fintype, Measure.sum_fintype] at hsum
  rw [properComplexGaussianMixtureMeasure_def, hpdf, ← Finset.sum_fn, hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : (C k).PosDef
  · rw [properComplexGaussianMeasure_eq_withDensity (m k) hk]
    exact (withDensity_smul' (μ := (volume : Measure (ι → ℂ)))
      (p.weights k : ℝ≥0∞) (properComplexGaussianPDF (m k) (C k)) ENNReal.coe_ne_top).symm
  · simp [weights_eq_zero_of_not_posDef hC hk]

/-- `properComplexGaussianMixturePDFReal` is Lebesgue integrable on `ι → ℂ` for all parameters. -/
theorem integrable_properComplexGaussianMixturePDFReal (p : StdSimplex ℝ≥0 κ) (m : κ → ι → ℂ)
    (C : κ → Matrix ι ι ℂ) :
    Integrable (properComplexGaussianMixturePDFReal p m C) := by
  rw [properComplexGaussianMixturePDFReal_def]
  exact integrable_sum_finset Finset.univ fun k _ ↦
    (integrable_properComplexGaussianPDFReal (m k) (C k)).const_mul _

/-- When every positive-weight component has positive-definite covariance, the real mixture
density integrates to `1` over `ι → ℂ`. -/
theorem integral_properComplexGaussianMixturePDFReal_eq_one {p : StdSimplex ℝ≥0 κ}
    {m : κ → ι → ℂ} {C : κ → Matrix ι ι ℂ} (hC : ∀ k, 0 < p.weights k → (C k).PosDef) :
    ∫ z, properComplexGaussianMixturePDFReal p m C z = 1 := by
  simp_rw [properComplexGaussianMixturePDFReal_apply]
  rw [integral_sum_finset Finset.univ fun k _ ↦
    (integrable_properComplexGaussianPDFReal (m k) (C k)).const_mul _]
  have hterm : ∀ k : κ,
      ∫ z, (p.weights k : ℝ) * properComplexGaussianPDFReal (m k) (C k) z = (p.weights k : ℝ) := by
    intro k
    by_cases hk : (C k).PosDef
    · rw [integral_const_mul, integral_properComplexGaussianPDFReal_eq_one (m k) hk, mul_one]
    · simp [weights_eq_zero_of_not_posDef hC hk]
  simp_rw [hterm]
  have htot : ∑ k : κ, p.weights k = 1 := by simp
  exact_mod_cast htot

end Mixture

/-! ### Conjugate proper complex Gaussian product, convolution, and conditional mean -/

section ConjugatePosterior

variable {ι : Type*}

/-- Posterior covariance matrix `C * (C + S)⁻¹ * S` of a latent proper complex Gaussian vector
with prior covariance `C` observed under independent additive proper complex Gaussian noise with
covariance `S`. -/
def properComplexGaussianPosteriorCov [Fintype ι] [DecidableEq ι]
    (C S : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  C * (C + S)⁻¹ * S

/-- Defining formula for `properComplexGaussianPosteriorCov`. -/
theorem properComplexGaussianPosteriorCov_def [Fintype ι] [DecidableEq ι]
    (C S : Matrix ι ι ℂ) :
    properComplexGaussianPosteriorCov C S = C * (C + S)⁻¹ * S := by
  rfl

/-- Posterior mean `(C * (C + S)⁻¹) *ᵥ (y - μ) + μ` (equivalently, the linear minimum mean-square
error estimator) of a latent proper complex Gaussian vector with prior mean `μ` and covariance `C`
given additive proper complex Gaussian observation `y` with noise covariance `S`. -/
def properComplexGaussianPosteriorMean [Fintype ι] [DecidableEq ι]
    (C S : Matrix ι ι ℂ) (μ y : ι → ℂ) : ι → ℂ :=
  (C * (C + S)⁻¹) *ᵥ (y - μ) + μ

/-- Defining formula for `properComplexGaussianPosteriorMean`. -/
theorem properComplexGaussianPosteriorMean_def [Fintype ι] [DecidableEq ι]
    (C S : Matrix ι ι ℂ) (μ y : ι → ℂ) :
    properComplexGaussianPosteriorMean C S μ y = (C * (C + S)⁻¹) *ᵥ (y - μ) + μ := by
  rfl

/-- At zero prior mean `μ = 0`, `properComplexGaussianPosteriorMean C S 0 y` reduces to the
Wiener / LMMSE linear filter `(C * (C + S)⁻¹) *ᵥ y`. -/
@[simp]
theorem properComplexGaussianPosteriorMean_zero [Fintype ι] [DecidableEq ι]
    (C S : Matrix ι ι ℂ) (y : ι → ℂ) :
    properComplexGaussianPosteriorMean C S 0 y = (C * (C + S)⁻¹) *ᵥ y := by
  simp [properComplexGaussianPosteriorMean]

variable [Fintype ι] [DecidableEq ι]

private theorem isUnit_det_of_posDef {M : Matrix ι ι ℂ} (hM : M.PosDef) : IsUnit M.det :=
  isUnit_iff_ne_zero.mpr hM.det_pos.ne'

/-- Precision-addition identity for the conjugate Gaussian posterior covariance:
`C * (C + S)⁻¹ * S = (C⁻¹ + S⁻¹)⁻¹` for positive-definite `C` and `S`. -/
theorem properComplexGaussianPosteriorCov_eq_inv_add_inv {C S : Matrix ι ι ℂ}
    (hC : C.PosDef) (hS : S.PosDef) :
    properComplexGaussianPosteriorCov C S = (C⁻¹ + S⁻¹)⁻¹ := by
  have hCu := isUnit_det_of_posDef hC
  have hSu := isUnit_det_of_posDef hS
  have hCSu := isUnit_det_of_posDef (hC.add hS)
  have h1 : (C⁻¹ + S⁻¹) * C = S⁻¹ * (C + S) := by
    rw [add_mul, Matrix.nonsing_inv_mul C hCu, Matrix.mul_add,
      Matrix.nonsing_inv_mul S hSu, add_comm]
  have h2 : (C⁻¹ + S⁻¹) * (C * (C + S)⁻¹ * S) = 1 := by
    calc (C⁻¹ + S⁻¹) * (C * (C + S)⁻¹ * S)
      _ = ((C⁻¹ + S⁻¹) * C) * (C + S)⁻¹ * S := by simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * (C + S)) * (C + S)⁻¹ * S := by rw [h1]
      _ = S⁻¹ * ((C + S) * (C + S)⁻¹) * S := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * 1 * S := by rw [Matrix.mul_nonsing_inv (C + S) hCSu]
      _ = 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul S hSu]
  rw [properComplexGaussianPosteriorCov_def]
  exact (Matrix.inv_eq_right_inv h2).symm

/-- `properComplexGaussianPosteriorCov C S` is Hermitian positive definite whenever `C` and `S`
are Hermitian positive definite. -/
theorem posDef_properComplexGaussianPosteriorCov {C S : Matrix ι ι ℂ}
    (hC : C.PosDef) (hS : S.PosDef) :
    (properComplexGaussianPosteriorCov C S).PosDef := by
  rw [properComplexGaussianPosteriorCov_eq_inv_add_inv hC hS]
  exact (hC.inv.add hS.inv).inv

/-- The inverse of `properComplexGaussianPosteriorCov C S` is the sum of the prior and noise
precision matrices `C⁻¹ + S⁻¹`. -/
theorem inv_properComplexGaussianPosteriorCov {C S : Matrix ι ι ℂ}
    (hC : C.PosDef) (hS : S.PosDef) :
    (properComplexGaussianPosteriorCov C S)⁻¹ = C⁻¹ + S⁻¹ := by
  rw [properComplexGaussianPosteriorCov_eq_inv_add_inv hC hS]
  exact Matrix.nonsing_inv_nonsing_inv (C⁻¹ + S⁻¹) (isUnit_det_of_posDef (hC.inv.add hS.inv))

private theorem det_re_mul_posteriorCov {C S : Matrix ι ι ℂ} (hC : C.PosDef) (hS : S.PosDef) :
    (C + S).det.re * (properComplexGaussianPosteriorCov C S).det.re = S.det.re * C.det.re := by
  have hCS := hC.add hS
  have hPost := posDef_properComplexGaussianPosteriorCov hC hS
  have hofReal : ∀ {M : Matrix ι ι ℂ}, M.PosDef → (M.det.re : ℂ) = M.det := fun hM ↦
    Complex.ext rfl (Complex.pos_iff.mp hM.det_pos).2
  have hdet : (C + S).det * (properComplexGaussianPosteriorCov C S).det = S.det * C.det := by
    rw [properComplexGaussianPosteriorCov_def, Matrix.det_mul, Matrix.det_mul]
    calc (C + S).det * (C.det * (C + S)⁻¹.det * S.det)
      _ = C.det * ((C + S).det * (C + S)⁻¹.det) * S.det := by ring
      _ = C.det * ((C + S) * (C + S)⁻¹).det * S.det := by rw [← Matrix.det_mul]
      _ = S.det * C.det := by
        rw [Matrix.mul_nonsing_inv (C + S) (isUnit_det_of_posDef hCS), Matrix.det_one]; ring
  apply Complex.ofReal_injective; push_cast
  rw [hofReal hCS, hofReal hPost, hofReal hS, hofReal hC, hdet]

private theorem conjugate_quadForm_eq {C S : Matrix ι ι ℂ} (hC : C.PosDef) (hS : S.PosDef)
    (μ y h : ι → ℂ) :
    star (y - h) ⬝ᵥ (S⁻¹ *ᵥ (y - h)) + star (h - μ) ⬝ᵥ (C⁻¹ *ᵥ (h - μ)) =
      star (y - μ) ⬝ᵥ ((C + S)⁻¹ *ᵥ (y - μ)) +
        star (h - properComplexGaussianPosteriorMean C S μ y) ⬝ᵥ
          ((properComplexGaussianPosteriorCov C S)⁻¹ *ᵥ
            (h - properComplexGaussianPosteriorMean C S μ y)) := by
  set u : ι → ℂ := h - μ
  set v : ι → ℂ := y - μ
  set P : Matrix ι ι ℂ := properComplexGaussianPosteriorCov C S
  set δ : ι → ℂ := (C * (C + S)⁻¹) *ᵥ v
  have hPost : P.PosDef := posDef_properComplexGaussianPosteriorCov hC hS
  have hPu : IsUnit P.det := isUnit_det_of_posDef hPost
  have hSu : IsUnit S.det := isUnit_det_of_posDef hS
  have hCSu : IsUnit (C + S).det := isUnit_det_of_posDef (hC.add hS)
  have hyh : y - h = v - u := by simp [u, v, sub_sub_sub_cancel_right]
  have hhm : h - properComplexGaussianPosteriorMean C S μ y = u - δ := by
    simp [properComplexGaussianPosteriorMean_def, u, v, δ, sub_add_eq_sub_sub, sub_right_comm]
  have hδ_eq : δ = (P * S⁻¹) *ᵥ v := by
    simp only [δ, P, properComplexGaussianPosteriorCov_def, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv S hSu, Matrix.mul_one]
  have hPinv_δ : P⁻¹ *ᵥ δ = S⁻¹ *ᵥ v := by
    rw [hδ_eq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P hPu, Matrix.one_mul]
  have hcross : star δ ⬝ᵥ (P⁻¹ *ᵥ u) = star v ⬝ᵥ (S⁻¹ *ᵥ u) := by
    have hmat : (P * S⁻¹).conjTranspose * P⁻¹ = S⁻¹ := by
      rw [Matrix.conjTranspose_mul, hPost.isHermitian.eq, hS.inv.isHermitian.eq,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPu, Matrix.mul_one]
    rw [hδ_eq, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hmat,
      ← Matrix.dotProduct_mulVec]
  have hnorm_v :
      star v ⬝ᵥ ((C + S)⁻¹ *ᵥ v) + star δ ⬝ᵥ (S⁻¹ *ᵥ v) = star v ⬝ᵥ (S⁻¹ *ᵥ v) := by
    have hδ_v : star δ ⬝ᵥ (S⁻¹ *ᵥ v) = star v ⬝ᵥ (((C + S)⁻¹ * C * S⁻¹) *ᵥ v) := by
      have hmat' : (C * (C + S)⁻¹).conjTranspose * S⁻¹ = (C + S)⁻¹ * C * S⁻¹ := by
        rw [Matrix.conjTranspose_mul, hC.isHermitian.eq, (hC.add hS).inv.isHermitian.eq]
      simp only [δ]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hmat',
        ← Matrix.dotProduct_mulVec]
    have hmat : (C + S)⁻¹ + (C + S)⁻¹ * C * S⁻¹ = S⁻¹ := by
      calc (C + S)⁻¹ + (C + S)⁻¹ * C * S⁻¹
        _ = (C + S)⁻¹ * (S * S⁻¹) + (C + S)⁻¹ * (C * S⁻¹) := by
          rw [Matrix.mul_nonsing_inv S hSu, Matrix.mul_one, Matrix.mul_assoc]
        _ = (C + S)⁻¹ * ((S + C) * S⁻¹) := by rw [← Matrix.mul_add, ← add_mul]
        _ = ((C + S)⁻¹ * (C + S)) * S⁻¹ := by rw [add_comm S C, Matrix.mul_assoc]
        _ = S⁻¹ := by rw [Matrix.nonsing_inv_mul (C + S) hCSu, Matrix.one_mul]
    rw [hδ_v, ← dotProduct_add, ← Matrix.add_mulVec, hmat]
  rw [hyh, hhm]
  simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [hPinv_δ, hcross, inv_properComplexGaussianPosteriorCov hC hS, Matrix.add_mulVec,
    dotProduct_add]
  linear_combination -hnorm_v

/-- **Pointwise conjugate proper complex Gaussian density identity**: for positive-definite prior
covariance `C` and noise covariance `S`, the joint likelihood-prior product factors into the
marginal observation density with covariance `C + S` times the posterior Gaussian density over `h`
with mean `properComplexGaussianPosteriorMean C S μ y` and covariance
`properComplexGaussianPosteriorCov C S`. -/
theorem properComplexGaussianPDFReal_zero_sub_mul_eq {C S : Matrix ι ι ℂ}
    (hC : C.PosDef) (hS : S.PosDef) (μ y h : ι → ℂ) :
    properComplexGaussianPDFReal 0 S (y - h) * properComplexGaussianPDFReal μ C h =
      properComplexGaussianPDFReal μ (C + S) y *
        properComplexGaussianPDFReal (properComplexGaussianPosteriorMean C S μ y)
          (properComplexGaussianPosteriorCov C S) h := by
  have hCS := hC.add hS
  have hPost := posDef_properComplexGaussianPosteriorCov hC hS
  rw [properComplexGaussianPDFReal_of_posDef 0 (y - h) hS,
    properComplexGaussianPDFReal_of_posDef μ h hC,
    properComplexGaussianPDFReal_of_posDef μ y hCS,
    properComplexGaussianPDFReal_of_posDef _ h hPost, sub_zero,
    div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add]
  have hq :
      -(star (y - h) ⬝ᵥ S⁻¹ *ᵥ (y - h)).re + -(star (h - μ) ⬝ᵥ C⁻¹ *ᵥ (h - μ)).re =
        -(star (y - μ) ⬝ᵥ (C + S)⁻¹ *ᵥ (y - μ)).re +
          -(star (h - properComplexGaussianPosteriorMean C S μ y) ⬝ᵥ
            (properComplexGaussianPosteriorCov C S)⁻¹ *ᵥ
              (h - properComplexGaussianPosteriorMean C S μ y)).re := by
    have hre := congrArg Complex.re (conjugate_quadForm_eq hC hS μ y h)
    simp only [Complex.add_re] at hre; linarith
  have hden :
      π ^ Fintype.card ι * S.det.re * (π ^ Fintype.card ι * C.det.re) =
        π ^ Fintype.card ι * (C + S).det.re *
          (π ^ Fintype.card ι * (properComplexGaussianPosteriorCov C S).det.re) := by
    calc π ^ Fintype.card ι * S.det.re * (π ^ Fintype.card ι * C.det.re)
      _ = (π ^ Fintype.card ι) ^ 2 * (S.det.re * C.det.re) := by ring
      _ = (π ^ Fintype.card ι) ^ 2 *
            ((C + S).det.re * (properComplexGaussianPosteriorCov C S).det.re) := by
        rw [det_re_mul_posteriorCov hC hS]
      _ = π ^ Fintype.card ι * (C + S).det.re *
            (π ^ Fintype.card ι * (properComplexGaussianPosteriorCov C S).det.re) := by ring
  rw [hq, hden]

/-- **Proper complex Gaussian convolution identity**: integrating the joint Gaussian product over
the latent vector `h` yields the marginal proper complex Gaussian density with mean `μ` and
covariance `C + S`. -/
theorem integral_properComplexGaussianPDFReal_zero_sub_mul {C S : Matrix ι ι ℂ}
    (hC : C.PosDef) (hS : S.PosDef) (μ y : ι → ℂ) :
    ∫ h, properComplexGaussianPDFReal 0 S (y - h) * properComplexGaussianPDFReal μ C h =
      properComplexGaussianPDFReal μ (C + S) y := by
  simp_rw [properComplexGaussianPDFReal_zero_sub_mul_eq hC hS μ y]
  rw [integral_const_mul,
    integral_properComplexGaussianPDFReal_eq_one _ (posDef_properComplexGaussianPosteriorCov hC hS),
    mul_one]

private theorem integrable_properComplexGaussianPDFReal_smul_id (m : ι → ℂ)
    (S : Matrix ι ι ℂ) :
    Integrable (fun h : ι → ℂ ↦ properComplexGaussianPDFReal m S h • h) volume := by
  by_cases hS : S.PosDef
  · have hid : Integrable (id : (ι → ℂ) → (ι → ℂ)) (properComplexGaussianMeasure m S) :=
      integrable_pi_iff.mpr fun i ↦
        (memLp_apply_properComplexGaussianMeasure m S i 1 ENNReal.one_ne_top).integrable le_rfl
    rw [properComplexGaussianMeasure_eq_withDensity m hS, properComplexGaussianPDF_eq_ofReal,
      TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
        (measurable_properComplexGaussianPDFReal m S).aemeasurable
        (Filter.Eventually.of_forall (properComplexGaussianPDFReal_nonneg m S))] at hid
    exact hid
  · have heq : (fun h : ι → ℂ ↦ properComplexGaussianPDFReal m S h • h) = fun _ ↦ 0 := by
      ext h i; simp [properComplexGaussianPDFReal_of_not_posDef m h hS]
    rw [heq]; exact integrable_zero _ _ _

/-- Integrability of the vector-valued numerator `(p_S(y - h) p_C(h)) • h` of the conditional mean
over `ι → ℂ`. -/
theorem integrable_properComplexGaussianPDFReal_zero_sub_mul_smul {C S : Matrix ι ι ℂ}
    (hC : C.PosDef) (hS : S.PosDef) (μ y : ι → ℂ) :
    Integrable
      (fun h : ι → ℂ ↦
        (properComplexGaussianPDFReal 0 S (y - h) * properComplexGaussianPDFReal μ C h) • h)
      volume := by
  have heq :
      (fun h : ι → ℂ ↦
        (properComplexGaussianPDFReal 0 S (y - h) * properComplexGaussianPDFReal μ C h) • h) =
        fun h ↦ properComplexGaussianPDFReal μ (C + S) y •
          (properComplexGaussianPDFReal (properComplexGaussianPosteriorMean C S μ y)
            (properComplexGaussianPosteriorCov C S) h • h) := by
    ext h i; rw [properComplexGaussianPDFReal_zero_sub_mul_eq hC hS μ y h, mul_smul]
  rw [heq]
  exact Integrable.smul (properComplexGaussianPDFReal μ (C + S) y)
    (integrable_properComplexGaussianPDFReal_smul_id _ _)

/-- **Conjugate proper complex Gaussian conditional expectation identity**: normalizing the joint
density product by the positive marginal density `properComplexGaussianPDFReal μ (C + S) y` and
integrating against `h` yields `properComplexGaussianPosteriorMean C S μ y`. -/
theorem integral_properComplexGaussianPDFReal_condMean_eq {C S : Matrix ι ι ℂ}
    (hC : C.PosDef) (hS : S.PosDef) (μ y : ι → ℂ) :
    ∫ h,
      (properComplexGaussianPDFReal 0 S (y - h) * properComplexGaussianPDFReal μ C h /
        properComplexGaussianPDFReal μ (C + S) y) • h =
      properComplexGaussianPosteriorMean C S μ y := by
  have hCS : (C + S).PosDef := hC.add hS
  have hPost : (properComplexGaussianPosteriorCov C S).PosDef :=
    posDef_properComplexGaussianPosteriorCov hC hS
  have hp_ne : properComplexGaussianPDFReal μ (C + S) y ≠ 0 :=
    (properComplexGaussianPDFReal_pos μ y hCS).ne'
  let mPost := properComplexGaussianPosteriorMean C S μ y
  let SPost := properComplexGaussianPosteriorCov C S
  have heq :
      (fun h : ι → ℂ ↦
        (properComplexGaussianPDFReal 0 S (y - h) * properComplexGaussianPDFReal μ C h /
          properComplexGaussianPDFReal μ (C + S) y) • h) =
        fun h ↦ properComplexGaussianPDFReal mPost SPost h • h := by
    ext h i
    rw [properComplexGaussianPDFReal_zero_sub_mul_eq hC hS μ y h, mul_div_cancel_left₀ _ hp_ne]
  rw [heq, ← TauCeti.MeasureTheory.integral_withDensity_ofReal
      (measurable_properComplexGaussianPDFReal mPost SPost).aemeasurable
      (Filter.Eventually.of_forall (properComplexGaussianPDFReal_nonneg mPost SPost))
      (fun h : ι → ℂ ↦ h),
    ← properComplexGaussianPDF_eq_ofReal,
    ← properComplexGaussianMeasure_eq_withDensity mPost hPost]
  exact integral_id_properComplexGaussianMeasure mPost SPost

end ConjugatePosterior

end ProbabilityTheory
