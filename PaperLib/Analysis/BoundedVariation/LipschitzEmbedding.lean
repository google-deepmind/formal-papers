module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Connected.Clopen
import TauCeti.Analysis.BoundedVariation.Approximation
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sobolev, Rellich–Kondrachov, and Poincaré–Wirtinger Theorems for BV on Lipschitz Domains

This module extends `TauCeti.BV` with the classical functional-analytic embeddings and
oscillation bounds for functions of bounded variation on bounded Lipschitz domains, proved
under standard Lean axioms:

* **Strict `W^{1,1}` approximation** (`TauCeti.BV.exists_w1p_one_strict_approximation`): on
  any open subset `Ω` of a finite-dimensional real inner product space, every `u ∈ BV(Ω)` is
  approximated in `L¹(Ω)` by smooth Sobolev functions `w_n ∈ W^{1,1}(Ω)` with
  `‖∇w_n‖_{L¹(Ω)} → |Du|(Ω)` and `‖w_n‖_{W^{1,1}(Ω)} ≤ ‖u‖_{BV(Ω)} + 1 / (n + 1)`.
* **Isometric coordinate invariance** (`TauCeti.BV.compLinearIsometryEquiv`): precomposition
  along a linear isometric equivalence `e : F ≃ₗᵢ[ℝ] G` induces a linear isometric equivalence
  between `BV` spaces preserving total variation.
* **BV Sobolev embedding** (`TauCeti.BV.exists_sobolevEmbeddingL_of_isLipschitzDomainWith`,
  `TauCeti.BV.exists_sobolevEmbeddingL_of_isLipschitzDomain`): on a bounded Lipschitz domain
  `Ω` of dimension `n` with critical exponent `1 / p⋆ + 1 / n = 1` (`p⋆ < ∞`), the natural
  inclusion `BV(Ω) → L^{p⋆}(Ω)` is a continuous linear map.
* **BV Rellich–Kondrachov compactness**
  (`TauCeti.BV.isCompactOperator_toL1CLM_of_isLipschitzDomain`,
  `TauCeti.BV.exists_isCompactOperator_of_isLipschitzDomain`): on a bounded Lipschitz domain
  `Ω` of dimension `n`, the inclusion `BV(Ω) → L^q(Ω)` is a compact linear operator for every
  `1 ≤ q < ∞` in the subcritical range `1 < 1 / q + 1 / n`.
* **BV Poincaré–Wirtinger inequality and constant characterization**
  (`TauCeti.BV.exists_setIntegral_sub_setAverage_le_of_isLipschitzDomain`,
  `TauCeti.BV.totalVariationOn_eq_zero_iff_ae_eq_const_of_isLipschitzDomain`): on a bounded
  preconnected Lipschitz domain `Ω` and any subset `S ⊆ Ω` of positive measure,
  `∫_Ω ‖u(x) - ⨍_S u‖ dx ≤ C |Du|(Ω)`, and `|Du|(Ω) = 0` if and only if `u` is almost
  everywhere constant on `Ω`.
* **Three-dimensional unit ball benchmark**
  (`TauCeti.BV.exists_sobolev_and_compact_embedding_unitBall_three`): non-vacuity witness on
  the open unit ball in `EuclideanSpace ℝ (Fin 3)` at critical exponent `p⋆ = 3 / 2` and
  subcritical exponent `q = 5 / 4`.

## Main declarations

* `TauCeti.BV.exists_w1p_one_strict_approximation`
* `TauCeti.BV.eLpNorm_le_of_forall_w1p_one`
* `TauCeti.BV.exists_lpEmbeddingL_of_eLpNorm_le`
* `TauCeti.BV.compLinearIsometryEquiv`
* `TauCeti.BV.exists_sobolevEmbeddingL_of_isLipschitzDomainWith`
* `TauCeti.BV.exists_sobolevEmbeddingL_of_isLipschitzDomain`
* `TauCeti.BV.isCompactOperator_toL1CLM_of_isLipschitzDomainWith`
* `TauCeti.BV.exists_isCompactOperator_of_isLipschitzDomainWith`
* `TauCeti.BV.isCompactOperator_toL1CLM_of_isLipschitzDomain`
* `TauCeti.BV.exists_isCompactOperator_of_isLipschitzDomain`
* `TauCeti.BV.exists_setIntegral_sub_setAverage_le_of_isLipschitzDomainWith`
* `TauCeti.BV.exists_setIntegral_sub_setAverage_le_of_isLipschitzDomain`
* `TauCeti.BV.totalVariationOn_eq_zero_iff_ae_eq_const_of_isLipschitzDomain`
* `TauCeti.BV.exists_sobolev_and_compact_embedding_unitBall_three`

## References

* Bogdan Toader, Jerome Boulanger, Yury Korolev, Martin O. Lenz, James Manton, et al., *Image
  reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise*,
  arXiv:2108.03642 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Gradient Topology

namespace TauCeti.BV

/-! ### 1. Strict `W^{1,1}` approximation and `L^r` embedding builder -/

section StrictApproximation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {Ω : Opens F}

private lemma enorm_eq_ofReal_norm {X : Type*} [SeminormedAddCommGroup X] (x : X) :
    ‖x‖ₑ = ENNReal.ofReal ‖x‖ := by
  simp [eNorm_eq_nnNorm, ENNReal.ofReal, Real.toNNReal_of_nonneg (norm_nonneg x), nnNorm]

/-- **Strict `W^{1,1}` approximation of `BV` functions.** On any open set `Ω`, every
`u ∈ BV(Ω)` is the `L¹(Ω)` limit of Sobolev functions `w n ∈ W^{1,1}(Ω)` whose weak-gradient
`L¹` norms converge to `(totalVariationOn μ Ω u).toReal` and whose `W^{1,1}` norms satisfy
`‖w n‖ ≤ ‖u‖ + 1 / (n + 1)`. -/
theorem exists_w1p_one_strict_approximation (u : BV μ Ω) :
    ∃ w : ℕ → W1p μ Ω 1,
      Tendsto (fun n ↦ W1p.value (w n)) atTop (𝓝 u.toL1) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ W1p.value (w n) x - u x) 1
        (μ.restrict (Ω : Set F))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖W1p.gradient (w n)‖) atTop
        (𝓝 (totalVariationOn μ Ω u).toReal) ∧
      ∀ n : ℕ, ‖w n‖ ≤ ‖u‖ + 1 / ((n : ℝ) + 1) := by
  obtain ⟨f, hf, hL, hV⟩ :=
    u.integrableOn.locallyIntegrableOn.exists_contDiffOn_tendsto_setLIntegral_enorm_fderiv
  set A : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x in Ω, ‖f k x - u x‖ₑ ∂μ
  set B : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x in Ω, ‖fderiv ℝ (f k) x‖ₑ ∂μ
  set V₀ : ℝ≥0∞ := totalVariationOn μ Ω u
  have hV₀ : V₀ ≠ ∞ := u.totalVariationOn_lt_top.ne
  have hA_fin : ∀ᶠ k in atTop, A k < ∞ := hL.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  have hB_fin : ∀ᶠ k in atTop, B k < ∞ :=
    hV.eventually (Iio_mem_nhds u.totalVariationOn_lt_top)
  have hA_real : Tendsto (fun k ↦ (A k).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hL
  have hB_real : Tendsto (fun k ↦ (B k).toReal) atTop (𝓝 V₀.toReal) :=
    (ENNReal.continuousAt_toReal hV₀).tendsto.comp hV
  have hstep (n : ℕ) : ∃ k : ℕ, A k < ∞ ∧ B k < ∞ ∧
      (A k).toReal < 1 / (2 * ((n : ℝ) + 1)) ∧
      |(B k).toReal - V₀.toReal| < 1 / (2 * ((n : ℝ) + 1)) := by
    have hδ : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    have h1 : ∀ᶠ k in atTop, (A k).toReal < 1 / (2 * ((n : ℝ) + 1)) :=
      (Metric.tendsto_nhds.mp hA_real _ hδ).mono fun k hk ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hk
        exact hk
    have h2 : ∀ᶠ k in atTop, |(B k).toReal - V₀.toReal| < 1 / (2 * ((n : ℝ) + 1)) :=
      (Metric.tendsto_nhds.mp hB_real _ hδ).mono fun k hk ↦ by
        rwa [Real.dist_eq] at hk
    exact (hA_fin.and (hB_fin.and (h1.and h2))).exists
  choose m hmA hmB hmA_lt hmB_lt using hstep
  have hsub_meas (n : ℕ) :
      AEStronglyMeasurable (fun x ↦ f (m n) x - u x) (μ.restrict (Ω : Set F)) :=
    ((hf (m n)).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet).sub
      u.integrableOn.aestronglyMeasurable
  have hsub_mem (n : ℕ) : MemLp (fun x ↦ f (m n) x - u x) 1 (μ.restrict (Ω : Set F)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero, eLpNorm_one_eq_lintegral_eNorm (hsub_meas n)]
    exact hmA n
  have hv_mem (n : ℕ) : MemLp (f (m n)) 1 (μ.restrict (Ω : Set F)) := by
    have hu_mem : MemLp (u : F → ℝ) 1 (μ.restrict (Ω : Set F)) :=
      memLp_one_iff_integrable.mpr u.integrableOn
    have hae : f (m n) =ᵐ[μ.restrict (Ω : Set F)]
        (fun x ↦ f (m n) x - u x) + (u : F → ℝ) :=
      Filter.Eventually.of_forall fun x ↦ (sub_add_cancel (f (m n) x) (u x)).symm
    exact ((hsub_mem n).add hu_mem).ae_eq hae.symm
  have hg_enorm (n : ℕ) : eLpNorm (∇ (f (m n))) 1 (μ.restrict (Ω : Set F)) = B (m n) := by
    rw [eLpNorm_one_eq_lintegral_eNorm
      (TauCeti.measurable_gradient (f (m n))).aestronglyMeasurable]
    refine lintegral_congr fun x ↦ ?_
    simp [eNorm_eq_nnNorm, nnNorm, TauCeti.norm_gradient_eq_norm_fderiv]
  have hg_mem (n : ℕ) : MemLp (∇ (f (m n))) 1 (μ.restrict (Ω : Set F)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero, hg_enorm n]
    exact hmB n
  choose w hw_val hw_grad using fun n : ℕ ↦
    W1p.exists_value_gradient_ae_eq_of_contDiffOn ((hf (m n)).of_le (by simp))
      (hv_mem n) (hg_mem n)
  have herr_eq (n : ℕ) :
      eLpNorm (fun x ↦ W1p.value (w n) x - u x) 1 (μ.restrict (Ω : Set F)) = A (m n) := by
    have hae : (fun x ↦ W1p.value (w n) x - u x) =ᵐ[μ.restrict (Ω : Set F)]
        fun x ↦ f (m n) x - u x := by
      filter_upwards [hw_val n] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm (hsub_meas n)]
  have hnorm_sub (n : ℕ) : ‖W1p.value (w n) - u.toL1‖ = (A (m n)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub (W1p.value (w n)) u.toL1)]
    exact congrArg ENNReal.toReal (herr_eq n)
  have hnorm_grad (n : ℕ) : ‖W1p.gradient (w n)‖ = (B (m n)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hw_grad n), hg_enorm]
  have hδ_zero : Tendsto (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
    simpa [mul_comm, div_div] using h0
  have hAm_real : Tendsto (fun n ↦ (A (m n)).toReal) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ_zero
      (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦ (hmA_lt n).le
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [hnorm_sub] using hAm_real
  · have hAm_ofReal : (fun n ↦ eLpNorm (fun x ↦ W1p.value (w n) x - u x) 1
        (μ.restrict (Ω : Set F))) = fun n ↦ ENNReal.ofReal (A (m n)).toReal := by
      ext n
      rw [herr_eq, ENNReal.ofReal_toReal (hmA n).ne]
    rw [hAm_ofReal]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hAm_real
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hδ_zero.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq, hnorm_grad]
    exact (hmB_lt n).trans hn
  · intro n
    have hv_le : ‖W1p.value (w n)‖ ≤ ‖u.toL1‖ + 1 / (2 * ((n : ℝ) + 1)) := by
      calc ‖W1p.value (w n)‖
          = ‖u.toL1 + (W1p.value (w n) - u.toL1)‖ := by rw [add_sub_cancel]
        _ ≤ ‖u.toL1‖ + ‖W1p.value (w n) - u.toL1‖ := norm_add_le _ _
        _ ≤ ‖u.toL1‖ + 1 / (2 * ((n : ℝ) + 1)) := by
            rw [hnorm_sub]
            exact add_le_add_right (hmA_lt n).le _
    have hg_le : ‖W1p.gradient (w n)‖ ≤ V₀.toReal + 1 / (2 * ((n : ℝ) + 1)) := by
      rw [hnorm_grad]
      linarith [(abs_lt.mp (hmB_lt n)).2]
    calc ‖w n‖
        ≤ ‖W1p.value (w n)‖ + ‖W1p.gradient (w n)‖ :=
          W1p.norm_le_norm_value_add_norm_gradient (w n)
      _ ≤ (‖u.toL1‖ + 1 / (2 * ((n : ℝ) + 1))) + (V₀.toReal + 1 / (2 * ((n : ℝ) + 1))) :=
          add_le_add hv_le hg_le
      _ = ‖u‖ + 1 / ((n : ℝ) + 1) := by
          rw [BV.norm_def]
          dsimp only [V₀]
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp
          ring

/-- **Transferring `L^r` norm bounds from `W^{1,1}(Ω)` to `BV(Ω)`.** If every `w ∈ W^{1,1}(Ω)`
satisfies `eLpNorm (W1p.value w) r (μ.restrict Ω) ≤ C * ‖w‖ₑ`, then every `u ∈ BV(Ω)` satisfies
`eLpNorm u r (μ.restrict Ω) ≤ C * ‖u‖ₑ`. -/
theorem eLpNorm_le_of_forall_w1p_one {r : ℝ≥0∞} {C : ℝ≥0}
    (hC : ∀ w : W1p μ Ω 1, eLpNorm (W1p.value w) r (μ.restrict (Ω : Set F)) ≤ C * ‖w‖ₑ)
    (u : BV μ Ω) :
    eLpNorm (u : F → ℝ) r (μ.restrict (Ω : Set F)) ≤ C * ‖u‖ₑ := by
  obtain ⟨w, -, hL1, -, hnorm⟩ := u.exists_w1p_one_strict_approximation
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1).exists_seq_tendsto_ae
  have hfatou : eLpNorm (u : F → ℝ) r (μ.restrict (Ω : Set F)) ≤
      liminf (fun k ↦ eLpNorm (W1p.value (w (ns k))) r (μ.restrict (Ω : Set F))) atTop :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k ↦ (Lp.memLp (W1p.value (w (ns k)))).aestronglyMeasurable) u
      u.integrableOn.aestronglyMeasurable hae
  have hstep (k : ℕ) : eLpNorm (W1p.value (w (ns k))) r (μ.restrict (Ω : Set F)) ≤
      C * ENNReal.ofReal (‖u‖ + 1 / ((ns k : ℝ) + 1)) := by
    refine (hC (w (ns k))).trans (mul_le_mul_right ?_ _)
    rw [enorm_eq_ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm (ns k))
  have hlim_rhs : Tendsto (fun k ↦ (C : ℝ≥0∞) * ENNReal.ofReal (‖u‖ + 1 / ((ns k : ℝ) + 1)))
      atTop (𝓝 ((C : ℝ≥0∞) * ‖u‖ₑ)) := by
    have hreal : Tendsto (fun k ↦ ‖u‖ + 1 / ((ns k : ℝ) + 1)) atTop (𝓝 ‖u‖) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hns.tendsto_atTop)
    have hofReal : Tendsto (fun k ↦ ENNReal.ofReal (‖u‖ + 1 / ((ns k : ℝ) + 1))) atTop
        (𝓝 ‖u‖ₑ) := by
      rw [enorm_eq_ofReal_norm]
      exact (ENNReal.continuous_ofReal.tendsto ‖u‖).comp hreal
    exact ENNReal.Tendsto.const_mul hofReal (Or.inr ENNReal.coe_ne_top)
  refine hfatou.trans ?_
  calc liminf (fun k ↦ eLpNorm (W1p.value (w (ns k))) r (μ.restrict (Ω : Set F))) atTop
      ≤ liminf (fun k ↦ (C : ℝ≥0∞) * ENNReal.ofReal (‖u‖ + 1 / ((ns k : ℝ) + 1))) atTop :=
        liminf_le_liminf (Filter.Eventually.of_forall hstep)
    _ = (C : ℝ≥0∞) * ‖u‖ₑ := hlim_rhs.liminf_eq

omit [μ.IsAddHaarMeasure] in
/-- **Bundling an `L^r` estimate on `BV(Ω)` into a continuous linear inclusion.** -/
theorem exists_lpEmbeddingL_of_eLpNorm_le {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hbound : ∃ C : ℝ≥0, ∀ u : BV μ Ω,
      eLpNorm (u : F → ℝ) r (μ.restrict (Ω : Set F)) ≤ C * ‖u‖ₑ) :
    ∃ S : BV μ Ω →L[ℝ] Lp ℝ r (μ.restrict (Ω : Set F)),
      ∀ u : BV μ Ω, (S u : F → ℝ) =ᵐ[μ.restrict (Ω : Set F)] (u : F → ℝ) := by
  obtain ⟨C, hC⟩ := hbound
  have hm (u : BV μ Ω) : MemLp (u : F → ℝ) r (μ.restrict (Ω : Set F)) :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).mpr
      ((hC u).trans_lt (by finiteness))
  let L : BV μ Ω →ₗ[ℝ] Lp ℝ r (μ.restrict (Ω : Set F)) :=
    { toFun u := (hm u).toLp (u : F → ℝ)
      map_add' u v := by
        rw [← MemLp.toLp_add]
        exact (hm (u + v)).toLp_congr ((hm u).add (hm v)) (BV.coeFn_add u v)
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact (hm (c • u)).toLp_congr ((hm u).const_smul c) (BV.coeFn_smul c u) }
  refine ⟨L.mkContinuous C fun u ↦ ?_, fun u ↦ (hm u).coeFn_toLp⟩
  change ‖(hm u).toLp (u : F → ℝ)‖ ≤ _
  rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
    ENNReal.toReal_mono (by finiteness : (C : ℝ≥0∞) * ‖u‖ₑ ≠ ∞) (hC u)

end StrictApproximation

/-! ### 2. Isometric change of coordinates for `BV` -/

section Isometry

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]

private lemma memBV_comp_linearIsometryEquiv (e : F ≃ₗᵢ[ℝ] G) {Ω : Opens F} {Ω' : Opens G}
    (hΩ : (Ω : Set F) = e ⁻¹' (Ω' : Set G)) (v : BV volume Ω') :
    MemBV volume Ω ((v : G → ℝ) ∘ e) := by
  have he_res : MeasurePreserving e (volume.restrict (Ω : Set F))
      (volume.restrict (Ω' : Set G)) :=
    hΩ ▸ e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  have hint : IntegrableOn ((v : G → ℝ) ∘ e) Ω volume :=
    (he_res.integrable_comp v.integrableOn.aestronglyMeasurable).mpr v.integrableOn
  have hmaps₁ : MapsTo e (Ω : Set F) (Ω' : Set G) := fun x hx ↦ by rwa [hΩ] at hx
  have hmaps₂ : MapsTo e.symm (Ω' : Set G) (Ω : Set F) := fun y hy ↦ by
    rw [hΩ, mem_preimage, e.apply_symm_apply]
    exact hy
  rw [memBV_iff, LinearIsometryEquiv.totalVariationOn_comp e e.measurePreserving
    e.symm.continuous.measurable hmaps₁ hmaps₂]
  exact ⟨hint, v.totalVariationOn_lt_top⟩

private lemma norm_ofFunction_comp_linearIsometryEquiv (e : F ≃ₗᵢ[ℝ] G) {Ω : Opens F}
    {Ω' : Opens G} (hΩ : (Ω : Set F) = e ⁻¹' (Ω' : Set G)) (v : BV volume Ω') :
    ‖BV.ofFunction ((v : G → ℝ) ∘ e) (memBV_comp_linearIsometryEquiv e hΩ v)‖ = ‖v‖ := by
  have he_res : MeasurePreserving e (volume.restrict (Ω : Set F))
      (volume.restrict (Ω' : Set G)) :=
    hΩ ▸ e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  have hmaps₁ : MapsTo e (Ω : Set F) (Ω' : Set G) := fun x hx ↦ by rwa [hΩ] at hx
  have hmaps₂ : MapsTo e.symm (Ω' : Set G) (Ω : Set F) := fun y hy ↦ by
    rw [hΩ, mem_preimage, e.apply_symm_apply]
    exact hy
  rw [BV.norm_def, BV.norm_def, BV.totalVariationOn_ofFunction,
    LinearIsometryEquiv.totalVariationOn_comp e e.measurePreserving
      e.symm.continuous.measurable hmaps₁ hmaps₂]
  congr 1
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (BV.coeFn_ofFunction _ (memBV_comp_linearIsometryEquiv e hΩ v)),
    eLpNorm_comp_measurePreserving v.integrableOn.aestronglyMeasurable he_res]

/-- **Isometric coordinate change for `BV`.** Precomposing with a linear isometric equivalence
`e : F ≃ₗᵢ[ℝ] G` induces a linear isometric equivalence `BV volume Ω' ≃ₗᵢ[ℝ] BV volume Ω`
whenever `Ω = e ⁻¹' Ω'`. -/
def compLinearIsometryEquiv (e : F ≃ₗᵢ[ℝ] G) {Ω : Opens F} {Ω' : Opens G}
    (hΩ : (Ω : Set F) = e ⁻¹' (Ω' : Set G)) :
    BV volume Ω' ≃ₗᵢ[ℝ] BV volume Ω := by
  have hΩ' : (Ω' : Set G) = e.symm ⁻¹' (Ω : Set F) := by
    ext y
    simp [hΩ]
  have he_res : MeasurePreserving e (volume.restrict (Ω : Set F))
      (volume.restrict (Ω' : Set G)) :=
    hΩ ▸ e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  have he_symm_res : MeasurePreserving e.symm (volume.restrict (Ω' : Set G))
      (volume.restrict (Ω : Set F)) :=
    hΩ' ▸ e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  refine
    { toFun v := BV.ofFunction ((v : G → ℝ) ∘ e) (memBV_comp_linearIsometryEquiv e hΩ v)
      invFun u := BV.ofFunction ((u : F → ℝ) ∘ e.symm)
        (memBV_comp_linearIsometryEquiv e.symm hΩ' u)
      map_add' u v := by
        apply BV.ext
        filter_upwards [BV.coeFn_ofFunction _ (memBV_comp_linearIsometryEquiv e hΩ (u + v)),
          BV.coeFn_add
            (BV.ofFunction ((u : G → ℝ) ∘ e) (memBV_comp_linearIsometryEquiv e hΩ u))
            (BV.ofFunction ((v : G → ℝ) ∘ e) (memBV_comp_linearIsometryEquiv e hΩ v)),
          BV.coeFn_ofFunction _ (memBV_comp_linearIsometryEquiv e hΩ u),
          BV.coeFn_ofFunction _ (memBV_comp_linearIsometryEquiv e hΩ v),
          he_res.quasiMeasurePreserving.ae_eq_comp (BV.coeFn_add u v)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
        rfl
      map_smul' c v := by
        rw [RingHom.id_apply]
        apply BV.ext
        filter_upwards [BV.coeFn_ofFunction _ (memBV_comp_linearIsometryEquiv e hΩ (c • v)),
          BV.coeFn_smul c
            (BV.ofFunction ((v : G → ℝ) ∘ e) (memBV_comp_linearIsometryEquiv e hΩ v)),
          BV.coeFn_ofFunction _ (memBV_comp_linearIsometryEquiv e hΩ v),
          he_res.quasiMeasurePreserving.ae_eq_comp (BV.coeFn_smul c v)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4]
        rfl
      left_inv v := by
        apply BV.ext
        have hcomp := he_symm_res.quasiMeasurePreserving.ae_eq_comp
          (BV.coeFn_ofFunction ((v : G → ℝ) ∘ e) (memBV_comp_linearIsometryEquiv e hΩ v))
        filter_upwards [BV.coeFn_ofFunction _ (memBV_comp_linearIsometryEquiv e.symm hΩ' _),
          hcomp] with y h1 h2
        rw [h1, h2]
        simp
      right_inv u := by
        apply BV.ext
        have hcomp := he_res.quasiMeasurePreserving.ae_eq_comp
          (BV.coeFn_ofFunction ((u : F → ℝ) ∘ e.symm)
            (memBV_comp_linearIsometryEquiv e.symm hΩ' u))
        filter_upwards [BV.coeFn_ofFunction _ (memBV_comp_linearIsometryEquiv e hΩ _),
          hcomp] with x h1 h2
        rw [h1, h2]
        simp
      norm_map' v := norm_ofFunction_comp_linearIsometryEquiv e hΩ v }

/-- Almost-everywhere evaluation law for `TauCeti.BV.compLinearIsometryEquiv`. -/
theorem coeFn_compLinearIsometryEquiv (e : F ≃ₗᵢ[ℝ] G) {Ω : Opens F} {Ω' : Opens G}
    (hΩ : (Ω : Set F) = e ⁻¹' (Ω' : Set G)) (v : BV volume Ω') :
    (compLinearIsometryEquiv e hΩ v : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      (v : G → ℝ) ∘ e :=
  BV.coeFn_ofFunction _ (memBV_comp_linearIsometryEquiv e hΩ v)

/-- `TauCeti.BV.compLinearIsometryEquiv` preserves variational total variation. -/
@[simp]
theorem totalVariationOn_compLinearIsometryEquiv (e : F ≃ₗᵢ[ℝ] G) {Ω : Opens F} {Ω' : Opens G}
    (hΩ : (Ω : Set F) = e ⁻¹' (Ω' : Set G)) (v : BV volume Ω') :
    totalVariationOn volume Ω (compLinearIsometryEquiv e hΩ v) =
      totalVariationOn volume Ω' v := by
  have hmaps₁ : MapsTo e (Ω : Set F) (Ω' : Set G) := fun x hx ↦ by rwa [hΩ] at hx
  have hmaps₂ : MapsTo e.symm (Ω' : Set G) (Ω : Set F) := fun y hy ↦ by
    rw [hΩ, mem_preimage, e.apply_symm_apply]
    exact hy
  rw [totalVariationOn_congr_ae (coeFn_compLinearIsometryEquiv e hΩ v),
    LinearIsometryEquiv.totalVariationOn_comp e e.measurePreserving
      e.symm.continuous.measurable hmaps₁ hmaps₂]

private lemma coeFn_compLinearIsometryEquiv_symm_comp (e : F ≃ₗᵢ[ℝ] G) {Ω : Opens F}
    {Ω' : Opens G} (hΩ : (Ω : Set F) = e ⁻¹' (Ω' : Set G)) (u : BV volume Ω) :
    (u : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      (((compLinearIsometryEquiv e hΩ).symm u : BV volume Ω') : G → ℝ) ∘ e := by
  let v : BV volume Ω' := (compLinearIsometryEquiv e hΩ).symm u
  have hv_eq : compLinearIsometryEquiv e hΩ v = u :=
    (compLinearIsometryEquiv e hΩ).apply_symm_apply u
  simpa only [hv_eq] using coeFn_compLinearIsometryEquiv e hΩ v

private lemma totalVariationOn_compLinearIsometryEquiv_symm (e : F ≃ₗᵢ[ℝ] G) {Ω : Opens F}
    {Ω' : Opens G} (hΩ : (Ω : Set F) = e ⁻¹' (Ω' : Set G)) (u : BV volume Ω) :
    totalVariationOn volume Ω' ((compLinearIsometryEquiv e hΩ).symm u) =
      totalVariationOn volume Ω u := by
  let v : BV volume Ω' := (compLinearIsometryEquiv e hΩ).symm u
  change totalVariationOn volume Ω' v = totalVariationOn volume Ω u
  rw [← totalVariationOn_compLinearIsometryEquiv e hΩ v,
    (compLinearIsometryEquiv e hΩ).apply_symm_apply u]

private def pullBackLpCLM (e : F ≃ₗᵢ[ℝ] G) {Ω : Opens F} {Ω' : Opens G}
    (hΩ : (Ω : Set F) = e ⁻¹' (Ω' : Set G)) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (S' : BV volume Ω' →L[ℝ] Lp ℝ r (volume.restrict (Ω' : Set G))) :
    BV volume Ω →L[ℝ] Lp ℝ r (volume.restrict (Ω : Set F)) :=
  let he_res : MeasurePreserving e (volume.restrict (Ω : Set F))
      (volume.restrict (Ω' : Set G)) :=
    hΩ ▸ e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  (Lp.compMeasurePreservingₗᵢ ℝ e he_res).toContinuousLinearMap.comp
    (S'.comp (compLinearIsometryEquiv e hΩ).symm.toLinearIsometry.toContinuousLinearMap)

private lemma coeFn_pullBackLpCLM (e : F ≃ₗᵢ[ℝ] G) {Ω : Opens F} {Ω' : Opens G}
    (hΩ : (Ω : Set F) = e ⁻¹' (Ω' : Set G)) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (S' : BV volume Ω' →L[ℝ] Lp ℝ r (volume.restrict (Ω' : Set G)))
    (hS' : ∀ v : BV volume Ω', (S' v : G → ℝ) =ᵐ[volume.restrict (Ω' : Set G)] (v : G → ℝ))
    (u : BV volume Ω) :
    (pullBackLpCLM e hΩ S' u : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)] (u : F → ℝ) := by
  have he_res : MeasurePreserving e (volume.restrict (Ω : Set F))
      (volume.restrict (Ω' : Set G)) :=
    hΩ ▸ e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  let v : BV volume Ω' := (compLinearIsometryEquiv e hΩ).symm u
  filter_upwards [Lp.coeFn_compMeasurePreserving (S' v) he_res,
    he_res.quasiMeasurePreserving.ae_eq_comp (hS' v),
    coeFn_compLinearIsometryEquiv_symm_comp e hΩ u] with x h1 h2 h3
  change ((Lp.compMeasurePreservingₗᵢ ℝ e he_res) (S' v)) x = u x
  rw [Lp.compMeasurePreservingₗᵢ_apply, h1, h2, ← h3]

private lemma isCompactOperator_pullBackLpCLM (e : F ≃ₗᵢ[ℝ] G) {Ω : Opens F} {Ω' : Opens G}
    (hΩ : (Ω : Set F) = e ⁻¹' (Ω' : Set G)) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {S' : BV volume Ω' →L[ℝ] Lp ℝ r (volume.restrict (Ω' : Set G))}
    (hK : IsCompactOperator S') :
    IsCompactOperator (pullBackLpCLM e hΩ S') := by
  have he_res : MeasurePreserving e (volume.restrict (Ω : Set F))
      (volume.restrict (Ω' : Set G)) :=
    hΩ ▸ e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  exact (hK.comp_clm
    (compLinearIsometryEquiv e hΩ).symm.toLinearIsometry.toContinuousLinearMap).clm_comp
    (Lp.compMeasurePreservingₗᵢ ℝ e he_res).toContinuousLinearMap

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private lemma not_isBounded_univ_of_nontrivial [Nontrivial F] : ¬ IsBounded (univ : Set F) := by
  intro hb
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℝ := (max R 0 + 1) / ‖v‖
  have hc_pos : 0 < c := by positivity
  have hle : ‖c • v‖ ≤ R := hR (c • v) (mem_univ _)
  rw [norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hv_pos.ne'] at hle
  linarith [le_max_left R 0]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- Extract a linear isometric equivalence `F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)` and a pushed-forward
bounded `L`-Lipschitz domain whenever `Ω ⊆ F` is a nonempty bounded Lipschitz domain in a
nontrivial space `F`. -/
private lemma exists_linearIsometryEquiv_and_isLipschitzDomainWith {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial F] {Ω : Opens F}
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hne : (Ω : Set F).Nonempty) :
    ∃ (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) (Ω' : Opens (WithLp 2 (ℝ × E))) (L : ℝ≥0),
      (Ω : Set F) = e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × E))) ∧
      (Ω' : Set (WithLp 2 (ℝ × E))) = e '' (Ω : Set F) ∧
      (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L ∧
      IsBounded (Ω' : Set (WithLp 2 (ℝ × E))) := by
  have hne_univ : (Ω : Set F) ≠ univ := fun hu ↦ not_isBounded_univ_of_nontrivial (hu ▸ hb)
  have hfront : (frontier (Ω : Set F)).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hempty
    rcases hempty with h0 | hu
    · exact hne.ne_empty h0
    · exact hne_univ hu
  obtain ⟨x₀, hx₀⟩ := hfront
  obtain ⟨g₀, -, -, -, -, -, -⟩ :=
    (Set.isLipschitzDomain_iff_exists_mem_normalCylinder.mp hΩ) x₀ hx₀
  let e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) := g₀.linearIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × E)) := ⟨e '' (Ω : Set F), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hpre : (Ω : Set F) = e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × E))) :=
    (e.injective.preimage_image (Ω : Set F)).symm
  have hb' : IsBounded (Ω' : Set (WithLp 2 (ℝ × E))) :=
    e.lipschitzWith.isBounded_image hb
  have hc_front : IsCompact (frontier (Ω' : Set (WithLp 2 (ℝ × E)))) :=
    hb'.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hlip' : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomain E :=
    hΩ.image e.toAffineIsometryEquiv
  obtain ⟨L, hL⟩ := hlip'.exists_isLipschitzDomainWith hc_front
  exact ⟨e, Ω', L, hpre, rfl, hL, hb'⟩

end Isometry

/-! ### 3. BV Sobolev embedding on bounded Lipschitz domains -/

section SobolevEmbeddingProd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The `BV` Sobolev inequality on bounded Lipschitz domains in `ℝ × E`.** If `Ω ⊆ ℝ × E`
is a bounded `L`-Lipschitz domain of dimension `n = finrank ℝ (WithLp 2 (ℝ × E))` and
`1 / p⋆ + 1 / n = 1` with `p⋆ < ∞`, then for every `q ≤ p⋆` there exists `C ≥ 0` such that
`‖u‖_{L^q(Ω)} ≤ C ‖u‖_{BV(Ω)}` for all `u ∈ BV(Ω)`. -/
theorem exists_eLpNorm_le_of_isLipschitzDomainWith {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = 1)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {q : ℝ≥0∞} (hq : q ≤ pstar) :
    ∃ C : ℝ≥0, ∀ u : BV volume Ω,
      eLpNorm (u : WithLp 2 (ℝ × E) → ℝ) q
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith (p := 1) hpstar
    (by simpa using hexp) hΩ hb hq
  exact ⟨C, eLpNorm_le_of_forall_w1p_one hC⟩

/-- **Sobolev integrability for `BV` on bounded Lipschitz domains in `ℝ × E`.** -/
theorem memLp_of_isLipschitzDomainWith {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = 1)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {q : ℝ≥0∞} (hq : q ≤ pstar)
    (u : BV volume Ω) :
    MemLp (u : WithLp 2 (ℝ × E) → ℝ) q (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_isLipschitzDomainWith hpstar hexp hΩ hb hq
  exact memLp_iff_eLpNorm_of_isFiniteMeasure.mpr ((hC u).trans_lt (by finiteness))

/-- **The `BV` Sobolev embedding on bounded Lipschitz domains in `ℝ × E`.** If `Ω ⊆ ℝ × E` is
a bounded `L`-Lipschitz domain of dimension `n` and `1 / p⋆ + 1 / n = 1` with `p⋆ < ∞`, then
inclusion is a continuous linear map `BV(Ω) →L[ℝ] L^{p⋆}(Ω)`. -/
theorem exists_sobolevEmbeddingL_of_isLipschitzDomainWith {Ω : Opens (WithLp 2 (ℝ × E))}
    {L : ℝ≥0} {pstar : ℝ≥0∞} [Fact (1 ≤ pstar)] (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = 1)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ S : BV volume Ω →L[ℝ] Lp ℝ pstar (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))),
      ∀ u : BV volume Ω,
        (S u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
          (u : WithLp 2 (ℝ × E) → ℝ) :=
  exists_lpEmbeddingL_of_eLpNorm_le
    (exists_eLpNorm_le_of_isLipschitzDomainWith hpstar hexp hΩ hb le_rfl)

/-- **Subcritical `BV` Sobolev inequality on bounded Lipschitz domains in `ℝ × E`.** For every
finite exponent `s` with `1 < 1 / s + 1 / n`, `‖u‖_{L^s(Ω)} ≤ C ‖u‖_{BV(Ω)}`. -/
theorem exists_eLpNorm_le_of_subcritical_gain_of_isLipschitzDomainWith
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {s : ℝ≥0∞} (hs : s ≠ ∞)
    (hs_sub : 1 < s⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C : ℝ≥0, ∀ u : BV volume Ω,
      eLpNorm (u : WithLp 2 (ℝ × E) → ℝ) s
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC⟩ :=
    W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith (p := 1) hs
      (by simpa using hs_sub) hΩ hb
  exact ⟨C, eLpNorm_le_of_forall_w1p_one hC⟩

end SobolevEmbeddingProd

section SobolevEmbeddingGeneral

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **The `BV` Sobolev embedding on general bounded Lipschitz domains.** Let `Ω ⊆ F` be a
bounded Lipschitz domain modeled on `ℝ × E`, and let `1 / p⋆ + 1 / dim_ℝ(F) = 1` with `p⋆ < ∞`.
Then inclusion is a continuous linear map `BV(Ω) →L[ℝ] L^{p⋆}(Ω)`. -/
theorem exists_sobolevEmbeddingL_of_isLipschitzDomain (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens F} {pstar : ℝ≥0∞} [Fact (1 ≤ pstar)]
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = 1)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    ∃ S : BV volume Ω →L[ℝ] Lp ℝ pstar (volume.restrict (Ω : Set F)),
      ∀ u : BV volume Ω, (S u : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)] (u : F → ℝ) := by
  rcases (Ω : Set F).eq_empty_or_nonempty with hempty | hne
  · refine ⟨0, fun u ↦ ?_⟩
    simp [EventuallyEq, hempty]
  rcases subsingleton_or_nontrivial F with hsub | hnt
  · exfalso
    have h0 : finrank ℝ F = 0 := finrank_zero_of_subsingleton
    simp [h0] at hexp
  obtain ⟨e, Ω', L, hpre, -, hL, hb'⟩ :=
    exists_linearIsometryEquiv_and_isLipschitzDomainWith hΩ hb hne
  have hexp' : pstar⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = 1 := by
    rwa [← e.toLinearEquiv.finrank_eq]
  obtain ⟨S', hS'⟩ := exists_sobolevEmbeddingL_of_isLipschitzDomainWith hpstar hexp' hL hb'
  exact ⟨pullBackLpCLM e hpre S', coeFn_pullBackLpCLM e hpre S' hS'⟩

/-- **The `BV` Sobolev inequality on general bounded Lipschitz domains.** -/
theorem exists_eLpNorm_le_of_isLipschitzDomain (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens F} {pstar : ℝ≥0∞}
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = 1)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    {q : ℝ≥0∞} (hq : q ≤ pstar) :
    ∃ C : ℝ≥0, ∀ u : BV volume Ω,
      eLpNorm (u : F → ℝ) q (volume.restrict (Ω : Set F)) ≤ C * ‖u‖ₑ := by
  let _ : Fact (1 ≤ pstar) := ⟨one_le_of_inv_add_eq_inv (p := 1) (by simpa using hexp)⟩
  obtain ⟨S, hS⟩ := exists_sobolevEmbeddingL_of_isLipschitzDomain E hpstar hexp hΩ hb
  exact MeasureTheory.exists_eLpNorm_le_mul_enorm_of_eLpNorm_le
    (by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top.ne) hq (K := ‖S‖₊) fun u ↦ by
    rw [← eLpNorm_congr_ae (hS u), ← Lp.eNorm_def, eNorm_eq_nnNorm, eNorm_eq_nnNorm,
      ← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.mpr (S.le_opNNNorm u)

/-- **Sobolev integrability for `BV` on general bounded Lipschitz domains.** -/
theorem memLp_of_isLipschitzDomain (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens F} {pstar : ℝ≥0∞}
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = 1)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    {q : ℝ≥0∞} (hq : q ≤ pstar) (u : BV volume Ω) :
    MemLp (u : F → ℝ) q (volume.restrict (Ω : Set F)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_isLipschitzDomain E hpstar hexp hΩ hb hq
  exact memLp_iff_eLpNorm_of_isFiniteMeasure.mpr ((hC u).trans_lt (by finiteness))

end SobolevEmbeddingGeneral

/-! ### 4. BV Rellich–Kondrachov compact embedding on bounded Lipschitz domains -/

section RellichKondrachovProd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Rellich–Kondrachov `L¹` compactness for `BV` on bounded Lipschitz domains in `ℝ × E`.**
The canonical inclusion `BV.toL1CLM : BV(Ω) →L[ℝ] L¹(Ω)` is a compact operator. -/
theorem isCompactOperator_toL1CLM_of_isLipschitzDomainWith {Ω : Opens (WithLp 2 (ℝ × E))}
    {L : ℝ≥0} (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsCompactOperator (BV.toL1CLM (μ := volume) (Ω := Ω)) := by
  rw [show IsCompactOperator (BV.toL1CLM (μ := volume) (Ω := Ω)) ↔
      TotallyBounded (BV.toL1CLM '' Metric.closedBall (0 : BV volume Ω) 1) from
    isCompactOperator_iff_totallyBounded_image_closedBall
      (BV.toL1CLM (μ := volume) (Ω := Ω)).toLinearMap zero_lt_one,
    Metric.totallyBounded_iff]
  intro ε hε
  have hK : TotallyBounded
      ((W1p.value (mu := volume) (Omega := Ω) (p := 1)) '' Metric.closedBall 0 2) :=
    (W1p.isCompactOperator_value_of_isLipschitzDomain (p := 1) hΩ.isLipschitzDomain hb
      |>.totallyBounded_image_closedBall 2)
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hK (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨u, hu_ball, rfl⟩
  have hu_norm : ‖u‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hu_ball
  obtain ⟨w, hw_lim, -, -, hw_norm⟩ := u.exists_w1p_one_strict_approximation
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hw_lim (ε / 2) (half_pos hε)).exists
  have hwn_ball : w n ∈ Metric.closedBall (0 : W1p volume Ω 1) 2 := by
    rw [mem_closedBall_zero_iff]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    linarith [hw_norm n]
  have hwn_mem : W1p.value (w n) ∈
      (W1p.value (mu := volume) (Omega := Ω) (p := 1)) '' Metric.closedBall 0 2 :=
    ⟨w n, hwn_ball, rfl⟩
  obtain ⟨y, hyt, hy_dist⟩ := mem_iUnion₂.mp (ht_cov hwn_mem)
  refine mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
  rw [mem_ball, BV.toL1CLM_apply]
  rw [mem_ball] at hy_dist
  calc dist u.toL1 y
      ≤ dist u.toL1 (W1p.value (w n)) + dist (W1p.value (w n)) y := dist_triangle _ _ _
    _ = dist (W1p.value (w n)) u.toL1 + dist (W1p.value (w n)) y := by rw [dist_comm]
    _ < ε / 2 + ε / 2 := add_lt_add hn hy_dist
    _ = ε := add_halves ε

/-- **Subcritical Rellich–Kondrachov compactness for `BV` on bounded Lipschitz domains in
`ℝ × E`.** For `1 ≤ q < ∞` with `1 < 1 / q + 1 / n`, inclusion `BV(Ω) →L[ℝ] L^q(Ω)` is a
compact linear operator. -/
theorem exists_isCompactOperator_of_isLipschitzDomainWith {Ω : Opens (WithLp 2 (ℝ × E))}
    {L : ℝ≥0} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hq_sub : 1 < q⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ S : BV volume Ω →L[ℝ] Lp ℝ q (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))),
      IsCompactOperator S ∧
      ∀ u : BV volume Ω,
        (S u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
          (u : WithLp 2 (ℝ × E) → ℝ) := by
  obtain ⟨S, hS⟩ := exists_lpEmbeddingL_of_eLpNorm_le
    (exists_eLpNorm_le_of_subcritical_gain_of_isLipschitzDomainWith hq hq_sub hΩ hb)
  refine ⟨S, ?_, hS⟩
  have hK := isCompactOperator_toL1CLM_of_isLipschitzDomainWith hΩ hb
  obtain ⟨s, θ, hs₁, hs, hps, hθ0, hθ1, hrel⟩ :=
    exists_inv_eq_of_inv_lt_inv_add (p := 1) Fact.out hq Fact.out (by simpa using hq_sub)
  let _ : Fact (1 ≤ s) := ⟨hs₁⟩
  obtain ⟨T, hT⟩ := exists_lpEmbeddingL_of_eLpNorm_le
    (exists_eLpNorm_le_of_subcritical_gain_of_isLipschitzDomainWith hs
      (by simpa using hps) hΩ hb)
  exact hK.of_forall_ae_eq_of_interpolation T hθ0 hθ1 hrel
    (fun u ↦ by rw [BV.toL1CLM_apply]; exact hS u)
    fun u ↦ (hS u).trans (hT u).symm

end RellichKondrachovProd

section RellichKondrachovGeneral

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

private lemma isCompactOperator_id_real : IsCompactOperator (ContinuousLinearMap.id ℝ ℝ) := by
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (ContinuousLinearMap.id ℝ ℝ).toLinearMap zero_lt_one).mpr ?_
  simpa using (isCompact_closedBall (0 : ℝ) 1).totallyBounded

private lemma exists_isCompactOperator_of_subsingleton [Subsingleton F] {Ω : Opens F}
    (hne : (Ω : Set F).Nonempty) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ S : BV volume Ω →L[ℝ] Lp ℝ q (volume.restrict (Ω : Set F)),
      IsCompactOperator S ∧
      ∀ u : BV volume Ω, (S u : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)] (u : F → ℝ) := by
  have hvol : volume (Ω : Set F) = 1 := TauCeti.volume_eq_one_of_subsingleton hne
  have hfin : (volume.restrict (Ω : Set F)) (Ω : Set F) < ∞ := by simp [hvol]
  have : IsFiniteMeasure (volume.restrict (Ω : Set F)) :=
    isFiniteMeasure_restrict.2 (by simp [hvol])
  let ℓ : BV volume Ω →L[ℝ] ℝ :=
    (setIntegralLp (𝕜 := ℝ) (Ω : Set F) hfin).comp BV.toL1CLM
  let cq : ℝ →L[ℝ] Lp ℝ q (volume.restrict (Ω : Set F)) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (Lp.const q (volume.restrict (Ω : Set F)) (1 : ℝ))
  refine ⟨cq.comp ℓ, (isCompactOperator_id_real.comp_clm ℓ).clm_comp cq, fun u ↦ ?_⟩
  obtain ⟨x₀, _⟩ := hne
  have hu_const : (u : F → ℝ) = fun _ ↦ u x₀ :=
    funext fun x ↦ congrArg u (Subsingleton.elim x x₀)
  have hℓu : ℓ u = u x₀ := by
    simp only [ℓ, ContinuousLinearMap.comp_apply, setIntegralLp_apply, BV.toL1CLM_apply,
      Measure.restrict_restrict_of_subset subset_rfl]
    change ∫ x in (Ω : Set F), (u : F → ℝ) x = u x₀
    rw [hu_const, setIntegral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]
  filter_upwards [Lp.coeFn_smul (ℓ u) (Lp.const q (volume.restrict (Ω : Set F)) (1 : ℝ)),
    Lp.coeFn_const q (volume.restrict (Ω : Set F)) (1 : ℝ)] with x hx hc
  change (ℓ u • Lp.const q (volume.restrict (Ω : Set F)) (1 : ℝ)) x = (u : F → ℝ) x
  rw [hx, Pi.smul_apply, hc, Function.const_apply, smul_eq_mul, mul_one, hℓu,
    Subsingleton.elim x x₀]

/-- **Rellich–Kondrachov `L¹` compactness for `BV` on general bounded Lipschitz domains.** -/
theorem isCompactOperator_toL1CLM_of_isLipschitzDomain (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens F}
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    IsCompactOperator (BV.toL1CLM (μ := volume) (Ω := Ω)) := by
  rcases (Ω : Set F).eq_empty_or_nonempty with hempty | hne
  · have hzero : (BV.toL1CLM (μ := volume) (Ω := Ω) : BV volume Ω → _) = 0 := by
      funext u
      apply Lp.ext
      simp [EventuallyEq, hempty]
    rw [hzero]
    exact isCompactOperator_zero
  rcases subsingleton_or_nontrivial F with hsub | hnt
  · obtain ⟨S, hKS, hS⟩ := exists_isCompactOperator_of_subsingleton hne 1
    have hEq : (BV.toL1CLM (μ := volume) (Ω := Ω) : BV volume Ω → _) = S := by
      funext u
      apply Lp.ext
      rw [BV.toL1CLM_apply]
      exact (hS u).symm
    rwa [hEq]
  obtain ⟨e, Ω', L, hpre, -, hL, hb'⟩ :=
    exists_linearIsometryEquiv_and_isLipschitzDomainWith hΩ hb hne
  have hK' := isCompactOperator_toL1CLM_of_isLipschitzDomainWith hL hb'
  have hEq : BV.toL1CLM (μ := volume) (Ω := Ω) =
      pullBackLpCLM e hpre (BV.toL1CLM (μ := volume) (Ω := Ω')) := by
    ext1 u
    apply Lp.ext
    rw [BV.toL1CLM_apply]
    exact (coeFn_pullBackLpCLM e hpre (BV.toL1CLM (μ := volume) (Ω := Ω'))
      (fun v ↦ by rw [BV.toL1CLM_apply]) u).symm
  rw [hEq]
  exact isCompactOperator_pullBackLpCLM e hpre hK'

/-- **Subcritical Rellich–Kondrachov compactness for `BV` on general bounded Lipschitz
domains.** For `1 ≤ q < ∞` with `1 < 1 / q + 1 / dim_ℝ(F)`, inclusion `BV(Ω) →L[ℝ] L^q(Ω)`
is a compact linear operator. -/
theorem exists_isCompactOperator_of_isLipschitzDomain (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens F} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) (hq_sub : 1 < q⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    ∃ S : BV volume Ω →L[ℝ] Lp ℝ q (volume.restrict (Ω : Set F)),
      IsCompactOperator S ∧
      ∀ u : BV volume Ω, (S u : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)] (u : F → ℝ) := by
  rcases (Ω : Set F).eq_empty_or_nonempty with hempty | hne
  · refine ⟨0, isCompactOperator_zero, fun u ↦ ?_⟩
    simp [EventuallyEq, hempty]
  rcases subsingleton_or_nontrivial F with hsub | hnt
  · exact exists_isCompactOperator_of_subsingleton hne q
  obtain ⟨e, Ω', L, hpre, -, hL, hb'⟩ :=
    exists_linearIsometryEquiv_and_isLipschitzDomainWith hΩ hb hne
  have hq_sub' : 1 < q⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ := by
    rwa [← e.toLinearEquiv.finrank_eq]
  obtain ⟨S', hK', hS'⟩ := exists_isCompactOperator_of_isLipschitzDomainWith hq hq_sub' hL hb'
  exact ⟨pullBackLpCLM e hpre S', isCompactOperator_pullBackLpCLM e hpre hK',
    coeFn_pullBackLpCLM e hpre S' hS'⟩

end RellichKondrachovGeneral

/-! ### 5. BV Poincaré–Wirtinger inequality and constant characterization -/

section PoincareWirtingerProd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The `BV` Poincaré–Wirtinger inequality on bounded connected Lipschitz domains in
`ℝ × E`.** For any subset `S ⊆ Ω` of positive measure, there exists `C ≥ 0` such that
`∫_{x ∈ Ω} ‖u x - ⨍_{y ∈ S} u y‖ ≤ C * (totalVariationOn volume Ω u).toReal` for all
`u ∈ BV(Ω)`. -/
theorem exists_setIntegral_sub_setAverage_le_of_isLipschitzDomainWith
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    {S : Set (WithLp 2 (ℝ × E))} (hS : S ⊆ Ω) (hS0 : volume S ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BV volume Ω,
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), ‖u x - ⨍ y in S, u y‖ ≤
        C * (totalVariationOn volume Ω u).toReal := by
  obtain ⟨C, hC⟩ :=
    W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomain (p := 1)
      hΩ.isLipschitzDomain hb hconn hS hS0
  refine ⟨(C : ℝ), C.coe_nonneg, fun u ↦ ?_⟩
  have hfin : volume (Ω : Set (WithLp 2 (ℝ × E))) ≠ ∞ := hb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hfin
  have hSfin : (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) S < ∞ := measure_lt_top _ S
  obtain ⟨w, hw_lim, -, hw_grad, -⟩ := u.exists_w1p_one_strict_approximation
  let avgL : ((WithLp 2 (ℝ × E)) →₁[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] ℝ) →L[ℝ] ℝ :=
    (volume.real S)⁻¹ • setIntegralLp (𝕜 := ℝ) S hSfin
  have havg_apply (f : (WithLp 2 (ℝ × E)) →₁[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] ℝ) :
      avgL f = ⨍ y in S, f y := by
    simp only [avgL, FunLike.coe_smul, Pi.smul_apply, setIntegralLp_apply,
      Measure.restrict_restrict_of_subset hS, setAverage_eq]
  have hconst_cont : Continuous fun c : ℝ ↦
      Lp.const 1 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) c :=
    (Lp.constL (E := ℝ) 1 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ℝ).continuous
  have hlhs_lim : Tendsto
      (fun n ↦ ‖W1p.value (w n) -
        Lp.const 1 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) (avgL (W1p.value (w n)))‖)
      atTop
      (𝓝 ‖u.toL1 -
        Lp.const 1 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) (avgL u.toL1)‖) :=
    (hw_lim.sub ((hconst_cont.tendsto _).comp ((avgL.continuous.tendsto _).comp hw_lim))).norm
  have hnorm_eq (f : (WithLp 2 (ℝ × E)) →₁[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] ℝ) :
      ‖f - Lp.const 1 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) (avgL f)‖ =
        ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), ‖f x - ⨍ y in S, f y‖ := by
    rw [havg_apply, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f
      (Lp.const 1 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) (⨍ y in S, f y)),
      Lp.coeFn_const 1 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) (⨍ y in S, f y)]
      with x hx hc
    rw [hx, Pi.sub_apply, hc, Function.const_apply]
  have hstep (n : ℕ) :
      ‖W1p.value (w n) -
        Lp.const 1 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) (avgL (W1p.value (w n)))‖ ≤
        (C : ℝ) * ‖W1p.gradient (w n)‖ := by
    rw [hnorm_eq]
    have h1 := hC (w n)
    have hfin_rhs : (C : ℝ≥0∞) * ‖W1p.gradient (w n)‖ₑ ≠ ∞ := by finiteness
    have hto := ENNReal.toReal_mono hfin_rhs h1
    have hmeas : AEStronglyMeasurable
        (fun x ↦ W1p.value (w n) x - ⨍ y in S, W1p.value (w n) y)
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
      (L1.integrable_coeFn (W1p.value (w n))).aestronglyMeasurable.sub
        aestronglyMeasurable_const
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas,
      ← integral_norm_eq_lintegral_eNorm hmeas,
      ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at hto
    exact hto
  have hlim_le := le_of_tendsto_of_tendsto hlhs_lim
    (tendsto_const_nhds.mul hw_grad) (Filter.Eventually.of_forall hstep)
  rwa [hnorm_eq u.toL1] at hlim_le

end PoincareWirtingerProd

section PoincareWirtingerGeneral

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **The `BV` Poincaré–Wirtinger inequality on general bounded connected Lipschitz domains.** -/
theorem exists_setIntegral_sub_setAverage_le_of_isLipschitzDomain (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens F}
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hconn : IsPreconnected (Ω : Set F)) {S : Set F} (hS : S ⊆ Ω) (hS0 : volume S ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BV volume Ω,
      ∫ x in (Ω : Set F), ‖u x - ⨍ y in S, u y‖ ≤ C * (totalVariationOn volume Ω u).toReal := by
  have hS_ne : S.Nonempty := nonempty_of_measure_ne_zero hS0
  have hne : (Ω : Set F).Nonempty := hS_ne.mono hS
  rcases subsingleton_or_nontrivial F with hsub | hnt
  · refine ⟨0, le_rfl, fun u ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := hS_ne
    have hu_const : (u : F → ℝ) = fun _ ↦ u x₀ :=
      funext fun x ↦ congrArg u (Subsingleton.elim x x₀)
    have hvolS : volume S = 1 := TauCeti.volume_eq_one_of_subsingleton ⟨x₀, hx₀⟩
    have havg : (⨍ y in S, (u : F → ℝ) y) = u x₀ := by
      rw [hu_const, setAverage_eq, setIntegral_const, Measure.real_def, hvolS,
        ENNReal.toReal_one, inv_one, one_smul, one_smul]
    have hzero : (fun x : F ↦ ‖(u : F → ℝ) x - ⨍ y in S, (u : F → ℝ) y‖) = fun _ ↦ 0 := by
      funext x
      rw [havg, Subsingleton.elim x x₀, sub_self, norm_zero]
    rw [hzero, integral_zero, zero_mul]
  obtain ⟨e, Ω', L, hpre, himg, hL, hb'⟩ :=
    exists_linearIsometryEquiv_and_isLipschitzDomainWith hΩ hb hne
  have hconn' : IsPreconnected (Ω' : Set (WithLp 2 (ℝ × E))) := by
    rw [himg]
    exact hconn.image e e.continuous.continuousOn
  let S' : Set (WithLp 2 (ℝ × E)) := e '' S
  have hS' : S' ⊆ (Ω' : Set (WithLp 2 (ℝ × E))) := by
    rw [himg]
    exact image_mono hS
  have hS0' : volume S' ≠ 0 := by
    have hpreS : e ⁻¹' S' = S := e.injective.preimage_image S
    have hvol_eq : volume S' = volume S := by
      rw [← e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding S', hpreS]
    rwa [hvol_eq]
  obtain ⟨C, hC0, hC⟩ :=
    exists_setIntegral_sub_setAverage_le_of_isLipschitzDomainWith hL hb' hconn' hS' hS0'
  refine ⟨C, hC0, fun u ↦ ?_⟩
  let v : BV volume Ω' := (compLinearIsometryEquiv e hpre).symm u
  have hv_var : totalVariationOn volume Ω' v = totalVariationOn volume Ω u :=
    totalVariationOn_compLinearIsometryEquiv_symm e hpre u
  have he_res : MeasurePreserving e (volume.restrict (Ω : Set F))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) :=
    hpre ▸ e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  have hv_ae : (u : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)] (v : _ → ℝ) ∘ e :=
    coeFn_compLinearIsometryEquiv_symm_comp e hpre u
  have hpreS : e ⁻¹' S' = S := e.injective.preimage_image S
  have he_S : MeasurePreserving e (volume.restrict S) (volume.restrict S') := by
    have hemb := e.toHomeomorph.measurableEmbedding
    refine ⟨e.continuous.measurable, ?_⟩
    ext A hA
    rw [Measure.map_apply e.continuous.measurable hA,
      Measure.restrict_apply (e.continuous.measurable hA),
      Measure.restrict_apply hA, ← e.measurePreserving.measure_preimage_emb hemb (A ∩ S'),
      preimage_inter, hpreS]
  have havg_eq : (⨍ y in S, (u : F → ℝ) y) = ⨍ z in S', (v : _ → ℝ) z := by
    have hv_ae_S : (u : F → ℝ) =ᵐ[volume.restrict S] fun x ↦ (v : _ → ℝ) (e x) :=
      ae_restrict_of_ae_restrict_of_subset hS hv_ae
    have hvol_eq : volume.real S = volume.real S' := by
      simp only [Measure.real_def,
        ← e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding S', hpreS]
    rw [setAverage_eq, setAverage_eq, hvol_eq, integral_congr_ae hv_ae_S,
      he_S.integral_comp e.toHomeomorph.measurableEmbedding (v : _ → ℝ)]
  have hint_eq : (∫ x in (Ω : Set F), ‖(u : F → ℝ) x - ⨍ y in S, (u : F → ℝ) y‖) =
      ∫ z in (Ω' : Set (WithLp 2 (ℝ × E))), ‖(v : _ → ℝ) z - ⨍ y in S', (v : _ → ℝ) y‖ := by
    rw [havg_eq]
    have hae_norm : (fun x ↦ ‖(u : F → ℝ) x - ⨍ z in S', (v : _ → ℝ) z‖)
        =ᵐ[volume.restrict (Ω : Set F)]
        fun x ↦ ‖(v : _ → ℝ) (e x) - ⨍ y in S', (v : _ → ℝ) y‖ := by
      filter_upwards [hv_ae] with x hx
      simp [hx]
    rw [integral_congr_ae hae_norm,
      he_res.integral_comp e.toHomeomorph.measurableEmbedding
        (fun z ↦ ‖(v : _ → ℝ) z - ⨍ y in S', (v : _ → ℝ) y‖)]
  rw [hint_eq, ← hv_var]
  exact hC v

/-- **Constant characterization of vanishing total variation on bounded connected Lipschitz
domains.** For `u ∈ BV(Ω)` on a bounded preconnected Lipschitz domain `Ω`, the variational
total variation vanishes if and only if `u` is almost everywhere equal to a constant on `Ω`. -/
theorem totalVariationOn_eq_zero_iff_ae_eq_const_of_isLipschitzDomain (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens F}
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hconn : IsPreconnected (Ω : Set F)) (u : BV volume Ω) :
    totalVariationOn volume Ω (u : F → ℝ) = 0 ↔
      ∃ c : ℝ, (u : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)] fun _ ↦ c := by
  constructor
  · intro hvar
    rcases (Ω : Set F).eq_empty_or_nonempty with hempty | hne
    · refine ⟨0, ?_⟩
      simp [EventuallyEq, hempty]
    have hvol0 : volume (Ω : Set F) ≠ 0 := (Ω.isOpen.measure_pos volume hne).ne'
    obtain ⟨C, -, hC⟩ :=
      exists_setIntegral_sub_setAverage_le_of_isLipschitzDomain E hΩ hb hconn subset_rfl hvol0
    set c : ℝ := ⨍ y in (Ω : Set F), (u : F → ℝ) y
    have hfin : volume (Ω : Set F) ≠ ∞ := hb.measure_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (Ω : Set F)) := isFiniteMeasure_restrict.2 hfin
    have hint_sub : Integrable (fun x ↦ ‖(u : F → ℝ) x - c‖) (volume.restrict (Ω : Set F)) :=
      (u.integrableOn.sub (integrable_const c)).norm
    have hle0 : ∫ x in (Ω : Set F), ‖(u : F → ℝ) x - c‖ ≤ 0 := by
      simpa [c, hvar] using hC u
    have heq0 : ∫ x in (Ω : Set F), ‖(u : F → ℝ) x - c‖ = 0 :=
      le_antisymm hle0 (integral_nonneg fun _ ↦ norm_nonneg _)
    have hae0 : (fun x ↦ ‖(u : F → ℝ) x - c‖) =ᵐ[volume.restrict (Ω : Set F)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        hint_sub).mp heq0
    refine ⟨c, ?_⟩
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp hx)
  · rintro ⟨c, hc⟩
    rw [totalVariationOn_congr_ae hc, totalVariationOn_const]

end PoincareWirtingerGeneral

/-! ### 6. Non-vacuity benchmark on the three-dimensional unit ball -/

section Benchmark

private lemma isLipschitzDomain_unitBall_three :
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin 2)) := by
  have hball_prod :
      (Metric.ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) 1).IsLipschitzDomain
        (EuclideanSpace ℝ (Fin 2)) :=
    (TauCeti.isLipschitzDomainWith_ball
      (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) (zero_lt_one : (0 : ℝ) < 1)
      (zero_lt_one : (0 : ℝ≥0) < 1)).isLipschitzDomain
  have hdim : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) =
      finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin 2))).toLinearEquiv.finrank_eq]
    simp [Module.finrank_prod]
  let b₁ := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))
  let b₂ := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))
  let e : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    b₁.repr.trans ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)).trans b₂.repr.symm)
  have himg : e.toAffineIsometryEquiv ''
      Metric.ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [mem_ball_zero_iff] using hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simpa [mem_ball_zero_iff] using hy
  rw [← himg]
  exact hball_prod.image e.toAffineIsometryEquiv

/-- **Non-vacuity benchmark on the open unit ball in `ℝ³`.** On
`B = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1`, all hypotheses of the `BV` Sobolev
embedding (at critical exponent `p⋆ = 3 / 2`), Rellich–Kondrachov compact embedding (at
subcritical exponent `q = 5 / 4`), and Poincaré–Wirtinger constant characterization are
simultaneously satisfied, and the coordinate function `u(x) = x₀` provides a genuine
non-constant witness `u ∈ BV(B)` with `0 < |Du|(B)`, `S u ≠ 0`, and `K u ≠ 0`. -/
theorem exists_sobolev_and_compact_embedding_unitBall_three :
    let B : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ 3 / 2) :=
      ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by finiteness))]; norm_num⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ 5 / 4) :=
      ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by finiteness))]; norm_num⟩
    ∃ (S : BV volume B →L[ℝ] Lp ℝ (3 / 2) (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))))
      (K : BV volume B →L[ℝ] Lp ℝ (5 / 4) (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))))
      (u : BV volume B),
      IsCompactOperator K ∧
      (∀ v : BV volume B, (S v : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))] v) ∧
      (∀ v : BV volume B, (K v : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))] v) ∧
      0 < totalVariationOn volume B (u : EuclideanSpace ℝ (Fin 3) → ℝ) ∧
      S u ≠ 0 ∧ K u ≠ 0 := by
  let B : Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ 3 / 2) :=
    ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by finiteness))]; norm_num⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ 5 / 4) :=
    ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by finiteness))]; norm_num⟩
  have hlip : (B : Set (EuclideanSpace ℝ (Fin 3))).IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)) :=
    isLipschitzDomain_unitBall_three
  have hb : IsBounded (B : Set (EuclideanSpace ℝ (Fin 3))) := Metric.isBounded_ball
  have hconn : IsPreconnected (B : Set (EuclideanSpace ℝ (Fin 3))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
  have hexp : (3 / 2 : ℝ≥0∞)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = 1 := by
    rw [finrank_euclideanSpace_fin,
      ENNReal.inv_div (Or.inl (by finiteness)) (Or.inl (by norm_num))]
    have hnn : (2 / 3 : ℝ≥0) + (3 : ℝ≥0)⁻¹ = 1 := by norm_num
    have hcoe := congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) hnn
    simpa [ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0)] using hcoe
  have hsub : 1 < (5 / 4 : ℝ≥0∞)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin,
      ENNReal.inv_div (Or.inl (by finiteness)) (Or.inl (by norm_num))]
    have hnn : (1 : ℝ≥0) < (4 / 5 : ℝ≥0) + (3 : ℝ≥0)⁻¹ := by norm_num
    have hcoe : ((1 : ℝ≥0) : ℝ≥0∞) < (((4 / 5 : ℝ≥0) + (3 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_lt_coe.mpr hnn
    simpa [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0)] using hcoe
  obtain ⟨S, hS⟩ := exists_sobolevEmbeddingL_of_isLipschitzDomain (EuclideanSpace ℝ (Fin 2))
    (by finiteness : (3 / 2 : ℝ≥0∞) ≠ ∞) hexp hlip hb
  obtain ⟨K, hKcpt, hK⟩ := exists_isCompactOperator_of_isLipschitzDomain (EuclideanSpace ℝ (Fin 2))
    (by finiteness : (5 / 4 : ℝ≥0∞) ≠ ∞) hsub hlip hb
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj 0
  have hℓ_bv : MemBV volume B (ℓ : EuclideanSpace ℝ (Fin 3) → ℝ) := by
    refine memBV_iff.mpr ⟨?_, ?_⟩
    · exact (ℓ.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).mono_set
        Metric.ball_subset_closedBall
    · rw [ℓ.lipschitzWith.locallyLipschitz.locallyLipschitzOn
        |>.totalVariationOn_eq_setLIntegral_enorm_fderiv (μ := volume) (Ω := B)]
      have hconst : (∫⁻ x in (B : Set (EuclideanSpace ℝ (Fin 3))),
          ‖fderiv ℝ (ℓ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ₑ) =
          ‖ℓ‖ₑ * volume (B : Set (EuclideanSpace ℝ (Fin 3))) := by
        simp [ContinuousLinearMap.fderiv, lintegral_const]
      rw [hconst]
      exact ENNReal.mul_lt_top (by finiteness) hb.measure_lt_top
  let u : BV volume B := BV.ofFunction ℓ hℓ_bv
  have hu_ae : (u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (B : Set _)] ℓ :=
    BV.coeFn_ofFunction ℓ hℓ_bv
  let xPos : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  let xNeg : EuclideanSpace ℝ (Fin 3) := (-1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hxPos : xPos ∈ (B : Set (EuclideanSpace ℝ (Fin 3))) := by
    simp [B, xPos, norm_smul]
    norm_num
  have hxNeg : xNeg ∈ (B : Set (EuclideanSpace ℝ (Fin 3))) := by
    simp [B, xNeg, norm_smul]
    norm_num
  have hnot_const : ¬ ∃ c : ℝ,
      (u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (B : Set _)] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have hℓ_const : (ℓ : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (B : Set _)] fun _ ↦ c := hu_ae.symm.trans hc
    have heq : EqOn (ℓ : EuclideanSpace ℝ (Fin 3) → ℝ) (fun _ ↦ c) (B : Set _) :=
      Measure.eqOn_of_ae_eq hℓ_const ℓ.continuous.continuousOn continuousOn_const
        (B.isOpen.interior_eq.symm ▸ subset_closure)
    have h1 : ℓ xPos = 1 / 2 := by simp [ℓ, xPos]
    have h2 : ℓ xNeg = -1 / 2 := by simp [ℓ, xNeg]
    linarith [heq hxPos, heq hxNeg]
  have hvar_pos : 0 < totalVariationOn volume B (u : EuclideanSpace ℝ (Fin 3) → ℝ) :=
    pos_iff_ne_zero.mpr fun h0 ↦ hnot_const
      ((totalVariationOn_eq_zero_iff_ae_eq_const_of_isLipschitzDomain
        (EuclideanSpace ℝ (Fin 2)) hlip hb hconn u).mp h0)
  have hu_not_zero : ¬ ((u : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (B : Set _)] (0 : EuclideanSpace ℝ (Fin 3) → ℝ)) := fun h0 ↦
    hnot_const ⟨0, h0⟩
  have hSu : S u ≠ 0 := by
    intro h0
    apply hu_not_zero
    exact (hS u).symm.trans (h0 ▸ Lp.coeFn_zero ℝ (3 / 2) _)
  have hKu : K u ≠ 0 := by
    intro h0
    apply hu_not_zero
    exact (hK u).symm.trans (h0 ▸ Lp.coeFn_zero ℝ (5 / 4) _)
  exact ⟨S, K, u, hKcpt, hS, hK, hvar_pos, hSu, hKu⟩

end Benchmark

end TauCeti.BV

end
