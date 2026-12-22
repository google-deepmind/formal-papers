module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Probability.Ergodic.CondExpProjection

import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.Dynamics.Ergodic.RadonNikodym
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Mean Ergodic Convergence, Cesàro Decorrelation, and Singularity of Ergodic Measures

This module develops $L^1$ mean ergodic convergence on finite measure spaces, space-average
formulas for conditional expectation and Birkhoff time averages under ergodicity, the six-way
equivalence of spectral, $L^2$/$L^1$ mean-ergodic, Cesàro set-decorrelation, and positive-measure
orbit-intersection characterizations of ergodicity, mutual singularity of distinct ergodic
probability measures, and concrete separation witnesses on the two-point probability space `Bool`:

- $L^1$ mean ergodic theorem (`MeasureTheory.tendsto_eLpNorm_one_birkhoffAverage_sub_condExp`,
  `MeasureTheory.tendsto_integral_abs_birkhoffAverage_sub_condExp_of_integrable`) for arbitrary
  integrable observables $f \in L^1(\mu)$ on a finite measure space, extending the $L^2$ theorem via
  dense simple-function approximation in $L^1(\mu)$.
- Ergodic collapse of conditional expectation given `MeasurableSpace.invariants T` to the space
  average `⨍ x, f x ∂μ` (`Ergodic.condExp_invariants_ae_eq_average`,
  `Ergodic.condExp_invariants_ae_eq_integral`) together with $L^2$ and $L^1$ convergence of Birkhoff
  averages to `⨍ x, f x ∂μ` (`Ergodic.tendsto_eLpNorm_two_birkhoffAverage_sub_average`,
  `Ergodic.tendsto_integral_abs_birkhoffAverage_sub_average`).
- Six-way equivalence (`MeasureTheory.MeasurePreserving.ergodic_tfae`) and individual
  characterizations of ergodicity via $L^2$ Koopman fixed points
  (`MeasureTheory.MeasurePreserving.ergodic_iff_fixedSpace_ae_eq_const`), $L^2$ and $L^1$ mean
  ergodic convergence
  (`MeasureTheory.MeasurePreserving.ergodic_iff_tendsto_eLpNorm_two_birkhoffAverage_sub_average`,
  `MeasureTheory.MeasurePreserving.ergodic_iff_tendsto_integral_abs_birkhoffAverage_sub_average`),
  Cesàro set decorrelation
  (`MeasureTheory.MeasurePreserving.ergodic_iff_tendsto_cesaro_measureReal_inter`,
  `MeasureTheory.MeasurePreserving.ergodic_prob_iff_tendsto_cesaro_measureReal_inter`), and
  positive-measure orbit intersection
  (`MeasureTheory.MeasurePreserving.ergodic_iff_exists_measure_inter_ne_zero`,
  `MeasureTheory.MeasurePreserving.ergodic_iff_exists_pos_measure_inter_ne_zero`).
- Dichotomy $\mu = \nu$ or $\mu \perp \nu$ for ergodic probability measures of the same
  transformation (`Ergodic.eq_or_mutuallySingular`, `Ergodic.mutuallySingular_of_ne`).
- Two-point uniform probability measure (`MeasureTheory.uniformBoolMeasure`) and separation
  witnesses (`MeasureTheory.ergodic_not_uniformBoolMeasure`,
  `MeasureTheory.not_ergodic_id_uniformBoolMeasure`, `MeasureTheory.ergodic_id_dirac_bool`,
  `MeasureTheory.mutuallySingular_dirac_bool`,
  `MeasureTheory.exists_nontrivial_ergodic_and_not_ergodic`).

## Main declarations

- `MeasureTheory.tendsto_eLpNorm_one_birkhoffAverage_sub_condExp`,
  `MeasureTheory.tendsto_integral_abs_birkhoffAverage_sub_condExp_of_integrable`: $L^1$ mean ergodic
  theorem on finite measure spaces.
- `Ergodic.condExp_invariants_ae_eq_average`, `Ergodic.condExp_invariants_ae_eq_integral`,
  `Ergodic.tendsto_eLpNorm_two_birkhoffAverage_sub_average`,
  `Ergodic.tendsto_integral_abs_birkhoffAverage_sub_average`: conditional expectation and mean
  ergodic convergence to space averages under ergodicity.
- `MeasureTheory.MeasurePreserving.ergodic_iff_fixedSpace_ae_eq_const`,
  `MeasureTheory.MeasurePreserving.ergodic_iff_tendsto_cesaro_measureReal_inter`,
  `MeasureTheory.MeasurePreserving.ergodic_prob_iff_tendsto_cesaro_measureReal_inter`,
  `MeasureTheory.MeasurePreserving.ergodic_iff_exists_measure_inter_ne_zero`,
  `MeasureTheory.MeasurePreserving.ergodic_iff_exists_pos_measure_inter_ne_zero`,
  `MeasureTheory.MeasurePreserving.ergodic_tfae`: equivalent characterizations of ergodicity.
- `Ergodic.eq_or_mutuallySingular`, `Ergodic.mutuallySingular_of_ne`: mutual singularity of distinct
  ergodic probability measures.
- `MeasureTheory.uniformBoolMeasure`, `MeasureTheory.ergodic_not_uniformBoolMeasure`,
  `MeasureTheory.not_ergodic_id_uniformBoolMeasure`, `MeasureTheory.mutuallySingular_dirac_bool`,
  `MeasureTheory.exists_nontrivial_ergodic_and_not_ergodic`: nontrivial separation witnesses on
  `Bool`.

## Source correspondence

- module overview of mean ergodic convergence, Cesàro
  decorrelation, and mutual singularity of ergodic measures.
-:
  `MeasureTheory.tendsto_eLpNorm_one_birkhoffAverage_sub_condExp`,
  `MeasureTheory.tendsto_integral_abs_birkhoffAverage_sub_condExp_of_integrable`.
-:
  `Ergodic.condExp_invariants_ae_eq_average`,
  `Ergodic.condExp_invariants_ae_eq_integral`,
  `Ergodic.tendsto_eLpNorm_two_birkhoffAverage_sub_average`,
  `Ergodic.tendsto_integral_abs_birkhoffAverage_sub_average`.
-
  `MeasureTheory.MeasurePreserving.ergodic_iff_fixedSpace_ae_eq_const`,
  `MeasureTheory.MeasurePreserving.ergodic_iff_tendsto_eLpNorm_two_birkhoffAverage_sub_average`,
  `MeasureTheory.MeasurePreserving.ergodic_iff_tendsto_integral_abs_birkhoffAverage_sub_average`,
  `MeasureTheory.MeasurePreserving.ergodic_iff_tendsto_cesaro_measureReal_inter`,
  `MeasureTheory.MeasurePreserving.ergodic_prob_iff_tendsto_cesaro_measureReal_inter`,
  `MeasureTheory.MeasurePreserving.ergodic_iff_exists_measure_inter_ne_zero`,
  `MeasureTheory.MeasurePreserving.ergodic_iff_exists_pos_measure_inter_ne_zero`,
  `MeasureTheory.MeasurePreserving.ergodic_tfae`.
-:
  `Ergodic.eq_or_mutuallySingular`, `Ergodic.mutuallySingular_of_ne`.
-:
  `MeasureTheory.uniformBoolMeasure`, `MeasureTheory.uniformBoolMeasure_def`,
  `MeasureTheory.instIsProbabilityMeasureUniformBoolMeasure`,
  `MeasureTheory.uniformBoolMeasure_singleton`,
  `MeasureTheory.measureReal_uniformBoolMeasure_singleton`,
  `MeasureTheory.measurePreserving_not_uniformBoolMeasure`,
  `MeasureTheory.ergodic_not_uniformBoolMeasure`,
  `MeasureTheory.not_ergodic_id_uniformBoolMeasure`,
  `MeasureTheory.ergodic_id_dirac_bool`,
  `MeasureTheory.mutuallySingular_dirac_bool`,
  `MeasureTheory.exists_nontrivial_ergodic_and_not_ergodic`.

## References

* Jiyuan Tan, Jose Blanchet, Vasilis Syrgkanis, *Estimation of Treatment Effects in Extreme and
  Unobserved Data*, arXiv:2506.14051 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

section MeanErgodicL1

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

private lemma eLpNorm_one_birkhoffAverage_le (hT : MeasurePreserving T μ μ) {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) (n : ℕ) :
    eLpNorm (birkhoffAverage ℝ T g n) 1 μ ≤ eLpNorm g 1 μ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hsum_fn : birkhoffSum T g n = ∑ k ∈ Finset.range n, g ∘ T^[k] := by
      ext x
      simp [birkhoffSum]
    have hba_fn : birkhoffAverage ℝ T g n = (n : ℝ)⁻¹ • birkhoffSum T g n := rfl
    rw [hba_fn, eLpNorm_const_smul, hsum_fn]
    have hsum_le :
        eLpNorm (∑ k ∈ Finset.range n, g ∘ T^[k]) 1 μ ≤
          ∑ k ∈ Finset.range n, eLpNorm (g ∘ T^[k]) 1 μ :=
      eLpNorm_sum_le le_rfl
    have hterm :
        ∑ k ∈ Finset.range n, eLpNorm (g ∘ T^[k]) 1 μ = (n : ℝ≥0∞) * eLpNorm g 1 μ := by
      calc
        ∑ k ∈ Finset.range n, eLpNorm (g ∘ T^[k]) 1 μ
            = ∑ _k ∈ Finset.range n, eLpNorm g 1 μ := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              exact eLpNorm_comp_measurePreserving hg (hT.iterate k)
        _ = (n : ℝ≥0∞) * eLpNorm g 1 μ := by
              simp
    have hnorm : ‖(n : ℝ)⁻¹‖ₑ = (n : ℝ≥0∞)⁻¹ := by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [Real.eNorm_of_nonneg (inv_nonneg.mpr hn_pos.le),
        ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
    rw [hnorm]
    calc
      (n : ℝ≥0∞)⁻¹ * eLpNorm (∑ k ∈ Finset.range n, g ∘ T^[k]) 1 μ
          ≤ (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * eLpNorm g 1 μ) := by
            gcongr
            exact hsum_le.trans_eq hterm
      _ = eLpNorm g 1 μ := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn)
              (ENNReal.natCast_ne_top n), one_mul]

/-- **$L^1$ Mean Ergodic Theorem (seminorm form).** On a finite measure space $(X, \mu)$, for any
measure-preserving map $T : X \to X$ and any integrable observable $f \in L^1(\mu)$, the Birkhoff
time averages $A_n f$ converge in $L^1(\mu)$ seminorm to the conditional expectation
$\mu[f \mid \mathcal{I}_T]$ given the invariant $\sigma$-algebra of $T$. -/
theorem tendsto_eLpNorm_one_birkhoffAverage_sub_condExp [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto
      (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - μ[f | MeasurableSpace.invariants T]) 1 μ)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hf1 : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε4 : 0 < (ε / 2) / 2 := ENNReal.half_pos hε2.ne'
  obtain ⟨g, hfg_lt, _⟩ := hf1.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hε4.ne'
  have hg2 : MemLp (⇑g) 2 μ := g.memLp_of_isFiniteMeasure 2 μ
  have hg_int : Integrable (⇑g) μ := g.integrable_of_isFiniteMeasure
  have hg_tendsto :
      Tendsto
        (fun n ↦ eLpNorm (birkhoffAverage ℝ T (⇑g) n - μ[⇑g | MeasurableSpace.invariants T]) 1 μ)
        atTop (𝓝 0) :=
    TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm one_le_two
      (TauCeti.Probability.tendsto_eLpNorm_birkhoffAverage_sub_condExp T hT hg2 hg_int)
  have hfg_asm : AEStronglyMeasurable (f - ⇑g) μ :=
    hf.aestronglyMeasurable.sub hg_int.aestronglyMeasurable
  have hcond_sub :
      μ[f - ⇑g | MeasurableSpace.invariants T] =ᵐ[μ]
        μ[f | MeasurableSpace.invariants T] - μ[⇑g | MeasurableSpace.invariants T] :=
    condExp_sub hf hg_int (MeasurableSpace.invariants T)
  filter_upwards [hg_tendsto.eventually (gt_mem_nhds hε2)] with n hn
  have hdecomp :
      birkhoffAverage ℝ T f n - μ[f | MeasurableSpace.invariants T] =ᵐ[μ]
        birkhoffAverage ℝ T (f - ⇑g) n +
          (birkhoffAverage ℝ T (⇑g) n - μ[⇑g | MeasurableSpace.invariants T]) -
          μ[f - ⇑g | MeasurableSpace.invariants T] := by
    filter_upwards [hcond_sub] with x hx
    have hba_sub :
        birkhoffAverage ℝ T (f - ⇑g) n x =
          birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (⇑g) n x :=
      birkhoffAverage_sub_apply n x
    simp only [Pi.sub_apply, Pi.add_apply] at hx ⊢
    linarith
  rw [eLpNorm_congr_ae hdecomp]
  calc
    eLpNorm
        (birkhoffAverage ℝ T (f - ⇑g) n +
            (birkhoffAverage ℝ T (⇑g) n - μ[⇑g | MeasurableSpace.invariants T]) -
          μ[f - ⇑g | MeasurableSpace.invariants T]) 1 μ
        ≤ eLpNorm
            (birkhoffAverage ℝ T (f - ⇑g) n +
              (birkhoffAverage ℝ T (⇑g) n - μ[⇑g | MeasurableSpace.invariants T])) 1 μ +
          eLpNorm (μ[f - ⇑g | MeasurableSpace.invariants T]) 1 μ :=
          eLpNorm_sub_le le_rfl
    _ ≤ eLpNorm (birkhoffAverage ℝ T (f - ⇑g) n) 1 μ +
          eLpNorm (birkhoffAverage ℝ T (⇑g) n - μ[⇑g | MeasurableSpace.invariants T]) 1 μ +
          eLpNorm (μ[f - ⇑g | MeasurableSpace.invariants T]) 1 μ := by
          gcongr
          exact eLpNorm_add_le le_rfl
    _ ≤ eLpNorm (f - ⇑g) 1 μ +
          eLpNorm (birkhoffAverage ℝ T (⇑g) n - μ[⇑g | MeasurableSpace.invariants T]) 1 μ +
          eLpNorm (f - ⇑g) 1 μ := by
          gcongr
          · exact eLpNorm_one_birkhoffAverage_le hT hfg_asm n
          · exact eLpNorm_condExp_le_eLpNorm (f - ⇑g) le_rfl
    _ ≤ (ε / 2) / 2 + ε / 2 + (ε / 2) / 2 :=
          (ENNReal.add_lt_add
            (ENNReal.add_lt_add hfg_lt hn) hfg_lt).le
    _ = ε := by
          rw [add_right_comm, ENNReal.add_halves (ε / 2), ENNReal.add_halves ε]

/-- **$L^1$ Mean Ergodic Theorem (mean absolute deviation form).** On a finite measure space
$(X, \mu)$, for any measure-preserving map $T : X \to X$ and any integrable observable
$f \in L^1(\mu)$, the mean absolute deviation of the Birkhoff time averages $A_n f$ from the
conditional expectation $\mu[f \mid \mathcal{I}_T]$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_integral_abs_birkhoffAverage_sub_condExp_of_integrable [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto
      (fun n ↦ ∫ x, |birkhoffAverage ℝ T f n x - μ[f | MeasurableSpace.invariants T] x| ∂μ)
      atTop (𝓝 0) := by
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm le_rfl
      (tendsto_eLpNorm_one_birkhoffAverage_sub_condExp hT hf)

end MeanErgodicL1

section ErgodicCondExpAndMean

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- On a finite measure space, if $T$ is ergodic for $\mu$ and $f \in L^1(\mu)$, then the
conditional expectation $\mu[f \mid \mathcal{I}_T]$ given the invariant $\sigma$-algebra of $T$
is $\mu$-almost everywhere equal to the constant space average `⨍ x, f x ∂μ`. -/
theorem _root_.Ergodic.condExp_invariants_ae_eq_average [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {f : X → ℝ} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ ↦ ⨍ x, f x ∂μ := by
  have hm : Measurable[MeasurableSpace.invariants T] (μ[f | MeasurableSpace.invariants T]) :=
    stronglyMeasurable_condExp.measurable
  have hm_amb : Measurable (μ[f | MeasurableSpace.invariants T]) :=
    hm.mono (MeasurableSpace.invariants_le T) le_rfl
  have hinv : (μ[f | MeasurableSpace.invariants T]) ∘ T = μ[f | MeasurableSpace.invariants T] :=
    MeasurableSpace.comp_eq_of_measurable_invariants hm
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp hm_amb hinv
  have hint_eq : ∫ x, μ[f | MeasurableSpace.invariants T] x ∂μ = ∫ x, f x ∂μ := by
    simpa only [Measure.restrict_univ] using
      setIntegral_condExp (MeasurableSpace.invariants_le T) hf
        (@MeasurableSet.univ X (MeasurableSpace.invariants T))
  by_cases hμ : μ = 0
  · subst hμ
    change _ =ᶠ[ae (0 : Measure X)] _
    rw [ae_zero]
    exact eventually_bot
  · have hc_int : μ.real univ * c = ∫ x, f x ∂μ := by
      calc
        μ.real univ * c = ∫ _x, c ∂μ := by
          rw [integral_const, smul_eq_mul]
        _ = ∫ x, μ[f | MeasurableSpace.invariants T] x ∂μ := (integral_congr_ae hc).symm
        _ = ∫ x, f x ∂μ := hint_eq
    have huniv_ne : μ.real univ ≠ 0 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)).ne'
    have hc_avg : c = ⨍ x, f x ∂μ := by
      rw [average_eq, smul_eq_mul, ← hc_int, inv_mul_cancel_left₀ huniv_ne]
    simpa only [Function.const_def, hc_avg] using hc

/-- On an ergodic probability space $(X, \mu)$, the conditional expectation
$\mu[f \mid \mathcal{I}_T]$ of an integrable observable $f \in L^1(\mu)$ is $\mu$-almost everywhere
equal to the constant integral `∫ x, f x ∂μ`. -/
theorem _root_.Ergodic.condExp_invariants_ae_eq_integral [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {f : X → ℝ} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ ↦ ∫ x, f x ∂μ := by
  simpa only [average_eq_integral] using hT.condExp_invariants_ae_eq_average hf

/-- On a finite measure space, if $T$ is ergodic for $\mu$, the Birkhoff time averages of any
$f \in L^2(\mu)$ converge in $L^2(\mu)$ to the constant space average `⨍ x, f x ∂μ`. -/
theorem _root_.Ergodic.tendsto_eLpNorm_two_birkhoffAverage_sub_average [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {f : X → ℝ} (hf : MemLp f 2 μ) :
    Tendsto
      (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) 2 μ)
      atTop (𝓝 0) := by
  have hf_int : Integrable f μ := hf.integrable one_le_two
  have hL2 :=
    TauCeti.Probability.tendsto_eLpNorm_birkhoffAverage_sub_condExp T hT.toMeasurePreserving hf
      hf_int
  have hcond := hT.condExp_invariants_ae_eq_average hf_int
  refine hL2.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hcond] with x hx
  simp [hx]

/-- On a finite measure space, if $T$ is ergodic for $\mu$, the Birkhoff time averages of any
integrable $f \in L^1(\mu)$ converge in $L^1(\mu)$ (mean absolute deviation) to the constant space
average `⨍ y, f y ∂μ`. -/
theorem _root_.Ergodic.tendsto_integral_abs_birkhoffAverage_sub_average [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto
      (fun n ↦ ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ)
      atTop (𝓝 0) := by
  have hL1 := tendsto_integral_abs_birkhoffAverage_sub_condExp_of_integrable
    hT.toMeasurePreserving hf
  have hcond := hT.condExp_invariants_ae_eq_average hf
  refine hL1.congr fun n ↦ integral_congr_ae ?_
  filter_upwards [hcond] with x hx
  simp [hx]

end ErgodicCondExpAndMean

section ErgodicCharacterizations

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

private lemma fixedSpace_ae_eq_const_imp_ergodic [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (hfix : ∀ g ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT,
      ∃ c : ℝ, (g : X → ℝ) =ᵐ[μ] Function.const X c) :
    Ergodic T μ := by
  refine Ergodic.of_preimage_eq hT fun A hA hTA ↦ ?_
  have hLp : MemLp (A.indicator fun _ ↦ (1 : ℝ)) 2 μ :=
    memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ A))
  let g : Lp ℝ 2 μ := hLp.toLp (A.indicator fun _ ↦ (1 : ℝ))
  have hg_comp : (A.indicator fun _ ↦ (1 : ℝ)) ∘ T = A.indicator fun _ ↦ (1 : ℝ) := by
    ext x
    have hmem : T x ∈ A ↔ x ∈ A := by
      rw [← mem_preimage, hTA]
    by_cases hx : x ∈ A
    · rw [Function.comp_apply, indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
    · rw [Function.comp_apply, indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
  have hg_mem : g ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT := by
    rw [TauCeti.Probability.mem_fixedSpace_iff,
      TauCeti.Probability.compMeasurePreserving_eq_self_iff]
    exact (hT.quasiMeasurePreserving.ae_eq_comp hLp.coeFn_toLp).trans
      ((EventuallyEq.of_eq hg_comp).trans hLp.coeFn_toLp.symm)
  obtain ⟨c, hc⟩ := hfix g hg_mem
  have hind_c : (A.indicator fun _ ↦ (1 : ℝ)) =ᵐ[μ] Function.const X c :=
    hLp.coeFn_toLp.symm.trans hc
  by_cases hc0 : c = 0
  · refine eventuallyEmptyOrUniv_iff.mpr (Or.inr ?_)
    filter_upwards [hind_c] with x hx xa
    rw [indicator_of_mem xa, Function.const_apply, hc0] at hx
    exact one_ne_zero hx
  · refine eventuallyEmptyOrUniv_iff.mpr (Or.inl ?_)
    filter_upwards [hind_c] with x hx
    by_contra hxa
    rw [indicator_of_notMem hxa, Function.const_apply] at hx
    exact hc0 hx.symm

private lemma fixedSpace_ae_eq_const_imp_l2_ergodic [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (hfix : ∀ g ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT,
      ∃ c : ℝ, (g : X → ℝ) =ᵐ[μ] Function.const X c) :
    ∀ f : X → ℝ, MemLp f 2 μ →
      Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) 2 μ)
        atTop (𝓝 0) :=
  fun _ hf ↦
    (fixedSpace_ae_eq_const_imp_ergodic hT hfix).tendsto_eLpNorm_two_birkhoffAverage_sub_average hf

private lemma l2_ergodic_imp_l1_ergodic [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (hl2 : ∀ f : X → ℝ, MemLp f 2 μ →
      Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) 2 μ)
        atTop (𝓝 0)) :
    ∀ f : X → ℝ, Integrable f μ →
      Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ)
        atTop (𝓝 0) := by
  intro f hf
  suffices h1 :
      Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) 1 μ)
        atTop (𝓝 0) by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm le_rfl h1
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hf1 : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε4 : 0 < (ε / 2) / 2 := ENNReal.half_pos hε2.ne'
  obtain ⟨g, hfg_lt, _⟩ := hf1.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hε4.ne'
  have hg2 : MemLp (⇑g) 2 μ := g.memLp_of_isFiniteMeasure 2 μ
  have hg_int : Integrable (⇑g) μ := g.integrable_of_isFiniteMeasure
  have hg1 :
      Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T (⇑g) n - fun _ ↦ ⨍ x, g x ∂μ) 1 μ)
        atTop (𝓝 0) :=
    TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm one_le_two (hl2 (⇑g) hg2)
  have hfg_asm : AEStronglyMeasurable (f - ⇑g) μ :=
    hf.aestronglyMeasurable.sub hg_int.aestronglyMeasurable
  have havg_le : eLpNorm (fun _ : X ↦ (⨍ x, f x ∂μ) - ⨍ x, g x ∂μ) 1 μ ≤ eLpNorm (f - ⇑g) 1 μ := by
    by_cases hμ : μ = 0
    · subst hμ
      simp
    · rw [← average_sub hf hg_int]
      have hconst :
          eLpNorm (fun _ : X ↦ ⨍ x, (f - ⇑g) x ∂μ) 1 μ =
            ‖⨍ x, (f - ⇑g) x ∂μ‖ₑ * μ univ := by
        rw [eLpNorm_const _ one_ne_zero hμ, ENNReal.toReal_one, div_one, ENNReal.rpow_one]
      rw [hconst, average_eq, smul_eq_mul, eNorm_mul]
      have hinv : ‖(μ.real univ)⁻¹‖ₑ * μ univ = 1 := by
        have hpos : 0 < μ.real univ :=
          ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)
        rw [Real.eNorm_of_nonneg (inv_nonneg.mpr hpos.le),
          ENNReal.ofReal_inv_of_pos hpos, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ univ),
          ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)]
      calc
        ‖(μ.real univ)⁻¹‖ₑ * ‖∫ x, (f - ⇑g) x ∂μ‖ₑ * μ univ
            = (‖(μ.real univ)⁻¹‖ₑ * μ univ) * ‖∫ x, (f - ⇑g) x ∂μ‖ₑ := by ring
        _ = ‖∫ x, (f - ⇑g) x ∂μ‖ₑ := by rw [hinv, one_mul]
        _ ≤ ∫⁻ x, ‖(f - ⇑g) x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
        _ = eLpNorm (f - ⇑g) 1 μ := (eLpNorm_one_eq_lintegral_eNorm hfg_asm).symm
  filter_upwards [hg1.eventually (gt_mem_nhds hε2)] with n hn
  have hdecomp :
      (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) =
        birkhoffAverage ℝ T (f - ⇑g) n +
          (birkhoffAverage ℝ T (⇑g) n - fun _ ↦ ⨍ x, g x ∂μ) -
          fun _ ↦ (⨍ x, f x ∂μ) - ⨍ x, g x ∂μ := by
    ext x
    have hba_sub :
        birkhoffAverage ℝ T (f - ⇑g) n x =
          birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (⇑g) n x :=
      birkhoffAverage_sub_apply n x
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith
  rw [hdecomp]
  calc
    eLpNorm
        (birkhoffAverage ℝ T (f - ⇑g) n +
            (birkhoffAverage ℝ T (⇑g) n - fun _ ↦ ⨍ x, g x ∂μ) -
          fun _ ↦ (⨍ x, f x ∂μ) - ⨍ x, g x ∂μ) 1 μ
        ≤ eLpNorm
            (birkhoffAverage ℝ T (f - ⇑g) n +
              (birkhoffAverage ℝ T (⇑g) n - fun _ ↦ ⨍ x, g x ∂μ)) 1 μ +
          eLpNorm (fun _ : X ↦ (⨍ x, f x ∂μ) - ⨍ x, g x ∂μ) 1 μ :=
          eLpNorm_sub_le le_rfl
    _ ≤ eLpNorm (birkhoffAverage ℝ T (f - ⇑g) n) 1 μ +
          eLpNorm (birkhoffAverage ℝ T (⇑g) n - fun _ ↦ ⨍ x, g x ∂μ) 1 μ +
          eLpNorm (fun _ : X ↦ (⨍ x, f x ∂μ) - ⨍ x, g x ∂μ) 1 μ := by
          gcongr
          exact eLpNorm_add_le le_rfl
    _ ≤ eLpNorm (f - ⇑g) 1 μ +
          eLpNorm (birkhoffAverage ℝ T (⇑g) n - fun _ ↦ ⨍ x, g x ∂μ) 1 μ +
          eLpNorm (f - ⇑g) 1 μ := by
          gcongr
          exact eLpNorm_one_birkhoffAverage_le hT hfg_asm n
    _ ≤ (ε / 2) / 2 + ε / 2 + (ε / 2) / 2 :=
          (ENNReal.add_lt_add (ENNReal.add_lt_add hfg_lt hn) hfg_lt).le
    _ = ε := by
          rw [add_right_comm, ENNReal.add_halves (ε / 2), ENNReal.add_halves ε]

private lemma l1_ergodic_imp_cesaro_decorrelation [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (hl1 : ∀ f : X → ℝ, Integrable f μ →
      Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ)
        atTop (𝓝 0)) :
    ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ)
        atTop (𝓝 (μ.real A * μ.real B)) := by
  intro A B hA hB
  let f : X → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hf : Integrable f μ :=
    (integrable_indicator_iff hA).mpr (integrableOn_const (measure_ne_top μ A))
  have hf_comp : ∀ k : ℕ, Integrable (f ∘ T^[k]) μ := fun k ↦
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving (hT.iterate k))
  have hf_int : ∫ x, f x ∂μ = μ.real A := by
    simpa [f] using integral_indicator_const (1 : ℝ) hA
  have havg_mul : (⨍ y, f y ∂μ) * μ.real univ = μ.real A := by
    have hsmul := measure_smul_average μ f
    rw [smul_eq_mul, mul_comm, hf_int] at hsmul
    exact hsmul
  have hlim := (hl1 f hf).const_mul (μ.real univ)
  rw [mul_zero] at hlim
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hterm_int :
      ∫ x in B, birkhoffAverage ℝ T f n x ∂μ =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) := by
    have hba_pt : ∀ x, birkhoffAverage ℝ T f n x =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (f ∘ T^[k]) x := by
      intro x
      simp [birkhoffAverage, birkhoffSum]
    simp_rw [hba_pt]
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun k _ ↦ (hf_comp k).integrableOn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfk : f ∘ T^[k] = (T^[k] ⁻¹' A).indicator fun _ ↦ (1 : ℝ) := rfl
    have hmeas_k : MeasurableSet (T^[k] ⁻¹' A) := (hT.iterate k).measurable hA
    calc
      ∫ x in B, (f ∘ T^[k]) x ∂μ
          = ∫ x, B.indicator (f ∘ T^[k]) x ∂μ := (integral_indicator hB).symm
      _ = ∫ x, (T^[k] ⁻¹' A ∩ B).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
          rw [hfk]
          congr 1
          ext x
          by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ T^[k] ⁻¹' A <;>
            simp [hxB, hxA]
      _ = μ.real (T^[k] ⁻¹' A ∩ B) := by
          simpa using integral_indicator_const (1 : ℝ) (hmeas_k.inter hB)
  have hconst_int : ∫ _x in B, (⨍ y, f y ∂μ) ∂μ = (⨍ y, f y ∂μ) * μ.real B := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hba_int : Integrable (birkhoffAverage ℝ T f n) μ := by
    have hba_eq : birkhoffAverage ℝ T f n = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f ∘ T^[k] := by
      ext x
      simp [birkhoffAverage, birkhoffSum]
    rw [hba_eq]
    exact (integrable_finsetSum' _ fun k _ ↦ hf_comp k).smul _
  have hdiff_eq :
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ -
          μ.real A * μ.real B =
        μ.real univ * ∫ x in B, (birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ) ∂μ := by
    rw [integral_sub hba_int.integrableOn (integrableOn_const (measure_ne_top μ B)),
      hterm_int, hconst_int, ← Finset.sum_mul]
    calc
      (n : ℝ)⁻¹ * ((∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B)) * μ.real univ) -
          μ.real A * μ.real B
          = μ.real univ * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B)) -
              ((⨍ y, f y ∂μ) * μ.real univ) * μ.real B := by
            rw [havg_mul]
            ring
      _ = μ.real univ *
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) -
              (⨍ y, f y ∂μ) * μ.real B) := by ring
  have hbound :
      dist ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ)
          (μ.real A * μ.real B) ≤
        μ.real univ * ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ := by
    rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_nonneg measureReal_nonneg]
    gcongr
    calc
      |∫ x in B, (birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ) ∂μ|
          ≤ ∫ x in B, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm fun x ↦ birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ
      _ ≤ ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ := by
            refine setIntegral_le_integral (hba_int.sub (integrable_const _)).abs ?_
            exact Eventually.of_forall fun x ↦ abs_nonneg _
  have hN_spec := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg measureReal_nonneg (integral_nonneg fun _ ↦ abs_nonneg _))] at hN_spec
  exact hbound.trans_lt hN_spec

private lemma cesaro_decorrelation_imp_exists_inter_ne_zero [IsFiniteMeasure μ]
    (hces : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ)
        atTop (𝓝 (μ.real A * μ.real B))) :
    ∀ A B : Set X, MeasurableSet A → MeasurableSet B → μ A ≠ 0 → μ B ≠ 0 →
      ∃ n : ℕ, μ (T^[n] ⁻¹' A ∩ B) ≠ 0 := by
  intro A B hA hB hμA hμB
  by_contra hnone
  push Not at hnone
  have hzero :
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ) =
        fun _ ↦ (0 : ℝ) := by
    ext n
    have hsum0 : ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [measureReal_def, hnone k]
    rw [hsum0, mul_zero]
  have hlim := hces A B hA hB
  rw [hzero] at hlim
  have hprod_eq : μ.real A * μ.real B = 0 :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  have hA_pos : 0 < μ.real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμA (measure_ne_top μ A)
  have hB_pos : 0 < μ.real B := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμB (measure_ne_top μ B)
  exact (mul_pos hA_pos hB_pos).ne' hprod_eq

private lemma exists_inter_ne_zero_imp_ergodic
    (hT : MeasurePreserving T μ μ)
    (hex : ∀ A B : Set X, MeasurableSet A → MeasurableSet B → μ A ≠ 0 → μ B ≠ 0 →
      ∃ n : ℕ, μ (T^[n] ⁻¹' A ∩ B) ≠ 0) :
    Ergodic T μ := by
  refine Ergodic.of_preimage_eq hT fun A hA hTA ↦ ?_
  by_contra hnot
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, not_or] at hnot
  have hiter : ∀ m : ℕ, T^[m] ⁻¹' A = A := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ, preimage_comp, ih, hTA]
  obtain ⟨n, hn⟩ := hex A Aᶜ hA hA.compl hnot.1 hnot.2
  rw [hiter n, inter_compl_self, measure_empty] at hn
  exact hn rfl

/-- On a finite measure space, a measure-preserving map $T$ is ergodic for $\mu$ if and only if
every observable in the $L^2(\mu)$ Koopman fixed subspace `TauCeti.Probability.fixedSpace` is
$\mu$-almost everywhere constant. -/
theorem MeasurePreserving.ergodic_iff_fixedSpace_ae_eq_const [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ g ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT,
        ∃ c : ℝ, (g : X → ℝ) =ᵐ[μ] Function.const X c := by
  refine ⟨fun h_erg g hg ↦ ?_, fixedSpace_ae_eq_const_imp_ergodic hT⟩
  rw [TauCeti.Probability.mem_fixedSpace_iff,
    TauCeti.Probability.compMeasurePreserving_eq_self_iff] at hg
  exact h_erg.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable g) hg

/-- **Six-way equivalence of ergodicity characterizations on a finite measure space.** For a
$\mu$-preserving map $T : X \to X$ on a finite measure space $(X, \mu)$, the following are
equivalent:
1. `Ergodic T μ`;
2. every element of the $L^2(\mu)$ Koopman fixed space is $\mu$-almost everywhere constant;
3. for every $f \in L^2(\mu)$, $A_n f$ converges in $L^2(\mu)$ to `⨍ x, f x ∂μ`;
4. for every $f \in L^1(\mu)$, $A_n f$ converges in $L^1(\mu)$ (mean absolute deviation) to
   `⨍ y, f y ∂μ`;
5. *(Cesàro set decorrelation)* for all measurable sets $A, B$,
   $\frac{1}{n}\sum_{k=0}^{n-1} \mu_{\mathbb{R}}(T^{-k}(A) \cap B)\,\mu_{\mathbb{R}}(X)$
   converges to $\mu_{\mathbb{R}}(A)\,\mu_{\mathbb{R}}(B)$;
6. *(Positive-measure orbit intersection)* for all measurable sets $A, B$ with $\mu(A) \ne 0$ and
   $\mu(B) \ne 0$, there exists $n \in \mathbb{N}$ such that $\mu(T^{-n}(A) \cap B) \ne 0$. -/
theorem MeasurePreserving.ergodic_tfae [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    List.TFAE
      [ Ergodic T μ,
        ∀ g ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT,
          ∃ c : ℝ, (g : X → ℝ) =ᵐ[μ] Function.const X c,
        ∀ f : X → ℝ, MemLp f 2 μ →
          Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) 2 μ)
            atTop (𝓝 0),
        ∀ f : X → ℝ, Integrable f μ →
          Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ)
            atTop (𝓝 0),
        ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
          Tendsto
            (fun n : ℕ ↦
              (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ)
            atTop (𝓝 (μ.real A * μ.real B)),
        ∀ A B : Set X, MeasurableSet A → MeasurableSet B → μ A ≠ 0 → μ B ≠ 0 →
          ∃ n : ℕ, μ (T^[n] ⁻¹' A ∩ B) ≠ 0 ] := by
  tfae_have 1 → 2 := hT.ergodic_iff_fixedSpace_ae_eq_const.mp
  tfae_have 2 → 3 := fixedSpace_ae_eq_const_imp_l2_ergodic hT
  tfae_have 3 → 4 := l2_ergodic_imp_l1_ergodic hT
  tfae_have 4 → 5 := l1_ergodic_imp_cesaro_decorrelation hT
  tfae_have 5 → 6 := cesaro_decorrelation_imp_exists_inter_ne_zero
  tfae_have 6 → 1 := exists_inter_ne_zero_imp_ergodic hT
  tfae_finish

/-- On a finite measure space, a measure-preserving map $T$ is ergodic for $\mu$ if and only if the
Birkhoff averages of every $f \in L^2(\mu)$ converge in $L^2(\mu)$ to the space average
`⨍ x, f x ∂μ`. -/
theorem MeasurePreserving.ergodic_iff_tendsto_eLpNorm_two_birkhoffAverage_sub_average
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ f : X → ℝ, MemLp f 2 μ →
        Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T f n - fun _ ↦ ⨍ x, f x ∂μ) 2 μ)
          atTop (𝓝 0) :=
  hT.ergodic_tfae.out 1 3

/-- On a finite measure space, a measure-preserving map $T$ is ergodic for $\mu$ if and only if the
Birkhoff averages of every integrable $f \in L^1(\mu)$ converge in $L^1(\mu)$ to the space average
`⨍ y, f y ∂μ`. -/
theorem MeasurePreserving.ergodic_iff_tendsto_integral_abs_birkhoffAverage_sub_average
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ f : X → ℝ, Integrable f μ →
        Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ T f n x - ⨍ y, f y ∂μ| ∂μ)
          atTop (𝓝 0) :=
  hT.ergodic_tfae.out 1 4

/-- **Cesàro set-decorrelation characterization of ergodicity on a finite measure space.** A
$\mu$-preserving map $T$ is ergodic for $\mu$ if and only if the Cesàro averages
$\frac{1}{n}\sum_{k=0}^{n-1} \mu_{\mathbb{R}}(T^{-k}(A) \cap B)\,\mu_{\mathbb{R}}(X)$ converge to
$\mu_{\mathbb{R}}(A)\,\mu_{\mathbb{R}}(B)$ for all measurable sets $A, B$. -/
theorem MeasurePreserving.ergodic_iff_tendsto_cesaro_measureReal_inter [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
        Tendsto
          (fun n : ℕ ↦
            (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B) * μ.real univ)
          atTop (𝓝 (μ.real A * μ.real B)) :=
  hT.ergodic_tfae.out 1 5

/-- **Cesàro set-decorrelation characterization of ergodicity on a probability space.** On a
probability space $(X, \mu)$, a $\mu$-preserving map $T$ is ergodic for $\mu$ if and only if
$\frac{1}{n}\sum_{k=0}^{n-1} \mu_{\mathbb{R}}(T^{-k}(A) \cap B)$ converges to
$\mu_{\mathbb{R}}(A)\,\mu_{\mathbb{R}}(B)$ for all measurable sets $A, B$. -/
theorem MeasurePreserving.ergodic_prob_iff_tendsto_cesaro_measureReal_inter
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
        Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (T^[k] ⁻¹' A ∩ B))
          atTop (𝓝 (μ.real A * μ.real B)) := by
  simpa only [probReal_univ, mul_one] using hT.ergodic_iff_tendsto_cesaro_measureReal_inter

/-- **Positive-measure orbit-intersection characterization of ergodicity.** On a finite measure
space $(X, \mu)$, a $\mu$-preserving map $T$ is ergodic for $\mu$ if and only if every pair of
measurable sets $A, B$ of non-zero $\mu$-measure satisfies $\mu(T^{-n}(A) \cap B) \ne 0$ for at
least one $n \in \mathbb{N}$. -/
theorem MeasurePreserving.ergodic_iff_exists_measure_inter_ne_zero [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ A B : Set X, MeasurableSet A → MeasurableSet B → μ A ≠ 0 → μ B ≠ 0 →
        ∃ n : ℕ, μ (T^[n] ⁻¹' A ∩ B) ≠ 0 :=
  hT.ergodic_tfae.out 1 6

/-- **Strictly positive-step orbit-intersection characterization of ergodicity.** On a finite
measure space $(X, \mu)$, a $\mu$-preserving map $T$ is ergodic for $\mu$ if and only if every pair
of measurable sets $A, B$ of non-zero $\mu$-measure satisfies $\mu(T^{-n}(A) \cap B) \ne 0$ for at
least one integer $n \ge 1$. -/
theorem MeasurePreserving.ergodic_iff_exists_pos_measure_inter_ne_zero [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ A B : Set X, MeasurableSet A → MeasurableSet B → μ A ≠ 0 → μ B ≠ 0 →
        ∃ n : ℕ, 1 ≤ n ∧ μ (T^[n] ⁻¹' A ∩ B) ≠ 0 := by
  rw [hT.ergodic_iff_exists_measure_inter_ne_zero]
  refine ⟨fun hex A B hA hB hμA hμB ↦ ?_, fun hex A B hA hB hμA hμB ↦ ?_⟩
  · have hμTA : μ (T ⁻¹' A) ≠ 0 := by
      rwa [hT.measure_preimage hA.nullMeasurableSet]
    obtain ⟨n, hn⟩ := hex (T ⁻¹' A) B (hT.measurable hA) hB hμTA hμB
    refine ⟨n + 1, Nat.le_add_left 1 n, ?_⟩
    rwa [Function.iterate_succ', preimage_comp]
  · obtain ⟨n, _, hn⟩ := hex A B hA hB hμA hμB
    exact ⟨n, hn⟩

end ErgodicCharacterizations

section ErgodicMutuallySingular

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {T : X → X}

/-- **Mutual singularity of distinct ergodic probability measures.** If $\mu$ and $\nu$ are
probability measures on $(X, \mathcal{B})$ that are both ergodic for the same transformation
$T : X \to X$, then either $\mu = \nu$ or $\mu$ and $\nu$ are mutually singular
($\mu \perp \nu$). -/
theorem _root_.Ergodic.eq_or_mutuallySingular [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Ergodic T μ) (hν : Ergodic T ν) :
    μ = ν ∨ μ ⟂ₘ ν := by
  have hle : ν.withDensity (μ.rnDeriv ν) ≤ μ := Measure.withDensity_rnDeriv_le μ ν
  have : IsFiniteMeasure (ν.withDensity (μ.rnDeriv ν)) := isFiniteMeasure_of_le μ hle
  have hmp_ac : MeasurePreserving T (ν.withDensity (μ.rnDeriv ν)) (ν.withDensity (μ.rnDeriv ν)) :=
    hμ.toMeasurePreserving.withDensity_rnDeriv hν.toMeasurePreserving
  obtain ⟨c, hc⟩ :=
    hν.eq_smul_of_absolutelyContinuous hmp_ac (withDensity_absolutelyContinuous ν _)
  rcases eq_or_ne c 0 with rfl | hc0
  · right
    rw [zero_smul] at hc
    have hsing : μ.singularPart ν = μ := by
      simpa only [hc, zero_add] using Measure.rnDeriv_add_singularPart μ ν
    rw [← hsing]
    exact μ.mutuallySingular_singularPart ν
  · left
    have hνμ : ν ≪ μ := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ ?_
      have hcs : (c • ν) s = 0 :=
        le_antisymm ((hc ▸ hle s).trans_eq hμs) zero_le
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hcs
      exact hcs.resolve_left hc0
    exact (hμ.eq_of_absolutelyContinuous hν.toMeasurePreserving hνμ).symm

/-- Two distinct probability measures $\mu \ne \nu$ that are both ergodic for the same
transformation $T : X \to X$ are mutually singular ($\mu \perp \nu$). -/
theorem _root_.Ergodic.mutuallySingular_of_ne [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Ergodic T μ) (hν : Ergodic T ν) (hne : μ ≠ ν) :
    μ ⟂ₘ ν :=
  (hμ.eq_or_mutuallySingular hν).resolve_left hne

end ErgodicMutuallySingular

section TwoPointWitnesses

/-- The uniform probability measure $\frac{1}{2}(\delta_{\mathrm{false}} + \delta_{\mathrm{true}})$
on the two-element discrete measurable space `Bool`. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

/-- Definitional expansion of `uniformBoolMeasure`. -/
lemma uniformBoolMeasure_def :
    uniformBoolMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) :=
  rfl

/-- `uniformBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureUniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure where
  measure_univ := by
    rw [uniformBoolMeasure_def, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top]

/-- Every singleton `{b}` in `Bool` has `uniformBoolMeasure` equal to `2⁻¹` in `ℝ≥0∞`. -/
@[simp, grind =]
lemma uniformBoolMeasure_singleton (b : Bool) :
    uniformBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [uniformBoolMeasure_def, smul_apply, add_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton b),
    Measure.dirac_apply' _ (MeasurableSet.singleton b)]
  cases b <;> simp

/-- Every singleton `{b}` in `Bool` has real-valued `uniformBoolMeasure.real` equal to `2⁻¹`. -/
@[simp, grind =]
lemma measureReal_uniformBoolMeasure_singleton (b : Bool) :
    uniformBoolMeasure.real {b} = 2⁻¹ := by
  simp [measureReal_def]

/-- Boolean negation `not : Bool → Bool` preserves `uniformBoolMeasure`. -/
theorem measurePreserving_not_uniformBoolMeasure :
    MeasurePreserving not uniformBoolMeasure uniformBoolMeasure := by
  refine ⟨measurable_of_countable not, ?_⟩
  ext s _
  rw [Measure.map_apply (measurable_of_countable not) MeasurableSet.of_discrete,
    uniformBoolMeasure_def, smul_apply, smul_apply, add_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  congr 1
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
    simp [indicator, mem_preimage, hf, ht, add_comm]

/-- Boolean negation `not : Bool → Bool` is ergodic with respect to `uniformBoolMeasure`. -/
theorem ergodic_not_uniformBoolMeasure :
    Ergodic not uniformBoolMeasure := by
  refine Ergodic.of_preimage_eq measurePreserving_not_uniformBoolMeasure fun s _ hs ↦ ?_
  by_cases hf : false ∈ s
  · have ht : true ∈ s := by
      have hpre : true ∈ not ⁻¹' s := by simpa using hf
      rwa [hs] at hpre
    refine eventuallyEmptyOrUniv_iff.mpr (Or.inl (Eventually.of_forall fun b ↦ ?_))
    cases b
    · exact hf
    · exact ht
  · have ht : true ∉ s := by
      intro ht
      have hpre : false ∈ not ⁻¹' s := by simpa using ht
      rw [hs] at hpre
      exact hf hpre
    refine eventuallyEmptyOrUniv_iff.mpr (Or.inr (Eventually.of_forall fun b ↦ ?_))
    cases b
    · exact hf
    · exact ht

/-- The identity map `id : Bool → Bool` is measure-preserving yet *not* ergodic with respect to
`uniformBoolMeasure`. -/
theorem not_ergodic_id_uniformBoolMeasure :
    ¬ Ergodic id uniformBoolMeasure := by
  intro herg
  have h01 :=
    herg.prob_eq_zero_or_one (MeasurableSet.singleton false).nullMeasurableSet EventuallyEqSet.rfl
  rw [uniformBoolMeasure_singleton] at h01
  rcases h01 with h0 | h1
  · exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) h0
  · have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 2 * 1 := congrArg (2 * ·) h1
    rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one] at h2
    norm_num at h2

/-- For each `b : Bool`, the identity map `id : Bool → Bool` is ergodic for the Dirac probability
measure `Measure.dirac b`. -/
theorem ergodic_id_dirac_bool (b : Bool) :
    Ergodic id (Measure.dirac b) := by
  refine Ergodic.of_preimage_eq (MeasurePreserving.id (Measure.dirac b)) fun s _ _ ↦ ?_
  by_cases hb : b ∈ s
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_dirac_iff MeasurableSet.of_discrete |>.mpr hb))
  · exact eventuallyEmptyOrUniv_iff.mpr
      (Or.inr (ae_dirac_iff MeasurableSet.of_discrete |>.mpr hb))

/-- The Dirac probability measures `Measure.dirac false` and `Measure.dirac true` on `Bool` are
distinct ergodic invariant measures for `id : Bool → Bool` and are mutually singular. -/
theorem mutuallySingular_dirac_bool :
    (Measure.dirac false : Measure Bool) ⟂ₘ Measure.dirac true := by
  refine (ergodic_id_dirac_bool false).mutuallySingular_of_ne (ergodic_id_dirac_bool true) ?_
  intro heq
  have hval := congrArg (fun m : Measure Bool ↦ m {false}) heq
  simp at hval

/-- Nontrivial separation witness: on the nontrivial measurable space `Bool` equipped with a
probability measure, there exist an ergodic map and a measure-preserving non-ergodic map. -/
theorem exists_nontrivial_ergodic_and_not_ergodic :
    ∃ (μ : Measure Bool) (T S : Bool → Bool),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧
        Ergodic T μ ∧ MeasurePreserving S μ μ ∧ ¬ Ergodic S μ :=
  ⟨uniformBoolMeasure, not, id, inferInstance, inferInstance,
    ergodic_not_uniformBoolMeasure, MeasurePreserving.id uniformBoolMeasure,
    not_ergodic_id_uniformBoolMeasure⟩

end TwoPointWitnesses

end MeasureTheory
