module

public import PaperLib.InformationTheory.Renyi.DataProcessing
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Filtration Limits and Product Tensorization of Hellinger Affinity

This module develops measure-theoretic convergence and product-Gaussian closed forms for the
Hellinger affinity `InformationTheory.ehellingerAffinity`:

1. **Pullback invariance and filtration convergence
   (`PaperLib.InformationTheory.ehellingerAffinity_trim_eq_map`,
   `PaperLib.InformationTheory.tendsto_ehellingerAffinity_trim`)**: restricting two finite measures
   `P, Q` on `(Ω, m₀)` to the pullback `σ`-algebra `MeasurableSpace.comap g mY` recovers the
   pushforward affinity `ehellingerAffinity (P.map g) (Q.map g)`; along any increasing filtration
   `ℱ : Filtration ℕ m₀` generating `m₀` (`⨆ n, ℱ n = m₀`), the trimmed affinities converge to
   `ehellingerAffinity P Q` via Lévy's upward martingale convergence theorem.
2. **Univariate and finite-product Gaussian Hellinger affinities
   (`PaperLib.InformationTheory.ehellingerAffinity_gaussianReal`,
   `PaperLib.InformationTheory.ehellingerAffinity_pi`,
   `PaperLib.InformationTheory.ehellingerAffinity_pi_gaussianReal`)**: closed-form exponential
   formulas for equal-variance univariate Gaussians (`v ≠ 0`), finite-product multiplicativity over
   arbitrary `Fintype` index sets, Dirac product invariance, and explicit finite-product Gaussian
   affinities, together with zero-variance boundary sharpness and nontrivial binary filtration
   witnesses.

## Main results

* `PaperLib.InformationTheory.ehellingerAffinity_trim_eq_map`
* `PaperLib.InformationTheory.tendsto_ehellingerAffinity_trim`
* `PaperLib.InformationTheory.ehellingerAffinity_gaussianReal`
* `PaperLib.InformationTheory.ehellingerAffinity_prod_dirac_left`
* `PaperLib.InformationTheory.ehellingerAffinity_pi`
* `PaperLib.InformationTheory.ehellingerAffinity_pi_gaussianReal`
* `PaperLib.InformationTheory.ehellingerAffinity_gaussianReal_zero_var_ne`
* `PaperLib.InformationTheory.exists_filtration_ehellingerAffinity_strict_and_tendsto`

## References

* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. (2) **49** (1948),
  214–224. DOI: `10.2307/1969123`.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer,
  1996. DOI: `10.1007/978-1-4757-2545-2`.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2008.
  DOI: `10.1007/b13794`.
* Alexis Derumigny, Johannes Schmidt-Hieber, *Lower bounds for the trade-off between bias and
  mean absolute deviation*, arXiv:2303.11706 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### Pullback invariance and filtration convergence of Hellinger affinity -/

section FiltrationConvergence

private lemma trim_add_measure {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (P Q : @Measure Ω m₀) : (P + Q).trim hm = P.trim hm + Q.trim hm := by
  refine @Measure.ext Ω m _ _ fun s hs ↦ ?_
  rw [trim_measurableSet_eq hm hs, add_apply, add_apply,
    trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs]

private lemma ehellingerAffinity_map_measurableEquiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ehellingerAffinity (μ.map e) (ν.map e) = ehellingerAffinity μ ν := by
  refine le_antisymm ?_ ?_
  · have h1 := hellingerIntegral_le_map (μ := μ.map e) (ν := ν.map e) (g := e.symm)
      (α := 1 / 2) (by norm_num) (by norm_num) e.symm.measurable
    simpa [ehellingerAffinity_def, Measure.map_map e.symm.measurable e.measurable] using h1
  · rw [ehellingerAffinity_def, ehellingerAffinity_def]
    exact hellingerIntegral_le_map (μ := μ) (ν := ν) (g := e) (α := 1 / 2)
      (by norm_num) (by norm_num) e.measurable

private lemma rnDeriv_comap_eq_map_comp {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {g : Ω → Y} (hg : Measurable g)
    (h_surj : ∀ s : Set Ω, MeasurableSet s → ∃ t : Set Y, MeasurableSet t ∧ g ⁻¹' t = s)
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.rnDeriv (μ + ν) =ᵐ[μ + ν] fun x ↦ (μ.map g).rnDeriv (μ.map g + ν.map g) (g x) := by
  let φ : Y → ℝ≥0∞ := (μ.map g).rnDeriv (μ.map g + ν.map g)
  have hφ_meas : Measurable φ := Measure.measurable_rnDeriv _ _
  have hμ_map_ac : μ.map g ≪ μ.map g + ν.map g := Measure.AbsolutelyContinuous.rfl.add_right _
  have hwd : (μ + ν).withDensity (φ ∘ g) = μ := by
    refine Measure.ext fun s hs ↦ ?_
    obtain ⟨t, ht, rfl⟩ := h_surj s hs
    rw [withDensity_apply _ (ht.preimage hg), ← lintegral_indicator (ht.preimage hg)]
    have hind : (g ⁻¹' t).indicator (φ ∘ g) = fun x ↦ t.indicator φ (g x) := by
      ext x; by_cases hx : g x ∈ t <;> simp [hx]
    rw [hind, ← lintegral_map (hφ_meas.indicator ht) hg, Measure.map_add μ ν hg,
      lintegral_indicator ht, ← withDensity_apply _ ht,
      Measure.withDensity_rnDeriv_eq (μ.map g) (μ.map g + ν.map g) hμ_map_ac,
      Measure.map_apply hg ht]
  have hrn := Measure.rnDeriv_withDensity (μ + ν) (hφ_meas.comp hg)
  rwa [hwd] at hrn

private lemma ehellingerAffinity_comap_eq_map {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {g : Ω → Y} (hg : Measurable g)
    (h_surj : ∀ s : Set Ω, MeasurableSet s → ∃ t : Set Y, MeasurableSet t ∧ g ⁻¹' t = s)
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ehellingerAffinity μ ν = ehellingerAffinity (μ.map g) (ν.map g) := by
  have hν_ac : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hν_map_ac : ν.map g ≪ μ.map g + ν.map g := Measure.AbsolutelyContinuous.rfl.add_right' _
  have hrn_μ := rnDeriv_comap_eq_map_comp hg h_surj μ ν
  have hrn_ν : ν.rnDeriv (μ + ν) =ᵐ[μ + ν]
      fun x ↦ (ν.map g).rnDeriv (μ.map g + ν.map g) (g x) := by
    simpa only [add_comm] using rnDeriv_comap_eq_map_comp hg h_surj ν μ
  let φμ : Y → ℝ≥0∞ := (μ.map g).rnDeriv (μ.map g + ν.map g)
  let φν : Y → ℝ≥0∞ := (ν.map g).rnDeriv (μ.map g + ν.map g)
  have hφ_meas : Measurable (fun y ↦ φμ y ^ (1 / 2 : ℝ) * φν y ^ (1 / 2 : ℝ)) :=
    ((Measure.measurable_rnDeriv _ _).pow_const _).mul
      ((Measure.measurable_rnDeriv _ _).pow_const _)
  rw [ehellingerAffinity_def, ehellingerAffinity_def,
    hellingerIntegral_eq_lintegral_rnDeriv_mul hν_ac (by norm_num) (by norm_num),
    hellingerIntegral_eq_lintegral_rnDeriv_mul hν_map_ac (by norm_num) (by norm_num),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
  have hcongr :
      ∫⁻ x, μ.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ) * ν.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ) ∂(μ + ν) =
        ∫⁻ x, φμ (g x) ^ (1 / 2 : ℝ) * φν (g x) ^ (1 / 2 : ℝ) ∂(μ + ν) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrn_μ, hrn_ν] with x hxμ hxν
    rw [hxμ, hxν]
  rw [hcongr]
  have hmap_int :
      ∫⁻ x, φμ (g x) ^ (1 / 2 : ℝ) * φν (g x) ^ (1 / 2 : ℝ) ∂(μ + ν) =
        ∫⁻ y, φμ y ^ (1 / 2 : ℝ) * φν y ^ (1 / 2 : ℝ) ∂((μ + ν).map g) :=
    (lintegral_map hφ_meas hg).symm
  rw [hmap_int, Measure.map_add μ ν hg]

/-- **Pullback invariance of Hellinger affinity**: restricting two finite measures `P, Q` on
`(Ω, m₀)` to the pullback `σ`-algebra `MeasurableSpace.comap g mY` along a measurable map
`g : Ω → Y` preserves Hellinger affinity (`ehellingerAffinity (P.trim _) (Q.trim _) =
ehellingerAffinity (P.map g) (Q.map g)`). -/
theorem ehellingerAffinity_trim_eq_map {Ω Y : Type*} {m₀ : MeasurableSpace Ω}
    [mY : MeasurableSpace Y] {g : Ω → Y} (hg : Measurable g) (P Q : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    @ehellingerAffinity Ω (MeasurableSpace.comap g mY) (P.trim hg.comap_le)
        (Q.trim hg.comap_le) =
      ehellingerAffinity (P.map g) (Q.map g) := by
  have hmP : @IsFiniteMeasure Ω (MeasurableSpace.comap g mY) (P.trim hg.comap_le) :=
    isFiniteMeasure_trim hg.comap_le
  have hmQ : @IsFiniteMeasure Ω (MeasurableSpace.comap g mY) (Q.trim hg.comap_le) :=
    isFiniteMeasure_trim hg.comap_le
  have hg_m : @Measurable Ω Y (MeasurableSpace.comap g mY) mY g :=
    measurable_iff_comap_le.mpr le_rfl
  have h_surj : ∀ s : Set Ω, @MeasurableSet Ω (MeasurableSpace.comap g mY) s →
      ∃ t : Set Y, MeasurableSet t ∧ g ⁻¹' t = s := fun _ hs ↦ hs
  have hPmap : @Measure.map Ω Y (MeasurableSpace.comap g mY) mY g (P.trim hg.comap_le) =
      P.map g := map_trim_comap hg
  have hQmap : @Measure.map Ω Y (MeasurableSpace.comap g mY) mY g (Q.trim hg.comap_le) =
      Q.map g := map_trim_comap hg
  rw [@ehellingerAffinity_comap_eq_map Ω Y (MeasurableSpace.comap g mY) mY g hg_m h_surj
      (P.trim hg.comap_le) (Q.trim hg.comap_le) hmP hmQ,
    hPmap, hQmap]

/-- **Filtration martingale convergence of Hellinger affinity**: for finite measures `P, Q` on
`(Ω, m₀)` and an increasing filtration `ℱ : Filtration ℕ m₀` generating `m₀` (`⨆ n, ℱ n = m₀`),
the trimmed affinities `ehellingerAffinity (P.trim (ℱ.le n)) (Q.trim (ℱ.le n))` converge to
`ehellingerAffinity P Q`. -/
theorem tendsto_ehellingerAffinity_trim {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m₀) (hgen : ⨆ n, ℱ n = m₀) (P Q : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Tendsto
      (fun n ↦ @ehellingerAffinity Ω (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)))
      atTop (𝓝 (ehellingerAffinity P Q)) := by
  let ρ : Measure Ω := P + Q
  have hPρ : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQρ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  let p : Ω → ℝ := fun ω ↦ (P.rnDeriv ρ ω).toReal
  let q : Ω → ℝ := fun ω ↦ (Q.rnDeriv ρ ω).toReal
  have hp_sm : StronglyMeasurable[⨆ n, ℱ n] p := by
    rw [hgen]; exact (Measure.measurable_rnDeriv P ρ).ennreal_toReal.stronglyMeasurable
  have hq_sm : StronglyMeasurable[⨆ n, ℱ n] q := by
    rw [hgen]; exact (Measure.measurable_rnDeriv Q ρ).ennreal_toReal.stronglyMeasurable
  have hp_int : Integrable p ρ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q ρ := Measure.integrable_toReal_rnDeriv
  have hp_le_one : ∀ᵐ ω ∂ρ, p ω ≤ 1 := by
    have hP_le : P ≤ ρ := le_add_of_nonneg_right bot_le
    filter_upwards [Measure.rnDeriv_le_one_of_le hP_le] with ω hω
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hω)
  have hq_le_one : ∀ᵐ ω ∂ρ, q ω ≤ 1 := by
    have hQ_le : Q ≤ ρ := le_add_of_nonneg_left bot_le
    filter_upwards [Measure.rnDeriv_le_one_of_le hQ_le] with ω hω
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hω)
  have hp_nonneg : ∀ᵐ ω ∂ρ, 0 ≤ p ω := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  have hq_nonneg : ∀ᵐ ω ∂ρ, 0 ≤ q ω := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  have hp_ae : ∀ᵐ ω ∂ρ, Tendsto (fun n ↦ ρ[p | ℱ n] ω) atTop (𝓝 (p ω)) :=
    hp_int.tendsto_ae_condExp hp_sm
  have hq_ae : ∀ᵐ ω ∂ρ, Tendsto (fun n ↦ ρ[q | ℱ n] ω) atTop (𝓝 (q ω)) :=
    hq_int.tendsto_ae_condExp hq_sm
  have hpn_bounds : ∀ n, ∀ᵐ ω ∂ρ, 0 ≤ ρ[p | ℱ n] ω ∧ ρ[p | ℱ n] ω ≤ 1 := fun n ↦ by
    have h0 := condExp_nonneg (m := ℱ n) hp_nonneg
    have h1 : ρ[p | ℱ n] ≤ᵐ[ρ] ρ[fun _ ↦ (1 : ℝ) | ℱ n] :=
      condExp_mono hp_int (integrable_const 1) hp_le_one
    have hconst : ρ[fun _ : Ω ↦ (1 : ℝ) | ℱ n] = fun _ ↦ 1 := condExp_const (ℱ.le n) 1
    filter_upwards [h0, h1] with ω hω0 hω1
    rw [hconst] at hω1
    exact ⟨hω0, hω1⟩
  have hqn_bounds : ∀ n, ∀ᵐ ω ∂ρ, 0 ≤ ρ[q | ℱ n] ω ∧ ρ[q | ℱ n] ω ≤ 1 := fun n ↦ by
    have h0 := condExp_nonneg (m := ℱ n) hq_nonneg
    have h1 : ρ[q | ℱ n] ≤ᵐ[ρ] ρ[fun _ ↦ (1 : ℝ) | ℱ n] :=
      condExp_mono hq_int (integrable_const 1) hq_le_one
    have hconst : ρ[fun _ : Ω ↦ (1 : ℝ) | ℱ n] = fun _ ↦ 1 := condExp_const (ℱ.le n) 1
    filter_upwards [h0, h1] with ω hω0 hω1
    rw [hconst] at hω1
    exact ⟨hω0, hω1⟩
  have hterm_eq : ∀ n,
      (@ehellingerAffinity Ω (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n))).toReal =
        ∫ ω, Real.sqrt (ρ[p | ℱ n] ω * ρ[q | ℱ n] ω) ∂ρ := fun n ↦ by
    have hPn : @IsFiniteMeasure Ω (ℱ n) (P.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
    have hQn : @IsFiniteMeasure Ω (ℱ n) (Q.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
    have hρn : @IsFiniteMeasure Ω (ℱ n) (ρ.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
    have hP_rn := toReal_rnDeriv_trim (ℱ.le n) hPρ
    have hQ_rn := toReal_rnDeriv_trim (ℱ.le n) hQρ
    have h_aff := @ehellingerAffinity_eq_ofReal_hellingerAffinity Ω (ℱ n)
      (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)) hPn hQn
    have h_haff_nn : 0 ≤ @hellingerAffinity Ω (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)) :=
      @hellingerAffinity_nonneg Ω (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n))
    rw [h_aff, ENNReal.toReal_ofReal h_haff_nn,
      @hellingerAffinity_eq_integral_of_ac Ω (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n))
        hPn hQn (ρ.trim (ℱ.le n)) hρn.toSigmaFinite (hPρ.trim (ℱ.le n)) (hQρ.trim (ℱ.le n))]
    have h_sm_prod : StronglyMeasurable[ℱ n]
        (fun ω ↦ Real.sqrt (ρ[p | ℱ n] ω * ρ[q | ℱ n] ω)) :=
      ((stronglyMeasurable_condExp.mul
        stronglyMeasurable_condExp).measurable.sqrt).stronglyMeasurable
    have hcongr :
        (∫ x, Real.sqrt (((P.trim (ℱ.le n)).rnDeriv (ρ.trim (ℱ.le n)) x).toReal *
          ((Q.trim (ℱ.le n)).rnDeriv (ρ.trim (ℱ.le n)) x).toReal) ∂(ρ.trim (ℱ.le n))) =
          ∫ ω, Real.sqrt (ρ[p | ℱ n] ω * ρ[q | ℱ n] ω) ∂(ρ.trim (ℱ.le n)) := by
      refine integral_congr_ae ?_
      filter_upwards [hP_rn, hQ_rn] with ω hPω hQω
      rw [hPω, hQω]
    rw [hcongr, integral_trim (ℱ.le n) h_sm_prod]
  have hlim_eq : (ehellingerAffinity P Q).toReal = ∫ ω, Real.sqrt (p ω * q ω) ∂ρ := by
    rw [ehellingerAffinity_eq_ofReal_hellingerAffinity,
      ENNReal.toReal_ofReal (hellingerAffinity_nonneg P Q),
      hellingerAffinity_eq_integral_of_ac hPρ hQρ]
  have htend_real :
      Tendsto (fun n ↦ ∫ ω, Real.sqrt (ρ[p | ℱ n] ω * ρ[q | ℱ n] ω) ∂ρ)
        atTop (𝓝 (∫ ω, Real.sqrt (p ω * q ω) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun _ ↦ ((stronglyMeasurable_condExp.mono (ℱ.le _)).mul
        (stronglyMeasurable_condExp.mono (ℱ.le _))).measurable.sqrt.aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ ?_) ?_
    · filter_upwards [hpn_bounds n, hqn_bounds n] with ω ⟨_, hp1⟩ ⟨hq0, hq1⟩
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      exact (mul_le_mul hp1 hq1 hq0 zero_le_one).trans_eq (one_mul 1)
    · filter_upwards [hp_ae, hq_ae] with ω hpl hql
      exact (hpl.mul hql).sqrt
  have htend_toReal :
      Tendsto (fun n ↦ (@ehellingerAffinity Ω (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n))).toReal)
        atTop (𝓝 (ehellingerAffinity P Q).toReal) := by
    simpa only [hterm_eq, hlim_eq] using htend_real
  have haff_lim_fin : ehellingerAffinity P Q ≠ ∞ := by
    rw [ehellingerAffinity_eq_ofReal_hellingerAffinity]
    exact ENNReal.ofReal_ne_top
  have htend_ofReal := (ENNReal.continuous_ofReal.tendsto _).comp htend_toReal
  rw [ENNReal.ofReal_toReal haff_lim_fin] at htend_ofReal
  refine htend_ofReal.congr' ?_
  filter_upwards with n
  have hPn : @IsFiniteMeasure Ω (ℱ n) (P.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
  have hQn : @IsFiniteMeasure Ω (ℱ n) (Q.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
  have haff_fin : @ehellingerAffinity Ω (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)) ≠ ∞ := by
    rw [@ehellingerAffinity_eq_ofReal_hellingerAffinity Ω (ℱ n) _ _ hPn hQn]
    exact ENNReal.ofReal_ne_top
  simp only [Function.comp_apply, ENNReal.ofReal_toReal haff_fin]

end FiltrationConvergence

/-! ### Univariate Gaussian and finite-product Hellinger affinities -/

section GaussianAndProduct

/-- **Univariate Gaussian Hellinger affinity**: for `m₁, m₂ : ℝ` and `v : ℝ≥0` with `v ≠ 0`,
`ehellingerAffinity (gaussianReal m₁ v) (gaussianReal m₂ v) =
  ENNReal.ofReal (Real.exp (-((m₁ - m₂) ^ 2 / (8 * (v : ℝ)))))`. -/
theorem ehellingerAffinity_gaussianReal (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ehellingerAffinity (gaussianReal m₁ v) (gaussianReal m₂ v) =
      ENNReal.ofReal (Real.exp (-((m₁ - m₂) ^ 2 / (8 * (v : ℝ))))) := by
  have hac₁ : gaussianReal m₁ v ≪ volume := gaussianReal_absolutelyContinuous m₁ hv
  have hac₂ : gaussianReal m₂ v ≪ volume := gaussianReal_absolutelyContinuous m₂ hv
  rw [ehellingerAffinity_eq_ofReal_hellingerAffinity,
    hellingerAffinity_eq_integral_of_ac hac₁ hac₂]
  have hpt :
      (fun x ↦ Real.sqrt
        (((gaussianReal m₁ v).rnDeriv volume x).toReal *
          ((gaussianReal m₂ v).rnDeriv volume x).toReal)) =ᵐ[volume]
      fun x ↦ Real.exp (-((m₁ - m₂) ^ 2 / (8 * (v : ℝ)))) *
        gaussianPDFReal ((m₁ + m₂) / 2) v x := by
    filter_upwards [rnDeriv_gaussianReal m₁ v, rnDeriv_gaussianReal m₂ v] with x h1 h2
    rw [h1, h2, toReal_gaussianPDF, toReal_gaussianPDF]
    have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hcoeff_pos : 0 < (√(2 * π * v))⁻¹ := by positivity
    simp only [gaussianPDFReal_def]
    have hquad :
        -(x - m₁) ^ 2 / (2 * (v : ℝ)) + -(x - m₂) ^ 2 / (2 * (v : ℝ)) =
          (-((m₁ - m₂) ^ 2 / (8 * (v : ℝ))) + -((x - (m₁ + m₂) / 2) ^ 2 / (2 * (v : ℝ)))) +
            (-((m₁ - m₂) ^ 2 / (8 * (v : ℝ))) + -((x - (m₁ + m₂) / 2) ^ 2 / (2 * (v : ℝ)))) := by
      field_simp [hv'.ne']
      ring
    calc
      Real.sqrt
          (((√(2 * π * v))⁻¹ * Real.exp (-(x - m₁) ^ 2 / (2 * v))) *
            ((√(2 * π * v))⁻¹ * Real.exp (-(x - m₂) ^ 2 / (2 * v))))
          = Real.sqrt (((√(2 * π * v))⁻¹) ^ 2 *
              Real.exp (-(x - m₁) ^ 2 / (2 * v) + -(x - m₂) ^ 2 / (2 * v))) := by
            rw [mul_mul_mul_comm, ← sq, ← Real.exp_add]
      _ = (√(2 * π * v))⁻¹ *
            Real.exp (-((m₁ - m₂) ^ 2 / (8 * (v : ℝ))) +
              -((x - (m₁ + m₂) / 2) ^ 2 / (2 * (v : ℝ)))) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcoeff_pos.le, hquad,
              Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
      _ = Real.exp (-((m₁ - m₂) ^ 2 / (8 * (v : ℝ)))) *
            ((√(2 * π * v))⁻¹ * Real.exp (-(x - (m₁ + m₂) / 2) ^ 2 / (2 * v))) := by
            rw [Real.exp_add, mul_left_comm]
            congr 2; rw [neg_div]
  rw [integral_congr_ae hpt, integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]

/-- Zero-variance sharpness: at `v = 0` with distinct means `m₁ ≠ m₂`, the Gaussian measures are
Dirac point masses with vanishing Hellinger affinity `0`, unlike the `v ≠ 0` formula. -/
theorem ehellingerAffinity_gaussianReal_zero_var_ne {m₁ m₂ : ℝ} (hne : m₁ ≠ m₂) :
    ehellingerAffinity (gaussianReal m₁ 0) (gaussianReal m₂ 0) = 0 := by
  rw [gaussianReal_zero_var, gaussianReal_zero_var, ehellingerAffinity_def,
    hellingerIntegral_eq_zero_iff (by norm_num) (by norm_num)]
  exact ⟨{m₁}ᶜ, (measurableSet_singleton m₁).compl, by simp, by simp [hne.symm]⟩

/-- Dirac product invariance: adjoining a common deterministic Dirac factor leaves Hellinger
affinity unchanged. -/
theorem ehellingerAffinity_prod_dirac_left {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]
    (a : α) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ehellingerAffinity ((Measure.dirac a).prod μ) ((Measure.dirac a).prod ν) =
      ehellingerAffinity μ ν := by
  rw [ehellingerAffinity_def, hellingerIntegral_prod_of_le_one (by norm_num) (by norm_num),
    ← ehellingerAffinity_def, ← ehellingerAffinity_def, ehellingerAffinity_self,
    measure_univ, one_mul]

private lemma ehellingerAffinity_pi_fin (n : ℕ) {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (P Q : (i : Fin n) → Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    ehellingerAffinity (Measure.pi P) (Measure.pi Q) =
      ∏ i : Fin n, ehellingerAffinity (P i) (Q i) := by
  induction n with
  | zero =>
    have huniv : (Measure.pi P) = (Measure.pi Q) := by
      ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨f, hf⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun g ↦ by
          have : g = f := Subsingleton.elim g f
          rwa [this]
        rw [hs, measure_univ, measure_univ]
    rw [huniv, ehellingerAffinity_self, measure_univ, Fin.prod_univ_zero]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun i : Fin (n + 1) ↦ X i) 0
    have hmpP : MeasurePreserving e (Measure.pi P)
        ((P 0).prod (Measure.pi fun j : Fin n ↦ P (Fin.succAbove 0 j))) :=
      measurePreserving_piFinSuccAbove P 0
    have hmpQ : MeasurePreserving e (Measure.pi Q)
        ((Q 0).prod (Measure.pi fun j : Fin n ↦ Q (Fin.succAbove 0 j))) :=
      measurePreserving_piFinSuccAbove Q 0
    rw [← ehellingerAffinity_map_measurableEquiv e (Measure.pi P) (Measure.pi Q),
      hmpP.map_eq, hmpQ.map_eq, ehellingerAffinity_def,
      hellingerIntegral_prod_of_le_one (by norm_num) (by norm_num),
      ← ehellingerAffinity_def, ← ehellingerAffinity_def,
      ih (fun j ↦ P (Fin.succAbove 0 j)) (fun j ↦ Q (Fin.succAbove 0 j))]
    simp only [Fin.succAbove_zero, Fin.prod_univ_succ]
    rfl

/-- **Finite-product multiplicativity of Hellinger affinity**: for any finite index type `ι` and
families of probability measures `(P i)` and `(Q i)`,
`ehellingerAffinity (Measure.pi P) (Measure.pi Q) = ∏ i, ehellingerAffinity (P i) (Q i)`. -/
theorem ehellingerAffinity_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P Q : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    ehellingerAffinity (Measure.pi P) (Measure.pi Q) = ∏ i : ι, ehellingerAffinity (P i) (Q i) := by
  classical
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : (∀ j : Fin (Fintype.card ι), X (σ j)) ≃ᵐ (∀ i : ι, X i) :=
    MeasurableEquiv.piCongrLeft X σ
  have hmpP : MeasurePreserving e (Measure.pi fun j ↦ P (σ j)) (Measure.pi P) :=
    measurePreserving_piCongrLeft P σ
  have hmpQ : MeasurePreserving e (Measure.pi fun j ↦ Q (σ j)) (Measure.pi Q) :=
    measurePreserving_piCongrLeft Q σ
  rw [← hmpP.map_eq, ← hmpQ.map_eq, ehellingerAffinity_map_measurableEquiv e,
    ehellingerAffinity_pi_fin]
  exact Equiv.prod_comp σ (fun i ↦ ehellingerAffinity (P i) (Q i))

/-- **Product Gaussian Hellinger affinity**: for any finite index type `ι`, mean vectors
`m₁, m₂ : ι → ℝ`, and strictly positive variances `v : ι → ℝ≥0` (`∀ i, v i ≠ 0`),
`ehellingerAffinity (Measure.pi fun i ↦ gaussianReal (m₁ i) (v i))
  (Measure.pi fun i ↦ gaussianReal (m₂ i) (v i)) =
  ENNReal.ofReal (Real.exp (- ∑ i, (m₁ i - m₂ i) ^ 2 / (8 * (v i : ℝ))))`. -/
theorem ehellingerAffinity_pi_gaussianReal {ι : Type*} [Fintype ι] (m₁ m₂ : ι → ℝ)
    (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    ehellingerAffinity (Measure.pi fun i ↦ gaussianReal (m₁ i) (v i))
        (Measure.pi fun i ↦ gaussianReal (m₂ i) (v i)) =
      ENNReal.ofReal (Real.exp (- ∑ i : ι, (m₁ i - m₂ i) ^ 2 / (8 * (v i : ℝ)))) := by
  rw [ehellingerAffinity_pi]
  simp_rw [fun i ↦ ehellingerAffinity_gaussianReal (m₁ i) (m₂ i) (hv i),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
    ← Real.exp_sum, Finset.sum_neg_distrib]

end GaussianAndProduct

/-! ### Nontrivial filtration witness -/

section Witness

/-- Concrete nontrivial witness on `ℕ → Bool` (fair vs `3/4`-biased i.i.d. Bernoulli sequences):
the cylinder-trimmed Hellinger affinities decay as `((√3 + 1) / (2√2)) ^ n`, stay strictly
below `1` for all `n ≥ 1`, converge to `ehellingerAffinity P Q`, and satisfy
`ehellingerAffinity P Q = 0`. -/
theorem exists_filtration_ehellingerAffinity_strict_and_tendsto :
    ∃ (P Q : Measure (ℕ → Bool)) (ℱ : Filtration ℕ inferInstance),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      (⨆ n, ℱ n = (inferInstance : MeasurableSpace (ℕ → Bool))) ∧
      (∀ n : ℕ,
        @ehellingerAffinity (ℕ → Bool) (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)) =
          ENNReal.ofReal (((Real.sqrt 3 + 1) / (2 * Real.sqrt 2)) ^ n)) ∧
      (∀ n : ℕ, 1 ≤ n →
        @ehellingerAffinity (ℕ → Bool) (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)) < 1) ∧
      ehellingerAffinity P Q = 0 ∧
      Tendsto (fun n ↦ @ehellingerAffinity (ℕ → Bool) (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)))
        atTop (𝓝 (ehellingerAffinity P Q)) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let b0 : Measure Bool := bernoulliMeasure true false p
  let b1 : Measure Bool := bernoulliMeasure true false q
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ b0
  let Q : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ b1
  let proj (n : ℕ) (ω : ℕ → Bool) : Fin n → Bool := fun i ↦ ω i.val
  let ℱ : Filtration ℕ inferInstance :=
    { seq n := MeasurableSpace.comap (proj n) inferInstance
      mono' m n hmn := by
        let rest : (Fin n → Bool) → (Fin m → Bool) := fun x i ↦ x (Fin.castLE hmn i)
        have hrest : Measurable rest := measurable_of_countable _
        have hcomp : proj m = rest ∘ proj n := by ext ω i; rfl
        change MeasurableSpace.comap (proj m) inferInstance ≤
          MeasurableSpace.comap (proj n) inferInstance
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hrest.comap_le
      le' n := Measurable.comap_le (Measurable.of_eval fun i ↦ measurable_pi_apply i.val) }
  have hgen : ⨆ n, ℱ n = (inferInstance : MeasurableSpace (ℕ → Bool)) := by
    refine le_antisymm (iSup_le ℱ.le) ?_
    have hpi : (inferInstance : MeasurableSpace (ℕ → Bool)) = MeasurableSpace.generateFrom
        {s | ∃ i A, MeasurableSet A ∧ (fun ω : ℕ → Bool ↦ ω i) ⁻¹' A = s} :=
      MeasurableSpace.pi_eq_generateFrom_projections
    conv_lhs => rw [hpi]
    rw [MeasurableSpace.generateFrom_le_iff]
    rintro s ⟨i, A, -, rfl⟩
    have hmem : MeasurableSet[ℱ (i + 1)] ((fun ω : ℕ → Bool ↦ ω i) ⁻¹' A) := by
      refine ⟨{x : Fin (i + 1) → Bool | x ⟨i, Nat.lt_succ_self i⟩ ∈ A},
        MeasurableSet.of_discrete, ?_⟩
      ext ω; rfl
    exact le_iSup ℱ (i + 1) _ hmem
  let c : ℝ := (Real.sqrt 3 + 1) / (2 * Real.sqrt 2)
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hc_lt : c < 1 := by
    dsimp [c]
    rw [div_lt_one (by positivity)]
    have hsq3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hsq_lt : (Real.sqrt 3 + 1) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hb_aff : ehellingerAffinity b0 b1 = ENNReal.ofReal c := by
    have hb0t : b0 {true} = ENNReal.ofReal (1 / 2) := by
      rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
        ENNReal.ofReal_eq_coe_nnreal (by norm_num), ENNReal.coe_inj, ← NNReal.coe_inj]
      norm_num [p]
    have hb0f : b0 {false} = ENNReal.ofReal (1 / 2) := by
      rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
        ENNReal.ofReal_eq_coe_nnreal (by norm_num), ENNReal.coe_inj, ← NNReal.coe_inj]
      simp [p, unitInterval.symm]; norm_num
    have hb1t : b1 {true} = ENNReal.ofReal (3 / 4) := by
      rw [bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
        ENNReal.ofReal_eq_coe_nnreal (by norm_num), ENNReal.coe_inj, ← NNReal.coe_inj]
      norm_num [q]
    have hb1f : b1 {false} = ENNReal.ofReal (1 / 4) := by
      rw [bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl,
        ENNReal.ofReal_eq_coe_nnreal (by norm_num), ENNReal.coe_inj, ← NNReal.coe_inj]
      simp [q, unitInterval.symm]; norm_num
    rw [ehellingerAffinity_def, hellingerIntegral_fintype b0 (by norm_num) (by norm_num),
      Fintype.sum_bool, hb0t, hb0f, hb1t, hb1f]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12,
      ENNReal.ofReal_rpow_of_nonneg (x := 1 / 2) (by norm_num) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (x := 3 / 4) (by norm_num) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (x := 1 / 4) (by norm_num) (by norm_num),
      ← Real.sqrt_eq_rpow (1 / 2), ← Real.sqrt_eq_rpow (3 / 4), ← Real.sqrt_eq_rpow (1 / 4),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    congr 1
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
    have h_t : Real.sqrt (1 / 2 * (3 / 4)) = Real.sqrt 3 / (2 * Real.sqrt 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 3 / (2 * Real.sqrt 2))]
      congr 1
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      ring
    have h_f : Real.sqrt (1 / 2 * (1 / 4)) = 1 / (2 * Real.sqrt 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * Real.sqrt 2))]
      congr 1
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [h_t, h_f, ← add_div]
  have htrim_eq : ∀ n : ℕ,
      @ehellingerAffinity (ℕ → Bool) (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)) =
        ENNReal.ofReal (c ^ n) := fun n ↦ by
    have hproj_meas : Measurable (proj n) := by fun_prop
    have hPmap : P.map (proj n) = Measure.pi fun _ : Fin n ↦ b0 :=
      (Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin n ↦ i.val)
        Fin.val_injective).trans (Measure.infinitePi_eq_pi _)
    have hQmap : Q.map (proj n) = Measure.pi fun _ : Fin n ↦ b1 :=
      (Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin n ↦ i.val)
        Fin.val_injective).trans (Measure.infinitePi_eq_pi _)
    have htrim := ehellingerAffinity_trim_eq_map hproj_meas P Q
    change @ehellingerAffinity (ℕ → Bool) (MeasurableSpace.comap (proj n) inferInstance)
      (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)) = _
    rw [htrim, hPmap, hQmap, ehellingerAffinity_pi, hb_aff,
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ hc_nn), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hstrict : ∀ n : ℕ, 1 ≤ n →
      @ehellingerAffinity (ℕ → Bool) (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)) < 1 := by
    intro n hn
    rw [htrim_eq n, ENNReal.ofReal_lt_one]
    exact (pow_le_pow_of_le_one hc_nn hc_lt.le hn).trans_lt (by simpa using hc_lt)
  have htend_aff := tendsto_ehellingerAffinity_trim ℱ hgen P Q
  have htend_zero : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c ^ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_lt)
  have hzero : ehellingerAffinity P Q = 0 := by
    have ht' := htend_aff
    simp_rw [htrim_eq] at ht'
    exact (tendsto_nhds_unique ht' htend_zero)
  exact ⟨P, Q, ℱ, inferInstance, inferInstance, hgen, htrim_eq, hstrict, hzero, htend_aff⟩

end Witness

end PaperLib.InformationTheory
