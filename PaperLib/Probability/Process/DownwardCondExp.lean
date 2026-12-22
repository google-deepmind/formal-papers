module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import TauCeti.Probability.Martingale.Convergence

/-!
# Downward Conditional Expectations and Total Variation Convergence

This module develops Banach-valued downward $L^p$, $L^2$, and $L^1$ conditional expectation
convergence along antitone sequences of sub-$\sigma$-algebras, collapse onto $\mu$-trivial
sub-$\sigma$-algebras, and downward convergence of restricted total variation distance.

## Main declarations

- `MeasureTheory.tendsto_eLpNorm_condExp_antitone`,
  `MeasureTheory.tendsto_eLpNorm_two_condExp_antitone`,
  `MeasureTheory.tendsto_eLpNorm_one_condExp_antitone`,
  `MeasureTheory.tendsto_integral_norm_condExp_antitone`,
  `MeasureTheory.tendsto_integral_abs_condExp_antitone`: Banach-valued and real-valued downward
  $L^p$, $L^2$, and $L^1$ convergence of `μ[f | 𝒢 n]` toward `μ[f | ⨅ k, 𝒢 k]`.
- `MeasureTheory.condExp_of_trivial_sigma_finite`, `MeasureTheory.condExp_of_trivial_sigma`,
  `MeasureTheory.tendsto_integral_abs_condExp_antitone_of_trivial_finite`,
  `MeasureTheory.tendsto_integral_abs_condExp_antitone_of_trivial`: collapse of conditional
  expectations onto $\mu$-trivial sub-$\sigma$-algebras and resulting downward $L^1$ convergence
  to the global mean.
- `MeasureTheory.tendsto_tvDist_trim_antitone`: downward convergence of restricted total variation
  distance `tvDist (P.trim (h𝒢_le n)) (Q.trim (h𝒢_le n))` toward
  `tvDist (P.trim (iInf_le_of_le 0 (h𝒢_le 0))) (Q.trim (iInf_le_of_le 0 (h𝒢_le 0)))`.

## References

* M. Karanasos, A. Paraskevopoulos, T. Magdalinos, A. Canepa, *A unified theory for ARMA models
  with varying coefficients: One solution fits all*, arXiv:2110.06168 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace MeasureTheory

section DownwardCondExp

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma condExp_finset_sum_indicator_smul {ι : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    (s : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ s, MeasurableSet (A i)) (v : ι → E)
    (m : MeasurableSpace Ω) :
    μ[∑ i ∈ s, fun ω ↦ ((A i).indicator (1 : Ω → ℝ) ω) • v i | m] =ᵐ[μ]
      ∑ i ∈ s, fun ω ↦ μ[(A i).indicator (1 : Ω → ℝ) | m] ω • v i := by
  let _ : MeasurableSpace Ω := m₀
  classical
  suffices h :
      Integrable (∑ i ∈ s, fun ω ↦ ((A i).indicator (1 : Ω → ℝ) ω) • v i) μ ∧
      μ[∑ i ∈ s, fun ω ↦ ((A i).indicator (1 : Ω → ℝ) ω) • v i | m] =ᵐ[μ]
        ∑ i ∈ s, fun ω ↦ μ[(A i).indicator (1 : Ω → ℝ) | m] ω • v i from h.2
  refine Finset.induction_on s (fun _ ↦ ⟨by simp, by simp⟩) (fun a s ha ih hAs ↦ ?_) hA
  have hint_a0 : Integrable ((A a).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hAs a (Finset.mem_insert_self a s))
  have hint_a : Integrable (fun ω ↦ ((A a).indicator (1 : Ω → ℝ) ω) • v a) μ :=
    hint_a0.smul_const (v a)
  obtain ⟨hint_s, hs_ce⟩ := ih fun i hi ↦ hAs i (Finset.mem_insert_of_mem hi)
  have ha_ce : μ[fun ω ↦ ((A a).indicator (1 : Ω → ℝ) ω) • v a | m] =ᵐ[μ]
      fun ω ↦ μ[(A a).indicator (1 : Ω → ℝ) | m] ω • v a :=
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v a)).comp_condExp_comm
      (m := m) hint_a0).symm
  simp only [Finset.sum_insert ha]
  refine ⟨hint_a.add hint_s, ?_⟩
  filter_upwards [condExp_add hint_a hint_s m, ha_ce, hs_ce] with ω hadd h1 h2
  simp only [Pi.add_apply] at hadd ⊢
  rw [hadd, h1, h2]

private lemma tendsto_eLpNorm_condExp_simpleFunc_antitone {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_anti : Antitone 𝒢)
    (h𝒢_le : ∀ n, 𝒢 n ≤ m₀) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp_top : p ≠ ∞)
    (g : @SimpleFunc Ω m₀ E) :
    Tendsto (fun n ↦ eLpNorm (μ[⇑g | 𝒢 n] - μ[⇑g | ⨅ k, 𝒢 k]) p μ)
      atTop (𝓝 0) := by
  let _ : MeasurableSpace Ω := m₀
  classical
  have hdecomp : (⇑g : Ω → E) = ∑ c ∈ g.range,
      fun ω ↦ ((g ⁻¹' {c}).indicator (1 : Ω → ℝ) ω) • c := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (g ω)]
    · simp
    · intro c _ hc
      have hnot : ω ∉ g ⁻¹' {c} := fun h ↦ hc (Set.mem_singleton_iff.mp h).symm
      simp [hnot]
    · intro hnot
      exact absurd (g.mem_range_self ω) hnot
  have hterm : ∀ c ∈ g.range, Tendsto (fun n ↦
      eLpNorm (fun ω ↦ (μ[(g ⁻¹' {c}).indicator (1 : Ω → ℝ) | 𝒢 n] ω -
        μ[(g ⁻¹' {c}).indicator (1 : Ω → ℝ) | ⨅ k, 𝒢 k] ω) • c) p μ)
      atTop (𝓝 0) := by
    intro c _
    have hmem : MemLp ((g ⁻¹' {c}).indicator (1 : Ω → ℝ)) p μ :=
      (memLp_const (1 : ℝ)).indicator (g.measurableSet_fiber c).nullMeasurableSet
    have hscalar := hmem.tendsto_eLpNorm_condExp_iInf h𝒢_anti (h𝒢_le 0) hp₁ hp_top
    have hlim := ENNReal.Tendsto.const_mul hscalar (Or.inr (eNorm_ne_top (x := ‖c‖)))
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hnorm_eq : eLpNorm (fun ω ↦ (μ[(g ⁻¹' {c}).indicator (1 : Ω → ℝ) | 𝒢 n] ω -
          μ[(g ⁻¹' {c}).indicator (1 : Ω → ℝ) | ⨅ k, 𝒢 k] ω) • c) p μ =
        ‖‖c‖‖ₑ * eLpNorm (μ[(g ⁻¹' {c}).indicator (1 : Ω → ℝ) | 𝒢 n] -
          μ[(g ⁻¹' {c}).indicator (1 : Ω → ℝ) | ⨅ k, 𝒢 k]) p μ := by
      rw [← eLpNorm_const_smul (‖c‖)]
      refine eLpNorm_congr_norm_ae
        (((integrable_condExp.sub integrable_condExp).smul_const c).aestronglyMeasurable)
        ((integrable_condExp.sub integrable_condExp).const_mul ‖c‖).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      simp [norm_smul, mul_comm]
    exact hnorm_eq.le
  have hsum_lim : ∀ s : Finset E, (∀ c ∈ s, c ∈ g.range) →
      Tendsto (fun n ↦ ∑ c ∈ s,
        eLpNorm (fun ω ↦ (μ[(g ⁻¹' {c}).indicator (1 : Ω → ℝ) | 𝒢 n] ω -
          μ[(g ⁻¹' {c}).indicator (1 : Ω → ℝ) | ⨅ k, 𝒢 k] ω) • c) p μ)
        atTop (𝓝 0) := by
    intro s
    refine Finset.induction_on s (fun _ ↦ by simp) fun a s ha ih hsub ↦ ?_
    simp only [Finset.sum_insert ha]
    simpa using (hterm a (hsub a (Finset.mem_insert_self a s))).add
      (ih fun c hc ↦ hsub c (Finset.mem_insert_of_mem hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hsum_lim g.range fun _ h ↦ h) (fun _ ↦ zero_le) fun n ↦ ?_
  have hce1 : μ[⇑g | 𝒢 n] =ᵐ[μ] ∑ c ∈ g.range,
      fun ω ↦ μ[(g ⁻¹' {c}).indicator (1 : Ω → ℝ) | 𝒢 n] ω • c := by
    nth_rw 1 [hdecomp]
    exact condExp_finset_sum_indicator_smul (μ := μ) g.range (fun c ↦ g ⁻¹' {c})
      (fun c _ ↦ g.measurableSet_fiber c) id (𝒢 n)
  have hce2 : μ[⇑g | ⨅ k, 𝒢 k] =ᵐ[μ] ∑ c ∈ g.range,
      fun ω ↦ μ[(g ⁻¹' {c}).indicator (1 : Ω → ℝ) | ⨅ k, 𝒢 k] ω • c := by
    nth_rw 1 [hdecomp]
    exact condExp_finset_sum_indicator_smul (μ := μ) g.range (fun c ↦ g ⁻¹' {c})
      (fun c _ ↦ g.measurableSet_fiber c) id (⨅ k, 𝒢 k)
  have hdiff : μ[⇑g | 𝒢 n] - μ[⇑g | ⨅ k, 𝒢 k] =ᵐ[μ]
      ∑ c ∈ g.range, fun ω ↦ (μ[(g ⁻¹' {c}).indicator (1 : Ω → ℝ) | 𝒢 n] ω -
        μ[(g ⁻¹' {c}).indicator (1 : Ω → ℝ) | ⨅ k, 𝒢 k] ω) • c := by
    filter_upwards [hce1, hce2] with ω h₁ h₂
    simp only [Pi.sub_apply, h₁, h₂, Finset.sum_apply, ← Finset.sum_sub_distrib, sub_smul]
  rw [eLpNorm_congr_ae hdiff]
  exact eLpNorm_sum_le hp₁

/-- **Downward $L^p$ conditional expectation convergence**: for a finite measure `μ`, a real Banach
space `E`, `1 ≤ p < ∞`, an antitone sequence `𝒢` of sub-$\sigma$-algebras of `m₀`, and
`f ∈ L^p(μ; E)`, `μ[f | 𝒢 n]` converges in `L^p(μ)` to `μ[f | ⨅ k, 𝒢 k]`. -/
theorem tendsto_eLpNorm_condExp_antitone {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_anti : Antitone 𝒢)
    (h𝒢_le : ∀ n, 𝒢 n ≤ m₀) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun n ↦ eLpNorm (μ[f | 𝒢 n] - μ[f | ⨅ k, 𝒢 k]) p μ) atTop (𝓝 0) := by
  let _ : MeasurableSpace Ω := m₀
  have hfi : Integrable f μ := hf.integrable hp₁
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨g, hfg, hg⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hp_top hε3.ne'
  have hgi : Integrable (⇑g) μ := hg.integrable hp₁
  filter_upwards [ENNReal.tendsto_nhds_zero.mp
    (tendsto_eLpNorm_condExp_simpleFunc_antitone (μ := μ) h𝒢_anti h𝒢_le hp₁ hp_top g)
    (ε / 3) hε3] with n hn
  have hsplit : μ[f | 𝒢 n] - μ[f | ⨅ k, 𝒢 k] =ᵐ[μ]
      (μ[⇑g | 𝒢 n] - μ[⇑g | ⨅ k, 𝒢 k]) +
      (μ[f - ⇑g | 𝒢 n] - μ[f - ⇑g | ⨅ k, 𝒢 k]) := by
    filter_upwards [condExp_sub hfi hgi (𝒢 n), condExp_sub hfi hgi (⨅ k, 𝒢 k)]
      with ω h₁ h₂
    simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]
    abel
  have hrem : ∀ m' : MeasurableSpace Ω, eLpNorm (μ[f - ⇑g | m']) p μ ≤ ε / 3 := fun m' ↦
    (eLpNorm_condExp_le_eLpNorm _ hp₁).trans hfg.le
  calc
    eLpNorm (μ[f | 𝒢 n] - μ[f | ⨅ k, 𝒢 k]) p μ
      ≤ eLpNorm (μ[⇑g | 𝒢 n] - μ[⇑g | ⨅ k, 𝒢 k]) p μ +
          (eLpNorm (μ[f - ⇑g | 𝒢 n]) p μ + eLpNorm (μ[f - ⇑g | ⨅ k, 𝒢 k]) p μ) := by
        rw [eLpNorm_congr_ae hsplit]
        exact (eLpNorm_add_le hp₁).trans (add_le_add le_rfl (eLpNorm_sub_le hp₁))
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add hn (add_le_add (hrem _) (hrem _))
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- **Downward $L^2$ conditional expectation convergence**: for a finite measure `μ`, an antitone
sequence `𝒢` of sub-$\sigma$-algebras of `m₀`, and `hf : MemLp f 2 μ`, `μ[f | 𝒢 n]`
converges in `L^2(μ)` to `μ[f | ⨅ k, 𝒢 k]`. -/
theorem tendsto_eLpNorm_two_condExp_antitone {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_anti : Antitone 𝒢)
    (h𝒢_le : ∀ n, 𝒢 n ≤ m₀) {f : Ω → E} (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ eLpNorm (μ[f | 𝒢 n] - μ[f | ⨅ k, 𝒢 k]) 2 μ) atTop (𝓝 0) :=
  tendsto_eLpNorm_condExp_antitone h𝒢_anti h𝒢_le one_le_two ENNReal.ofNat_ne_top hf

/-- **Downward $L^1$ conditional expectation convergence**: for a finite measure `μ`, an antitone
sequence `𝒢` of sub-$\sigma$-algebras of `m₀`, and `hf : Integrable f μ`, `μ[f | 𝒢 n]`
converges in `L^1(μ)` to `μ[f | ⨅ k, 𝒢 k]`. -/
theorem tendsto_eLpNorm_one_condExp_antitone {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_anti : Antitone 𝒢)
    (h𝒢_le : ∀ n, 𝒢 n ≤ m₀) {f : Ω → E} (hf : Integrable f μ) :
    Tendsto (fun n ↦ eLpNorm (μ[f | 𝒢 n] - μ[f | ⨅ k, 𝒢 k]) 1 μ) atTop (𝓝 0) :=
  tendsto_eLpNorm_condExp_antitone h𝒢_anti h𝒢_le le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr hf)

/-- **Downward Bochner $L^1$ norm convergence**: for a finite measure `μ`, an antitone
sequence `𝒢` of sub-$\sigma$-algebras of `m₀`, and `hf : Integrable f μ`,
`∫ ω, ‖μ[f | 𝒢 n] ω - μ[f | ⨅ k, 𝒢 k] ω‖ ∂μ → 0`. -/
theorem tendsto_integral_norm_condExp_antitone {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_anti : Antitone 𝒢)
    (h𝒢_le : ∀ n, 𝒢 n ≤ m₀) {f : Ω → E} (hf : Integrable f μ) :
    Tendsto (fun n ↦ ∫ ω, ‖μ[f | 𝒢 n] ω - μ[f | ⨅ k, 𝒢 k] ω‖ ∂μ)
      atTop (𝓝 0) := by
  let _ : MeasurableSpace Ω := m₀
  have htoReal : Tendsto
      (fun n ↦ (eLpNorm (μ[f | 𝒢 n] - μ[f | ⨅ k, 𝒢 k]) 1 μ).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_one_condExp_antitone h𝒢_anti h𝒢_le hf)
  refine htoReal.congr fun n ↦ ?_
  have hsub : Integrable (μ[f | 𝒢 n] - μ[f | ⨅ k, 𝒢 k]) μ :=
    integrable_condExp.sub integrable_condExp
  rw [eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hsub.aestronglyMeasurable]
  rfl

/-- **Conditional expectation on a $\mu$-trivial sub-$\sigma$-algebra (finite measure)**: if every
`m`-measurable set has measure `0` or null complement under a finite measure `μ`, then for every
Bochner-integrable `f`, `μ[f | m]` equals `(μ Set.univ).toReal⁻¹ • ∫ ω, f ω ∂μ` almost
everywhere. -/
theorem condExp_of_trivial_sigma_finite {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (htriv : ∀ s, MeasurableSet[m] s → μ s = 0 ∨ μ sᶜ = 0)
    {f : Ω → E} (hf : Integrable f μ) :
    μ[f | m] =ᵐ[μ] fun _ ↦ (μ Set.univ).toReal⁻¹ • ∫ ω, f ω ∂μ := by
  let _ : MeasurableSpace Ω := m₀
  by_cases hμ0 : μ = 0
  · subst hμ0; simp [Filter.EventuallyEq]
  have hμ_univ_ne : μ Set.univ ≠ 0 := fun h ↦ hμ0 (Measure.measure_univ_eq_zero.mp h)
  have htoReal_ne : (μ Set.univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hμ_univ_ne, measure_ne_top μ Set.univ⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ ↦ integrableOn_const) ?_
    stronglyMeasurable_const.aestronglyMeasurable).symm
  intro s hs _
  rcases htriv s hs with hs0 | hsc0
  · rw [setIntegral_measure_zero _ hs0, setIntegral_measure_zero _ hs0]
  · have hae_mem : ∀ᵐ ω ∂μ, ω ∈ s := mem_ae_iff.mpr hsc0
    have hms : μ s = μ Set.univ := by
      simpa using measure_congr (ae_eq_univ.mpr hae_mem)
    rw [setIntegral_const, Measure.restrict_eq_self_of_ae_mem hae_mem, measureReal_def, hms,
      smul_smul, mul_inv_cancel₀ htoReal_ne, one_smul]

/-- **Conditional expectation on a $\mu$-trivial sub-$\sigma$-algebra (probability measure)**: when
`μ` is a probability measure and every `m`-measurable set satisfies `μ s = 0 ∨ μ sᶜ = 0`,
`μ[f | m]` equals the constant `∫ ω, f ω ∂μ` almost everywhere. -/
theorem condExp_of_trivial_sigma {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (htriv : ∀ s, MeasurableSet[m] s → μ s = 0 ∨ μ sᶜ = 0)
    {f : Ω → E} (hf : Integrable f μ) :
    μ[f | m] =ᵐ[μ] fun _ ↦ ∫ ω, f ω ∂μ := by
  let _ : MeasurableSpace Ω := m₀
  simpa [measure_univ] using condExp_of_trivial_sigma_finite hm htriv hf

end DownwardCondExp

section DownwardRealAndTV

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- **Downward $L^1$ absolute-error convergence** of real conditional expectations along an antitone
sequence `𝒢` of sub-$\sigma$-algebras of `m₀`. -/
theorem tendsto_integral_abs_condExp_antitone {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_anti : Antitone 𝒢)
    (h𝒢_le : ∀ n, 𝒢 n ≤ m₀) {f : Ω → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n ↦ ∫ ω, |μ[f | 𝒢 n] ω - μ[f | ⨅ k, 𝒢 k] ω| ∂μ)
      atTop (𝓝 0) := by
  simpa [Real.norm_eq_abs] using tendsto_integral_norm_condExp_antitone h𝒢_anti h𝒢_le hf

/-- **Downward $L^1$ convergence to the global mean (finite measure)** when `⨅ k, 𝒢 k` is
$\mu$-trivial. -/
theorem tendsto_integral_abs_condExp_antitone_of_trivial_finite {μ : Measure Ω}
    [IsFiniteMeasure μ] {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_anti : Antitone 𝒢)
    (h𝒢_le : ∀ n, 𝒢 n ≤ m₀)
    (htriv : ∀ s, MeasurableSet[⨅ k, 𝒢 k] s → μ s = 0 ∨ μ sᶜ = 0)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    Tendsto
      (fun n ↦ ∫ ω, |μ[f | 𝒢 n] ω - (μ Set.univ).toReal⁻¹ * ∫ x, f x ∂μ| ∂μ)
      atTop (𝓝 0) := by
  let _ : MeasurableSpace Ω := m₀
  have hconst := condExp_of_trivial_sigma_finite (iInf_le_of_le 0 (h𝒢_le 0)) htriv hf
  refine (tendsto_integral_abs_condExp_antitone h𝒢_anti h𝒢_le hf).congr fun n ↦
    integral_congr_ae ?_
  filter_upwards [hconst] with ω hω
  simp [hω, smul_eq_mul]

/-- **Downward $L^1$ convergence to the expectation** on a probability space when `⨅ k, 𝒢 k` is
$\mu$-trivial. -/
theorem tendsto_integral_abs_condExp_antitone_of_trivial {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_anti : Antitone 𝒢)
    (h𝒢_le : ∀ n, 𝒢 n ≤ m₀)
    (htriv : ∀ s, MeasurableSet[⨅ k, 𝒢 k] s → μ s = 0 ∨ μ sᶜ = 0)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n ↦ ∫ ω, |μ[f | 𝒢 n] ω - ∫ x, f x ∂μ| ∂μ) atTop (𝓝 0) := by
  let _ : MeasurableSpace Ω := m₀
  simpa [measure_univ] using
    tendsto_integral_abs_condExp_antitone_of_trivial_finite h𝒢_anti h𝒢_le htriv hf

private lemma tvDist_trim_eq_integral_abs_condExp {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {m : MeasurableSpace Ω} (hm : m ≤ m₀) :
    tvDist (P.trim hm) (Q.trim hm) =
      ∫ ω, |(P + Q)[fun x ↦ (P.rnDeriv (P + Q) x).toReal -
        (Q.rnDeriv (P + Q) x).toReal | m] ω| ∂(P + Q) := by
  let _ : MeasurableSpace Ω := m₀
  let μ : Measure Ω := P + Q
  have hPμ : P ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQμ : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hp_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne
  have hq_int : Integrable (fun x ↦ (Q.rnDeriv μ x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne
  let f : Ω → ℝ := fun x ↦ (P.rnDeriv μ x).toReal - (Q.rnDeriv μ x).toReal
  have hf_int : Integrable f μ := hp_int.sub hq_int
  let g : Ω → ℝ := μ[f | m]
  have hg_sm : StronglyMeasurable[m] g := stronglyMeasurable_condExp
  have hg_int : Integrable g μ := integrable_condExp
  have hset_eq : ∀ A, MeasurableSet[m] A → ∫ ω in A, g ω ∂μ = P.real A - Q.real A := by
    intro A hA
    rw [setIntegral_condExp hm hf_int hA, integral_sub hp_int.integrableOn hq_int.integrableOn,
      Measure.setIntegral_toReal_rnDeriv hPμ, Measure.setIntegral_toReal_rnDeriv hQμ]
  let Apos : Set Ω := {ω | 0 ≤ g ω}
  have hApos_m : MeasurableSet[m] Apos :=
    measurableSet_le measurable_const hg_sm.measurable
  have hApos : MeasurableSet Apos := hm Apos hApos_m
  let Aneg : Set Ω := Aposᶜ
  have hAneg_m : MeasurableSet[m] Aneg := hApos_m.compl
  have hAneg : MeasurableSet Aneg := hm Aneg hAneg_m
  have hpos_nn : 0 ≤ ∫ ω in Apos, g ω ∂μ :=
    setIntegral_nonneg hApos fun ω hω ↦ hω
  have hneg_nn : 0 ≤ ∫ ω in Aneg, -g ω ∂μ :=
    setIntegral_nonneg hAneg fun ω hω ↦ neg_nonneg.mpr (not_le.mp hω).le
  have habs_split :
      ∫ ω, |g ω| ∂μ = (∫ ω in Apos, g ω ∂μ) + ∫ ω in Aneg, -g ω ∂μ := by
    rw [← integral_add_compl hApos hg_int.abs]
    congr 1
    · exact setIntegral_congr_fun hApos fun ω hω ↦ abs_of_nonneg hω
    · exact setIntegral_congr_fun hAneg fun ω hω ↦ abs_of_neg (not_le.mp hω)
  have hPt : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hQt : IsFiniteMeasure (Q.trim hm) := isFiniteMeasure_trim hm
  have hetv : @etvDist Ω m (P.trim hm) (Q.trim hm) = ENNReal.ofReal (∫ ω, |g ω| ∂μ) := by
    apply le_antisymm
    · rw [habs_split, ENNReal.ofReal_add hpos_nn hneg_nn]
      refine @etvDist_le_of_forall_le_add Ω m (P.trim hm) (Q.trim hm) hPt hQt _ _
        (fun A hA ↦ ?_) (fun A hA ↦ ?_)
      · have hle : P.real A - Q.real A ≤ ∫ ω in Apos, g ω ∂μ := by
          rw [← hset_eq A hA]
          have hsub : ∫ ω in A ∩ Apos, g ω ∂μ ≤ ∫ ω in Apos, g ω ∂μ :=
            setIntegral_mono_set hg_int.integrableOn
              ((ae_restrict_iff' hApos).mpr (ae_of_all _ fun _ h ↦ h))
              Set.inter_subset_right.eventuallySubset
          have hunion : ∫ ω in A, g ω ∂μ =
              (∫ ω in A ∩ Apos, g ω ∂μ) + ∫ ω in A \ Apos, g ω ∂μ :=
            (integral_inter_add_sdiff hApos hg_int.integrableOn).symm
          have hcomp : ∫ ω in A \ Apos, g ω ∂μ ≤ 0 :=
            setIntegral_nonpos ((hm A hA).diff hApos) fun ω hω ↦ (not_le.mp hω.2).le
          linarith
        rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA,
          ← ofReal_measureReal (μ := P), ← ofReal_measureReal (μ := Q),
          ← ENNReal.ofReal_add measureReal_nonneg hpos_nn]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · have hle : Q.real A - P.real A ≤ ∫ ω in Aneg, -g ω ∂μ := by
          have hEq : Q.real A - P.real A = ∫ ω in A, -g ω ∂μ := by
            rw [integral_neg, hset_eq A hA]; ring
          rw [hEq]
          have hsub_set : A \ Apos ⊆ Aneg := fun _ h ↦ h.2
          have hsub : ∫ ω in A \ Apos, -g ω ∂μ ≤ ∫ ω in Aneg, -g ω ∂μ :=
            setIntegral_mono_set hg_int.neg.integrableOn
              ((ae_restrict_iff' hAneg).mpr
                (ae_of_all _ fun _ h ↦ neg_nonneg.mpr (not_le.mp h).le))
              hsub_set.eventuallySubset
          have hunion : ∫ ω in A, -g ω ∂μ =
              (∫ ω in A ∩ Apos, -g ω ∂μ) + ∫ ω in A \ Apos, -g ω ∂μ :=
            (integral_inter_add_sdiff hApos hg_int.neg.integrableOn).symm
          have hcomp : ∫ ω in A ∩ Apos, -g ω ∂μ ≤ 0 :=
            setIntegral_nonpos ((hm A hA).inter hApos) fun ω hω ↦ neg_nonpos.mpr hω.2
          linarith
        rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA,
          ← ofReal_measureReal (μ := Q), ← ofReal_measureReal (μ := P),
          ← ENNReal.ofReal_add measureReal_nonneg hneg_nn]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [@etvDist_eq_iSup_sub_add_iSup_sub Ω m (P.trim hm) (Q.trim hm) hPt hQt,
        habs_split, ENNReal.ofReal_add hpos_nn hneg_nn]
      refine add_le_add ?_ ?_
      · refine le_trans ?_ (le_iSup₂ (f := fun (A : Set Ω) (_ : MeasurableSet[m] A) ↦
          P.trim hm A - Q.trim hm A) Apos hApos_m)
        rw [trim_measurableSet_eq hm hApos_m, trim_measurableSet_eq hm hApos_m,
          hset_eq Apos hApos_m, ENNReal.ofReal_sub _ measureReal_nonneg,
          ofReal_measureReal, ofReal_measureReal]
      · refine le_trans ?_ (le_iSup₂ (f := fun (A : Set Ω) (_ : MeasurableSet[m] A) ↦
          Q.trim hm A - P.trim hm A) Aneg hAneg_m)
        have hEq : ∫ ω in Aneg, -g ω ∂μ = Q.real Aneg - P.real Aneg := by
          rw [integral_neg, hset_eq Aneg hAneg_m]; ring
        rw [trim_measurableSet_eq hm hAneg_m, trim_measurableSet_eq hm hAneg_m, hEq,
          ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
  rw [tvDist, hetv, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-- **Downward convergence of restricted total variation distance**: for finite measures `P, Q` on
`m₀` and an antitone sequence `𝒢` of sub-$\sigma$-algebras of `m₀`,
`tvDist (P.trim (h𝒢_le n)) (Q.trim (h𝒢_le n))` converges to
`tvDist (P.trim (iInf_le_of_le 0 (h𝒢_le 0))) (Q.trim (iInf_le_of_le 0 (h𝒢_le 0)))`. -/
theorem tendsto_tvDist_trim_antitone {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢_anti : Antitone 𝒢)
    (h𝒢_le : ∀ n, 𝒢 n ≤ m₀) :
    Tendsto (fun n ↦ tvDist (P.trim (h𝒢_le n)) (Q.trim (h𝒢_le n))) atTop
      (𝓝 (tvDist (P.trim (iInf_le_of_le 0 (h𝒢_le 0)))
        (Q.trim (iInf_le_of_le 0 (h𝒢_le 0))))) := by
  let _ : MeasurableSpace Ω := m₀
  let μ : Measure Ω := P + Q
  have hp_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne
  have hq_int : Integrable (fun x ↦ (Q.rnDeriv μ x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne
  let f : Ω → ℝ := fun x ↦ (P.rnDeriv μ x).toReal - (Q.rnDeriv μ x).toReal
  have hf_int : Integrable f μ := hp_int.sub hq_int
  have hlim := tendsto_integral_abs_condExp_antitone (μ := μ) h𝒢_anti h𝒢_le hf_int
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  rw [Real.norm_eq_abs, tvDist_trim_eq_integral_abs_condExp (h𝒢_le n),
    tvDist_trim_eq_integral_abs_condExp (iInf_le_of_le 0 (h𝒢_le 0)),
    ← integral_sub integrable_condExp.abs integrable_condExp.abs]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (integrable_condExp.abs.sub integrable_condExp.abs).abs
      (integrable_condExp.sub integrable_condExp).abs fun ω ↦ abs_abs_sub_abs_le_abs_sub _ _)

end DownwardRealAndTV

end MeasureTheory
