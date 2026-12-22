module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Measure.FiniteMeasure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Scheffé's Lemma, Bounded Test Integrals, and Unnormalized Density Limits

This module develops density-to-law convergence and normalized expectation asymptotics on general
measure spaces and topological measure spaces, extending `TauCeti.MeasureTheory.Integral.Scheffe`
and `TauCeti.MeasureTheory.Measure.FiniteMeasure.WithDensity`:

1. **Scheffé's lemma and bounded-test convergence**:
   - `MeasureTheory.tendsto_integral_abs_sub_of_tendsto_ae`: sequential `L¹(μ)` convergence
     `∫ x, |f n x - g x| ∂μ → 0` for nonnegative integrable functions converging `μ`-a.e. with
     converging integrals, proved directly via `(g - f n)⁺ ≤ g` and dominated convergence.
   - `MeasureTheory.tendsto_integral_mul_of_tendsto_density_ae`: convergence of
     `∫ x, φ x * f i x ∂μ → ∫ x, φ x * g x ∂μ` along any countably generated filter for every
     `AEStronglyMeasurable` bounded test function `φ`.
2. **Weak convergence of normalized density probability measures**:
   - `MeasureTheory.isProbabilityMeasure_withDensity_ofReal`: `μ.withDensity (ENNReal.ofReal ∘ f)`
     is a probability measure whenever `f` is `μ`-a.e. nonnegative, integrable, and satisfies
     `∫ x, f x ∂μ = 1`.
   - `MeasureTheory.tendsto_probabilityMeasure_withDensity_of_tendsto_ae`: weak convergence in
     `ProbabilityMeasure α` of `μ.withDensity (ENNReal.ofReal ∘ f i)` to
     `μ.withDensity (ENNReal.ofReal ∘ g)` from `μ`-a.e. density convergence.
3. **Dominated unnormalized density convergence and moment transfer**:
   - `MeasureTheory.tendsto_integral_abs_sub_div_of_dominated_convergence`: `L¹(μ)` convergence of
     normalized densities `h i x / ∫ y, h i y ∂μ → h₀ x / ∫ y, h₀ y ∂μ` under an integrable
     dominating envelope `G` and `0 < ∫ x, h₀ x ∂μ`.
   - `MeasureTheory.tendsto_integral_mul_div_of_dominated_convergence`: convergence and uniform
     eventual boundedness of normalized expectations `∫ x, ψ x * (h i x / ∫ y, h i y ∂μ) ∂μ`
     whenever `Integrable (fun x ↦ |ψ x| * G x) μ`.
   - `MeasureTheory.tendsto_probabilityMeasure_withDensity_unnormalized_of_dom`: simultaneous
     eventual positivity of `∫ x, h n x ∂μ`, `L¹(μ)` convergence of normalized densities, weak
     convergence of normalized density `ProbabilityMeasure`s, and dominated expectation convergence
     plus uniform boundedness.
4. **Nontrivial witness and sharpness**:
   - `MeasureTheory.exists_nontrivial_tendsto_probabilityMeasure_withDensity_unnormalized`:
     concrete `[Nontrivial]` Gaussian-envelope witness on `ℝ`.
   - `MeasureTheory.exists_tendsto_ae_withDensity_not_tendsto_integral_abs_sub`: escaping-mass
     sliding-window witness `𝟙_[n, n + 1]` on `ℝ` showing that the integral convergence hypothesis
     in Scheffé's lemma cannot be omitted.

## Main declarations

* `MeasureTheory.tendsto_integral_abs_sub_of_tendsto_ae`
* `MeasureTheory.tendsto_integral_mul_of_tendsto_density_ae`
* `MeasureTheory.isProbabilityMeasure_withDensity_ofReal`
* `MeasureTheory.tendsto_probabilityMeasure_withDensity_of_tendsto_ae`
* `MeasureTheory.tendsto_integral_abs_sub_div_of_dominated_convergence`
* `MeasureTheory.tendsto_integral_mul_div_of_dominated_convergence`
* `MeasureTheory.tendsto_probabilityMeasure_withDensity_unnormalized_of_dom`
* `MeasureTheory.exists_nontrivial_tendsto_probabilityMeasure_withDensity_unnormalized`
* `MeasureTheory.exists_tendsto_ae_withDensity_not_tendsto_integral_abs_sub`

## References

* Nayef Shkeir, Tobias Grafke, *Optimal scaling and curvature correction for constrained MCMC on
  spheres*, arXiv:2610.17946 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Scheffé's lemma and bounded-test integral convergence -/

section ScheffeAndBoundedTest

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Scheffé's lemma (`L¹` absolute-difference form).** If `f : ℕ → α → ℝ` and `g : α → ℝ` are
`μ`-a.e. nonnegative integrable functions with `f n → g` `μ`-a.e. and `∫ f n ∂μ → ∫ g ∂μ`, then
`∫ x, |f n x - g x| ∂μ → 0` as `n → ∞`. -/
theorem tendsto_integral_abs_sub_of_tendsto_ae {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hf_nn : ∀ n, 0 ≤ᵐ[μ] f n) (hg_nn : 0 ≤ᵐ[μ] g)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hint : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun n ↦ ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  have hpos : ∀ n, Integrable (fun x ↦ max (g x - f n x) 0) μ := fun n ↦ (hg.sub (hf n)).pos_part
  have hdom : Tendsto (fun n ↦ ∫ x, max (g x - f n x) 0 ∂μ) atTop (𝓝 0) := by
    simpa only [sub_self, max_self, integral_zero] using
      tendsto_integral_of_dominated_convergence g
        (fun n ↦ (hpos n).aestronglyMeasurable) hg
        (fun n ↦ ((hf_nn n).and hg_nn).mono fun x ⟨hfx, hgx⟩ ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_le (sub_le_self _ hfx) hgx)
        (hlim.mono fun x hx ↦ (tendsto_const_nhds.sub hx).max tendsto_const_nhds)
  have hsplit : ∀ n, ∫ x, |f n x - g x| ∂μ =
      (∫ x, f n x ∂μ - ∫ x, g x ∂μ) + 2 * ∫ x, max (g x - f n x) 0 ∂μ := fun n ↦ by
    have hsub : Integrable (fun x ↦ f n x - g x) μ := (hf n).sub hg
    rw [← integral_sub (hf n) hg, ← integral_const_mul,
      ← integral_add hsub ((hpos n).const_mul 2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rcases le_total (f n x) (g x) with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]; ring
  simp_rw [hsplit]
  simpa using (hint.sub_const (∫ x, g x ∂μ)).add (hdom.const_mul 2)

/-- **Bounded-test integral convergence under Scheffé hypotheses.** Along any countably generated
filter `l`, if nonnegative integrable functions `f i` converge `μ`-a.e. to an integrable function
`g` and `∫ f i ∂μ → ∫ g ∂μ`, then `∫ φ * f i ∂μ → ∫ φ * g ∂μ` for every `AEStronglyMeasurable`
bounded function `φ : α → ℝ` (`∃ C, ∀ x, |φ x| ≤ C`). -/
theorem tendsto_integral_mul_of_tendsto_density_ae {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → α → ℝ} {g φ : α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hg : Integrable g μ)
    (hf_nn : ∀ i, 0 ≤ᵐ[μ] f i)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hint : Tendsto (fun i ↦ ∫ x, f i x ∂μ) l (𝓝 (∫ x, g x ∂μ)))
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    Tendsto (fun i ↦ ∫ x, φ x * f i x ∂μ) l (𝓝 (∫ x, φ x * g x ∂μ)) := by
  obtain ⟨C, hC⟩ := hφ_bdd
  set B : ℝ := max C 0
  have hφB : ∀ x, ‖φ x‖ ≤ B := fun x ↦ by
    rw [Real.norm_eq_abs]; exact (hC x).trans (le_max_left C 0)
  have hφ_ae : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B := ae_of_all _ hφB
  have hL1 := tendsto_integral_norm_sub_of_tendsto_integral hf hg hf_nn hlim hint
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa only [mul_zero] using hL1.const_mul B)
  have hfi_int : Integrable (fun x ↦ φ x * f i x) μ := (hf i).bdd_mul hφ_meas hφ_ae
  have hg_int : Integrable (fun x ↦ φ x * g x) μ := hg.bdd_mul hφ_meas hφ_ae
  rw [← integral_sub hfi_int hg_int, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) (((hf i).sub hg).norm.const_mul B)
    (ae_of_all _ fun x ↦ ?_))
  dsimp only
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hφB x) (norm_nonneg _)

end ScheffeAndBoundedTest

/-! ### 2. Weak convergence of density probability measures -/

section ProbabilityMeasureWithDensity

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If `f : α → ℝ` is `μ`-a.e. nonnegative, integrable, and integrates to `1`, then
`μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` is a probability measure. -/
theorem isProbabilityMeasure_withDensity_ofReal {f : α → ℝ}
    (hf : Integrable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hint : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf hf_nn, hint, ENNReal.ofReal_one]

/-- **Weak convergence of density probability measures from `μ`-a.e. convergence.** On a
topological space with `[OpensMeasurableSpace α]`, if `f i` and `g` are `μ`-a.e. nonnegative
integrable probability densities (`∫ f i ∂μ = 1`, `∫ g ∂μ = 1`) and `f i → g` `μ`-a.e. along a
countably generated filter `l` (such as `atTop` on `ℕ`), then the `ProbabilityMeasure`s with
densities `f i` converge weakly to the `ProbabilityMeasure` with density `g`. -/
theorem tendsto_probabilityMeasure_withDensity_of_tendsto_ae [TopologicalSpace α]
    [OpensMeasurableSpace α] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → α → ℝ} {g : α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hg : Integrable g μ)
    (hf_nn : ∀ i, 0 ≤ᵐ[μ] f i) (hg_nn : 0 ≤ᵐ[μ] g)
    (hf_one : ∀ i, ∫ x, f i x ∂μ = 1) (hg_one : ∫ x, g x ∂μ = 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto
      (fun i ↦ @Measure.toProbabilityMeasure α _
        (μ.withDensity fun x ↦ ENNReal.ofReal (f i x))
        (isProbabilityMeasure_withDensity_ofReal (hf i) (hf_nn i) (hf_one i)))
      l (𝓝 (@Measure.toProbabilityMeasure α _
        (μ.withDensity fun x ↦ ENNReal.ofReal (g x))
        (isProbabilityMeasure_withDensity_ofReal hg hg_nn hg_one))) := by
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
  refine FiniteMeasure.tendsto_of_ae_tendsto_of_tendsto_integral hf hg hf_nn
    (fun _ ↦ rfl) rfl hlim ?_
  simp_rw [hf_one, hg_one]
  exact tendsto_const_nhds

end ProbabilityMeasureWithDensity

/-! ### 3. Dominated unnormalized density convergence and expectations -/

section UnnormalizedDominated

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Dominated `L¹` convergence of normalized densities.** If unnormalized `μ`-a.e. nonnegative
`AEStronglyMeasurable` functions `h i` are dominated `μ`-a.e. by an integrable envelope `G`,
converge `μ`-a.e. along a countably generated filter `l` to `h₀`, and `0 < ∫ x, h₀ x ∂μ`, then
`∫ x, h i x ∂μ` is eventually positive and the normalized densities `h i x / ∫ y, h i y ∂μ`
converge in `L¹(μ)` to `h₀ x / ∫ y, h₀ y ∂μ`. -/
theorem tendsto_integral_abs_sub_div_of_dominated_convergence {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {h : ι → α → ℝ} {h₀ G : α → ℝ}
    (hh_meas : ∀ i, AEStronglyMeasurable (h i) μ)
    (hh_nn : ∀ i, 0 ≤ᵐ[μ] h i)
    (hG : Integrable G μ)
    (hdom : ∀ i, ∀ᵐ x ∂μ, h i x ≤ G x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ h i x) l (𝓝 (h₀ x)))
    (hpos : 0 < ∫ x, h₀ x ∂μ) :
    (∀ᶠ i in l, 0 < ∫ x, h i x ∂μ) ∧
      Tendsto (fun i ↦ ∫ x, |h i x / (∫ y, h i y ∂μ) - h₀ x / (∫ y, h₀ y ∂μ)| ∂μ) l (𝓝 0) := by
  have hh_int : ∀ i, Integrable (h i) μ := fun i ↦
    hG.mono' (hh_meas i) (((hh_nn i).and (hdom i)).mono fun x ⟨h1, h2⟩ ↦ by
      rw [Real.norm_of_nonneg h1]; exact h2)
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨trivial, tendsto_bot⟩
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have hh₀_nn : 0 ≤ᵐ[μ] h₀ := by
    filter_upwards [hlim, ae_all_iff.2 fun n ↦ hh_nn (u n)] with x hx hn
    exact ge_of_tendsto' (hx.comp hu) hn
  have hh₀_le_G : ∀ᵐ x ∂μ, h₀ x ≤ G x := by
    filter_upwards [hlim, ae_all_iff.2 fun n ↦ hdom (u n)] with x hx hn
    exact le_of_tendsto' (hx.comp hu) hn
  have hh₀_meas : AEStronglyMeasurable h₀ μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hh_meas (u n))
      (hlim.mono fun x hx ↦ hx.comp hu)
  have hh₀_int : Integrable h₀ μ :=
    hG.mono' hh₀_meas ((hh₀_nn.and hh₀_le_G).mono fun x ⟨h1, h2⟩ ↦ by
      rw [Real.norm_of_nonneg h1]; exact h2)
  have hint_Z : Tendsto (fun i ↦ ∫ x, h i x ∂μ) l (𝓝 (∫ x, h₀ x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence G
      (Eventually.of_forall hh_meas)
      (Eventually.of_forall fun i ↦ ((hh_nn i).and (hdom i)).mono fun x ⟨h1, h2⟩ ↦ by
        rw [Real.norm_of_nonneg h1]; exact h2)
      hG hlim
  have hev_pos : ∀ᶠ i in l, 0 < ∫ x, h i x ∂μ := hint_Z (Ioi_mem_nhds hpos)
  refine ⟨hev_pos, ?_⟩
  have hL1_raw : Tendsto (fun i ↦ ∫ x, ‖h i x - h₀ x‖ ∂μ) l (𝓝 0) :=
    tendsto_integral_norm_sub_of_tendsto_integral hh_int hh₀_int hh_nn hlim hint_Z
  have hbound_ev : ∀ᶠ i in l,
      ∫ x, |h i x / (∫ y, h i y ∂μ) - h₀ x / (∫ y, h₀ y ∂μ)| ∂μ ≤
        (∫ x, ‖h i x - h₀ x‖ ∂μ) / (∫ y, h i y ∂μ) +
          |1 / (∫ y, h i y ∂μ) - 1 / (∫ y, h₀ y ∂μ)| * ∫ x, h₀ x ∂μ := by
    filter_upwards [hev_pos] with i hi_pos
    let Zi : ℝ := ∫ y, h i y ∂μ
    let Z₀ : ℝ := ∫ y, h₀ y ∂μ
    have htri : ∀ x, |h i x / Zi - h₀ x / Z₀| ≤
        ‖h i x - h₀ x‖ / Zi + |1 / Zi - 1 / Z₀| * |h₀ x| := fun x ↦ by
      have heq : h i x / Zi - h₀ x / Z₀ =
          (h i x - h₀ x) / Zi + (1 / Zi - 1 / Z₀) * h₀ x := by ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hi_pos, Real.norm_eq_abs, abs_mul]
    have hint1 : Integrable (fun x ↦ ‖h i x - h₀ x‖ / Zi) μ :=
      ((hh_int i).sub hh₀_int).norm.div_const Zi
    have hint2 : Integrable (fun x ↦ |1 / Zi - 1 / Z₀| * |h₀ x|) μ := hh₀_int.abs.const_mul _
    calc ∫ x, |h i x / Zi - h₀ x / Z₀| ∂μ
        ≤ ∫ x, (‖h i x - h₀ x‖ / Zi + |1 / Zi - 1 / Z₀| * |h₀ x|) ∂μ :=
          integral_mono (((hh_int i).div_const Zi).sub (hh₀_int.div_const Z₀)).abs
            (hint1.add hint2) htri
      _ = (∫ x, ‖h i x - h₀ x‖ ∂μ) / Zi + |1 / Zi - 1 / Z₀| * ∫ x, h₀ x ∂μ := by
          rw [integral_add hint1 hint2, integral_div, integral_const_mul,
            integral_congr_ae (hh₀_nn.mono fun x hx ↦ abs_of_nonneg hx)]
  have hinv : Tendsto (fun i ↦ 1 / ∫ y, h i y ∂μ) l (𝓝 (1 / ∫ y, h₀ y ∂μ)) :=
    tendsto_const_nhds.div hint_Z hpos.ne'
  have hrhs_zero : Tendsto (fun i ↦
      (∫ x, ‖h i x - h₀ x‖ ∂μ) / (∫ y, h i y ∂μ) +
        |1 / (∫ y, h i y ∂μ) - 1 / (∫ y, h₀ y ∂μ)| * ∫ x, h₀ x ∂μ) l (𝓝 0) := by
    have ht1 : Tendsto (fun i ↦ (∫ x, ‖h i x - h₀ x‖ ∂μ) / ∫ y, h i y ∂μ) l (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using Filter.Tendsto.div hL1_raw hint_Z hpos.ne'
    have ht2 : Tendsto (fun i ↦ |1 / (∫ y, h i y ∂μ) - 1 / (∫ y, h₀ y ∂μ)| * ∫ x, h₀ x ∂μ)
        l (𝓝 0) := by
      have habs : Tendsto (fun i ↦ |1 / (∫ y, h i y ∂μ) - 1 / (∫ y, h₀ y ∂μ)|) l (𝓝 0) := by
        simpa only [sub_self, abs_zero] using (hinv.sub_const (1 / ∫ y, h₀ y ∂μ)).abs
      simpa only [zero_mul] using habs.mul_const (∫ x, h₀ x ∂μ)
    simpa only [add_zero] using ht1.add ht2
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    hbound_ev hrhs_zero

/-- **Dominated normalized expectation convergence and uniform bound.** Under the hypotheses of
`tendsto_integral_abs_sub_div_of_dominated_convergence`, for any `AEStronglyMeasurable` test
function `ψ : α → ℝ` with `Integrable (fun x ↦ |ψ x| * G x) μ`, the normalized expectations
`∫ x, ψ x * (h i x / ∫ y, h i y ∂μ) ∂μ` converge to `∫ x, ψ x * (h₀ x / ∫ y, h₀ y ∂μ) ∂μ` and
`∫ x, |ψ x| * (h i x / ∫ y, h i y ∂μ) ∂μ` is eventually uniformly bounded by
`2 * (∫ x, |ψ x| * G x ∂μ) / (∫ y, h₀ y ∂μ)`. -/
theorem tendsto_integral_mul_div_of_dominated_convergence {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {h : ι → α → ℝ} {h₀ G ψ : α → ℝ}
    (hh_meas : ∀ i, AEStronglyMeasurable (h i) μ)
    (hh_nn : ∀ i, 0 ≤ᵐ[μ] h i)
    (hG : Integrable G μ)
    (hdom : ∀ i, ∀ᵐ x ∂μ, h i x ≤ G x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ h i x) l (𝓝 (h₀ x)))
    (hpos : 0 < ∫ x, h₀ x ∂μ)
    (hψ_meas : AEStronglyMeasurable ψ μ)
    (hψG : Integrable (fun x ↦ |ψ x| * G x) μ) :
    Tendsto (fun i ↦ ∫ x, ψ x * (h i x / ∫ y, h i y ∂μ) ∂μ)
        l (𝓝 (∫ x, ψ x * (h₀ x / ∫ y, h₀ y ∂μ) ∂μ)) ∧
      ∀ᶠ i in l, ∫ x, |ψ x| * (h i x / ∫ y, h i y ∂μ) ∂μ ≤
        2 * (∫ x, |ψ x| * G x ∂μ) / ∫ y, h₀ y ∂μ := by
  have hint_Z : Tendsto (fun i ↦ ∫ x, h i x ∂μ) l (𝓝 (∫ x, h₀ x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence G
      (Eventually.of_forall hh_meas)
      (Eventually.of_forall fun i ↦ ((hh_nn i).and (hdom i)).mono fun x ⟨h1, h2⟩ ↦ by
        rw [Real.norm_of_nonneg h1]; exact h2)
      hG hlim
  have hint_ψh : Tendsto (fun i ↦ ∫ x, ψ x * h i x ∂μ) l (𝓝 (∫ x, ψ x * h₀ x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x ↦ |ψ x| * G x)
      (Eventually.of_forall fun i ↦ hψ_meas.mul (hh_meas i))
      (Eventually.of_forall fun i ↦ ((hh_nn i).and (hdom i)).mono fun x ⟨h1, h2⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      hψG (hlim.mono fun x hx ↦ hx.const_mul (ψ x))
  have htend_norm : Tendsto (fun i ↦ ∫ x, ψ x * (h i x / ∫ y, h i y ∂μ) ∂μ)
      l (𝓝 (∫ x, ψ x * (h₀ x / ∫ y, h₀ y ∂μ) ∂μ)) := by
    have heq_i : ∀ i, ∫ x, ψ x * (h i x / ∫ y, h i y ∂μ) ∂μ =
        (∫ x, ψ x * h i x ∂μ) / ∫ y, h i y ∂μ := fun i ↦ by
      rw [← integral_div]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (mul_div_assoc _ _ _).symm)
    have heq_0 : ∫ x, ψ x * (h₀ x / ∫ y, h₀ y ∂μ) ∂μ =
        (∫ x, ψ x * h₀ x ∂μ) / ∫ y, h₀ y ∂μ := by
      rw [← integral_div]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (mul_div_assoc _ _ _).symm)
    simp_rw [heq_i, heq_0]
    exact Filter.Tendsto.div hint_ψh hint_Z hpos.ne'
  refine ⟨htend_norm, ?_⟩
  have hev_half : ∀ᶠ i in l, (∫ y, h₀ y ∂μ) / 2 ≤ ∫ y, h i y ∂μ :=
    hint_Z (Ici_mem_nhds (half_lt_self hpos))
  filter_upwards [hev_half] with i hi_half
  have hi_pos : 0 < ∫ y, h i y ∂μ := (half_pos hpos).trans_le hi_half
  have hψ_abs_meas : AEStronglyMeasurable (fun x ↦ |ψ x|) μ := by
    simpa only [Real.norm_eq_abs] using hψ_meas.norm
  have hψhi_int : Integrable (fun x ↦ |ψ x| * h i x) μ :=
    hψG.mono' (hψ_abs_meas.mul (hh_meas i)) (((hh_nn i).and (hdom i)).mono fun x ⟨h1, h2⟩ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) h1)]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hmono : ∫ x, |ψ x| * h i x ∂μ ≤ ∫ x, |ψ x| * G x ∂μ :=
    integral_mono_ae hψhi_int hψG ((hdom i).mono fun x hx ↦
      mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  have hG_nn : 0 ≤ ∫ x, |ψ x| * G x ∂μ :=
    integral_nonneg_of_ae (((hh_nn i).and (hdom i)).mono fun x ⟨h1, h2⟩ ↦
      mul_nonneg (abs_nonneg _) (h1.trans h2))
  have hlhs_eq : ∫ x, |ψ x| * (h i x / ∫ y, h i y ∂μ) ∂μ =
      (∫ x, |ψ x| * h i x ∂μ) / ∫ y, h i y ∂μ := by
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (mul_div_assoc _ _ _).symm)
  rw [hlhs_eq]
  calc (∫ x, |ψ x| * h i x ∂μ) / ∫ y, h i y ∂μ
      ≤ (∫ x, |ψ x| * G x ∂μ) / ∫ y, h i y ∂μ :=
        div_le_div_of_nonneg_right hmono hi_pos.le
    _ ≤ (∫ x, |ψ x| * G x ∂μ) / ((∫ y, h₀ y ∂μ) / 2) :=
        div_le_div_of_nonneg_left hG_nn (half_pos hpos) hi_half
    _ = 2 * (∫ x, |ψ x| * G x ∂μ) / ∫ y, h₀ y ∂μ := by ring

/-- **Dominated unnormalized density convergence (Scheffé + weak convergence + moments).**
On a `[TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]`, let `h : ℕ → α → ℝ` and
`h₀ : α → ℝ` be `μ`-a.e. nonnegative `AEStronglyMeasurable` functions such that `h n → h₀`
`μ`-a.e., `h n ≤ G` `μ`-a.e. for an integrable envelope `G : α → ℝ`, and `0 < ∫ x, h₀ x ∂μ`. Then:
1. `∫ x, h n x ∂μ > 0` eventually as `n → ∞`, so there exists `N` such that for all `n ≥ N`,
   `x ↦ h n x / ∫ y, h n y ∂μ` is a probability density (`∫ (h n / ∫ h n) ∂μ = 1`);
2. the normalized densities `x ↦ h n x / ∫ y, h n y ∂μ` converge in `L¹(μ)` to
   `x ↦ h₀ x / ∫ y, h₀ y ∂μ`;
3. for every sequence of `ProbabilityMeasure α` laws `νs` that eventually agrees with
   `μ.withDensity (fun x ↦ ENNReal.ofReal (h n x / ∫ y, h n y ∂μ))` (for instance, normalized
   finite-measure laws when `[Nonempty α]` or shifted sequences `n ↦ n + N`), `νs` converges weakly
   in `ProbabilityMeasure α` to `μ.withDensity (fun x ↦ ENNReal.ofReal (h₀ x / ∫ y, h₀ y ∂μ))`;
4. for every `AEStronglyMeasurable` function `ψ : α → ℝ` with `Integrable (fun x ↦ |ψ x| * G x) μ`,
   `∫ x, ψ x * (h n x / ∫ y, h n y ∂μ) ∂μ → ∫ x, ψ x * (h₀ x / ∫ y, h₀ y ∂μ) ∂μ` and there exists
   `M ≥ 0` such that for all `n` with `0 < ∫ y, h n y ∂μ` (and eventually for all `n`),
   `∫ x, |ψ x| * (h n x / ∫ y, h n y ∂μ) ∂μ ≤ M`. -/
theorem tendsto_probabilityMeasure_withDensity_unnormalized_of_dom [TopologicalSpace α]
    [OpensMeasurableSpace α] {h : ℕ → α → ℝ} {h₀ G : α → ℝ}
    (hh_meas : ∀ n, AEStronglyMeasurable (h n) μ)
    (hh_nn : ∀ n, 0 ≤ᵐ[μ] h n)
    (hG : Integrable G μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, h n x ≤ G x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (h₀ x)))
    (hpos : 0 < ∫ x, h₀ x ∂μ) :
    let hh₀_int : Integrable h₀ μ := by
      have hh₀_nn : 0 ≤ᵐ[μ] h₀ := by
        filter_upwards [hlim, ae_all_iff.2 hh_nn] with x hx hn
        exact ge_of_tendsto' hx hn
      have hh₀_le : ∀ᵐ x ∂μ, h₀ x ≤ G x := by
        filter_upwards [hlim, ae_all_iff.2 hdom] with x hx hn
        exact le_of_tendsto' hx hn
      exact hG.mono' (aestronglyMeasurable_of_tendsto_ae atTop hh_meas hlim)
        ((hh₀_nn.and hh₀_le).mono fun x ⟨h1, h2⟩ ↦ by rw [Real.norm_of_nonneg h1]; exact h2)
    let hh₀_prob : IsProbabilityMeasure
        (μ.withDensity fun x ↦ ENNReal.ofReal (h₀ x / ∫ y, h₀ y ∂μ)) := by
      have hh₀_nn : 0 ≤ᵐ[μ] h₀ := by
        filter_upwards [hlim, ae_all_iff.2 hh_nn] with x hx hn
        exact ge_of_tendsto' hx hn
      exact isProbabilityMeasure_withDensity_ofReal (hh₀_int.div_const _)
        (hh₀_nn.mono fun x hx ↦ div_nonneg hx hpos.le)
        (by rw [integral_div, div_self hpos.ne'])
    (∀ᶠ n in atTop, 0 < ∫ x, h n x ∂μ) ∧
      Tendsto (fun n ↦ ∫ x, |h n x / (∫ y, h n y ∂μ) - h₀ x / (∫ y, h₀ y ∂μ)| ∂μ) atTop (𝓝 0) ∧
      (∀ νs : ℕ → ProbabilityMeasure α,
        (∀ᶠ n in atTop, (νs n : Measure α) =
          μ.withDensity fun x ↦ ENNReal.ofReal (h n x / ∫ y, h n y ∂μ)) →
        Tendsto νs atTop
          (𝓝 (@Measure.toProbabilityMeasure α _
            (μ.withDensity fun x ↦ ENNReal.ofReal (h₀ x / ∫ y, h₀ y ∂μ)) hh₀_prob))) ∧
      ∀ ψ : α → ℝ, AEStronglyMeasurable ψ μ → Integrable (fun x ↦ |ψ x| * G x) μ →
        Tendsto (fun n ↦ ∫ x, ψ x * (h n x / ∫ y, h n y ∂μ) ∂μ) atTop
          (𝓝 (∫ x, ψ x * (h₀ x / ∫ y, h₀ y ∂μ) ∂μ)) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∫ x, |ψ x| * (h n x / ∫ y, h n y ∂μ) ∂μ ≤ M := by
  intro hh₀_int hh₀_prob
  obtain ⟨hev_pos, hL1⟩ :=
    tendsto_integral_abs_sub_div_of_dominated_convergence hh_meas hh_nn hG hdom hlim hpos
  have hh_int : ∀ n, Integrable (h n) μ := fun n ↦
    hG.mono' (hh_meas n) (((hh_nn n).and (hdom n)).mono fun x ⟨h1, h2⟩ ↦ by
      rw [Real.norm_of_nonneg h1]; exact h2)
  have hh₀_nn : 0 ≤ᵐ[μ] h₀ := by
    filter_upwards [hlim, ae_all_iff.2 hh_nn] with x hx hn
    exact ge_of_tendsto' hx hn
  have hweak_gen : ∀ νs : ℕ → ProbabilityMeasure α,
      (∀ᶠ n in atTop, (νs n : Measure α) =
        μ.withDensity fun x ↦ ENNReal.ofReal (h n x / ∫ y, h n y ∂μ)) →
      Tendsto νs atTop
        (𝓝 (@Measure.toProbabilityMeasure α _
          (μ.withDensity fun x ↦ ENNReal.ofReal (h₀ x / ∫ y, h₀ y ∂μ)) hh₀_prob)) := by
    intro νs hνs
    rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
    let f : ℕ → α → ℝ := fun n x ↦ h n x / ∫ y, h n y ∂μ
    let g : α → ℝ := fun x ↦ h₀ x / ∫ y, h₀ y ∂μ
    have hf_int : ∀ n, Integrable (f n) μ := fun n ↦ (hh_int n).div_const _
    have hg_int : Integrable g μ := hh₀_int.div_const _
    have hf_nn : ∀ n, 0 ≤ᵐ[μ] f n := fun n ↦ (hh_nn n).mono fun x hx ↦
      div_nonneg hx (integral_nonneg_of_ae (hh_nn n))
    have hg_nn : 0 ≤ᵐ[μ] g := hh₀_nn.mono fun x hx ↦ div_nonneg hx hpos.le
    have hf_fin : ∀ n, IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f n x)) := fun n ↦ by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hf_int n) (hf_nn n)]
      exact ENNReal.ofReal_lt_top
    let μs' : ℕ → FiniteMeasure α := fun n ↦
      ⟨μ.withDensity fun x ↦ ENNReal.ofReal (f n x), hf_fin n⟩
    have hL1_norm : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ∂μ) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs] using hL1
    have hμs'_tend := FiniteMeasure.tendsto_of_tendsto_integral_norm_sub
      (μs := μs') (ν := (@Measure.toProbabilityMeasure α _
        (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) hh₀_prob).toFiniteMeasure)
      hf_int hg_int hf_nn hg_nn (fun _ ↦ rfl) rfl hL1_norm
    refine hμs'_tend.congr' ?_
    filter_upwards [hνs] with n hn
    exact FiniteMeasure.toMeasure_injective hn.symm
  refine ⟨hev_pos, hL1, hweak_gen, fun ψ hψ_meas hψG ↦ ?_⟩
  obtain ⟨hψ_tend, hψ_bdd⟩ :=
    tendsto_integral_mul_div_of_dominated_convergence hh_meas hh_nn hG hdom hlim hpos hψ_meas hψG
  have hG_nn : 0 ≤ ∫ x, |ψ x| * G x ∂μ :=
    integral_nonneg_of_ae ((hh₀_nn.and (by
      filter_upwards [hlim, ae_all_iff.2 hdom] with x hx hn
      exact le_of_tendsto' hx hn)).mono fun x ⟨h1, h2⟩ ↦
      mul_nonneg (abs_nonneg _) (h1.trans h2))
  exact ⟨hψ_tend, 2 * (∫ x, |ψ x| * G x ∂μ) / ∫ y, h₀ y ∂μ,
    div_nonneg (mul_nonneg two_pos.le hG_nn) hpos.le, hψ_bdd⟩

end UnnormalizedDominated

/-! ### 4. Nontrivial witness and sharpness counterexample on `ℝ` -/

section Witnesses

/-- **Nontrivial witness on `ℝ`.** The unnormalized Gaussian-modulated sequence
`h n x = exp (-x ^ 2 / 2) * (1 + sin x ^ 2 / (n + 1))` on `(ℝ, volume)` is dominated by the
integrable envelope `G x = 2 * exp (-x ^ 2 / 2)`, converges pointwise to `h₀ x = exp (-x ^ 2 / 2)`
with `∫ h₀ = √(2 * π) > 0`, and satisfies `L¹` normalized density convergence and weak
convergence in `ProbabilityMeasure ℝ`. -/
theorem exists_nontrivial_tendsto_probabilityMeasure_withDensity_unnormalized :
    ∃ (α : Type) (_ : TopologicalSpace α) (_ : MeasurableSpace α) (_ : BorelSpace α)
      (_ : Nontrivial α) (μ : Measure α) (h : ℕ → α → ℝ) (h₀ G : α → ℝ),
      (∀ n, AEStronglyMeasurable (h n) μ) ∧
      (∀ n, 0 ≤ᵐ[μ] h n) ∧
      Integrable G μ ∧
      (∀ n, ∀ᵐ x ∂μ, h n x ≤ G x) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (h₀ x))) ∧
      0 < ∫ x, h₀ x ∂μ ∧
      Tendsto (fun n ↦ ∫ x, |h n x / (∫ y, h n y ∂μ) - h₀ x / (∫ y, h₀ y ∂μ)| ∂μ)
        atTop (𝓝 0) := by
  let h₀ : ℝ → ℝ := fun x ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  let G : ℝ → ℝ := fun x ↦ 2 * h₀ x
  let h : ℕ → ℝ → ℝ := fun n x ↦ h₀ x * (1 + Real.sin x ^ 2 / ((n : ℝ) + 1))
  have hh₀_int : Integrable h₀ volume := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hG_int : Integrable G volume := hh₀_int.const_mul 2
  have hh_meas : ∀ n, AEStronglyMeasurable (h n) volume := fun n ↦ by
    dsimp only [h, h₀]; fun_prop
  have hh_nn : ∀ n, 0 ≤ᵐ[volume] h n := fun n ↦ ae_of_all _ fun x ↦
    mul_nonneg (Real.exp_nonneg _)
      (add_nonneg zero_le_one (div_nonneg (sq_nonneg _) (by positivity)))
  have hdom : ∀ n, ∀ᵐ x ∂volume, h n x ≤ G x := fun n ↦ ae_of_all _ fun x ↦ by
    dsimp only [h, G]
    have hsin : Real.sin x ^ 2 / ((n : ℝ) + 1) ≤ 1 := by
      have h1 : Real.sin x ^ 2 ≤ 1 := Real.sin_sq_le_one x
      exact (div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans h1
    nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * x ^ 2)]
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ h n x) atTop (𝓝 (h₀ x)) := ae_of_all _ fun x ↦ by
    have hinv : Tendsto (fun n : ℕ ↦ Real.sin x ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hadd : Tendsto (fun n : ℕ ↦ 1 + Real.sin x ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    simpa only [h, add_zero, mul_one] using hadd.const_mul (h₀ x)
  have hpos : 0 < ∫ x, h₀ x := by
    have heq : (∫ x : ℝ, h₀ x) = Real.sqrt (Real.pi / (1 / 2 : ℝ)) := by
      simpa only [h₀, neg_mul] using integral_gaussian (1 / 2 : ℝ)
    rw [heq]
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos (by norm_num))
  obtain ⟨_, hL1⟩ := tendsto_integral_abs_sub_div_of_dominated_convergence
    hh_meas hh_nn hG_int hdom hlim hpos
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, volume,
    h, h₀, G, hh_meas, hh_nn, hG_int, hdom, hlim, hpos, hL1⟩

/-- **Sharpness of integral convergence in Scheffé's lemma.** On `(ℝ, volume)`, the sliding
unit-mass indicator densities `f n = (Icc (n : ℝ) ((n : ℝ) + 1)).indicator 1` are nonnegative,
integrable with `∫ f n = 1`, and converge pointwise everywhere to `g = 0`, yet
`∫ x, |f n x - g x| = 1` does not converge to `0`. -/
theorem exists_tendsto_ae_withDensity_not_tendsto_integral_abs_sub :
    ∃ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
      (∀ n, Integrable (f n) volume) ∧ Integrable g volume ∧
      (∀ n, 0 ≤ᵐ[volume] f n) ∧ (0 ≤ᵐ[volume] g) ∧
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
      ¬ Tendsto (fun n ↦ ∫ x, |f n x - g x|) atTop (𝓝 0) := by
  let f : ℕ → ℝ → ℝ := fun n ↦ (Icc (n : ℝ) ((n : ℝ) + 1)).indicator fun _ ↦ 1
  let g : ℝ → ℝ := fun _ ↦ 0
  have hf_int : ∀ n, Integrable (f n) volume := fun n ↦
    (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have hf_nn : ∀ n, 0 ≤ᵐ[volume] f n := fun n ↦ ae_of_all _ fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hpt : ∀ x : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := fun x ↦ by
    refine tendsto_nhds_of_eventually_eq ?_
    obtain ⟨N, hN⟩ := exists_nat_gt x
    filter_upwards [eventually_ge_atTop N] with n hn
    have hxn : x < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    have hnot : x ∉ Icc (n : ℝ) ((n : ℝ) + 1) := fun hx ↦ not_le_of_gt hxn hx.1
    simp [f, g, Set.indicator_of_notMem hnot]
  have hint_one : ∀ n : ℕ, ∫ x, |f n x - g x| = 1 := fun n ↦ by
    have hcongr : (fun x ↦ |f n x - g x|) = f n := by
      funext x
      simp only [g, sub_zero, abs_eq_self]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    rw [hcongr, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Icc]
    simp
  refine ⟨f, g, hf_int, integrable_zero _ _ _, hf_nn, ae_of_all _ (fun _ ↦ le_rfl), hpt, ?_⟩
  simp_rw [hint_one]
  intro htend
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at h10

end Witnesses

end MeasureTheory

end
