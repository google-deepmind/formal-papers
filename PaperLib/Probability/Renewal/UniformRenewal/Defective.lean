module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Renewal.Equation

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Subprobability Renewal Equations and Asymptotic Limits

This module develops renewal measures, renewal equations, and dominated-convergence asymptotic
limits for general subprobability Borel measures $\mu$ on $\mathbb{R}_{\ge 0}$ satisfying
$\mu(\mathbb{R}_{\ge 0}) < 1$ (without requiring $\mu(\{0\}) = 0$).

1. **Finite total mass of subprobability renewal measures**: for any measure $\mu$ on a measurable
   additive monoid $\alpha$ with $\mu(\alpha) < 1$, each convolution power has total mass
   $\mu^{*n}(\alpha) = \mu(\alpha)^n$ and the renewal measure $U = \sum_{n=0}^\infty \mu^{*n}$ is
   a finite measure of total mass $(1 - \mu(\alpha))^{-1} < \infty$.
2. **Existence, uniqueness, and initial value for subprobability renewal equations**: on
   $\mathbb{R}_{\ge 0}$, every locally bounded measurable forcing $z : \mathbb{R}_{\ge 0} \to
   \mathbb{R}$ admits $Z = z * U$ as the unique locally bounded measurable solution of
   $Z = z + Z * \mu$.
3. **Subprobability renewal limit theorem**: if $z : \mathbb{R}_{\ge 0} \to \mathbb{R}$ is
   measurable, globally bounded, and satisfies $\lim_{t \to \infty} z(t) = L$, then
   $\lim_{t \to \infty} (z * U)(t) = L / (1 - \mu(\mathbb{R}_{\ge 0}))$, and the same limit holds
   for every locally bounded measurable solution $Z$ of $Z = z + Z * \mu$.

## Main declarations

- `MeasureTheory.Measure.convolutionPower_univ`,
  `MeasureTheory.Measure.renewalMeasure_univ_of_lt_one`,
  `MeasureTheory.Measure.renewalMeasure_univ_lt_top`,
  `MeasureTheory.Measure.isFiniteMeasure_renewalMeasure_of_lt_one`,
  `MeasureTheory.Measure.renewalMeasure_real_univ_of_lt_one`: exact total mass and finiteness of
  subprobability renewal measures.
- `TauCeti.Probability.existsUnique_eq_add_renewalConv_of_lt_one`: existence and uniqueness of
  locally bounded measurable solutions to $Z = z + Z * \mu$ when $\mu(\mathbb{R}_{\ge 0}) < 1$.
- `TauCeti.Probability.tendsto_renewalConv_renewalMeasure_of_lt_one`,
  `TauCeti.Probability.tendsto_of_eq_add_renewalConv_of_lt_one`: subprobability renewal limit
  theorem for $z * U$ and for arbitrary locally bounded measurable solutions of $Z = z + Z * \mu$.
- `TauCeti.Probability.tendsto_renewalConv_half_dirac_one`,
  `TauCeti.Probability.renewalMeasure_univ_dirac_eq_top`: positive subprobability witness and
  critical mass-$1$ sharpness witness.

## References

* Volker Betz, Steffen Polzer, *A functional central limit theorem for Polaron path measures*,
  arXiv:2106.06447 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

section SubprobabilityMass

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α]

private lemma conv_univ {μ ν : Measure α} [SFinite ν] :
    (μ ∗ ν) Set.univ = μ Set.univ * ν Set.univ := by
  rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod]

/-- On any measurable additive monoid, the total mass of the `n`-th convolution power of an
s-finite measure `μ` is `(μ Set.univ) ^ n`. -/
@[simp]
theorem convolutionPower_univ (μ : Measure α) [SFinite μ] (n : ℕ) :
    μ.convolutionPower n Set.univ = (μ Set.univ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [convolutionPower_succ, conv_univ, ih, pow_succ]

/-- For any measure `μ` with `μ Set.univ < 1`, the renewal measure `μ.renewalMeasure` has total
mass `(1 - μ Set.univ)⁻¹`. -/
theorem renewalMeasure_univ_of_lt_one {μ : Measure α} (hμ : μ Set.univ < 1) :
    μ.renewalMeasure Set.univ = (1 - μ Set.univ)⁻¹ := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_le le_top⟩
  rw [renewalMeasure_apply]
  simp_rw [convolutionPower_univ]
  exact ENNReal.tsum_geometric (μ Set.univ)

/-- For any measure `μ` with `μ Set.univ < 1`, the renewal measure `μ.renewalMeasure` has finite
total mass. -/
theorem renewalMeasure_univ_lt_top {μ : Measure α} (hμ : μ Set.univ < 1) :
    μ.renewalMeasure Set.univ < ∞ := by
  rw [renewalMeasure_univ_of_lt_one hμ, ENNReal.inv_lt_top]
  exact tsub_pos_iff_lt.2 hμ

/-- For any measure `μ` with `μ Set.univ < 1`, `μ.renewalMeasure` is a finite measure. -/
theorem isFiniteMeasure_renewalMeasure_of_lt_one {μ : Measure α} (hμ : μ Set.univ < 1) :
    IsFiniteMeasure μ.renewalMeasure :=
  ⟨renewalMeasure_univ_lt_top hμ⟩

/-- Real total mass of `μ.renewalMeasure` for a subprobability measure `μ Set.univ < 1`:
`μ.renewalMeasure.real Set.univ = (1 - μ.real Set.univ)⁻¹`. -/
theorem renewalMeasure_real_univ_of_lt_one {μ : Measure α} (hμ : μ Set.univ < 1) :
    μ.renewalMeasure.real Set.univ = (1 - μ.real Set.univ)⁻¹ := by
  have hfin : μ Set.univ ≠ ∞ := (hμ.trans_le le_top).ne
  have hsub_ne_zero : 1 - μ Set.univ ≠ 0 := (tsub_pos_iff_lt.2 hμ).ne'
  rw [measureReal_def, renewalMeasure_univ_of_lt_one hμ, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le hμ.le ENNReal.one_ne_top, ENNReal.toReal_one, measureReal_def]

end SubprobabilityMass

end MeasureTheory.Measure

namespace TauCeti.Probability

section SubprobabilityRenewal

/-- **Subprobability Renewal Equation Existence and Uniqueness.** For any Borel measure `μ` on
`ℝ≥0` with `μ Set.univ < 1` and any measurable locally bounded forcing `z : ℝ≥0 → ℝ`, the
convolution `Z = renewalConv z μ.renewalMeasure` is the unique measurable locally bounded solution
of `Z = z + renewalConv Z μ`. -/
theorem existsUnique_eq_add_renewalConv_of_lt_one {μ : Measure ℝ≥0} (hμ : μ Set.univ < 1)
    {z : ℝ≥0 → ℝ} (hz_meas : Measurable z) (hz_bdd : ∀ T, ∃ C, ∀ s ≤ T, |z s| ≤ C) :
    ∃! Z : ℝ≥0 → ℝ,
      (Measurable Z ∧ (∀ T, ∃ C, ∀ s ≤ T, |Z s| ≤ C)) ∧ Z = z + renewalConv Z μ := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_le le_top⟩
  have : IsFiniteMeasure μ.renewalMeasure := Measure.isFiniteMeasure_renewalMeasure_of_lt_one hμ
  refine ⟨renewalConv z μ.renewalMeasure, ⟨⟨measurable_renewalConv hz_meas _, fun T ↦ ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨C, hC⟩ := hz_bdd T
    exact ⟨C * μ.renewalMeasure.real (Iic T),
      fun s hs ↦ abs_renewalConv_le hC measure_Iic_lt_top.ne hs⟩
  · ext t
    obtain ⟨C, hC⟩ := hz_bdd t
    exact renewalConv_renewalMeasure_eq_add hz_meas hC
  · rintro Z ⟨⟨hZ_meas, hZ_bdd⟩, hZ_eq⟩
    exact eq_renewalConv_renewalMeasure hz_meas hz_bdd hZ_meas hZ_bdd hZ_eq

/-- **Subprobability Renewal Limit Theorem (Convolution Form).** Let `μ` be a Borel measure on
`ℝ≥0` with `μ Set.univ < 1`. If `z : ℝ≥0 → ℝ` is measurable, globally bounded
(`∃ M, ∀ t, |z t| ≤ M`), and converges as `t → ∞` to `L : ℝ`, then
`renewalConv z μ.renewalMeasure t` converges as `t → ∞` to `L / (1 - μ.real Set.univ)`. -/
theorem tendsto_renewalConv_renewalMeasure_of_lt_one {μ : Measure ℝ≥0} (hμ : μ Set.univ < 1)
    {z : ℝ≥0 → ℝ} (hz_meas : Measurable z) (hz_bdd : ∃ M, ∀ t, |z t| ≤ M)
    {L : ℝ} (hz_lim : Tendsto z atTop (𝓝 L)) :
    Tendsto (renewalConv z μ.renewalMeasure) atTop (𝓝 (L / (1 - μ.real Set.univ))) := by
  have : IsFiniteMeasure μ.renewalMeasure := Measure.isFiniteMeasure_renewalMeasure_of_lt_one hμ
  obtain ⟨M, hM⟩ := hz_bdd
  have hM0 : 0 ≤ M := (abs_nonneg (z 0)).trans (hM 0)
  let F : ℝ≥0 → ℝ≥0 → ℝ := fun t s ↦ (Iic t).indicator (fun u ↦ z (t - u)) s
  have hconv_eq : renewalConv z μ.renewalMeasure = fun t ↦ ∫ s, F t s ∂μ.renewalMeasure := by
    ext t
    exact renewalConv_eq_integral_indicator z μ.renewalMeasure t
  rw [hconv_eq]
  have hF_meas (t : ℝ≥0) : AEStronglyMeasurable (F t) μ.renewalMeasure :=
    ((hz_meas.comp (measurable_const.sub measurable_id)).indicator
      measurableSet_Iic).aestronglyMeasurable
  have hF_bdd (t : ℝ≥0) : ∀ᵐ s ∂μ.renewalMeasure, ‖F t s‖ ≤ M := by
    refine ae_of_all _ fun s ↦ ?_
    dsimp only [F]
    by_cases hs : s ≤ t
    · simp only [indicator_of_mem (mem_Iic.2 hs), Real.norm_eq_abs]
      exact hM (t - s)
    · rw [indicator_of_notMem (show s ∉ Iic t from hs), norm_zero]
      exact hM0
  have hF_lim : ∀ᵐ s ∂μ.renewalMeasure, Tendsto (fun t ↦ F t s) atTop (𝓝 L) := by
    refine ae_of_all _ fun s ↦ ?_
    have hsub_top : Tendsto (fun t : ℝ≥0 ↦ t - s) atTop atTop := by
      refine tendsto_atTop.2 fun b ↦ ?_
      filter_upwards [eventually_ge_atTop (b + s)] with t ht
      exact le_tsub_of_add_le_right ht
    refine (hz_lim.comp hsub_top).congr' ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    simp [F, indicator_of_mem (mem_Iic.2 ht)]
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bdd) (integrable_const M) hF_lim
  have hconst : ∫ _ : ℝ≥0, L ∂μ.renewalMeasure = L / (1 - μ.real Set.univ) := by
    rw [integral_const, smul_eq_mul, Measure.renewalMeasure_real_univ_of_lt_one hμ, mul_comm,
      div_eq_mul_inv]
  rwa [hconst] at hdct

/-- **Subprobability Renewal Limit Theorem (Solution Form).** Let `μ` be a Borel measure on `ℝ≥0`
with `μ Set.univ < 1`, let `z : ℝ≥0 → ℝ` be measurable, globally bounded, and satisfy
`Tendsto z atTop (𝓝 L)`, and let `Z : ℝ≥0 → ℝ` be any measurable locally bounded solution of
`Z = z + renewalConv Z μ`. Then `Tendsto Z atTop (𝓝 (L / (1 - μ.real Set.univ)))`. -/
theorem tendsto_of_eq_add_renewalConv_of_lt_one {μ : Measure ℝ≥0} (hμ : μ Set.univ < 1)
    {z Z : ℝ≥0 → ℝ} (hz_meas : Measurable z) (hz_bdd : ∃ M, ∀ t, |z t| ≤ M)
    {L : ℝ} (hz_lim : Tendsto z atTop (𝓝 L))
    (hZ_meas : Measurable Z) (hZ_bdd : ∀ T, ∃ C, ∀ s ≤ T, |Z s| ≤ C)
    (hZ_eq : Z = z + renewalConv Z μ) :
    Tendsto Z atTop (𝓝 (L / (1 - μ.real Set.univ))) := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_le le_top⟩
  have : IsFiniteMeasure μ.renewalMeasure := Measure.isFiniteMeasure_renewalMeasure_of_lt_one hμ
  obtain ⟨M, hM⟩ := hz_bdd
  have hZ_conv : Z = renewalConv z μ.renewalMeasure :=
    eq_renewalConv_renewalMeasure hz_meas (fun _ ↦ ⟨M, fun s _ ↦ hM s⟩) hZ_meas hZ_bdd hZ_eq
  rw [hZ_conv]
  exact tendsto_renewalConv_renewalMeasure_of_lt_one hμ hz_meas ⟨M, hM⟩ hz_lim

/-- Positive witness for subprobability renewal asymptotics: for the defective measure
`(2⁻¹ : ℝ≥0∞) • Measure.dirac 1` of mass `1 / 2 < 1` and constant forcing `1`, the renewal
convolution converges to `2`. -/
theorem tendsto_renewalConv_half_dirac_one :
    Tendsto (renewalConv (fun _ : ℝ≥0 ↦ (1 : ℝ))
      (((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ≥0)).renewalMeasure)) atTop (𝓝 2) := by
  let μ : Measure ℝ≥0 := (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ≥0)
  have hmass : μ Set.univ = 2⁻¹ := by simp [μ]
  have hlt : μ Set.univ < 1 := by
    rw [hmass]
    exact ENNReal.inv_lt_one.2 (by norm_num)
  have hreal : (1 : ℝ) / (1 - μ.real Set.univ) = 2 := by
    rw [measureReal_def, hmass]
    norm_num
  rw [← hreal]
  exact tendsto_renewalConv_renewalMeasure_of_lt_one hlt measurable_const
    ⟨1, fun _ ↦ by norm_num⟩ tendsto_const_nhds

/-- Sharpness witness at critical mass `1`: for the probability point mass `Measure.dirac a` on
`ℝ≥0`, the renewal measure has infinite total mass `∞`, showing `μ Set.univ < 1` is indispensable
for finiteness of `μ.renewalMeasure`. -/
theorem renewalMeasure_univ_dirac_eq_top (a : ℝ≥0) :
    (Measure.dirac a).renewalMeasure Set.univ = ∞ := by
  rw [Measure.renewalMeasure_apply]
  simp [Measure.convolutionPower_dirac]

end SubprobabilityRenewal

end TauCeti.Probability
