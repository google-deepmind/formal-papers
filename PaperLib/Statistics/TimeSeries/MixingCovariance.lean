module

public import PaperLib.Statistics.TimeSeries.Mixing
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Ibragimov–Davydov Mixing Covariance Inequalities and Partial-Sum Variance Bounds

This module establishes the bounded $\alpha$-mixing and $L^1$–$L^\infty$ $\phi$-mixing
covariance inequalities of Ibragimov and Davydov via conditional-expectation sign-set
conditioning, and derives finite-horizon and summable-mixing linear partial-sum variance bounds
for bounded measurable processes.

## Main declarations

- `ProbabilityTheory.abs_covariance_le_four_mul_alphaMixing`: bounded $\alpha$-mixing covariance
  inequality $|\mathrm{Cov}(U, V)| \le 4\,\alpha(\mathcal{A}, \mathcal{B})\,M_U M_V$.
- `ProbabilityTheory.abs_covariance_le_two_mul_phiMixing`: Ibragimov $L^1$–$L^\infty$
  $\phi$-mixing covariance inequality
  $|\mathrm{Cov}(U, V)| \le 2\,\phi(\mathcal{A}, \mathcal{B})\,\mathbb{E}[|U|]\,M_V$.
- `ProbabilityTheory.variance_sum_range_le_of_processAlphaMixing`,
  `ProbabilityTheory.variance_sum_range_le_tsum_processAlphaMixing`: finite-horizon and linear
  partial-sum variance bounds under $\alpha$-mixing.

## References

* Duc Trong Dang, Van Ha Hoang, Phuc Hung Thai, *Nonparametric density estimation for stationary
  processes under multiplicative measurement errors*, arXiv:2403.13410 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-! ### Ibragimov–Davydov bounded and $L^1$–$L^\infty$ covariance inequalities -/

section CovarianceInequalities

variable {Ω : Type*} {mA mB mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma nonneg_of_ae_abs_le [IsProbabilityMeasure μ] {f : Ω → ℝ} {M : ℝ}
    (hb : ∀ᵐ ω ∂μ, |f ω| ≤ M) : 0 ≤ M := by
  have hne : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  rcases hb.exists with ⟨ω, hω⟩
  exact (abs_nonneg (f ω)).trans hω

private lemma integrable_mul_of_integrable_of_ae_abs_le
    {f g : Ω → ℝ} {M : ℝ} (hf : Integrable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hbg : ∀ᵐ ω ∂μ, |g ω| ≤ M) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  refine (hf.norm.mul_const M).mono' (hf.aestronglyMeasurable.mul hg_meas) ?_
  filter_upwards [hbg] with ω hω
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)

private lemma covariance_eq_integral_mul_sub [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} {MV : ℝ} (hUint : Integrable U μ)
    (hVmeas : AEStronglyMeasurable V μ) (hbV : ∀ᵐ ω ∂μ, |V ω| ≤ MV) :
    cov[U, V; μ] = ∫ ω, U ω * (V ω - μ[V]) ∂μ := by
  have hVint : Integrable V μ :=
    Integrable.of_bound hVmeas MV (by simpa only [Real.norm_eq_abs] using hbV)
  have hVsub_bdd : ∀ᵐ ω ∂μ, |V ω - μ[V]| ≤ MV + |μ[V]| := by
    filter_upwards [hbV] with ω hω
    linarith [abs_sub (V ω) μ[V]]
  have hint1 : Integrable (fun ω ↦ U ω * (V ω - μ[V])) μ :=
    integrable_mul_of_integrable_of_ae_abs_le hUint
      (hVmeas.sub aestronglyMeasurable_const) hVsub_bdd
  have hint2 : Integrable (fun ω ↦ μ[U] * (V ω - μ[V])) μ :=
    (hVint.sub (integrable_const _)).const_mul _
  have hzero : ∫ ω, μ[U] * (V ω - μ[V]) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hVint (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self, mul_zero]
  calc
    cov[U, V; μ] = ∫ ω, (U ω * (V ω - μ[V]) - μ[U] * (V ω - μ[V])) ∂μ := by
      rw [covariance]; congr 1 with ω; ring
    _ = ∫ ω, U ω * (V ω - μ[V]) ∂μ - ∫ ω, μ[U] * (V ω - μ[V]) ∂μ := integral_sub hint1 hint2
    _ = ∫ ω, U ω * (V ω - μ[V]) ∂μ := by rw [hzero, sub_zero]

/-- Core sign-set conditioning bound: for integrable `W` and essentially `MV`-bounded
`mB`-strongly measurable `V`, conditioning on `{ω | 0 ≤ μ[W - ∫ W | mB] ω} ∈ mB` bounds
`∫ (W - ∫ W) * V` by `2 * MV * (∫_B W - μ.real B * ∫ W)`. -/
private lemma exists_measurableSet_integral_sub_mean_mul_le [IsProbabilityMeasure μ]
    (hmB : mB ≤ mΩ) {W V : Ω → ℝ} {MV : ℝ}
    (hW : Integrable W μ) (hV : StronglyMeasurable[mB] V)
    (hbV : ∀ᵐ ω ∂μ, |V ω| ≤ MV) :
    ∃ B : Set Ω, MeasurableSet[mB] B ∧
      ∫ ω, (W ω - ∫ x, W x ∂μ) * V ω ∂μ ≤
        2 * MV * ((∫ ω in B, W ω ∂μ) - μ.real B * ∫ x, W x ∂μ) := by
  have hMV : 0 ≤ MV := nonneg_of_ae_abs_le hbV
  set mW := ∫ x, W x ∂μ
  set Wc : Ω → ℝ := fun ω ↦ W ω - mW
  have hWc : Integrable Wc μ := hW.sub (integrable_const mW)
  set Z : Ω → ℝ := μ[Wc | mB]
  have hZm : StronglyMeasurable[mB] Z := stronglyMeasurable_condExp
  have hZint : Integrable Z μ := integrable_condExp
  let B : Set Ω := {ω | 0 ≤ Z ω}
  have hBmB : MeasurableSet[mB] B := measurableSet_le measurable_const hZm.measurable
  have hBm : MeasurableSet B := hmB B hBmB
  refine ⟨B, hBmB, ?_⟩
  have hVm : AEStronglyMeasurable V μ := (hV.mono hmB).aestronglyMeasurable
  have hWcV : Integrable (Wc * V) μ := integrable_mul_of_integrable_of_ae_abs_le hWc hVm hbV
  have hZV : Integrable (Z * V) μ := integrable_mul_of_integrable_of_ae_abs_le hZint hVm hbV
  have htower : ∫ ω, Wc ω * V ω ∂μ = ∫ ω, Z ω * V ω ∂μ :=
    (integral_condExp hmB).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hV hWcV hWc))
  have hbound : ∫ ω, Z ω * V ω ∂μ ≤ MV * ∫ ω, |Z ω| ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hZV (hZint.abs.const_mul MV) ?_
    filter_upwards [hbV] with ω hω
    calc
      Z ω * V ω ≤ |Z ω * V ω| := le_abs_self _
      _ = |Z ω| * |V ω| := abs_mul _ _
      _ ≤ |Z ω| * MV := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
      _ = MV * |Z ω| := mul_comm _ _
  have hZmean : ∫ ω, Z ω ∂μ = 0 := by
    rw [integral_condExp hmB]
    simp only [Wc]
    rw [integral_sub hW (integrable_const mW), integral_const, probReal_univ, one_smul, sub_self]
  have hsplit_Z : (∫ ω in B, Z ω ∂μ) + ∫ ω in Bᶜ, Z ω ∂μ = 0 := by
    rw [integral_add_compl hBm hZint, hZmean]
  have hpos_part : ∫ ω in B, |Z ω| ∂μ = ∫ ω in B, Z ω ∂μ :=
    setIntegral_congr_fun hBm fun _ hω ↦ abs_of_nonneg hω
  have hneg_part : ∫ ω in Bᶜ, |Z ω| ∂μ = -(∫ ω in Bᶜ, Z ω ∂μ) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hBm.compl fun _ hω ↦ abs_of_neg (not_le.mp hω)
  have habs_Z : ∫ ω, |Z ω| ∂μ = 2 * ∫ ω in B, Z ω ∂μ := by
    rw [← integral_add_compl hBm hZint.abs, hpos_part, hneg_part]; linarith
  have hsetB : ∫ ω in B, Z ω ∂μ = (∫ ω in B, W ω ∂μ) - μ.real B * mW := by
    rw [setIntegral_condExp hmB hWc hBmB]
    simp only [Wc]
    rw [integral_sub hW.integrableOn (integrable_const mW), setIntegral_const, smul_eq_mul]
  rw [htower]
  calc
    ∫ ω, Z ω * V ω ∂μ ≤ MV * ∫ ω, |Z ω| ∂μ := hbound
    _ = 2 * MV * ∫ ω in B, Z ω ∂μ := by rw [habs_Z]; ring
    _ = 2 * MV * ((∫ ω in B, W ω ∂μ) - μ.real B * mW) := by rw [hsetB]

private lemma setIntegral_sub_mean_le_two_mul_alpha_phi [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) {V : Ω → ℝ} {MV : ℝ}
    (hV : StronglyMeasurable[mB] V) (hbV : ∀ᵐ ω ∂μ, |V ω| ≤ MV)
    {A : Set Ω} (hA : MeasurableSet[mA] A) :
    ∃ B : Set Ω, MeasurableSet[mB] B ∧
      ∫ ω in A, (V ω - μ[V]) ∂μ ≤ 2 * MV * (μ.real (A ∩ B) - μ.real B * μ.real A) := by
  have hAm : MeasurableSet A := hmA A hA
  have hVint : Integrable V μ :=
    Integrable.of_bound (hV.mono hmB).aestronglyMeasurable MV
      (by simpa only [Real.norm_eq_abs] using hbV)
  let W : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hWint : Integrable W μ := (integrable_const (1 : ℝ)).indicator hAm
  obtain ⟨B, hBmB, hBineq⟩ :=
    exists_measurableSet_integral_sub_mean_mul_le hmB hWint hV hbV
  refine ⟨B, hBmB, ?_⟩
  have hWmean : ∫ x, W x ∂μ = μ.real A := by
    simp only [W]; rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one]
  have hWB : ∫ ω in B, W ω ∂μ = μ.real (A ∩ B) := by
    simp only [W]
    rw [setIntegral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  have hWV : ∫ ω, (W ω - ∫ x, W x ∂μ) * V ω ∂μ = ∫ ω in A, (V ω - μ[V]) ∂μ := by
    have h1 : ∀ ω, W ω * V ω = A.indicator V ω := fun ω ↦ by
      by_cases hω : ω ∈ A <;> simp [W, hω]
    calc
      ∫ ω, (W ω - ∫ x, W x ∂μ) * V ω ∂μ
          = ∫ ω, (A.indicator V ω - μ.real A * V ω) ∂μ := by
            rw [hWmean]; congr 1 with ω; linarith [h1 ω]
      _ = (∫ ω, A.indicator V ω ∂μ) - ∫ ω, μ.real A * V ω ∂μ :=
            integral_sub (hVint.indicator hAm) (hVint.const_mul _)
      _ = (∫ ω in A, V ω ∂μ) - μ.real A * μ[V] := by
            rw [integral_indicator hAm, integral_const_mul]
      _ = ∫ ω in A, (V ω - μ[V]) ∂μ := by
            rw [integral_sub hVint.integrableOn (integrable_const _), setIntegral_const,
              smul_eq_mul]
  rwa [hWV, hWB, hWmean] at hBineq

/-- **Ibragimov–Davydov bounded $\alpha$-mixing covariance inequality**: for `mA`-strongly
measurable `U` and `mB`-strongly measurable `V` on a probability space with `|U| ≤ MU` and
`|V| ≤ MV` almost everywhere, `|cov[U, V; μ]| ≤ 4 * alphaMixing mA mB μ * MU * MV`. -/
theorem abs_covariance_le_four_mul_alphaMixing [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) {U V : Ω → ℝ} {MU MV : ℝ}
    (hU : StronglyMeasurable[mA] U) (hV : StronglyMeasurable[mB] V)
    (hbU : ∀ᵐ ω ∂μ, |U ω| ≤ MU) (hbV : ∀ᵐ ω ∂μ, |V ω| ≤ MV) :
    |cov[U, V; μ]| ≤ 4 * alphaMixing mA mB μ * MU * MV := by
  have hMU : 0 ≤ MU := nonneg_of_ae_abs_le hbU
  have hMV : 0 ≤ MV := nonneg_of_ae_abs_le hbV
  have hVint : Integrable V μ :=
    Integrable.of_bound (hV.mono hmB).aestronglyMeasurable MV
      (by simpa only [Real.norm_eq_abs] using hbV)
  have h_one_sided : ∀ {U' : Ω → ℝ}, StronglyMeasurable[mA] U' →
      (∀ᵐ ω ∂μ, |U' ω| ≤ MU) → cov[U', V; μ] ≤ 4 * alphaMixing mA mB μ * MU * MV := by
    intro U' hU' hbU'
    have hU'int : Integrable U' μ :=
      Integrable.of_bound (hU'.mono hmA).aestronglyMeasurable MU
        (by simpa only [Real.norm_eq_abs] using hbU')
    have hcov : cov[U', V; μ] = ∫ ω, (V ω - μ[V]) * U' ω ∂μ := by
      rw [covariance_eq_integral_mul_sub hU'int (hV.mono hmB).aestronglyMeasurable hbV]
      congr 1 with ω; ring
    obtain ⟨A, hAmA, hAineq⟩ := exists_measurableSet_integral_sub_mean_mul_le hmA hVint hU' hbU'
    obtain ⟨B, hBmB, hBineq⟩ := setIntegral_sub_mean_le_two_mul_alpha_phi hmA hmB hV hbV hAmA
    have hsetA : (∫ ω in A, V ω ∂μ) - μ.real A * μ[V] = ∫ ω in A, (V ω - μ[V]) ∂μ := by
      rw [integral_sub hVint.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul]
    have halpha : μ.real (A ∩ B) - μ.real B * μ.real A ≤ alphaMixing mA mB μ := by
      rw [mul_comm (μ.real B)]; exact (le_abs_self _).trans (le_alphaMixing hAmA hBmB)
    calc
      cov[U', V; μ] = ∫ ω, (V ω - μ[V]) * U' ω ∂μ := hcov
      _ ≤ 2 * MU * ∫ ω in A, (V ω - μ[V]) ∂μ := by rwa [← hsetA]
      _ ≤ 2 * MU * (2 * MV * (μ.real (A ∩ B) - μ.real B * μ.real A)) :=
          mul_le_mul_of_nonneg_left hBineq (by positivity)
      _ ≤ 2 * MU * (2 * MV * alphaMixing mA mB μ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left halpha (by positivity)) (by positivity)
      _ = 4 * alphaMixing mA mB μ * MU * MV := by ring
  rw [abs_le]
  refine ⟨?_, h_one_sided hU hbU⟩
  have hbnegU : ∀ᵐ ω ∂μ, |(-U) ω| ≤ MU := by
    filter_upwards [hbU] with ω hω using by simpa using hω
  have hneg := h_one_sided hU.neg hbnegU
  rw [covariance_neg_left] at hneg
  linarith

private lemma ae_le_const_of_forall_setIntegral_le [IsFiniteMeasure μ]
    (hmA : mA ≤ mΩ) {g : Ω → ℝ} {C : ℝ}
    (hg_meas : StronglyMeasurable[mA] g) (hg_int : Integrable g μ)
    (hset : ∀ A : Set Ω, MeasurableSet[mA] A → ∫ ω in A, g ω ∂μ ≤ C * μ.real A) :
    ∀ᵐ ω ∂μ, g ω ≤ C := by
  let Apos : Set Ω := {ω | C < g ω}
  have hApos_mA : MeasurableSet[mA] Apos := measurableSet_lt measurable_const hg_meas.measurable
  have hsub_int : IntegrableOn (fun ω ↦ g ω - C) Apos μ :=
    hg_int.integrableOn.sub (integrable_const _)
  have hle0 : ∫ ω in Apos, (g ω - C) ∂μ ≤ 0 := by
    rw [integral_sub hg_int.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul]
    linarith [hset Apos hApos_mA]
  have hnonneg : 0 ≤ᵐ[μ.restrict Apos] fun ω ↦ g ω - C :=
    (ae_restrict_mem (hmA Apos hApos_mA)).mono fun _ hω ↦ sub_nonneg.mpr (le_of_lt hω)
  have heq0 : ∫ ω in Apos, (g ω - C) ∂μ = 0 := le_antisymm hle0 (integral_nonneg_of_ae hnonneg)
  have hae0 : (fun ω ↦ g ω - C) =ᵐ[μ.restrict Apos] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hsub_int).mp heq0
  filter_upwards [ae_imp_of_ae_restrict hae0] with ω hω
  by_contra! hgt
  have hzero : g ω - C = 0 := hω hgt
  linarith

/-- **Ibragimov $L^1$–$L^\infty$ $\phi$-mixing covariance inequality**: for integrable
`mA`-strongly measurable `U` and essentially `MV`-bounded `mB`-strongly measurable `V` on a
probability space, `|cov[U, V; μ]| ≤ 2 * phiMixing mA mB μ * (∫ ω, |U ω| ∂μ) * MV`. -/
theorem abs_covariance_le_two_mul_phiMixing [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) {U V : Ω → ℝ} {MV : ℝ}
    (hU : StronglyMeasurable[mA] U) (hV : StronglyMeasurable[mB] V)
    (hUint : Integrable U μ) (hbV : ∀ᵐ ω ∂μ, |V ω| ≤ MV) :
    |cov[U, V; μ]| ≤ 2 * phiMixing mA mB μ * (∫ ω, |U ω| ∂μ) * MV := by
  have hMV : 0 ≤ MV := nonneg_of_ae_abs_le hbV
  have hVint : Integrable V μ :=
    Integrable.of_bound (hV.mono hmB).aestronglyMeasurable MV
      (by simpa only [Real.norm_eq_abs] using hbV)
  set Vc : Ω → ℝ := fun ω ↦ V ω - μ[V]
  have hVc_int : Integrable Vc μ := hVint.sub (integrable_const _)
  set D : Ω → ℝ := μ[Vc | mA]
  set C : ℝ := 2 * phiMixing mA mB μ * MV
  have hset_phi : ∀ {V' : Ω → ℝ}, StronglyMeasurable[mB] V' →
      (∀ᵐ ω ∂μ, |V' ω| ≤ MV) → ∀ A : Set Ω, MeasurableSet[mA] A →
        ∫ ω in A, (V' ω - μ[V']) ∂μ ≤ C * μ.real A := by
    intro V' hV' hbV' A hA
    obtain ⟨B, hBmB, hBineq⟩ := setIntegral_sub_mean_le_two_mul_alpha_phi hmA hmB hV' hbV' hA
    have hphi : μ.real (A ∩ B) - μ.real B * μ.real A ≤ phiMixing mA mB μ * μ.real A := by
      rw [mul_comm (μ.real B)]; exact (le_abs_self _).trans (mul_le_phiMixing_mul hA hBmB)
    calc
      ∫ ω in A, (V' ω - μ[V']) ∂μ ≤ 2 * MV * (μ.real (A ∩ B) - μ.real B * μ.real A) := hBineq
      _ ≤ 2 * MV * (phiMixing mA mB μ * μ.real A) :=
          mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = C * μ.real A := by ring
  have hC_pos : ∀ A : Set Ω, MeasurableSet[mA] A → ∫ ω in A, D ω ∂μ ≤ C * μ.real A := fun A hA ↦ by
    rw [setIntegral_condExp hmA hVc_int hA]; exact hset_phi hV hbV A hA
  have hC_neg : ∀ A : Set Ω, MeasurableSet[mA] A → ∫ ω in A, (-D) ω ∂μ ≤ C * μ.real A := by
    intro A hA
    have hbnegV : ∀ᵐ ω ∂μ, |(-V) ω| ≤ MV := by
      filter_upwards [hbV] with ω hω using by simpa using hω
    have hnegD : ∫ ω in A, (-D) ω ∂μ = ∫ ω in A, ((-V) ω - μ[-V]) ∂μ := by
      rw [Pi.neg_def, integral_neg, setIntegral_condExp hmA hVc_int hA, ← integral_neg]
      refine setIntegral_congr_fun (hmA A hA) fun ω _ ↦ ?_
      simp only [Vc, Pi.neg_apply, integral_neg]; ring
    rw [hnegD]
    exact hset_phi hV.neg hbnegV A hA
  have hD_abs : ∀ᵐ ω ∂μ, |D ω| ≤ C := by
    filter_upwards [
      ae_le_const_of_forall_setIntegral_le hmA stronglyMeasurable_condExp
        integrable_condExp hC_pos,
      ae_le_const_of_forall_setIntegral_le hmA stronglyMeasurable_condExp.neg
        integrable_condExp.neg hC_neg] with ω h1 h2
    exact abs_le.mpr ⟨by simp only [Pi.neg_apply] at h2; linarith, h1⟩
  have hVc_bdd : ∀ᵐ ω ∂μ, |Vc ω| ≤ MV + |μ[V]| := by
    filter_upwards [hbV] with ω hω; linarith [abs_sub (V ω) μ[V]]
  have hUVc_int : Integrable (U * Vc) μ :=
    integrable_mul_of_integrable_of_ae_abs_le hUint
      ((hV.mono hmB).aestronglyMeasurable.sub aestronglyMeasurable_const) hVc_bdd
  have hUD_int : Integrable (fun ω ↦ U ω * D ω) μ :=
    integrable_mul_of_integrable_of_ae_abs_le hUint
      (stronglyMeasurable_condExp.mono hmA).aestronglyMeasurable hD_abs
  have hcov_eq : cov[U, V; μ] = ∫ ω, U ω * D ω ∂μ := by
    rw [covariance_eq_integral_mul_sub hUint (hV.mono hmB).aestronglyMeasurable hbV]
    exact (integral_condExp hmA).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hU hUVc_int hVc_int))
  rw [hcov_eq]
  calc
    |∫ ω, U ω * D ω ∂μ| ≤ ∫ ω, |U ω * D ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ U ω * D ω)
    _ ≤ ∫ ω, |U ω| * C ∂μ := by
      refine integral_mono_ae hUD_int.abs (hUint.abs.mul_const C) ?_
      filter_upwards [hD_abs] with ω hω
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
    _ = (∫ ω, |U ω| ∂μ) * C := integral_mul_const C _
    _ = 2 * phiMixing mA mB μ * (∫ ω, |U ω| ∂μ) * MV := by simp only [C]; ring

end CovarianceInequalities

/-! ### Partial-sum variance bounds under $\alpha$-mixing -/

section PartialSumVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Finite-horizon partial-sum variance bound for an almost-everywhere bounded measurable process
`X : ℤ → Ω → ℝ` in terms of its lag-$k$ $\alpha$-mixing coefficients. -/
theorem variance_sum_range_le_of_processAlphaMixing [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {M : ℝ} (hmeas : ∀ t : ℤ, Measurable (X t))
    (hbdd : ∀ t : ℤ, ∀ᵐ ω ∂μ, |X t ω| ≤ M) (n : ℕ) :
    Var[∑ t ∈ Finset.range n, X (t : ℤ); μ] ≤
      (n : ℝ) * M ^ 2 +
        8 * M ^ 2 * ∑ t ∈ Finset.range n, ∑ k ∈ Finset.Ico 1 (n - t), processAlphaMixing X μ k := by
  have hM : 0 ≤ M := nonneg_of_ae_abs_le (hbdd 0)
  have hmemLp : ∀ t : ℤ, MemLp (X t) 2 μ := fun t ↦
    MemLp.of_bound (hmeas t).aestronglyMeasurable M
      (by simpa only [Real.norm_eq_abs] using hbdd t)
  induction n with
  | zero => simp
  | succ n ih =>
    let S : Ω → ℝ := ∑ t ∈ Finset.range n, X (t : ℤ)
    have hSLp : MemLp S 2 μ := memLp_finsetSum' (Finset.range n) fun t _ ↦ hmemLp (t : ℤ)
    have hsum_eq : (∑ t ∈ Finset.range (n + 1), X (t : ℤ)) = S + X (n : ℤ) :=
      Finset.sum_range_succ (fun t : ℕ ↦ X (t : ℤ)) n
    have hvar_X : Var[X (n : ℤ); μ] ≤ M ^ 2 := by
      have hsq_bdd : ∀ᵐ ω ∂μ, (X (n : ℤ) ω) ^ 2 ≤ M ^ 2 := by
        filter_upwards [hbdd (n : ℤ)] with ω hω
        rw [← sq_abs (X (n : ℤ) ω)]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2
      calc
        Var[X (n : ℤ); μ] ≤ ∫ ω, (X (n : ℤ) ω) ^ 2 ∂μ :=
          variance_le_expectation_sq (hmeas (n : ℤ)).aestronglyMeasurable
        _ ≤ ∫ _, M ^ 2 ∂μ :=
          integral_mono_ae (hmemLp (n : ℤ)).integrable_sq (integrable_const _) hsq_bdd
        _ = M ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    have hcov_sum :
        cov[S, X (n : ℤ); μ] ≤
          ∑ t ∈ Finset.range n, 4 * M ^ 2 * processAlphaMixing X μ (n - t) := by
      rw [show S = ∑ t ∈ Finset.range n, X (t : ℤ) from rfl,
        covariance_sum_left' (X := fun t : ℕ ↦ X (t : ℤ))
          (fun t _ ↦ hmemLp (t : ℤ)) (hmemLp (n : ℤ))]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have htn : t < n := Finset.mem_range.mp ht
      have hlag : (t : ℤ) + ((n - t : ℕ) : ℤ) = (n : ℤ) := by omega
      have hUt : StronglyMeasurable[pastSigma X (t : ℤ)] (X (t : ℤ)) :=
        (measurable_pastSigma_self X (t : ℤ)).stronglyMeasurable
      have hVn : StronglyMeasurable[futureSigma X ((t : ℤ) + ((n - t : ℕ) : ℤ))] (X (n : ℤ)) := by
        rw [hlag]; exact (measurable_futureSigma_self X (n : ℤ)).stronglyMeasurable
      have hcov_t :=
        abs_covariance_le_four_mul_alphaMixing (pastSigma_le hmeas (t : ℤ))
          (futureSigma_le hmeas ((t : ℤ) + ((n - t : ℕ) : ℤ))) hUt hVn
          (hbdd (t : ℤ)) (hbdd (n : ℤ))
      have hmod := alphaMixing_pastSigma_futureSigma_le X μ (t : ℤ) (n - t)
      have h4 : 0 ≤ 4 * M * M := by positivity
      calc
        cov[X (t : ℤ), X (n : ℤ); μ] ≤ |cov[X (t : ℤ), X (n : ℤ); μ]| := le_abs_self _
        _ ≤ 4 * alphaMixing (pastSigma X (t : ℤ))
              (futureSigma X ((t : ℤ) + ((n - t : ℕ) : ℤ))) μ * M * M := hcov_t
        _ ≤ 4 * processAlphaMixing X μ (n - t) * M * M := by nlinarith
        _ = 4 * M ^ 2 * processAlphaMixing X μ (n - t) := by ring
    have hrhs_step :
        (∑ t ∈ Finset.range (n + 1), ∑ k ∈ Finset.Ico 1 (n + 1 - t), processAlphaMixing X μ k) =
          (∑ t ∈ Finset.range n, ∑ k ∈ Finset.Ico 1 (n - t), processAlphaMixing X μ k) +
            ∑ t ∈ Finset.range n, processAlphaMixing X μ (n - t) := by
      rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, Finset.Ico_self, Finset.sum_empty,
        add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htn : t < n := Finset.mem_range.mp ht
      rw [show n + 1 - t = (n - t) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    rw [hsum_eq, variance_add hSLp (hmemLp (n : ℤ)), hrhs_step]
    have hmul_sum :
        2 * (∑ t ∈ Finset.range n, 4 * M ^ 2 * processAlphaMixing X μ (n - t)) =
          8 * M ^ 2 * ∑ t ∈ Finset.range n, processAlphaMixing X μ (n - t) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    push_cast; linarith

/-- Linear-in-$n$ partial-sum variance bound for an almost-everywhere bounded measurable process
under summability of positive-lag strong mixing coefficients
`Summable (fun k : ℕ ↦ processAlphaMixing X μ (k + 1))`. -/
theorem variance_sum_range_le_tsum_processAlphaMixing [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {M : ℝ} (hmeas : ∀ t : ℤ, Measurable (X t))
    (hbdd : ∀ t : ℤ, ∀ᵐ ω ∂μ, |X t ω| ≤ M)
    (hsum : Summable (fun k : ℕ ↦ processAlphaMixing X μ (k + 1))) (n : ℕ) :
    Var[∑ t ∈ Finset.range n, X (t : ℤ); μ] ≤
      (n : ℝ) * M ^ 2 * (1 + 8 * ∑' k : ℕ, processAlphaMixing X μ (k + 1)) := by
  have hbase := variance_sum_range_le_of_processAlphaMixing (μ := μ) hmeas hbdd n
  have hinner : ∀ t ∈ Finset.range n,
      (∑ k ∈ Finset.Ico 1 (n - t), processAlphaMixing X μ k) ≤
        ∑' k : ℕ, processAlphaMixing X μ (k + 1) := by
    intro t _
    rw [Finset.sum_Ico_eq_sum_range, show (∑ j ∈ Finset.range (n - t - 1),
      processAlphaMixing X μ (1 + j)) =
        ∑ j ∈ Finset.range (n - t - 1), processAlphaMixing X μ (j + 1) from
      Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j]]
    exact hsum.sum_le_tsum (Finset.range (n - t - 1)) fun j _ ↦
      processAlphaMixing_nonneg X μ (j + 1)
  have houter :
      (∑ t ∈ Finset.range n, ∑ k ∈ Finset.Ico 1 (n - t), processAlphaMixing X μ k) ≤
        (n : ℝ) * ∑' k : ℕ, processAlphaMixing X μ (k + 1) :=
    (Finset.sum_le_sum hinner).trans (by simp)
  have hscaled := mul_le_mul_of_nonneg_left houter (show 0 ≤ 8 * M ^ 2 by positivity)
  have hring :
      (n : ℝ) * M ^ 2 + 8 * M ^ 2 * ((n : ℝ) * ∑' k : ℕ, processAlphaMixing X μ (k + 1)) =
        (n : ℝ) * M ^ 2 * (1 + 8 * ∑' k : ℕ, processAlphaMixing X μ (k + 1)) := by ring
  linarith

end PartialSumVariance

end ProbabilityTheory
