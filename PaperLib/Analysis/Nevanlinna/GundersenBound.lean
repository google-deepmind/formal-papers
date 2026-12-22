module

public import PaperLib.Analysis.Nevanlinna.Defs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.DyadicMarkov
import PaperLib.Analysis.Nevanlinna.PoissonJensen
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.PSeries

/-!
# Gundersen's Pointwise Logarithmic-Derivative Estimates

This module establishes Gundersen's pointwise logarithmic-derivative estimates for meromorphic
functions of finite Nevanlinna order on `ℂ`, showing that for every `ε > 0` and integers
`0 ≤ j < k`, `‖deriv f z / f z‖ ≤ ‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)` and
`‖iteratedDeriv k f z / iteratedDeriv j f z‖ ≤`
`‖z‖ ^ ((k - j) * ((nevanlinnaOrder f).toReal - 1 + ε))`
away from a measurable exceptional radial set `E ⊆ Set.Ioi 1` of finite logarithmic measure.

## Main declarations

* `ValueDistribution.exists_hasFiniteLogMeasure_norm_logDeriv_le`: Gundersen's pointwise estimate
  for the first logarithmic derivative `deriv f z / f z`.
* `ValueDistribution.exists_hasFiniteLogMeasure_norm_iteratedDeriv_div_le`: Gundersen's pointwise
  estimate for higher logarithmic-derivative quotients `iteratedDeriv k f z / iteratedDeriv j f z`.

## References

* Rachid Bellaama, Benharrat Belaïdi, *Lower Bound Estimates of the Order of Meromorphic
  Solutions to Non-Homogeneous Linear Differential-Difference Equations*, arXiv:2106.00101
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal

namespace ValueDistribution

/-! ### Private Measure, Poisson–Jensen, and Telescoping Helpers -/

private lemma hasFiniteLogMeasure_biUnion_finset {ι : Type*} (s : Finset ι) {E : ι → Set ℝ}
    (hE : ∀ i ∈ s, HasFiniteLogMeasure (E i)) :
    HasFiniteLogMeasure (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    exact (hE a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))

private lemma summable_three_div_add_sq (m₀ : ℕ) :
    Summable (fun k : ℕ ↦ (3 : ℝ) / (((m₀ + k : ℕ) : ℝ) + 1) ^ 2) := by
  have h1 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + (m₀ + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (m₀ + 1)).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact (h1.mul_left 3).congr fun k ↦ by push_cast; ring

private lemma norm_herglotz_circleAverage_le_dyadic {f : ℂ → ℂ} (hf : Meromorphic f)
    {m : ℕ} {R : ℝ} {z : ℂ} (hRm_lo : 4 * (2 : ℝ) ^ m < R) (hRm_hi : R < 5 * (2 : ℝ) ^ m)
    (hzm_hi : ‖z‖ ≤ (2 : ℝ) ^ (m + 1)) :
    ‖circleAverage (fun ζ ↦ (2 * ζ / (ζ - z) ^ 2) * (Real.log ‖f ζ‖ : ℂ)) 0 R‖ ≤
      (3 * ((2 : ℝ) ^ m)⁻¹) * (2 * characteristic f ⊤ R +
        max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2pow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
  have hR_pos : 0 < R := by linarith
  have hR_ge1 : 1 ≤ R := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
    linarith
  have hR_sub_ge : 2 * (2 : ℝ) ^ m ≤ R - ‖z‖ := by linarith
  have hker_le : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R|,
      ‖(2 * ζ / (ζ - z) ^ 2) * (Real.log ‖f ζ‖ : ℂ)‖ ≤
        (3 * ((2 : ℝ) ^ m)⁻¹) * |Real.log ‖f ζ‖| := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ = R := by
      simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hR_pos] using hζ
    have hsub_ge : 2 * (2 : ℝ) ^ m ≤ ‖ζ - z‖ := by
      linarith [norm_sub_norm_le ζ z, hζ_norm]
    have hnum_le : ‖2 * ζ‖ ≤ 10 * (2 : ℝ) ^ m := by
      rw [norm_mul, Complex.norm_ofNat, hζ_norm]
      linarith
    have hden_ge : (2 * (2 : ℝ) ^ m) ^ 2 ≤ ‖(ζ - z) ^ 2‖ := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (by positivity) hsub_ge 2
    have hfrac_le : ‖2 * ζ / (ζ - z) ^ 2‖ ≤ 3 * ((2 : ℝ) ^ m)⁻¹ := by
      rw [norm_div]
      refine (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans ?_
      have hid : 10 * (2 : ℝ) ^ m / (2 * (2 : ℝ) ^ m) ^ 2 = (10 / 4 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
        field_simp [h2m_pos.ne']
        ring
      rw [hid]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hfrac_le (abs_nonneg _)
  have hlog_int : CircleIntegrable (fun ζ : ℂ ↦ |Real.log ‖f ζ‖|) 0 R :=
    hf.meromorphicOn.circleIntegrable_log_norm.abs
  have hcont_ker : ContinuousOn (fun ζ : ℂ ↦ ‖2 * ζ / (ζ - z) ^ 2‖) (Metric.sphere (0 : ℂ) |R|) :=
    continuous_norm.comp_continuousOn <| ContinuousOn.div (by fun_prop) (by fun_prop) fun ζ hζ ↦
      pow_ne_zero 2 <| sub_ne_zero.mpr fun h ↦ by
        have hζ_norm : ‖ζ‖ = R := by
          simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hR_pos] using hζ
        linarith [h ▸ hζ_norm]
  have hnorm_int : CircleIntegrable
      (fun ζ : ℂ ↦ ‖(2 * ζ / (ζ - z) ^ 2) * (Real.log ‖f ζ‖ : ℂ)‖) 0 R :=
    (circleIntegrable_congr (fun ζ _ ↦ by
      simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs] :
        EqOn _ _ _)).mp (hlog_int.continuousOn_mul hcont_ker)
  have hrhs_int : CircleIntegrable (fun ζ ↦ (3 * ((2 : ℝ) ^ m)⁻¹) • |Real.log ‖f ζ‖|) 0 R :=
    hlog_int.const_smul (a := 3 * ((2 : ℝ) ^ m)⁻¹)
  have havg_le : ‖circleAverage (fun ζ ↦ (2 * ζ / (ζ - z) ^ 2) * (Real.log ‖f ζ‖ : ℂ)) 0 R‖ ≤
      (3 * ((2 : ℝ) ^ m)⁻¹) * (proximity f ⊤ R + proximity f 0 R) := by
    refine norm_circleAverage_le_circleAverage_norm.trans ?_
    refine (circleAverage_mono hnorm_int hrhs_int fun ζ hζ ↦ ?_).trans_eq ?_
    · simpa only [smul_eq_mul] using hker_le ζ hζ
    · rw [circleAverage_fun_smul, smul_eq_mul, circleAverage_abs_log_norm_eq hf]
  rw [← proximity_inv] at havg_le
  have hm1 : proximity f ⊤ R ≤ characteristic f ⊤ R :=
    le_add_of_nonneg_right (logCounting_nonneg hR_ge1)
  have hm2 : proximity f⁻¹ ⊤ R ≤ characteristic f⁻¹ ⊤ R :=
    le_add_of_nonneg_right (logCounting_nonneg hR_ge1)
  have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := R))).1
  refine havg_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma tendsto_log_cube_div_rpow {η : ℝ} (hη : 0 < η) (C : ℝ) :
    Tendsto (fun r : ℝ ↦ C * (Real.log r) ^ 3 / r ^ η) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ (Real.log r / r ^ (η / 3)) ^ 3) atTop (𝓝 ((0 : ℝ) ^ 3)) :=
    ((isLittleO_log_rpow_atTop (div_pos hη three_pos)).tendsto_div_nhds_zero).pow 3
  rw [zero_pow (by norm_num)] at h1
  have h2 : Tendsto (fun r : ℝ ↦ C * (Real.log r / r ^ (η / 3)) ^ 3) atTop (𝓝 0) := by
    simpa using h1.const_mul C
  refine h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  have hrpow : (r ^ (η / 3)) ^ 3 = r ^ η := by
    rw [← Real.rpow_natCast (r ^ (η / 3)) 3, ← Real.rpow_mul hr.le]
    norm_num
  dsimp only
  rw [div_pow, hrpow, mul_div_assoc]

private lemma iteratedDeriv_eventuallyEq_zero_of_codiscrete {g : ℂ → ℂ}
    (hg : g =ᶠ[codiscrete ℂ] 0) (n : ℕ) :
    iteratedDeriv n g =ᶠ[codiscrete ℂ] 0 := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ n ih =>
    rw [iteratedDeriv_succ]
    simpa [deriv_const] using ih.codiscrete_deriv

private lemma not_codiscrete_deriv_iteratedDeriv {f : ℂ → ℂ} {l k : ℕ} (hlk : l < k)
    (hk : ¬ (iteratedDeriv k f =ᶠ[codiscrete ℂ] 0)) :
    ¬ (deriv (iteratedDeriv l f) =ᶠ[codiscrete ℂ] 0) := by
  intro hderiv0
  apply hk
  have hk_eq : k = (k - (l + 1)) + (l + 1) := by omega
  have hfn : iteratedDeriv k f = iteratedDeriv (k - (l + 1)) (deriv (iteratedDeriv l f)) := by
    conv_lhs =>
      rw [hk_eq, iteratedDeriv_eq_iterate, Function.iterate_add_apply, ← iteratedDeriv_eq_iterate,
        ← iteratedDeriv_eq_iterate, iteratedDeriv_succ]
  rw [hfn]
  exact iteratedDeriv_eventuallyEq_zero_of_codiscrete hderiv0 (k - (l + 1))

private lemma iteratedDeriv_div_eq_prod {f : ℂ → ℂ} {z : ℂ} {j k : ℕ} (hjk : j ≤ k)
    (hj0 : iteratedDeriv j f z ≠ 0)
    (hIco : ∀ l ∈ Finset.Ico j k, iteratedDeriv l f z ≠ 0) :
    iteratedDeriv k f z / iteratedDeriv j f z =
      ∏ l ∈ Finset.Ico j k, (deriv (iteratedDeriv l f) z / iteratedDeriv l f z) := by
  induction k, hjk using Nat.le_induction with
  | base => simp [div_self hj0]
  | @succ m hjm ih =>
    have hm_ne : iteratedDeriv m f z ≠ 0 :=
      hIco m (Finset.mem_Ico.mpr ⟨hjm, Nat.lt_succ_self m⟩)
    have ih' := ih fun l hl ↦ hIco l (Finset.Ico_subset_Ico_right (Nat.le_succ m) hl)
    rw [Finset.prod_Ico_succ_top hjm, ← ih', iteratedDeriv_succ, mul_comm,
      div_mul_div_cancel₀ hm_ne]

/-! ### Gundersen's Pointwise Logarithmic-Derivative Estimates -/

/-- **Gundersen's pointwise estimate for the first logarithmic derivative**: for every meromorphic
function `f : ℂ → ℂ` of finite Nevanlinna order `nevanlinnaOrder f < ⊤` and every `ε > 0`, there
exists a measurable subset `E ⊆ Set.Ioi 1` of finite logarithmic measure
(`MeasureTheory.HasFiniteLogMeasure E`) such that for every `z : ℂ` with `1 < ‖z‖` and
`‖z‖ ∉ E`, whenever `deriv f` is not codiscretely zero `f` is analytic and nonzero at `z`, and
`‖deriv f z / f z‖ ≤ ‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)`. -/
theorem exists_hasFiniteLogMeasure_norm_logDeriv_le
    {f : ℂ → ℂ} (hf : Meromorphic f) (hfin : nevanlinnaOrder f < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ E →
        (¬ (deriv f =ᶠ[codiscrete ℂ] 0) → AnalyticAt ℂ f z ∧ f z ≠ 0) ∧
          ‖deriv f z / f z‖ ≤ ‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε) := by
  classical
  by_cases hderiv0 : deriv f =ᶠ[codiscrete ℂ] 0
  · let E : Set ℝ := ((fun z : ℂ ↦ ‖z‖) '' {z : ℂ | deriv f z ≠ 0}) ∩ Set.Ioi 1
    have hE_cnt : E.Countable :=
      ((countable_setOf_not_of_eventually_codiscrete hderiv0).image _).mono Set.inter_subset_left
    have hE_log : HasFiniteLogMeasure E :=
      (hasFiniteLogMeasure_norm_image_of_eventually_codiscrete hderiv0).mono Set.inter_subset_left
    refine ⟨E, Set.inter_subset_right, hE_cnt.measurableSet, hE_log, fun z hz1 hzE ↦ ?_⟩
    refine ⟨fun hne ↦ absurd hderiv0 hne, ?_⟩
    have hdz : deriv f z = 0 := by
      by_contra hne
      exact hzE ⟨⟨z, hne, rfl⟩, hz1⟩
    rw [hdz, zero_div, norm_zero]
    exact Real.rpow_nonneg (zero_lt_one.trans hz1).le _
  have hne : ¬ (f =ᶠ[codiscrete ℂ] 0) := fun hf0 ↦
    hderiv0 (by simpa [deriv_const] using hf0.codiscrete_deriv)
  have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := fun u htop ↦
    hne (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨u, htop⟩)
  have han : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f z :=
    hf.meromorphicOn.analyticAt_mem_codiscreteWithin
  have hne0 : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
    hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u
  have hgood : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f z ∧ f z ≠ 0 := han.and hne0
  let E₀ : Set ℝ :=
    ((fun z : ℂ ↦ ‖z‖) '' {z : ℂ | ¬ (AnalyticAt ℂ f z ∧ f z ≠ 0)}) ∩ Set.Ioi 1
  have hE₀_cnt : E₀.Countable :=
    ((countable_setOf_not_of_eventually_codiscrete hgood).image _).mono Set.inter_subset_left
  have hE₀_meas : MeasurableSet E₀ := hE₀_cnt.measurableSet
  have hE₀_log : HasFiniteLogMeasure E₀ :=
    (hasFiniteLogMeasure_norm_image_of_eventually_codiscrete hgood).mono Set.inter_subset_left
  let ρ : ℝ := (nevanlinnaOrder f).toReal
  let η : ℝ := ε / 2
  have hρ_nn : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hη_pos : 0 < η := half_pos hε
  have hρη_pos : 0 < ρ + η := add_pos_of_nonneg_of_pos hρ_nn hη_pos
  obtain ⟨Rstar, hRstar⟩ := eventually_atTop.mp (eventually_characteristic_le_rpow hfin hη_pos)
  let m₁ : ℕ := ⌈max Rstar 2⌉₊ + 1
  have hm₁_ge1 : 1 ≤ m₁ := by dsimp only [m₁]; omega
  have hm₁_pow : max Rstar 2 ≤ (2 : ℝ) ^ m₁ := by
    have h1 : max Rstar 2 ≤ (m₁ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact h1.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hR_ex : ∀ m : ℕ, ∃ R ∈ Set.Ioo (4 * (2 : ℝ) ^ m) (5 * (2 : ℝ) ^ m),
      ∀ ζ ∈ Metric.sphere (0 : ℂ) R, MeromorphicOn.divisor f Set.univ ζ = 0 := fun m ↦
    exists_radius_no_divisor_on_sphere hf (by positivity) (by
      have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      linarith)
  choose R hR_mem hR_sph using hR_ex
  have hD_fin : ∀ m : ℕ, (divisor f (Metric.closedBall (0 : ℂ) (R m))).support.Finite :=
    fun m ↦ (divisor f (Metric.closedBall (0 : ℂ) (R m))).finiteSupport
      (isCompact_closedBall 0 (R m))
  let S : ℕ → Finset ℂ := fun m ↦ (hD_fin m).toFinset
  let w : ℕ → ℂ → ℝ := fun m a ↦ |(divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ)|
  have hw : ∀ m : ℕ, ∀ a ∈ S m, 0 ≤ w m a := fun _ _ _ ↦ abs_nonneg _
  have hmarkov_ex : ∀ m : ℕ, ∃ E : Set ℝ, MeasurableSet E ∧
      E ⊆ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) ∧
      volume E ≤ ENNReal.ofReal (3 * (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) ∧
      logMeasure E ≤ ENNReal.ofReal (3 / ((m : ℝ) + 1) ^ 2) ∧
      ∀ r ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), r ∉ E →
        let δ : ℝ := (2 : ℝ) ^ m / (((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1))
        let W : ℝ := ∑ a ∈ S m, w m a
        let M : ℝ := 2 * ((m : ℝ) + 1) ^ 2 * W / (2 : ℝ) ^ m *
          Real.log (1 + ((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1))
        (∀ a ∈ S m, δ ≤ |r - ‖a‖|) ∧
        Complex.truncatedCauchyRadialSum (S m) (w m) δ r ≤ M ∧
        ∀ z : ℂ, ‖z‖ = r → (∑ a ∈ S m, w m a / ‖z - a‖) ≤ M := fun m ↦
    Complex.exists_measurableSet_dyadic_cauchy_markov m (S m) (hw m)
  choose Em hEm_meas hEm_sub _ hEm_log hEm_prop using hmarkov_ex
  let K_f : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hKf_nn : 0 ≤ K_f := (abs_nonneg _).trans (le_max_left _ _)
  let C₁ : ℝ := 4 * (10 : ℝ) ^ (ρ + η) + 2 * K_f + 1
  have hC₁_ge1 : 1 ≤ C₁ := by
    dsimp only [C₁]
    linarith [show (0 : ℝ) ≤ 4 * (10 : ℝ) ^ (ρ + η) by positivity]
  let C_M : ℝ := 8 / (Real.log 2) ^ 2 * (Real.log (2 * C₁) / Real.log 2 + (ρ + η + 2))
  let C₃ : ℝ := 2 * ((6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁) / (Real.log 2) ^ 3 + C₁ * C_M)
  have hbound_m : ∀ (m : ℕ), m₁ ≤ m → ∀ z : ℂ, (2 : ℝ) ^ m ≤ ‖z‖ → ‖z‖ ≤ (2 : ℝ) ^ (m + 1) →
      ‖z‖ ∉ Em m → AnalyticAt ℂ f z → f z ≠ 0 →
      ‖deriv f z / f z‖ ≤ C₃ * (Real.log ‖z‖) ^ 3 * ‖z‖ ^ (ρ - 1 + η) := by
    intro m hm z hzm_lo hzm_hi hz_notEm hfz hfz0
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m :=
      (le_max_right Rstar 2).trans (hm₁_pow.trans (pow_le_pow_right₀ (by norm_num) hm))
    have h2m_geR : Rstar ≤ (2 : ℝ) ^ m :=
      (le_max_left Rstar 2).trans (hm₁_pow.trans (pow_le_pow_right₀ (by norm_num) hm))
    have hz_ge2 : (2 : ℝ) ≤ ‖z‖ := h2m_ge2.trans hzm_lo
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_ge1 : (1 : ℝ) ≤ ‖z‖ := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_le : Real.log 2 ≤ Real.log ‖z‖ := Real.log_le_log zero_lt_two hz_ge2
    have hlogz_pos : 0 < Real.log ‖z‖ := hlog2_pos.trans_le hlog2_le
    have hone_le_div : 1 ≤ Real.log ‖z‖ / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlog2_le
    have hpow_ge1 : 1 ≤ ‖z‖ ^ (ρ + η) := Real.one_le_rpow hz_ge1 hρη_pos.le
    have h2m_pow_ge1 : 1 ≤ ((2 : ℝ) ^ m) ^ (ρ + η) :=
      Real.one_le_rpow (by linarith) hρη_pos.le
    have h2m_rpow_le : ((2 : ℝ) ^ m) ^ (ρ + η) ≤ ‖z‖ ^ (ρ + η) :=
      Real.rpow_le_rpow h2m_pos.le hzm_lo hρη_pos.le
    have h2pow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    have h2m_inv_le : ((2 : ℝ) ^ m)⁻¹ ≤ 2 * ‖z‖⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ h2m_pos hz_pos]
      linarith
    have hRm_lo : 4 * (2 : ℝ) ^ m < R m := (hR_mem m).1
    have hRm_hi : R m < 5 * (2 : ℝ) ^ m := (hR_mem m).2
    have hRm_pos : 0 < R m := by linarith
    have hRm_ge1 : 1 ≤ R m := by linarith
    have hRm_geR : Rstar ≤ R m := h2m_geR.trans (by linarith)
    have h2Rm_geR : Rstar ≤ 2 * R m := by linarith
    have hRm_sub_ge : 2 * (2 : ℝ) ^ m ≤ R m - ‖z‖ := by linarith
    have hz_ball : z ∈ Metric.ball (0 : ℂ) (R m) := mem_ball_zero_iff.mpr (by linarith)
    have hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) (R m),
        divisor f (Metric.closedBall (0 : ℂ) (R m)) ζ = 0 := fun ζ hζ ↦ by
      have hf_cb : MeromorphicOn f (Metric.closedBall (0 : ℂ) (R m)) := fun u _ ↦ hf u
      rw [MeromorphicOn.divisor_apply hf_cb (Metric.sphere_subset_closedBall hζ),
        ← MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ ζ)]
      exact hR_sph m ζ hζ
    have hpj := deriv_div_eq_poisson_jensen hRm_pos (fun u _ ↦ hf u)
      (fun u _ ↦ hntop u) hsph hz_ball hfz hfz0
    have hS_ball : ∀ a ∈ S m, ‖a‖ < R m := fun a ha ↦ by
      have ha_supp : a ∈ (divisor f (Metric.closedBall (0 : ℂ) (R m))).support :=
        (hD_fin m).mem_toFinset.mp ha
      have ha_le : ‖a‖ ≤ R m := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          (divisor f (Metric.closedBall (0 : ℂ) (R m))).supportWithinDomain ha_supp
      refine lt_of_le_of_ne ha_le fun heq ↦ ha_supp ?_
      exact hsph a (by simpa [Metric.mem_sphere, dist_zero_right] using heq)
    have hsum_eq :
        ∑ᶠ a ∈ Metric.ball (0 : ℂ) (R m),
          (divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℂ) *
            ((z - a)⁻¹ + starRingEnd ℂ a / ((R m : ℂ) ^ 2 - starRingEnd ℂ a * z)) =
        ∑ a ∈ S m,
          (divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℂ) *
            ((z - a)⁻¹ + starRingEnd ℂ a / ((R m : ℂ) ^ 2 - starRingEnd ℂ a * z)) := by
      refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
        (fun a ha ↦ mem_ball_zero_iff.mpr (hS_ball a ha))
      simp only [Set.mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
      exact (hD_fin m).mem_toFinset.mpr ha.2.1
    have hTRm_le : characteristic f ⊤ (R m) ≤ (5 : ℝ) ^ (ρ + η) * ((2 : ℝ) ^ m) ^ (ρ + η) := by
      have h1 := hRstar (R m) hRm_geR
      have h2 : (R m) ^ (ρ + η) ≤ (5 * (2 : ℝ) ^ m) ^ (ρ + η) :=
        Real.rpow_le_rpow hRm_pos.le hRm_hi.le hρη_pos.le
      exact h1.trans (h2.trans_eq (Real.mul_rpow (by norm_num) h2m_pos.le))
    have hI_le : ‖circleAverage (fun ζ ↦ (2 * ζ / (ζ - z) ^ 2) * (Real.log ‖f ζ‖ : ℂ)) 0
        (R m)‖ ≤ (6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f) * ((2 : ℝ) ^ m) ^ (ρ + η) *
          ((2 : ℝ) ^ m)⁻¹ := by
      have h0 := norm_herglotz_circleAverage_le_dyadic hf hRm_lo hRm_hi hzm_hi
      have hK_le : K_f ≤ K_f * ((2 : ℝ) ^ m) ^ (ρ + η) := le_mul_of_one_le_right hKf_nn h2m_pow_ge1
      have h1 : 2 * characteristic f ⊤ (R m) + K_f ≤
          (2 * (5 : ℝ) ^ (ρ + η) + K_f) * ((2 : ℝ) ^ m) ^ (ρ + η) := by
        linarith
      exact h0.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
    let W : ℝ := ∑ a ∈ S m, w m a
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hT2Rm_le : characteristic f ⊤ (2 * R m) ≤
        (10 : ℝ) ^ (ρ + η) * ((2 : ℝ) ^ m) ^ (ρ + η) := by
      have h1 := hRstar (2 * R m) h2Rm_geR
      have h2 : (2 * R m) ^ (ρ + η) ≤ (10 * (2 : ℝ) ^ m) ^ (ρ + η) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hρη_pos.le
      exact h1.trans (h2.trans_eq (Real.mul_rpow (by norm_num) h2m_pos.le))
    have hW_le : W ≤ (4 * (10 : ℝ) ^ (ρ + η) + 2 * K_f) * ((2 : ℝ) ^ m) ^ (ρ + η) := by
      have hsum := (sum_abs_divisor_closedBall_le_characteristic hf hRm_ge1
        (by linarith : R m < 2 * R m) (hD_fin m)).2
      have hratio : 2 * R m / (2 * R m - R m) = 2 := by field_simp [hRm_pos.ne']; ring
      rw [hratio] at hsum
      have hK_le : K_f ≤ K_f * ((2 : ℝ) ^ m) ^ (ρ + η) := le_mul_of_one_le_right hKf_nn h2m_pow_ge1
      exact hsum.trans (by linarith)
    have hW_le_C1 : W ≤ C₁ * ((2 : ℝ) ^ m) ^ (ρ + η) := by
      dsimp only [C₁]; linarith
    have hcard_le_W : ((S m).card : ℝ) ≤ W := by
      calc ((S m).card : ℝ)
          = ∑ _ ∈ S m, (1 : ℝ) := by simp
        _ ≤ ∑ a ∈ S m, w m a := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have ha_ne : divisor f (Metric.closedBall (0 : ℂ) (R m)) a ≠ 0 :=
              (hD_fin m).mem_toFinset.mp ha
            dsimp only [w]
            exact_mod_cast Int.one_le_abs ha_ne
    have hS1_le : ((S m).card : ℝ) + 1 ≤ C₁ * ‖z‖ ^ (ρ + η) := by
      have h1 : ((S m).card : ℝ) + 1 ≤ C₁ * ((2 : ℝ) ^ m) ^ (ρ + η) := by
        dsimp only [C₁]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2m_rpow_le (by linarith))
    have htail_le : ∑ a ∈ S m, w m a *
        ‖starRingEnd ℂ a / ((R m : ℂ) ^ 2 - starRingEnd ℂ a * z)‖ ≤
          C₁ * ((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹ := by
      have hterm : ∑ a ∈ S m, w m a *
          ‖starRingEnd ℂ a / ((R m : ℂ) ^ 2 - starRingEnd ℂ a * z)‖ ≤
            ∑ a ∈ S m, w m a * ((2 : ℝ) ^ m)⁻¹ := by
        refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (hw m a ha)
        have h1 := norm_conj_div_sq_sub_conj_mul_le (hS_ball a ha) le_rfl (by linarith : ‖z‖ < R m)
        have h2 : 1 / (R m - ‖z‖) ≤ ((2 : ℝ) ^ m)⁻¹ := by
          rw [one_div]
          exact inv_anti₀ h2m_pos (by linarith)
        exact h1.trans h2
      rw [← Finset.sum_mul] at hterm
      exact hterm.trans (mul_le_mul_of_nonneg_right hW_le_C1 (by positivity))
    have hcauchy_pt := ((hEm_prop m ‖z‖ ⟨hzm_lo, hzm_hi⟩ hz_notEm).2.2 z rfl)
    have hm1_le_log : (m : ℝ) + 1 ≤ (2 / Real.log 2) * Real.log ‖z‖ := by
      have hm_log : (m : ℝ) * Real.log 2 ≤ Real.log ‖z‖ := by
        have h1 := Real.log_le_log h2m_pos hzm_lo
        rwa [Real.log_pow] at h1
      have hm_div : (m : ℝ) ≤ Real.log ‖z‖ / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hm_log
      linarith [hone_le_div, show (2 / Real.log 2) * Real.log ‖z‖ =
        Real.log ‖z‖ / Real.log 2 + Real.log ‖z‖ / Real.log 2 by ring]
    have hm_sq_log : ((m : ℝ) + 1) ^ 2 ≤ (4 / (Real.log 2) ^ 2) * (Real.log ‖z‖) ^ 2 := by
      calc ((m : ℝ) + 1) ^ 2 ≤ ((2 / Real.log 2) * Real.log ‖z‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hm1_le_log 2
        _ = (4 / (Real.log 2) ^ 2) * (Real.log ‖z‖) ^ 2 := by ring
    have hm_le_z : (m : ℝ) + 1 ≤ ‖z‖ :=
      (by exact_mod_cast (Nat.lt_two_pow_self : m < 2 ^ m) : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m).trans
        hzm_lo
    have hm_sq_z : ((m : ℝ) + 1) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hm_le_z 2
    have hlog_arg_le : 1 + ((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1) ≤
        (2 * C₁) * ‖z‖ ^ (ρ + η + 2) := by
      have hrpow_id : ‖z‖ ^ 2 * ‖z‖ ^ (ρ + η) = ‖z‖ ^ (ρ + η + 2) := by
        rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hz_pos]
        congr 1; ring
      have h1_le : (1 : ℝ) ≤ C₁ * ‖z‖ ^ (ρ + η + 2) :=
        one_le_mul_of_one_le_of_one_le hC₁_ge1 (Real.one_le_rpow hz_ge1 (by positivity))
      have hprod : ((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1) ≤ ‖z‖ ^ 2 * (C₁ * ‖z‖ ^ (ρ + η)) :=
        mul_le_mul hm_sq_z hS1_le (by positivity) (by positivity)
      linarith [show ‖z‖ ^ 2 * (C₁ * ‖z‖ ^ (ρ + η)) = C₁ * ‖z‖ ^ (ρ + η + 2) by
        linear_combination C₁ * hrpow_id]
    have hlog_bd : Real.log (1 + ((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1)) ≤
        (Real.log (2 * C₁) / Real.log 2 + (ρ + η + 2)) * Real.log ‖z‖ := by
      have h1 := Real.log_le_log (by positivity) hlog_arg_le
      rw [Real.log_mul (by linarith : 2 * C₁ ≠ 0) (Real.rpow_pos_of_pos hz_pos _).ne',
        Real.log_rpow hz_pos] at h1
      have hlogC : Real.log (2 * C₁) ≤ (Real.log (2 * C₁) / Real.log 2) * Real.log ‖z‖ :=
        (le_mul_of_one_le_right (Real.log_nonneg (by linarith)) hone_le_div).trans_eq (by ring)
      linarith
    have hM_le : 2 * ((m : ℝ) + 1) ^ 2 * W / (2 : ℝ) ^ m *
        Real.log (1 + ((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1)) ≤
          C₁ * C_M * (Real.log ‖z‖) ^ 3 * ((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹ := by
      have hlog_nn : 0 ≤ Real.log (1 + ((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1)) :=
        Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      have hcoef : 2 * ((m : ℝ) + 1) ^ 2 *
          Real.log (1 + ((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1)) ≤
            C_M * (Real.log ‖z‖) ^ 3 := by
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hm_sq_log zero_le_two) hlog_bd hlog_nn
          (by positivity)
        exact h1.trans_eq (by dsimp only [C_M]; ring)
      have hW_div : W / (2 : ℝ) ^ m ≤ C₁ * ((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hW_le_C1 (by positivity)
      have hC_M_nn : 0 ≤ C_M := by
        dsimp only [C_M]
        exact mul_nonneg (by positivity)
          (add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le) (by positivity))
      calc 2 * ((m : ℝ) + 1) ^ 2 * W / (2 : ℝ) ^ m *
              Real.log (1 + ((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1))
          = (W / (2 : ℝ) ^ m) * (2 * ((m : ℝ) + 1) ^ 2 *
              Real.log (1 + ((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1))) := by ring
        _ ≤ (C₁ * ((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹) * (C_M * (Real.log ‖z‖) ^ 3) :=
            mul_le_mul hW_div hcoef (by positivity) (by positivity)
        _ = C₁ * C_M * (Real.log ‖z‖) ^ 3 * ((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹ := by ring
    have hcauchy_le : ∑ a ∈ S m, w m a / ‖z - a‖ ≤
        C₁ * C_M * (Real.log ‖z‖) ^ 3 * ((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹ :=
      hcauchy_pt.trans hM_le
    have hsum_bd : ‖∑ a ∈ S m, (divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℂ) *
        ((z - a)⁻¹ + starRingEnd ℂ a / ((R m : ℂ) ^ 2 - starRingEnd ℂ a * z))‖ ≤
          ∑ a ∈ S m, w m a / ‖z - a‖ +
          ∑ a ∈ S m, w m a * ‖starRingEnd ℂ a / ((R m : ℂ) ^ 2 - starRingEnd ℂ a * z)‖ := by
      refine (norm_sum_le (S m) _).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      dsimp only [w]
      rw [norm_mul, Complex.norm_intCast]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans_eq ?_
      rw [norm_inv, mul_add]
      simp only [div_eq_mul_inv]
    have hone_le_cube : (1 : ℝ) ≤ (Real.log ‖z‖) ^ 3 / (Real.log 2) ^ 3 := by
      rw [← div_pow]
      exact one_le_pow₀ hone_le_div
    have hA_le : (6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁) ≤
        ((6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁) / (Real.log 2) ^ 3) * (Real.log ‖z‖) ^ 3 := by
      have hc : 0 ≤ 6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁ := by positivity
      calc 6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁
          ≤ (6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁) * ((Real.log ‖z‖) ^ 3 / (Real.log 2) ^ 3) :=
            le_mul_of_one_le_right hc hone_le_cube
        _ = ((6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁) / (Real.log 2) ^ 3) * (Real.log ‖z‖) ^ 3 := by
            ring
    have hrpow_trans : ((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹ ≤ 2 * ‖z‖ ^ (ρ - 1 + η) := by
      calc ((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹
          ≤ ‖z‖ ^ (ρ + η) * (2 * ‖z‖⁻¹) :=
            mul_le_mul h2m_rpow_le h2m_inv_le (by positivity) (by positivity)
        _ = 2 * (‖z‖ ^ (ρ + η) * ‖z‖ ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
        _ = 2 * ‖z‖ ^ (ρ - 1 + η) := by
            rw [← Real.rpow_add hz_pos]; congr 2; ring
    have htot_dyadic : ‖deriv f z / f z‖ ≤
        ((6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁) / (Real.log 2) ^ 3 + C₁ * C_M) *
          (Real.log ‖z‖) ^ 3 * (((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹) := by
      rw [hpj, hsum_eq]
      have htri := (norm_add_le _ _).trans (add_le_add hI_le (hsum_bd.trans (add_le_add hcauchy_le
        htail_le)))
      have hrew : (6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f) * ((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹ +
          (C₁ * C_M * (Real.log ‖z‖) ^ 3 * ((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹ +
          C₁ * ((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹) =
          ((6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁) + C₁ * C_M * (Real.log ‖z‖) ^ 3) *
          (((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m)⁻¹) := by ring
      rw [hrew] at htri
      have hpre_le : (6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁) + C₁ * C_M * (Real.log ‖z‖) ^ 3 ≤
          ((6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁) / (Real.log 2) ^ 3 + C₁ * C_M) *
            (Real.log ‖z‖) ^ 3 := by
        linarith [hA_le, show
          ((6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁) / (Real.log 2) ^ 3 + C₁ * C_M) *
            (Real.log ‖z‖) ^ 3 =
          ((6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁) / (Real.log 2) ^ 3) * (Real.log ‖z‖) ^ 3 +
            C₁ * C_M * (Real.log ‖z‖) ^ 3 by ring]
      exact htri.trans (mul_le_mul_of_nonneg_right hpre_le (by positivity))
    refine htot_dyadic.trans ?_
    have hpre_nn : 0 ≤ ((6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f + C₁) / (Real.log 2) ^ 3 + C₁ * C_M) *
        (Real.log ‖z‖) ^ 3 := by
      have hC_M_nn : 0 ≤ C_M := by
        dsimp only [C_M]
        exact mul_nonneg (by positivity)
          (add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le) (by positivity))
      exact mul_nonneg (add_nonneg (by positivity) (mul_nonneg (by linarith) hC_M_nn))
        (pow_nonneg hlogz_pos.le 3)
    exact (mul_le_mul_of_nonneg_left hrpow_trans hpre_nn).trans_eq (by dsimp only [C₃]; ring)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_log_cube_div_rpow hη_pos C₃).eventually (Iic_mem_nhds zero_lt_one))
  let m₀ : ℕ := max m₁ (⌈R₀⌉₊ + 1)
  have hm₁_m₀ : m₁ ≤ m₀ := le_max_left _ _
  have hm₀_ge1 : 1 ≤ m₀ := hm₁_ge1.trans hm₁_m₀
  have hR₀_pow : R₀ ≤ (2 : ℝ) ^ m₀ := by
    have h1 : R₀ ≤ (m₀ : ℝ) :=
      (Nat.le_ceil R₀).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right m₁ _))
    exact h1.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  let E : Set ℝ := E₀ ∪ Set.Ioc (1 : ℝ) ((2 : ℝ) ^ m₀) ∪ ⋃ k : ℕ, Em (m₀ + k)
  have hE_sub : E ⊆ Set.Ioi 1 := by
    intro r hr
    rcases hr with (hr0 | hr1) | hr2
    · exact hr0.2
    · exact hr1.1
    · obtain ⟨k, hkr⟩ := Set.mem_iUnion.mp hr2
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (m₀ + k) := by
        have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m₀ + k) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      exact Set.mem_Ioi.mpr (by linarith [(hEm_sub (m₀ + k) hkr).1])
  have hE_meas : MeasurableSet E :=
    (hE₀_meas.union measurableSet_Ioc).union (MeasurableSet.iUnion fun k ↦ hEm_meas (m₀ + k))
  have hE₂_log : HasFiniteLogMeasure (⋃ k : ℕ, Em (m₀ + k)) :=
    HasFiniteLogMeasure.iUnion_of_summable (summable_three_div_add_sq m₀) fun k ↦ hEm_log (m₀ + k)
  have hE_log : HasFiniteLogMeasure E :=
    (hE₀_log.union (hasFiniteLogMeasure_Ioc 1 ((2 : ℝ) ^ m₀))).union hE₂_log
  refine ⟨E, hE_sub, hE_meas, hE_log, ?_⟩
  intro z hz1 hz_notE
  have hz_notE₀ : ‖z‖ ∉ E₀ := fun h ↦ hz_notE (Or.inl (Or.inl h))
  have hz_notE₁ : ‖z‖ ∉ Set.Ioc (1 : ℝ) ((2 : ℝ) ^ m₀) := fun h ↦ hz_notE (Or.inl (Or.inr h))
  have hz_notE₂ : ‖z‖ ∉ ⋃ k : ℕ, Em (m₀ + k) := fun h ↦ hz_notE (Or.inr h)
  have hfz_good : AnalyticAt ℂ f z ∧ f z ≠ 0 := by
    by_contra hbad
    exact hz_notE₀ ⟨⟨z, hbad, rfl⟩, hz1⟩
  refine ⟨fun _ ↦ hfz_good, ?_⟩
  have hz_gt_m₀ : (2 : ℝ) ^ m₀ < ‖z‖ := by
    by_contra! hle
    exact hz_notE₁ ⟨hz1, hle⟩
  have hex_pow : ∃ n : ℕ, ‖z‖ < (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, hn.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le)⟩
  let n : ℕ := Nat.find hex_pow
  have hn_gt : ‖z‖ < (2 : ℝ) ^ n := Nat.find_spec hex_pow
  have hm₀_lt_n : m₀ < n := by
    by_contra! hle
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m₀ := pow_le_pow_right₀ (by norm_num) hle
    linarith
  let m : ℕ := n - 1
  have hm₀_m : m₀ ≤ m := by omega
  have hm_succ : m + 1 = n := by omega
  have hzm_lo : (2 : ℝ) ^ m ≤ ‖z‖ := by
    by_contra! hlt
    exact Nat.find_min hex_pow (by omega : m < n) hlt
  have hzm_hi : ‖z‖ ≤ (2 : ℝ) ^ (m + 1) := (hm_succ ▸ hn_gt).le
  have hz_notEm : ‖z‖ ∉ Em m := fun hmem ↦ by
    apply hz_notE₂
    refine Set.mem_iUnion.mpr ⟨m - m₀, ?_⟩
    simpa [Nat.add_sub_cancel' hm₀_m] using hmem
  have hlog_le_1 : ‖deriv f z / f z‖ ≤ C₃ * (Real.log ‖z‖) ^ 3 * ‖z‖ ^ (ρ - 1 + η) :=
    hbound_m m (hm₁_m₀.trans hm₀_m) z hzm_lo hzm_hi hz_notEm hfz_good.1 hfz_good.2
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
  have hzη_pos : 0 < ‖z‖ ^ η := Real.rpow_pos_of_pos hz_pos η
  have hC₃_log_le : C₃ * (Real.log ‖z‖) ^ 3 ≤ ‖z‖ ^ η := by
    have hle1 := hR₀ ‖z‖ (hR₀_pow.trans hz_gt_m₀.le)
    exact (div_le_one hzη_pos).mp hle1
  calc ‖deriv f z / f z‖
      ≤ (C₃ * (Real.log ‖z‖) ^ 3) * ‖z‖ ^ (ρ - 1 + η) := hlog_le_1
    _ ≤ ‖z‖ ^ η * ‖z‖ ^ (ρ - 1 + η) :=
        mul_le_mul_of_nonneg_right hC₃_log_le (Real.rpow_nonneg hz_pos.le _)
    _ = ‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε) := by
        rw [← Real.rpow_add hz_pos]
        congr 1
        dsimp only [ρ, η]
        ring

/-- **Gundersen's pointwise estimate for higher logarithmic derivatives**: for every meromorphic
function `f : ℂ → ℂ` of finite Nevanlinna order `nevanlinnaOrder f < ⊤`, integers `j < k`, and
`ε > 0`, there exists a measurable subset `E ⊆ Set.Ioi 1` of finite logarithmic measure
(`MeasureTheory.HasFiniteLogMeasure E`) such that for every `z : ℂ` with `1 < ‖z‖` and `‖z‖ ∉ E`,
whenever `iteratedDeriv k f` is not codiscretely zero `iteratedDeriv j f` is analytic and nonzero at
`z`, and `‖iteratedDeriv k f z / iteratedDeriv j f z‖ ≤`
`‖z‖ ^ ((k - j) * ((nevanlinnaOrder f).toReal - 1 + ε))`. -/
theorem exists_hasFiniteLogMeasure_norm_iteratedDeriv_div_le
    {f : ℂ → ℂ} (hf : Meromorphic f) (hfin : nevanlinnaOrder f < ⊤)
    {j k : ℕ} (hjk : j < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ E →
        (¬ (iteratedDeriv k f =ᶠ[codiscrete ℂ] 0) →
          AnalyticAt ℂ (iteratedDeriv j f) z ∧ iteratedDeriv j f z ≠ 0) ∧
        ‖iteratedDeriv k f z / iteratedDeriv j f z‖ ≤
          ‖z‖ ^ (((k - j : ℕ) : ℝ) * ((nevanlinnaOrder f).toReal - 1 + ε)) := by
  classical
  by_cases hk0 : iteratedDeriv k f =ᶠ[codiscrete ℂ] 0
  · let E : Set ℝ := ((fun z : ℂ ↦ ‖z‖) '' {z : ℂ | iteratedDeriv k f z ≠ 0}) ∩ Set.Ioi 1
    have hE_cnt : E.Countable :=
      ((countable_setOf_not_of_eventually_codiscrete hk0).image _).mono Set.inter_subset_left
    have hE_log : HasFiniteLogMeasure E :=
      (hasFiniteLogMeasure_norm_image_of_eventually_codiscrete hk0).mono Set.inter_subset_left
    refine ⟨E, Set.inter_subset_right, hE_cnt.measurableSet, hE_log, fun z hz1 hzE ↦ ?_⟩
    refine ⟨fun hne ↦ absurd hk0 hne, ?_⟩
    have hkz : iteratedDeriv k f z = 0 := by
      by_contra hne
      exact hzE ⟨⟨z, hne, rfl⟩, hz1⟩
    rw [hkz, zero_div, norm_zero]
    exact Real.rpow_nonneg (zero_lt_one.trans hz1).le _
  have hstep : ∀ l : ℕ, ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ MeasurableSet E ∧ HasFiniteLogMeasure E ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ E →
        (¬ (deriv (iteratedDeriv l f) =ᶠ[codiscrete ℂ] 0) →
          AnalyticAt ℂ (iteratedDeriv l f) z ∧ iteratedDeriv l f z ≠ 0) ∧
        ‖deriv (iteratedDeriv l f) z / iteratedDeriv l f z‖ ≤
          ‖z‖ ^ ((nevanlinnaOrder (iteratedDeriv l f)).toReal - 1 + ε) := fun l ↦
    exists_hasFiniteLogMeasure_norm_logDeriv_le (meromorphic_iteratedDeriv hf l)
      ((nevanlinnaOrder_iteratedDeriv_le hf l).trans_lt hfin) hε
  choose El hEl_sub hEl_meas hEl_log hEl_prop using hstep
  let E : Set ℝ := ⋃ l ∈ Finset.Ico j k, El l
  have hE_sub : E ⊆ Set.Ioi 1 := Set.iUnion₂_subset fun l _ ↦ hEl_sub l
  have hE_meas : MeasurableSet E := Finset.measurableSet_biUnion _ fun l _ ↦ hEl_meas l
  have hE_log : HasFiniteLogMeasure E := hasFiniteLogMeasure_biUnion_finset _ fun l _ ↦ hEl_log l
  refine ⟨E, hE_sub, hE_meas, hE_log, fun z hz1 hzE ↦ ?_⟩
  have hz_notEl : ∀ l ∈ Finset.Ico j k, ‖z‖ ∉ El l := fun l hl hmem ↦
    hzE (Set.mem_iUnion₂.mpr ⟨l, hl, hmem⟩)
  have hl_good : ∀ l ∈ Finset.Ico j k,
      AnalyticAt ℂ (iteratedDeriv l f) z ∧ iteratedDeriv l f z ≠ 0 := fun l hl ↦
    (hEl_prop l z hz1 (hz_notEl l hl)).1
      (not_codiscrete_deriv_iteratedDeriv (Finset.mem_Ico.mp hl).2 hk0)
  have hj_good : AnalyticAt ℂ (iteratedDeriv j f) z ∧ iteratedDeriv j f z ≠ 0 :=
    hl_good j (Finset.mem_Ico.mpr ⟨le_rfl, hjk⟩)
  refine ⟨fun _ ↦ hj_good, ?_⟩
  have htel := iteratedDeriv_div_eq_prod hjk.le hj_good.2 fun l hl ↦ (hl_good l hl).2
  rw [htel, norm_prod]
  have hfactor : ∀ l ∈ Finset.Ico j k,
      ‖deriv (iteratedDeriv l f) z / iteratedDeriv l f z‖ ≤
        ‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε) := fun l hl ↦ by
    have h1 := (hEl_prop l z hz1 (hz_notEl l hl)).2
    have hord : (nevanlinnaOrder (iteratedDeriv l f)).toReal ≤ (nevanlinnaOrder f).toReal :=
      ENNReal.toReal_mono hfin.ne (nevanlinnaOrder_iteratedDeriv_le hf l)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hz1.le (by linarith))
  calc ∏ l ∈ Finset.Ico j k, ‖deriv (iteratedDeriv l f) z / iteratedDeriv l f z‖
      ≤ ∏ _ ∈ Finset.Ico j k, ‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfactor
    _ = (‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)) ^ (Finset.Ico j k).card := Finset.prod_const _
    _ = ‖z‖ ^ (((k - j : ℕ) : ℝ) * ((nevanlinnaOrder f).toReal - 1 + ε)) := by
        rw [Nat.card_Ico, ← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans hz1).le, mul_comm]

end ValueDistribution
