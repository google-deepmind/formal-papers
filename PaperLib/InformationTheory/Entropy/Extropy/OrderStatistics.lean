module

public import PaperLib.InformationTheory.Entropy.Extropy.PastLifetime
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Cdf.Density
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density

/-!
# Extropy and Past Extropy of Order Statistics

This module develops extropy, past extropy, conditional lifetime identities, and monotone-density
bounds for extreme order statistics of i.i.d. real random variables:

- `PaperLib.InformationTheory.orderStatMeasure`,
  `PaperLib.InformationTheory.maxOrderStatMeasure`,
  `PaperLib.InformationTheory.minOrderStatMeasure`: the pushforward laws of the `k`-th, maximum,
  and minimum order statistics of `n` independent `μ`-distributed coordinates;
- CDF and Lebesgue-density formulas for the maximum and minimum order statistics
  (`cdf_maxOrderStatMeasure`, `cdf_minOrderStatMeasure`, `maxOrderStatMeasure_eq_withDensity`,
  `minOrderStatMeasure_eq_withDensity`);
- Conditioning and past-lifetime reduction identities
  (`cond_Iio_maxOrderStatMeasure`, `pastLifetimeMeasure_maxOrderStatMeasure`,
  `pastExtropy_maxOrderStatMeasure_eq_extropy_cond`,
  `pastExtropy_maxOrderStatMeasure_eq_integral`);
- Monotone-density results: decreasing past extropy of the sample maximum in sample size `n ≥ 1`
  (`antitoneOn_pastExtropy_maxOrderStatMeasure`,
  `antitoneOn_pastExtropy_maxOrderStatMeasure_of_Icc_zero`) and the `-(τ(t) / 2)` lower bound
  (`neg_reversedHazardRate_div_two_le_pastExtropy`,
  `neg_reversedHazardRate_div_two_le_pastExtropy_of_Icc_zero`).

## Main declarations

- `PaperLib.InformationTheory.orderStatMeasure`,
  `PaperLib.InformationTheory.maxOrderStatMeasure`,
  `PaperLib.InformationTheory.minOrderStatMeasure`
- `PaperLib.InformationTheory.cdf_maxOrderStatMeasure`,
  `PaperLib.InformationTheory.cdf_minOrderStatMeasure`
- `PaperLib.InformationTheory.maxOrderStatMeasure_eq_withDensity`,
  `PaperLib.InformationTheory.minOrderStatMeasure_eq_withDensity`
- `PaperLib.InformationTheory.pastLifetimeMeasure_maxOrderStatMeasure`,
  `PaperLib.InformationTheory.pastExtropy_maxOrderStatMeasure_eq_integral`
- `PaperLib.InformationTheory.antitoneOn_pastExtropy_maxOrderStatMeasure`,
  `PaperLib.InformationTheory.neg_reversedHazardRate_div_two_le_pastExtropy`

## References

- Guoxin Qiu, *The extropy of order statistics and record values*,
  *Statistics & Probability Letters* 120 (2017), 107–115, DOI `10.1016/j.spl.2016.09.016`.
- Shilpa Bansal and Nitin Gupta, *Weighted extropies and past extropy of order statistics and
  k-record values*, *Communications in Statistics - Theory and Methods* (2021),
  DOI `10.1080/03610926.2020.1853773`.
- Herbert A. David and Haikady N. Nagaraja, *Order Statistics*, 3rd ed., John Wiley & Sons, 2003,
  DOI `10.1002/0471722162`.
- Moshe Shaked and J. George Shanthikumar, *Stochastic Orders*, Springer, New York, 2007,
  DOI `10.1007/978-0-387-34675-5`.
* Osman Kamari, Francesco Buono, *On extropy of past lifetime distribution*, arXiv:2009.02056
  (2020) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Order-Statistic Measures, CDFs, and Lebesgue Densities -/

section CoreDefs

/-- The law of the `k`-th order statistic (0-indexed) of `n` i.i.d. samples from `μ`. -/
@[expose] noncomputable def orderStatMeasure (n : ℕ) (k : Fin n) (μ : Measure ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)

/-- Definitional unfolding of `orderStatMeasure`. -/
theorem orderStatMeasure_def (n : ℕ) (k : Fin n) (μ : Measure ℝ) :
    orderStatMeasure n k μ = (Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k) :=
  rfl

/-- The law of the maximum order statistic of `n` i.i.d. samples from `μ` (returning `0` at
`n = 0`). -/
@[expose] noncomputable def maxOrderStatMeasure (n : ℕ) (μ : Measure ℝ) : Measure ℝ :=
  if hn : n = 0 then 0 else
    orderStatMeasure n ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) one_pos⟩ μ

/-- Definitional unfolding of `maxOrderStatMeasure`. -/
theorem maxOrderStatMeasure_def (n : ℕ) (μ : Measure ℝ) :
    maxOrderStatMeasure n μ =
      if hn : n = 0 then 0 else
        orderStatMeasure n ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) one_pos⟩ μ :=
  rfl

/-- The law of the minimum order statistic of `n` i.i.d. samples from `μ` (returning `0` at
`n = 0`). -/
@[expose] noncomputable def minOrderStatMeasure (n : ℕ) (μ : Measure ℝ) : Measure ℝ :=
  if hn : n = 0 then 0 else
    orderStatMeasure n ⟨0, Nat.pos_of_ne_zero hn⟩ μ

/-- Definitional unfolding of `minOrderStatMeasure`. -/
theorem minOrderStatMeasure_def (n : ℕ) (μ : Measure ℝ) :
    minOrderStatMeasure n μ =
      if hn : n = 0 then 0 else
        orderStatMeasure n ⟨0, Nat.pos_of_ne_zero hn⟩ μ :=
  rfl

/-- For `n ≥ 1`, `maxOrderStatMeasure n μ` reduces to `orderStatMeasure` at index `n - 1`. -/
theorem maxOrderStatMeasure_eq_orderStatMeasure {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ) :
    maxOrderStatMeasure n μ =
      orderStatMeasure n ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) one_pos⟩ μ := by
  have hn0 : n ≠ 0 := by omega
  simp [maxOrderStatMeasure_def, hn0]

/-- For `n ≥ 1`, `minOrderStatMeasure n μ` reduces to `orderStatMeasure` at index `0`. -/
theorem minOrderStatMeasure_eq_orderStatMeasure {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ) :
    minOrderStatMeasure n μ =
      orderStatMeasure n ⟨0, Nat.pos_of_ne_zero (by omega)⟩ μ := by
  have hn0 : n ≠ 0 := by omega
  simp [minOrderStatMeasure_def, hn0]

/-- Order-statistic law of the zero measure vanishes (note `k : Fin n` forces `1 ≤ n`). -/
@[simp, grind =]
theorem orderStatMeasure_zero {n : ℕ} (k : Fin n) : orderStatMeasure n k (0 : Measure ℝ) = 0 := by
  rw [orderStatMeasure_def]
  have hpi : (Measure.pi fun _ : Fin n ↦ (0 : Measure ℝ)) = 0 := by
    rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
    have hpos : 0 < n := k.pos
    rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨m, rfl⟩
    simp [Finset.prod_const]
  simp [hpi]

/-- At `n = 0`, `maxOrderStatMeasure 0 μ` vanishes. -/
@[simp, grind =]
theorem maxOrderStatMeasure_zero_nat (μ : Measure ℝ) : maxOrderStatMeasure 0 μ = 0 := by
  simp [maxOrderStatMeasure_def]

/-- Maximum order-statistic law of the zero measure vanishes. -/
@[simp, grind =]
theorem maxOrderStatMeasure_zero (n : ℕ) : maxOrderStatMeasure n (0 : Measure ℝ) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [maxOrderStatMeasure_eq_orderStatMeasure (Nat.one_le_iff_ne_zero.mpr hn),
      orderStatMeasure_zero]

/-- At `n = 0`, `minOrderStatMeasure 0 μ` vanishes. -/
@[simp, grind =]
theorem minOrderStatMeasure_zero_nat (μ : Measure ℝ) : minOrderStatMeasure 0 μ = 0 := by
  simp [minOrderStatMeasure_def]

/-- Minimum order-statistic law of the zero measure vanishes. -/
@[simp, grind =]
theorem minOrderStatMeasure_zero (n : ℕ) : minOrderStatMeasure n (0 : Measure ℝ) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [minOrderStatMeasure_eq_orderStatMeasure (Nat.one_le_iff_ne_zero.mpr hn),
      orderStatMeasure_zero]

/-- For a probability measure `μ`, every `orderStatMeasure n k μ` is a probability measure. -/
theorem isProbabilityMeasure_orderStatMeasure {n : ℕ} (k : Fin n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (orderStatMeasure n k μ) := by
  rw [orderStatMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (TauCeti.measurable_orderStatistic k).aemeasurable).mpr inferInstance

/-- For `1 ≤ n` and a probability measure `μ`, `maxOrderStatMeasure n μ` is a probability
measure. -/
theorem isProbabilityMeasure_maxOrderStatMeasure {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (maxOrderStatMeasure n μ) := by
  rw [maxOrderStatMeasure_eq_orderStatMeasure hn]
  exact isProbabilityMeasure_orderStatMeasure _ μ

/-- For `1 ≤ n` and a probability measure `μ`, `minOrderStatMeasure n μ` is a probability
measure. -/
theorem isProbabilityMeasure_minOrderStatMeasure {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (minOrderStatMeasure n μ) := by
  rw [minOrderStatMeasure_eq_orderStatMeasure hn]
  exact isProbabilityMeasure_orderStatMeasure _ μ

/-- **CDF of the sample maximum.** For `1 ≤ n`, `cdf (maxOrderStatMeasure n μ) t = cdf μ t ^ n`. -/
theorem cdf_maxOrderStatMeasure {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) : cdf (maxOrderStatMeasure n μ) t = cdf μ t ^ n := by
  rw [maxOrderStatMeasure_eq_orderStatMeasure hn, orderStatMeasure_def,
    TauCeti.Probability.cdf_map_orderStatistic_pi]
  have hsub : (⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) one_pos⟩ : Fin n).val + 1 = n :=
    by simp; omega
  rw [hsub, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.sub_self, pow_zero]
  ring

/-- **CDF of the sample minimum.** For `1 ≤ n`,
`cdf (minOrderStatMeasure n μ) t = 1 - (1 - cdf μ t) ^ n`. -/
theorem cdf_minOrderStatMeasure {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) : cdf (minOrderStatMeasure n μ) t = 1 - (1 - cdf μ t) ^ n := by
  rw [minOrderStatMeasure_eq_orderStatMeasure hn, orderStatMeasure_def,
    TauCeti.Probability.cdf_map_orderStatistic_pi]
  dsimp only [Fin.val_zero]
  rw [zero_add]
  have hadd := add_pow (cdf μ t) (1 - cdf μ t) n
  have h1 : (cdf μ t + (1 - cdf μ t)) ^ n = 1 := by simp
  rw [h1, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)] at hadd
  simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero, Nat.cast_one] at hadd
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIco] at hadd
  have hsum : (∑ j ∈ Finset.Icc 1 n,
      (n.choose j : ℝ) * cdf μ t ^ j * (1 - cdf μ t) ^ (n - j)) =
      ∑ x ∈ Finset.Icc 1 n, cdf μ t ^ x * (1 - cdf μ t) ^ (n - x) * (n.choose x : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  linarith

/-- For a probability measure `μ`, the `1`-sample maximum order-statistic law equals `μ`. -/
@[simp, grind =]
theorem maxOrderStatMeasure_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    maxOrderStatMeasure 1 μ = μ := by
  let _ : IsProbabilityMeasure (maxOrderStatMeasure 1 μ) :=
    isProbabilityMeasure_maxOrderStatMeasure le_rfl μ
  refine (Measure.cdf_eq_iff _ _).mp (StieltjesFunction.ext fun t ↦ ?_)
  rw [cdf_maxOrderStatMeasure le_rfl μ t, pow_one]

/-- For a probability measure `μ`, the `1`-sample minimum order-statistic law equals `μ`. -/
@[simp, grind =]
theorem minOrderStatMeasure_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    minOrderStatMeasure 1 μ = μ := by
  let _ : IsProbabilityMeasure (minOrderStatMeasure 1 μ) :=
    isProbabilityMeasure_minOrderStatMeasure le_rfl μ
  refine (Measure.cdf_eq_iff _ _).mp (StieltjesFunction.ext fun t ↦ ?_)
  rw [cdf_minOrderStatMeasure le_rfl μ t, pow_one]
  ring

private lemma measure_eq_withDensity_ofReal_of_absolutelyContinuous {M : Measure ℝ}
    [IsProbabilityMeasure M] {G g : ℝ → ℝ}
    (hGm : ∀ x, cdf M x = G x) (hgnn : 0 ≤ᵐ[volume] g)
    (hG_bot : Tendsto G atBot (𝓝 0))
    (hG_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval G a b)
    (hG_deriv : ∀ᵐ x, HasDerivAt G (g x) x) :
    M = volume.withDensity fun x ↦ ENNReal.ofReal (g x) := by
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hIic : ∀ b : ℝ, ν (Set.Iic b) = M (Set.Iic b) := by
    intro b
    have hUnion : Set.Iic b = ⋃ m : ℕ, Set.Ioc (b - (m : ℝ)) b := by
      ext x
      simp only [mem_Iic, mem_iUnion, mem_Ioc]
      constructor
      · intro hxb
        obtain ⟨m, hm⟩ := exists_nat_gt (b - x)
        exact ⟨m, by linarith, hxb⟩
      · rintro ⟨m, _, hxb⟩
        exact hxb
    have hmono : Monotone fun m : ℕ ↦ Set.Ioc (b - (m : ℝ)) b := fun m₁ m₂ hm ↦
      Set.Ioc_subset_Ioc_left (by gcongr)
    have hlim_ν : Tendsto (fun m : ℕ ↦ ν (Set.Ioc (b - (m : ℝ)) b)) atTop (𝓝 (ν (Set.Iic b))) :=
      by rw [hUnion]; exact tendsto_measure_iUnion_atTop hmono
    have hval : ∀ m : ℕ, ν (Set.Ioc (b - (m : ℝ)) b) = ENNReal.ofReal (G b - G (b - (m : ℝ))) := by
      intro m
      have hle : b - (m : ℝ) ≤ b := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h_int : IntervalIntegrable g volume (b - (m : ℝ)) b :=
        (hG_ac (b - (m : ℝ)) b).intervalIntegrable_of_ae_hasDerivAt
          (hG_deriv.mono fun _ hx _ ↦ hx)
      have h_eq : ∫ x in (b - (m : ℝ))..b, g x = G b - G (b - (m : ℝ)) :=
        (hG_ac (b - (m : ℝ)) b).integral_eq_sub_of_ae_hasDerivAt
          (hG_deriv.mono fun _ hx _ ↦ hx)
      rw [withDensity_apply _ measurableSet_Ioc, ← h_eq, intervalIntegral.integral_of_le hle]
      exact (ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_iff_integrableOn_Ioc_of_le
        hle |>.mp h_int) (ae_restrict_of_ae hgnn)).symm
    have hsub_bot : Tendsto (fun m : ℕ ↦ b - (m : ℝ)) atTop atBot := by
      rw [tendsto_atBot]
      intro c
      obtain ⟨N, hN⟩ := exists_nat_gt (b - c)
      refine eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩
      have hm_real : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    have hlim_G : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (G b - G (b - (m : ℝ)))) atTop
        (𝓝 (ENNReal.ofReal (G b))) := by
      have ht := ((tendsto_const_nhds (x := G b)).sub (hG_bot.comp hsub_bot))
      rw [sub_zero] at ht
      exact ENNReal.continuous_ofReal.tendsto (G b) |>.comp ht
    have hlim_eq : ν (Set.Iic b) = ENNReal.ofReal (G b) :=
      tendsto_nhds_unique hlim_ν (hlim_G.congr fun m ↦ (hval m).symm)
    rw [hlim_eq, ← hGm b, ofReal_cdf M b]
  have hν_univ : ν Set.univ = 1 := by
    have hUnion : (Set.univ : Set ℝ) = ⋃ m : ℕ, Set.Iic (m : ℝ) := by
      ext x
      exact ⟨fun _ ↦ Set.mem_iUnion.mpr (exists_nat_ge x), fun _ ↦ Set.mem_univ x⟩
    have hmono : Monotone fun m : ℕ ↦ Set.Iic (m : ℝ) := fun m₁ m₂ hm ↦
      Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hm)
    have hlim_ν : Tendsto (fun m : ℕ ↦ ν (Set.Iic (m : ℝ))) atTop (𝓝 (ν Set.univ)) := by
      rw [hUnion]
      exact tendsto_measure_iUnion_atTop hmono
    have hlim_M : Tendsto (fun m : ℕ ↦ M (Set.Iic (m : ℝ))) atTop (𝓝 (M Set.univ)) := by
      rw [hUnion]
      exact tendsto_measure_iUnion_atTop hmono
    rw [measure_univ] at hlim_M
    exact tendsto_nhds_unique hlim_ν (hlim_M.congr fun m ↦ (hIic (m : ℝ)).symm)
  let _ : IsProbabilityMeasure ν := ⟨hν_univ⟩
  exact (Measure.ext_of_Iic M ν fun b ↦ (hIic b).symm)

private lemma aemeasurable_maxOrderStatDensity (n : ℕ) (μ : Measure ℝ) {f : ℝ → ℝ}
    (hfm : AEMeasurable f) :
    AEMeasurable (fun x ↦ (n : ℝ) * cdf μ x ^ (n - 1) * f x) :=
  ((((monotone_cdf μ).measurable.aemeasurable).pow_const _).const_mul _).mul hfm

private lemma ae_nonneg_maxOrderStatDensity (n : ℕ) (μ : Measure ℝ) {f : ℝ → ℝ}
    (hnn : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] fun x ↦ (n : ℝ) * cdf μ x ^ (n - 1) * f x := by
  filter_upwards [hnn] with x hx
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (cdf_nonneg μ x) _)) hx

private lemma sq_maxOrderStatDensity {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ) (f : ℝ → ℝ) :
    (fun x ↦ ((n : ℝ) * cdf μ x ^ (n - 1) * f x) ^ 2) =
      fun x ↦ (n : ℝ) ^ 2 * (f x ^ 2 * cdf μ x ^ (2 * n - 2)) := by
  funext x
  have hpow : cdf μ x ^ (n - 1) * cdf μ x ^ (n - 1) = cdf μ x ^ (2 * n - 2) := by
    rw [← pow_add]
    congr 1
    omega
  calc ((n : ℝ) * cdf μ x ^ (n - 1) * f x) ^ 2
      = (n : ℝ) ^ 2 * (f x ^ 2 * (cdf μ x ^ (n - 1) * cdf μ x ^ (n - 1))) := by ring
    _ = (n : ℝ) ^ 2 * (f x ^ 2 * cdf μ x ^ (2 * n - 2)) := by rw [hpow]

/-- **Lebesgue density of the sample maximum.** For `1 ≤ n` and any probability measure `μ`
presented by a nonnegative density `f`, `maxOrderStatMeasure n μ` is presented by
`x ↦ n * cdf μ x ^ (n - 1) * f x`. -/
theorem maxOrderStatMeasure_eq_withDensity {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    maxOrderStatMeasure n μ =
      volume.withDensity fun x ↦ ENNReal.ofReal ((n : ℝ) * cdf μ x ^ (n - 1) * f x) := by
  let _ : IsProbabilityMeasure (maxOrderStatMeasure n μ) :=
    isProbabilityMeasure_maxOrderStatMeasure hn μ
  let g : ℝ → ℝ := fun x ↦ (n : ℝ) * cdf μ x ^ (n - 1) * f x
  have hgnn : 0 ≤ᵐ[volume] g := ae_nonneg_maxOrderStatDensity n μ hnn
  have hG_bot : Tendsto (fun x ↦ cdf μ x ^ n) atBot (𝓝 0) := by
    have h0 : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
    simpa [h0] using (tendsto_cdf_atBot μ).pow n
  have hG_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (fun x ↦ cdf μ x ^ n) a b := fun a b ↦
    AbsolutelyContinuousOnInterval.comp_of_contDiffAt
      (TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hμ hfm hnn a b)
      (φ := fun u : ℝ ↦ u ^ n) fun _ _ ↦ (contDiff_id.pow n).contDiffAt
  have hG_deriv : ∀ᵐ x, HasDerivAt (fun x ↦ cdf μ x ^ n) (g x) x := by
    filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn]
      with x hx
    simpa [g] using hx.fun_pow n
  exact measure_eq_withDensity_ofReal_of_absolutelyContinuous
    (fun x ↦ cdf_maxOrderStatMeasure hn μ x) hgnn hG_bot hG_ac hG_deriv

/-- **Lebesgue density of the sample minimum.** For `1 ≤ n` and any probability measure `μ`
presented by a nonnegative density `f`, `minOrderStatMeasure n μ` is presented by
`x ↦ n * (1 - cdf μ x) ^ (n - 1) * f x`. -/
theorem minOrderStatMeasure_eq_withDensity {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    minOrderStatMeasure n μ =
      volume.withDensity fun x ↦ ENNReal.ofReal ((n : ℝ) * (1 - cdf μ x) ^ (n - 1) * f x) := by
  let _ : IsProbabilityMeasure (minOrderStatMeasure n μ) :=
    isProbabilityMeasure_minOrderStatMeasure hn μ
  let g : ℝ → ℝ := fun x ↦ (n : ℝ) * (1 - cdf μ x) ^ (n - 1) * f x
  have hgnn : 0 ≤ᵐ[volume] g := by
    filter_upwards [hnn] with x hx
    have h1 : 0 ≤ 1 - cdf μ x := sub_nonneg.mpr (cdf_le_one μ x)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg h1 _)) hx
  have hG_bot : Tendsto (fun x ↦ 1 - (1 - cdf μ x) ^ n) atBot (𝓝 0) := by
    have ht1 : Tendsto (fun x ↦ (1 - cdf μ x) ^ n) atBot (𝓝 1) := by
      have h1 : (1 - (0 : ℝ)) ^ n = 1 := by simp
      simpa [h1] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atBot μ)).pow n
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht1
  have hG_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (fun x ↦ 1 - (1 - cdf μ x) ^ n) a b :=
    fun a b ↦ AbsolutelyContinuousOnInterval.comp_of_contDiffAt
      (TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hμ hfm hnn a b)
      (φ := fun u : ℝ ↦ 1 - (1 - u) ^ n)
      fun _ _ ↦ (contDiff_const.sub ((contDiff_const.sub contDiff_id).pow n)).contDiffAt
  have hG_deriv : ∀ᵐ x, HasDerivAt (fun x ↦ 1 - (1 - cdf μ x) ^ n) (g x) x := by
    filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn]
      with x hx
    have hsub := (hasDerivAt_const x (1 : ℝ)).sub hx
    have hpow := hsub.fun_pow n
    have hfull := (hasDerivAt_const x (1 : ℝ)).sub hpow
    refine hfull.congr_deriv ?_
    dsimp [g]
    ring
  exact measure_eq_withDensity_ofReal_of_absolutelyContinuous
    (fun x ↦ cdf_minOrderStatMeasure hn μ x) hgnn hG_bot hG_ac hG_deriv

/-- For `1 ≤ n` and any probability measure `μ`, the mass that `maxOrderStatMeasure n μ` assigns
to `(-∞, t)` is `μ (-∞, t) ^ n`. -/
theorem maxOrderStatMeasure_Iio {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) : maxOrderStatMeasure n μ (Set.Iio t) = μ (Set.Iio t) ^ n := by
  have hk_lt : n - 1 < n := Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) one_pos
  let k : Fin n := ⟨n - 1, hk_lt⟩
  have hpre : TauCeti.orderStatistic k ⁻¹' Set.Iio t = Set.univ.pi fun _ : Fin n ↦ Set.Iio t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ_pi]
    rw [TauCeti.orderStatistic_lt_iff]
    constructor
    · intro hcard i
      by_contra hi
      have hsub : Finset.univ.filter (fun j ↦ x j < t) ⊆ Finset.univ.erase i := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun hji ↦ hi (hji ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
      have hk_val : (k : ℕ) = n - 1 := rfl
      omega
    · intro hlt
      have heq : (Finset.univ.filter fun j ↦ x j < t) = Finset.univ :=
        Finset.filter_eq_self.mpr fun j _ ↦ hlt j
      rw [heq, Finset.card_univ, Fintype.card_fin]
      have hk_val : (k : ℕ) = n - 1 := rfl
      omega
  rw [maxOrderStatMeasure_eq_orderStatMeasure hn, orderStatMeasure_def,
    Measure.map_apply (TauCeti.measurable_orderStatistic k) measurableSet_Iio, hpre,
    Measure.pi_pi]
  simp

/-- Conditioning `maxOrderStatMeasure n μ` on `(-∞, t)` yields the maximum order-statistic law
of `cond μ (-∞, t)` whenever `μ (-∞, t) ≠ 0`. -/
theorem cond_Iio_maxOrderStatMeasure {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : μ (Set.Iio t) ≠ 0) :
    ProbabilityTheory.cond (maxOrderStatMeasure n μ) (Set.Iio t) =
      maxOrderStatMeasure n (ProbabilityTheory.cond μ (Set.Iio t)) := by
  have _ : IsProbabilityMeasure (maxOrderStatMeasure n μ) :=
    isProbabilityMeasure_maxOrderStatMeasure hn μ
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond μ (Set.Iio t)) :=
    cond_isProbabilityMeasure ht
  have hmax_pos : maxOrderStatMeasure n μ (Set.Iio t) ≠ 0 := by
    rw [maxOrderStatMeasure_Iio hn]
    exact pow_ne_zero n ht
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond (maxOrderStatMeasure n μ) (Set.Iio t)) :=
    cond_isProbabilityMeasure hmax_pos
  have _ : IsProbabilityMeasure (maxOrderStatMeasure n (ProbabilityTheory.cond μ (Set.Iio t))) :=
    isProbabilityMeasure_maxOrderStatMeasure hn _
  refine (Measure.cdf_eq_iff _ _).mp (StieltjesFunction.ext fun s ↦ ?_)
  rw [cdf_eq_real, measureReal_def,
    ProbabilityTheory.cond_apply measurableSet_Iio (maxOrderStatMeasure n μ) (Set.Iic s),
    cdf_maxOrderStatMeasure hn, cdf_eq_real, measureReal_def,
    ProbabilityTheory.cond_apply measurableSet_Iio μ (Set.Iic s)]
  have htop : μ (Set.Iio t) ≠ ⊤ := measure_ne_top μ _
  by_cases hst : s < t
  · have hinter : Set.Iio t ∩ Set.Iic s = Set.Iic s :=
      Set.inter_eq_right.mpr fun _ hx ↦ hx.trans_lt hst
    have hmax_Iic : maxOrderStatMeasure n μ (Set.Iic s) = μ (Set.Iic s) ^ n := by
      rw [← ofReal_cdf, cdf_maxOrderStatMeasure hn, ← ofReal_cdf,
        ENNReal.ofReal_pow (cdf_nonneg μ s)]
    rw [hinter, maxOrderStatMeasure_Iio hn, hmax_Iic, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_inv, mul_pow,
      inv_pow]
  · have hsub : Set.Iio t ⊆ Set.Iic s := fun _ hx ↦ hx.le.trans (not_lt.mp hst)
    have hinter : Set.Iio t ∩ Set.Iic s = Set.Iio t := Set.inter_eq_left.mpr hsub
    rw [hinter, ENNReal.inv_mul_cancel hmax_pos (measure_ne_top _ _),
      ENNReal.inv_mul_cancel ht htop, ENNReal.toReal_one, one_pow]

/-- **Past lifetime of the sample maximum equals minimum order statistic of past lifetimes.**
For every `n ≥ 1`, `pastLifetimeMeasure (maxOrderStatMeasure n μ) t` equals
`minOrderStatMeasure n (pastLifetimeMeasure μ t)`. -/
theorem pastLifetimeMeasure_maxOrderStatMeasure {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t : ℝ) :
    pastLifetimeMeasure (maxOrderStatMeasure n μ) t =
      minOrderStatMeasure n (pastLifetimeMeasure μ t) := by
  by_cases ht : μ (Set.Iio t) = 0
  · have hmax0 : maxOrderStatMeasure n μ (Set.Iio t) = 0 := by
      rw [maxOrderStatMeasure_Iio hn, ht, zero_pow (by omega)]
    rw [pastLifetimeMeasure_def, pastLifetimeMeasure_def,
      cond_eq_zero_of_meas_eq_zero hmax0, cond_eq_zero_of_meas_eq_zero ht]
    simp
  · let ν := ProbabilityTheory.cond μ (Set.Iio t)
    have _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure ht
    have hcomp : (fun x : Fin n → ℝ ↦ t - TauCeti.orderStatistic ⟨n - 1,
        Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) one_pos⟩ x) =
        TauCeti.orderStatistic ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ∘ fun x i ↦ t - x i := by
      funext x
      apply eq_of_forall_le_iff
      intro y
      have h_lhs : y ≤ t - TauCeti.orderStatistic ⟨n - 1,
          Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) one_pos⟩ x ↔
          TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) one_pos⟩ x ≤
            t - y :=
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [h_lhs, TauCeti.orderStatistic_le_iff]
      simp only [Function.comp_apply]
      have h_rhs : y ≤ TauCeti.orderStatistic ⟨0, Nat.pos_of_ne_zero (by omega)⟩
          (fun i ↦ t - x i) ↔ ∀ i, y ≤ t - x i := by
        rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
        simp only [Fin.mk_zero, TauCeti.orderStatistic_zero, Finset.le_inf'_iff, Finset.mem_univ,
          forall_true_left]
      rw [h_rhs]
      constructor
      · intro hcard i
        by_contra hi
        have hsub : Finset.univ.filter (fun j ↦ x j ≤ t - y) ⊆ Finset.univ.erase i := fun j hj ↦
          Finset.mem_erase.mpr ⟨fun hji ↦ hi (by
            have hjle : x j ≤ t - y := (Finset.mem_filter.mp hj).2
            rw [hji] at hjle
            linarith), Finset.mem_univ j⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
        change n - 1 < (Finset.univ.filter fun j ↦ x j ≤ t - y).card at hcard
        omega
      · intro hle
        have heq : (Finset.univ.filter fun j ↦ x j ≤ t - y) = Finset.univ :=
          Finset.filter_eq_self.mpr fun j _ ↦ le_sub_comm.mp (hle j)
        rw [heq, Finset.card_univ, Fintype.card_fin]
        change n - 1 < n
        omega
    have hm_sub : Measurable (fun x : ℝ ↦ t - x) := by fun_prop
    have hmap_pi : (Measure.pi fun _ : Fin n ↦ ν).map (fun (x : Fin n → ℝ) i ↦ t - x i) =
        Measure.pi fun _ : Fin n ↦ ν.map (fun x ↦ t - x) :=
      Measure.pi_map_pi (μ := fun _ : Fin n ↦ ν) fun _ ↦ hm_sub.aemeasurable
    rw [pastLifetimeMeasure_def, cond_Iio_maxOrderStatMeasure hn μ ht,
      maxOrderStatMeasure_eq_orderStatMeasure hn, orderStatMeasure_def,
      Measure.map_map hm_sub (TauCeti.measurable_orderStatistic _)]
    change Measure.map (fun x ↦ t - TauCeti.orderStatistic ⟨n - 1,
        Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) one_pos⟩ x) (Measure.pi fun _ ↦ ν) =
      minOrderStatMeasure n (pastLifetimeMeasure μ t)
    rw [hcomp, ← Measure.map_map (TauCeti.measurable_orderStatistic _) (by fun_prop),
      hmap_pi, ← orderStatMeasure_def, ← minOrderStatMeasure_eq_orderStatMeasure hn]
    rfl

end CoreDefs

/-! ### Extropy and Past Extropy Integral Formulas for Order Statistics -/

section PastExtropyFormulas

/-- **Extropy of the sample maximum.** For `1 ≤ n` and `μ` presented by a nonnegative density `f`,
`extropy (maxOrderStatMeasure n μ) = -(n^2 / 2) * ∫ x, f x ^ 2 * cdf μ x ^ (2 * n - 2)`. -/
theorem extropy_maxOrderStatMeasure_eq_integral {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    extropy (maxOrderStatMeasure n μ) =
      -((n : ℝ) ^ 2 / 2) * ∫ x, f x ^ 2 * cdf μ x ^ (2 * n - 2) := by
  rw [extropy_eq_of_eq_withDensity (maxOrderStatMeasure_eq_withDensity hn hμ hfm hnn)
    (aemeasurable_maxOrderStatDensity n μ hfm) (ae_nonneg_maxOrderStatDensity n μ hnn),
    sq_maxOrderStatDensity hn μ f, integral_const_mul]
  ring

/-- **Extropy of the sample minimum.** For `1 ≤ n` and `μ` presented by a nonnegative density `f`,
`extropy (minOrderStatMeasure n μ) = -(n^2 / 2) * ∫ x, f x ^ 2 * (1 - cdf μ x) ^ (2 * n - 2)`. -/
theorem extropy_minOrderStatMeasure_eq_integral {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    extropy (minOrderStatMeasure n μ) =
      -((n : ℝ) ^ 2 / 2) * ∫ x, f x ^ 2 * (1 - cdf μ x) ^ (2 * n - 2) := by
  let g : ℝ → ℝ := fun x ↦ (n : ℝ) * (1 - cdf μ x) ^ (n - 1) * f x
  have hcdf_m : AEMeasurable (fun x ↦ cdf μ x) := (monotone_cdf μ).measurable.aemeasurable
  have hgm : AEMeasurable g := (((hcdf_m.const_sub 1).pow_const _).const_mul _).mul hfm
  have hgnn : 0 ≤ᵐ[volume] g := by
    filter_upwards [hnn] with x hx
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ x)) _)) hx
  rw [extropy_eq_of_eq_withDensity (minOrderStatMeasure_eq_withDensity hn hμ hfm hnn) hgm hgnn]
  have hfun : (fun x ↦ g x ^ 2) =
      fun x ↦ (n : ℝ) ^ 2 * (f x ^ 2 * (1 - cdf μ x) ^ (2 * n - 2)) := by
    funext x
    have hpow : (1 - cdf μ x) ^ (n - 1) * (1 - cdf μ x) ^ (n - 1) =
        (1 - cdf μ x) ^ (2 * n - 2) := by
      rw [← pow_add]
      congr 1
      omega
    dsimp [g]
    calc ((n : ℝ) * (1 - cdf μ x) ^ (n - 1) * f x) ^ 2
        = (n : ℝ) ^ 2 * (f x ^ 2 * ((1 - cdf μ x) ^ (n - 1) * (1 - cdf μ x) ^ (n - 1))) := by
          ring
      _ = (n : ℝ) ^ 2 * (f x ^ 2 * (1 - cdf μ x) ^ (2 * n - 2)) := by rw [hpow]
  rw [hfun, integral_const_mul]
  ring

/-- Reduction of `pastExtropy (maxOrderStatMeasure n μ) t` to the extropy of the sample maximum
of the conditional distribution `cond μ (Iio t)` (when `μ (Iio t) ≠ 0`). -/
theorem pastExtropy_maxOrderStatMeasure_eq_extropy_cond {n : ℕ} (hn : 1 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : μ (Set.Iio t) ≠ 0) :
    pastExtropy (maxOrderStatMeasure n μ) t =
      extropy (maxOrderStatMeasure n (ProbabilityTheory.cond μ (Set.Iio t))) := by
  rw [pastExtropy_eq_extropy_cond_Iio, cond_Iio_maxOrderStatMeasure hn μ ht]

/-- **Integral formula for past extropy of the sample maximum.** For `1 ≤ n` and `μ` presented
by a nonnegative density `f`, `pastExtropy (maxOrderStatMeasure n μ) t` equals
`-(n^2 / (2 * cdf μ t ^ (2 * n))) * ∫ x in Iio t, f x ^ 2 * cdf μ x ^ (2 * n - 2)`. -/
theorem pastExtropy_maxOrderStatMeasure_eq_integral {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (t : ℝ) :
    pastExtropy (maxOrderStatMeasure n μ) t =
      -((n : ℝ) ^ 2 / (2 * cdf μ t ^ (2 * n))) *
        ∫ x in Set.Iio t, f x ^ 2 * cdf μ x ^ (2 * n - 2) := by
  let _ : IsProbabilityMeasure (maxOrderStatMeasure n μ) :=
    isProbabilityMeasure_maxOrderStatMeasure hn μ
  rw [pastExtropy_eq_integral_of_eq_withDensity
    (maxOrderStatMeasure_eq_withDensity hn hμ hfm hnn)
    (aemeasurable_maxOrderStatDensity n μ hfm)
    (ae_nonneg_maxOrderStatDensity n μ hnn) t, cdf_maxOrderStatMeasure hn,
    sq_maxOrderStatDensity hn μ f, integral_const_mul]
  have hpow2 : (cdf μ t ^ n) ^ 2 = cdf μ t ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
  rw [hpow2]
  ring

/-- **Interval-integral formula for past extropy of the sample maximum** when `μ (Iio 0) = 0`
and `0 ≤ t`. -/
theorem pastExtropy_maxOrderStatMeasure_eq_intervalIntegral {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    pastExtropy (maxOrderStatMeasure n μ) t =
      -((n : ℝ) ^ 2 / (2 * cdf μ t ^ (2 * n))) *
        ∫ x in (0 : ℝ)..t, f x ^ 2 * cdf μ x ^ (2 * n - 2) := by
  let _ : IsProbabilityMeasure (maxOrderStatMeasure n μ) :=
    isProbabilityMeasure_maxOrderStatMeasure hn μ
  have hmax0 : maxOrderStatMeasure n μ (Set.Iio 0) = 0 := by
    rw [maxOrderStatMeasure_Iio hn, h0, zero_pow (by omega)]
  rw [pastExtropy_eq_intervalIntegral_of_eq_withDensity
    (maxOrderStatMeasure_eq_withDensity hn hμ hfm hnn)
    (aemeasurable_maxOrderStatDensity n μ hfm)
    (ae_nonneg_maxOrderStatDensity n μ hnn) hmax0 ht,
    cdf_maxOrderStatMeasure hn, sq_maxOrderStatDensity hn μ f, intervalIntegral.integral_const_mul]
  have hpow2 : (cdf μ t ^ n) ^ 2 = cdf μ t ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
  rw [hpow2]
  ring

end PastExtropyFormulas

/-! ### Monotone Densities: Sample-Size Antitonicity and Lower Bound -/

section MonotoneDensity

private lemma ae_eq_zero_Iio_of_measure_Iio_eq_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {a : ℝ} (ha : μ (Set.Iio a) = 0) :
    f =ᵐ[volume.restrict (Set.Iio a)] 0 := by
  have hle : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (Set.Iio a) = 0 := hμ ▸ ha
  rw [withDensity_apply _ measurableSet_Iio,
    lintegral_eq_zero_iff' (hfm.ennreal_ofReal.mono_measure Measure.restrict_le_self)] at hle
  filter_upwards [hle, ae_restrict_of_ae hnn] with x hx hfx
  have htoReal := congrArg ENNReal.toReal hx
  simpa [ENNReal.toReal_ofReal hfx] using htoReal

private lemma integrableOn_f_and_sq_of_monotoneOn {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {a t : ℝ} (ha : μ (Set.Iio a) = 0) (hat : a ≤ t)
    (hf_mono : MonotoneOn f (Set.Icc a t)) :
    IntegrableOn f (Set.Iio t) volume ∧ IntegrableOn (fun x ↦ f x ^ 2) (Set.Iio t) volume := by
  have hzero : f =ᵐ[volume.restrict (Set.Iio a)] 0 :=
    ae_eq_zero_Iio_of_measure_Iio_eq_zero hμ hfm hnn ha
  have hzero_sq : (fun x ↦ f x ^ 2) =ᵐ[volume.restrict (Set.Iio a)] 0 := by
    filter_upwards [hzero] with x hx
    simp [hx]
  have hsplit : Set.Iio t = Set.Iio a ∪ Set.Ico a t := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ico]
    constructor
    · intro hxt
      rcases lt_or_ge x a with hxa | hxa
      · exact Or.inl hxa
      · exact Or.inr ⟨hxa, hxt⟩
    · rintro (hxa | ⟨_, hxt⟩)
      · exact hxa.trans_le hat
      · exact hxt
  have hIco_f : IntegrableOn f (Set.Ico a t) volume := by
    let C : ℝ := max (f t) 0
    have hconst : IntegrableOn (fun _ : ℝ ↦ C) (Set.Ico a t) volume :=
      integrableOn_const (hs := measure_Ico_lt_top.ne)
    refine hconst.mono' (hfm.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae hnn] with x hx hfx
    have hxIcc : x ∈ Set.Icc a t := ⟨hx.1, hx.2.le⟩
    have htIcc : t ∈ Set.Icc a t := ⟨hat, le_rfl⟩
    rw [Real.norm_of_nonneg hfx]
    exact (hf_mono hxIcc htIcc hx.2.le).trans (le_max_left _ _)
  have hIco_sq : IntegrableOn (fun x ↦ f x ^ 2) (Set.Ico a t) volume := by
    let C : ℝ := max (f t) 0 ^ 2
    have hconst : IntegrableOn (fun _ : ℝ ↦ C) (Set.Ico a t) volume :=
      integrableOn_const (hs := measure_Ico_lt_top.ne)
    refine hconst.mono'
      ((hfm.pow_const 2).aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae hnn] with x hx hfx
    have hxIcc : x ∈ Set.Icc a t := ⟨hx.1, hx.2.le⟩
    have htIcc : t ∈ Set.Icc a t := ⟨hat, le_rfl⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : f x ≤ max (f t) 0 := (hf_mono hxIcc htIcc hx.2.le).trans (le_max_left _ _)
    have hfx_nn : 0 ≤ f x := hfx
    dsimp [C]
    nlinarith [le_max_right (f t) 0]
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    exact (integrableOn_zero.congr_fun_ae hzero.symm).union hIco_f
  · rw [hsplit]
    exact (integrableOn_zero.congr_fun_ae hzero_sq.symm).union hIco_sq

private lemma integral_le_of_isStochasticallyDominated_monotoneOn {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : IsStochasticallyDominated μ ν)
    {S : Set ℝ} (hS : MeasurableSet S) (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g S) (hg_μ : Integrable g μ) (hg_ν : Integrable g ν) :
    ∫ x, g x ∂μ ≤ ∫ y, g y ∂ν := by
  obtain ⟨γ, hγ⟩ := (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real μ ν).2 h
  let _ : IsProbabilityMeasure γ := hγ.isCoupling.isProbabilityMeasure
  have hae₁ : ∀ᵐ z ∂γ, z.1 ∈ S := by
    rw [ae_iff, show {z : ℝ × ℝ | ¬ z.1 ∈ S} = Sᶜ ×ˢ Set.univ by ext z; simp,
      hγ.isCoupling.measure_prod_univ hS.compl, hμS]
  have hae₂ : ∀ᵐ z ∂γ, z.2 ∈ S := by
    rw [ae_iff, show {z : ℝ × ℝ | ¬ z.2 ∈ S} = Set.univ ×ˢ Sᶜ by ext z; simp,
      hγ.isCoupling.measure_univ_prod hS.compl, hνS]
  have hg_fst : Integrable (fun z : ℝ × ℝ ↦ g z.1) γ :=
    hγ.isCoupling.integrable_comp_fst hg_μ
  have hg_snd : Integrable (fun z : ℝ × ℝ ↦ g z.2) γ :=
    hγ.isCoupling.integrable_comp_snd hg_ν
  have hle_γ : ∫ z, g z.1 ∂γ ≤ ∫ z, g z.2 ∂γ := by
    refine integral_mono_ae hg_fst hg_snd ?_
    filter_upwards [hae₁, hae₂, hγ.ae_le] with z hz₁ hz₂ hle
    exact hg_mono hz₁ hz₂ hle
  rwa [hγ.isCoupling.integral_comp_fst hg_μ.aestronglyMeasurable,
    hγ.isCoupling.integral_comp_snd hg_ν.aestronglyMeasurable] at hle_γ

private lemma maxOrderStatMeasure_weighted_step {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {a t : ℝ} (ha : μ (Set.Iio a) = 0) (hat : a ≤ t)
    (hf_mono : MonotoneOn f (Set.Icc a t)) :
    pastExtropy (maxOrderStatMeasure (n + 1) μ) t ≤
      pastExtropy (maxOrderStatMeasure n μ) t := by
  by_cases htF : cdf μ t = 0
  · rw [pastExtropy_maxOrderStatMeasure_eq_integral (by omega) hμ hfm hnn t,
      pastExtropy_maxOrderStatMeasure_eq_integral hn hμ hfm hnn t, htF]
    have h1 : (0 : ℝ) ^ (2 * (n + 1)) = 0 := zero_pow (by omega)
    have h2 : (0 : ℝ) ^ (2 * n) = 0 := zero_pow (by omega)
    simp [h1, h2]
  · have htF_pos : 0 < cdf μ t := (cdf_nonneg μ t).lt_of_ne' htF
    let f₀ : ℝ → ℝ := hfm.mk f
    have hf₀_meas : Measurable f₀ := hfm.measurable_mk
    have hff₀ : f =ᵐ[volume] f₀ := hfm.ae_eq_mk
    let w : ℕ → ℝ → ℝ := fun m x ↦ (Set.Iio t).indicator
      (fun x ↦ (m : ℝ) * max (f₀ x) 0 * cdf μ x ^ (m - 1) / cdf μ t ^ m) x
    have hw_meas : ∀ m, Measurable (w m) := fun m ↦ by
      refine Measurable.indicator ?_ measurableSet_Iio
      have hm_cdf : Measurable (cdf μ) := (monotone_cdf μ).measurable
      exact (((measurable_const (a := (m : ℝ))).mul
        (hf₀_meas.max (measurable_const (a := (0 : ℝ))))).mul
        (hm_cdf.pow_const _)).div_const _
    have hw_nonneg : ∀ m x, 0 ≤ w m x := fun m x ↦ by
      by_cases hx : x < t
      · simp only [w, Set.mem_Iio.mpr hx, Set.indicator_of_mem]
        exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (le_max_right _ _))
          (pow_nonneg (cdf_nonneg μ x) _)) (pow_nonneg htF_pos.le _)
      · simp [w, hx]
    let σ : ℕ → Measure ℝ := fun m ↦ volume.withDensity fun x ↦ ENNReal.ofReal (w m x)
    have hσ_univ : ∀ m, 1 ≤ m → σ m Set.univ = 1 := by
      intro m hm
      have hmax_m := maxOrderStatMeasure_eq_withDensity hm hμ hfm hnn
      have _ : IsProbabilityMeasure (maxOrderStatMeasure m μ) :=
        isProbabilityMeasure_maxOrderStatMeasure hm μ
      have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
      have hμ_Iio : μ (Set.Iio t) = ENNReal.ofReal (cdf μ t) := by
        rw [measure_congr (Iio_ae_eq_Iic' (measure_singleton t)), ← ofReal_cdf μ t]
      have hmax_Iio : maxOrderStatMeasure m μ (Set.Iio t) = ENNReal.ofReal (cdf μ t ^ m) := by
        rw [maxOrderStatMeasure_Iio hm, hμ_Iio, ENNReal.ofReal_pow htF_pos.le]
      have hpow_pos : 0 < cdf μ t ^ m := pow_pos htF_pos m
      have hae_w : (fun x ↦ ENNReal.ofReal (w m x)) =ᵐ[volume]
          (Set.Iio t).indicator (fun x ↦ (ENNReal.ofReal (cdf μ t ^ m))⁻¹ *
            ENNReal.ofReal ((m : ℝ) * cdf μ x ^ (m - 1) * f x)) := by
        filter_upwards [hff₀, hnn] with x hfx₀ hfx_nn
        by_cases hxt : x < t
        · simp only [w, Set.mem_Iio.mpr hxt, Set.indicator_of_mem]
          have hf₀_nn : 0 ≤ f₀ x := hfx₀ ▸ hfx_nn
          rw [max_eq_left hf₀_nn, ← hfx₀, div_eq_inv_mul,
            ENNReal.ofReal_mul (inv_nonneg.mpr hpow_pos.le), ENNReal.ofReal_inv_of_pos hpow_pos]
          congr 2
          ring
        · simp [w, hxt]
      rw [show σ m Set.univ = (volume.withDensity fun x ↦ ENNReal.ofReal (w m x)) Set.univ from rfl,
        withDensity_congr_ae hae_w, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ∫⁻ x, (Set.Iio t).indicator (fun x ↦ (ENNReal.ofReal (cdf μ t ^ m))⁻¹ *
            ENNReal.ofReal ((m : ℝ) * cdf μ x ^ (m - 1) * f x)) x
          = ∫⁻ x in Set.Iio t, (ENNReal.ofReal (cdf μ t ^ m))⁻¹ *
              ENNReal.ofReal ((m : ℝ) * cdf μ x ^ (m - 1) * f x) :=
            lintegral_indicator measurableSet_Iio _
        _ = (ENNReal.ofReal (cdf μ t ^ m))⁻¹ *
              ∫⁻ x in Set.Iio t, ENNReal.ofReal ((m : ℝ) * cdf μ x ^ (m - 1) * f x) :=
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpow_pos).ne')
        _ = (ENNReal.ofReal (cdf μ t ^ m))⁻¹ * maxOrderStatMeasure m μ (Set.Iio t) := by
            rw [hmax_m, withDensity_apply _ measurableSet_Iio]
        _ = 1 := by
            rw [hmax_Iio]
            exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpow_pos).ne'
              ENNReal.ofReal_lt_top.ne
    have hσ_prob : ∀ m, 1 ≤ m → IsProbabilityMeasure (σ m) := fun m hm ↦ ⟨hσ_univ m hm⟩
    have hlr : IsLikelihoodRatioDominated (w (2 * n - 1)) (w (2 * n + 1)) := by
      refine isLikelihoodRatioDominated_iff.2 ⟨hw_nonneg _, hw_nonneg _, fun x y hxy ↦ ?_⟩
      by_cases hy : y < t
      · have hx : x < t := hxy.trans_lt hy
        simp only [w, Set.mem_Iio.mpr hx, Set.mem_Iio.mpr hy, Set.indicator_of_mem]
        have hFxy : cdf μ x ≤ cdf μ y := monotone_cdf μ hxy
        have hsq_xy : cdf μ x ^ 2 ≤ cdf μ y ^ 2 := by nlinarith [cdf_nonneg μ x, cdf_nonneg μ y]
        have h_eq1 : (2 * n - 1 : ℕ) - 1 = 2 * n - 2 := by omega
        have h_eq2 : (2 * n + 1 : ℕ) - 1 = (2 * n - 2) + 2 := by omega
        have hpow_y : cdf μ y ^ ((2 * n + 1 : ℕ) - 1) = cdf μ y ^ (2 * n - 2) * cdf μ y ^ 2 := by
          rw [h_eq2, pow_add]
        have hpow_x : cdf μ x ^ ((2 * n + 1 : ℕ) - 1) = cdf μ x ^ (2 * n - 2) * cdf μ x ^ 2 := by
          rw [h_eq2, pow_add]
        rw [h_eq1, hpow_y, hpow_x]
        have hconst_nn : 0 ≤ ((2 * n - 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) *
            max (f₀ y) 0 * max (f₀ x) 0 * cdf μ y ^ (2 * n - 2) * cdf μ x ^ (2 * n - 2) /
            (cdf μ t ^ (2 * n - 1) * cdf μ t ^ (2 * n + 1)) :=
          div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_max_right _ _))
            (le_max_right _ _)) (pow_nonneg (cdf_nonneg μ y) _))
            (pow_nonneg (cdf_nonneg μ x) _))
            (mul_nonneg (pow_nonneg htF_pos.le _) (pow_nonneg htF_pos.le _))
        have hmul := mul_le_mul_of_nonneg_left hsq_xy hconst_nn
        calc (((2 * n - 1 : ℕ) : ℝ) * max (f₀ y) 0 * cdf μ y ^ (2 * n - 2) /
              cdf μ t ^ (2 * n - 1)) *
            (((2 * n + 1 : ℕ) : ℝ) * max (f₀ x) 0 * (cdf μ x ^ (2 * n - 2) * cdf μ x ^ 2) /
              cdf μ t ^ (2 * n + 1))
            = (((2 * n - 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * max (f₀ y) 0 * max (f₀ x) 0 *
                cdf μ y ^ (2 * n - 2) * cdf μ x ^ (2 * n - 2) /
                (cdf μ t ^ (2 * n - 1) * cdf μ t ^ (2 * n + 1))) * cdf μ x ^ 2 := by ring
          _ ≤ (((2 * n - 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * max (f₀ y) 0 * max (f₀ x) 0 *
                cdf μ y ^ (2 * n - 2) * cdf μ x ^ (2 * n - 2) /
                (cdf μ t ^ (2 * n - 1) * cdf μ t ^ (2 * n + 1))) * cdf μ y ^ 2 := hmul
          _ = (((2 * n - 1 : ℕ) : ℝ) * max (f₀ x) 0 * cdf μ x ^ (2 * n - 2) /
                cdf μ t ^ (2 * n - 1)) *
              (((2 * n + 1 : ℕ) : ℝ) * max (f₀ y) 0 * (cdf μ y ^ (2 * n - 2) * cdf μ y ^ 2) /
                cdf μ t ^ (2 * n + 1)) := by ring
      · simp only [w, Set.mem_Iio, hy, not_false_eq_true, Set.indicator_of_notMem, zero_mul,
          mul_zero, le_refl]
    have h_prob₁ : IsProbabilityMeasure (σ (2 * n - 1)) := hσ_prob (2 * n - 1) (by omega)
    have h_prob₂ : IsProbabilityMeasure (σ (2 * n + 1)) := hσ_prob (2 * n + 1) (by omega)
    have hsd : IsStochasticallyDominated (σ (2 * n - 1)) (σ (2 * n + 1)) :=
      hlr.isStochasticallyDominated_volume_withDensity (hw_meas _) (hw_meas _)
    have hσ_null : ∀ m, σ m (Set.Icc a t)ᶜ = 0 := by
      intro m
      have h_sub : (Set.Icc a t)ᶜ = Set.Iio a ∪ Set.Ioi t := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          not_and_or, not_le]
      rw [h_sub, measure_union_null_iff]
      constructor
      · have hzero_a : f =ᵐ[volume.restrict (Set.Iio a)] 0 :=
          ae_eq_zero_Iio_of_measure_Iio_eq_zero hμ hfm hnn ha
        have hw0 : (fun x ↦ ENNReal.ofReal (w m x)) =ᵐ[volume.restrict (Set.Iio a)] 0 := by
          filter_upwards [ae_restrict_of_ae hff₀, ae_restrict_of_ae hnn, hzero_a] with x h1 h2 h3
          have hfx0 : f₀ x = 0 := by simpa [h3] using h1.symm
          by_cases hxt : x < t
          · simp [w, hxt, hfx0]
          · simp [w, hxt]
        rw [withDensity_apply _ measurableSet_Iio, lintegral_congr_ae hw0]
        simp
      · have hw0 : ∀ x ∈ Set.Ioi t, ENNReal.ofReal (w m x) = 0 := fun x (hx : t < x) ↦ by
          have hnot : ¬ x < t := not_lt.mpr hx.le
          simp [w, hnot]
        rw [withDensity_apply _ measurableSet_Ioi]
        exact setLIntegral_eq_zero measurableSet_Ioi hw0
    have hf_int_σ : ∀ m, 1 ≤ m → Integrable f (σ m) := by
      intro m hm
      let _ : IsProbabilityMeasure (σ m) := hσ_prob m hm
      have h_ae_Icc : ∀ᵐ x ∂σ m, x ∈ Set.Icc a t := ae_iff.2 (hσ_null m)
      have h_ac : σ m ≪ volume := withDensity_absolutelyContinuous _ _
      have h_ae_nn : ∀ᵐ x ∂σ m, 0 ≤ f x := h_ac.ae_le hnn
      have h_bound : ∀ᵐ x ∂σ m, ‖f x‖ ≤ max (f t) 0 := by
        filter_upwards [h_ae_Icc, h_ae_nn] with x hx hfx
        rw [Real.norm_of_nonneg hfx]
        exact (hf_mono hx ⟨hat, le_rfl⟩ hx.2).trans (le_max_left _ _)
      exact (integrable_const (max (f t) 0)).mono' (hfm.aestronglyMeasurable.mono_ac h_ac) h_bound
    have hE_le : ∫ x, f x ∂σ (2 * n - 1) ≤ ∫ y, f y ∂σ (2 * n + 1) :=
      integral_le_of_isStochasticallyDominated_monotoneOn hsd measurableSet_Icc
        (hσ_null _) (hσ_null _) hf_mono (hf_int_σ _ (by omega)) (hf_int_σ _ (by omega))
    have hE_nonneg : 0 ≤ ∫ x, f x ∂σ (2 * n - 1) :=
      integral_nonneg_of_ae ((withDensity_absolutelyContinuous _ _).ae_le hnn)
    have hE_eq : ∀ m, 1 ≤ m →
        ∫ x, f x ∂σ m = ((m : ℝ) / cdf μ t ^ m) *
          ∫ x in Set.Iio t, f x ^ 2 * cdf μ x ^ (m - 1) := by
      intro m hm
      rw [TauCeti.MeasureTheory.integral_withDensity_ofReal (hw_meas m).aemeasurable
        (ae_of_all _ (hw_nonneg m))]
      have hae_int : (fun x ↦ w m x • f x) =ᵐ[volume]
          (Set.Iio t).indicator (fun x ↦ ((m : ℝ) / cdf μ t ^ m) *
            (f x ^ 2 * cdf μ x ^ (m - 1))) := by
        filter_upwards [hff₀, hnn] with x hx hfx
        by_cases hxt : x < t
        · have hf₀_nn : 0 ≤ f₀ x := hx ▸ hfx
          simp only [w, Set.mem_Iio, hxt, indicator_of_mem, smul_eq_mul]
          rw [max_eq_left hf₀_nn, ← hx]
          ring
        · simp [w, hxt]
      rw [integral_congr_ae hae_int, integral_indicator measurableSet_Iio, integral_const_mul]
    have hJ₁ : pastExtropy (maxOrderStatMeasure n μ) t =
        -((n : ℝ) ^ 2 / (2 * (2 * n - 1 : ℝ) * cdf μ t)) * ∫ x, f x ∂σ (2 * n - 1) := by
      rw [hE_eq (2 * n - 1) (by omega), pastExtropy_maxOrderStatMeasure_eq_integral hn hμ hfm hnn t]
      have h_pow1 : (2 * n - 1 : ℕ) - 1 = 2 * n - 2 := by omega
      have h_nat : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
        push_cast
        ring
      have h_sub1 : (2 * (n : ℝ) - 1) ≠ 0 := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have h_pow_split : cdf μ t ^ (2 * n) = cdf μ t * cdf μ t ^ (2 * n - 1) := by
        have h2n : 2 * n = (2 * n - 1) + 1 := by omega
        conv_lhs => rw [h2n]
        rw [pow_succ']
      have h_scalar : -((n : ℝ) ^ 2 / (2 * (cdf μ t * cdf μ t ^ (2 * n - 1)))) =
          -((n : ℝ) ^ 2 / (2 * (2 * (n : ℝ) - 1) * cdf μ t)) *
            ((2 * (n : ℝ) - 1) / cdf μ t ^ (2 * n - 1)) := by
        rw [neg_mul, div_mul_div_comm]
        congr 1
        calc (n : ℝ) ^ 2 / (2 * (cdf μ t * cdf μ t ^ (2 * n - 1)))
            = ((n : ℝ) ^ 2 * (2 * (n : ℝ) - 1)) /
                ((2 * (cdf μ t * cdf μ t ^ (2 * n - 1))) * (2 * (n : ℝ) - 1)) :=
              (mul_div_mul_right _ _ h_sub1).symm
          _ = ((n : ℝ) ^ 2 * (2 * (n : ℝ) - 1)) /
                (2 * (2 * (n : ℝ) - 1) * cdf μ t * cdf μ t ^ (2 * n - 1)) := by
              congr 1; ring
      rw [h_pow1, h_nat, h_pow_split, h_scalar, mul_assoc]
    have hJ₂ : pastExtropy (maxOrderStatMeasure (n + 1) μ) t =
        -(((n + 1 : ℕ) : ℝ) ^ 2 / (2 * (2 * n + 1 : ℝ) * cdf μ t)) *
          ∫ x, f x ∂σ (2 * n + 1) := by
      rw [hE_eq (2 * n + 1) (by omega),
        pastExtropy_maxOrderStatMeasure_eq_integral (by omega) hμ hfm hnn t]
      have h_pow1 : (2 * n + 1 : ℕ) - 1 = 2 * (n + 1) - 2 := by omega
      have h_eq2 : 2 * (n + 1) - 2 = 2 * n := by omega
      have h_nat : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
      have h_sub2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have h_pow_split : cdf μ t ^ (2 * (n + 1)) = cdf μ t * cdf μ t ^ (2 * n + 1) := by
        have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        conv_lhs => rw [h2n]
        rw [pow_succ']
      have h_scalar : -(((n + 1 : ℕ) : ℝ) ^ 2 / (2 * (cdf μ t * cdf μ t ^ (2 * n + 1)))) =
          -(((n + 1 : ℕ) : ℝ) ^ 2 / (2 * (2 * (n : ℝ) + 1) * cdf μ t)) *
            ((2 * (n : ℝ) + 1) / cdf μ t ^ (2 * n + 1)) := by
        rw [neg_mul, div_mul_div_comm]
        congr 1
        calc ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * (cdf μ t * cdf μ t ^ (2 * n + 1)))
            = (((n + 1 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) + 1)) /
                ((2 * (cdf μ t * cdf μ t ^ (2 * n + 1))) * (2 * (n : ℝ) + 1)) :=
              (mul_div_mul_right _ _ h_sub2).symm
          _ = (((n + 1 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) + 1)) /
                (2 * (2 * (n : ℝ) + 1) * cdf μ t * cdf μ t ^ (2 * n + 1)) := by
              congr 1; ring
      rw [h_pow1, h_eq2, h_nat, h_pow_split, h_scalar, mul_assoc]
    have hcoef_le : (n : ℝ) ^ 2 / (2 * (2 * n - 1 : ℝ) * cdf μ t) ≤
        ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * (2 * n + 1 : ℝ) * cdf μ t) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hd1 : 0 < 2 * (2 * (n : ℝ) - 1) * cdf μ t := by
        have : 0 < 2 * (n : ℝ) - 1 := by linarith
        positivity
      have hd2 : 0 < 2 * (2 * (n : ℝ) + 1) * cdf μ t := by positivity
      rw [div_le_div_iff₀ hd1 hd2]
      push_cast
      have hdiff : ((n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) - 1) - (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) =
          2 * (n : ℝ) ^ 2 - 1 := by ring
      have hpos_poly : 0 ≤ ((n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) - 1) -
          (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) := by
        rw [hdiff]
        nlinarith
      nlinarith [htF_pos]
    rw [hJ₂, hJ₁]
    have hcoef_nn₂ : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * (2 * n + 1 : ℝ) * cdf μ t) := by
      positivity
    have hprod := mul_le_mul hcoef_le hE_le hE_nonneg hcoef_nn₂
    linarith

/-- **Monotonicity of past extropy of the sample maximum in sample size.** If a probability law `μ`
with nonnegative density `f` assigns no mass below `a` and `f` is increasing on `[a, t]`, then
`n ↦ pastExtropy (maxOrderStatMeasure n μ) t` is antitone on `Set.Ici 1`. -/
theorem antitoneOn_pastExtropy_maxOrderStatMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {a t : ℝ} (ha : μ (Set.Iio a) = 0) (hat : a ≤ t)
    (hf_mono : MonotoneOn f (Set.Icc a t)) :
    AntitoneOn (fun n : ℕ ↦ pastExtropy (maxOrderStatMeasure n μ) t) (Set.Ici 1) :=
  antitoneOn_nat_Ici_of_succ_le fun _ hn ↦
    maxOrderStatMeasure_weighted_step hn hμ hfm hnn ha hat hf_mono

/-- Specialization of `antitoneOn_pastExtropy_maxOrderStatMeasure` to a nonnegative lifetime
distribution (`μ (Iio 0) = 0`) with an increasing density on `[0, T]` (`t < T`). -/
theorem antitoneOn_pastExtropy_maxOrderStatMeasure_of_Icc_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t < T)
    (hf_mono : MonotoneOn f (Set.Icc 0 T)) :
    AntitoneOn (fun n : ℕ ↦ pastExtropy (maxOrderStatMeasure n μ) t) (Set.Ici 1) :=
  antitoneOn_pastExtropy_maxOrderStatMeasure hμ hfm hnn h0 ht0
    (hf_mono.mono (Set.Icc_subset_Icc_right htT.le))

/-- **Lower bound on past extropy under a monotone density.** If a probability law `μ` with
nonnegative density `f` assigns no mass below `a` and `f` is increasing on `[a, t]`, then
`-(reversedHazardRate μ f t / 2) ≤ pastExtropy μ t`. -/
theorem neg_reversedHazardRate_div_two_le_pastExtropy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {a t : ℝ} (ha : μ (Set.Iio a) = 0) (hat : a ≤ t)
    (hf_mono : MonotoneOn f (Set.Icc a t)) :
    -(reversedHazardRate μ f t / 2) ≤ pastExtropy μ t := by
  by_cases htF : cdf μ t = 0
  · rw [pastExtropy_eq_integral_of_eq_withDensity hμ hfm hnn t, reversedHazardRate_def, htF]
    simp
  · have htF_pos : 0 < cdf μ t := (cdf_nonneg μ t).lt_of_ne' htF
    have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
    obtain ⟨hf_int, hsq_int⟩ := integrableOn_f_and_sq_of_monotoneOn hμ hfm hnn ha hat hf_mono
    have hzero : f =ᵐ[volume.restrict (Set.Iio a)] 0 :=
      ae_eq_zero_Iio_of_measure_Iio_eq_zero hμ hfm hnn ha
    have hle_Iio : ∀ᵐ x ∂volume.restrict (Set.Iio t), f x ^ 2 ≤ f t * f x := by
      rw [ae_restrict_iff' measurableSet_Iio]
      have h_null_ae : ∀ᵐ x ∂volume, x ∈ Set.Iio a → f x = 0 :=
        (ae_restrict_iff' measurableSet_Iio).mp hzero
      filter_upwards [hnn, h_null_ae] with x hfx hx_null hxt
      rcases lt_or_ge x a with hxa | hxa
      · simp [hx_null hxa]
      · have hfx_le : f x ≤ f t := hf_mono ⟨hxa, hxt.le⟩ ⟨hat, le_rfl⟩ hxt.le
        have hfx0 : 0 ≤ f x := hfx
        nlinarith
    have hint_le : ∫ x in Set.Iio t, f x ^ 2 ≤ ∫ x in Set.Iio t, f t * f x :=
      integral_mono_ae hsq_int (hf_int.const_mul (f t)) hle_Iio
    have hint_f : ∫ x in Set.Iio t, f x = cdf μ t := by
      rw [cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' (measure_singleton t)), hμ]
      exact (TauCeti.MeasureTheory.measureReal_withDensity_ofReal (ae_restrict_of_ae hnn)
        measurableSet_Iio.nullMeasurableSet hf_int.aemeasurable).symm
    rw [integral_const_mul, hint_f] at hint_le
    rw [pastExtropy_eq_integral_of_eq_withDensity hμ hfm hnn t, reversedHazardRate_def]
    have h_div_pos : 0 ≤ (1 : ℝ) / (2 * cdf μ t ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hint_le h_div_pos
    have h_rhs : (1 / (2 * cdf μ t ^ 2)) * (f t * cdf μ t) = f t / cdf μ t / 2 := by
      have hne : cdf μ t ≠ 0 := htF_pos.ne'
      field_simp
    linarith

/-- Specialization of `neg_reversedHazardRate_div_two_le_pastExtropy` to a nonnegative lifetime
distribution (`μ (Iio 0) = 0`) with an increasing density on `[0, T]` (`t < T`). -/
theorem neg_reversedHazardRate_div_two_le_pastExtropy_of_Icc_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t < T)
    (hf_mono : MonotoneOn f (Set.Icc 0 T)) :
    -(reversedHazardRate μ f t / 2) ≤ pastExtropy μ t :=
  neg_reversedHazardRate_div_two_le_pastExtropy hμ hfm hnn h0 ht0
    (hf_mono.mono (Set.Icc_subset_Icc_right htT.le))

end MonotoneDensity

end PaperLib.InformationTheory
