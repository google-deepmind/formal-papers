module

public import PaperLib.Probability.Queueing.DiscreteUpdating

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Marginal Distribution, Mean AoI, and Ergodic Laws of Bufferless $Ber/Geo/1/1$ Updating

Exact marginal stationary distribution, closed-form expected Age of Information (AoI) in both
arrival-service rate and traffic-intensity coordinates, path-law stationarity, and Cesàro strong
laws of large numbers for the discrete-time bufferless status updating system ($Ber/Geo/1/1$):

- `ProbabilityTheory.berGeo11TrafficIntensity`, `ProbabilityTheory.berGeo11Marginal`,
  `ProbabilityTheory.berGeo11Marginal_eq_of_ne`, `ProbabilityTheory.berGeo11MarginalPMF`,
  `ProbabilityTheory.berGeo11MarginalMeasure`,
  `ProbabilityTheory.map_aoi_berGeo11StationaryMeasure`,
  `ProbabilityTheory.map_aoi_eval_berGeo11PathLaw_stationary`: cancellation-free and closed-form
  marginal stationary AoI distributions and pushforward identities.
- `ProbabilityTheory.berGeo11AverageAoI`, `ProbabilityTheory.berGeo11AverageAoIByLoad`,
  `ProbabilityTheory.berGeo11AverageAoI_eq_berGeo11AverageAoIByLoad`,
  `ProbabilityTheory.integrable_aoi_berGeo11StationaryMeasure`,
  `ProbabilityTheory.integral_aoi_berGeo11StationaryMeasure`,
  `ProbabilityTheory.integral_berGeo11MarginalMeasure`: closed-form stationary expected AoI across
  all $0 < p < 1$, $0 < \gamma < 1$ (including $p = \gamma$).
- `ProbabilityTheory.ae_tendsto_cesaro_aoi_berGeo11PathLaw`,
  `ProbabilityTheory.tendsto_integral_abs_cesaro_aoi_berGeo11PathLaw`: almost-sure and $L^1$
  Cesàro ergodic theorems.

## References

* Jixiang Zhang, Yinfei Xu, *On Discrete Age of Information of Infinite Size Status Updating
  System*, arXiv:2204.11532 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology unitInterval

section MarginalDistribution

/-- Discrete traffic intensity `ρ_d = p / γ`. -/
@[expose] noncomputable def berGeo11TrafficIntensity (p γ : ℝ) : ℝ :=
  p / γ

/-- Definitional equation for `berGeo11TrafficIntensity`. -/
lemma berGeo11TrafficIntensity_def (p γ : ℝ) :
    berGeo11TrafficIntensity p γ = p / γ := rfl

/-- Cancellation-free marginal stationary AoI probability `Pr{Δ_{Ber/Geo/1/1} = n}` (`0` at
`n = 0`), defined for all `0 < p < 1` and `0 < γ < 1` (including `p = γ`). -/
@[expose] noncomputable def berGeo11Marginal (p γ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else
    let c := p * γ ^ 2 / (p + γ - p * γ)
    let conv (k : ℕ) := ∑ j ∈ Finset.range k, (1 - p) ^ j * (1 - γ) ^ (k - 1 - j)
    c * conv n + c * p * ∑ m ∈ Finset.Icc 1 (n - 1), conv (n - m) * (1 - γ) ^ m

/-- Definitional equation for `berGeo11Marginal`. -/
lemma berGeo11Marginal_def (p γ : ℝ) (n : ℕ) :
    berGeo11Marginal p γ n =
      if n = 0 then 0
      else
        let c := p * γ ^ 2 / (p + γ - p * γ)
        let conv (k : ℕ) := ∑ j ∈ Finset.range k, (1 - p) ^ j * (1 - γ) ^ (k - 1 - j)
        c * conv n + c * p * ∑ m ∈ Finset.Icc 1 (n - 1), conv (n - m) * (1 - γ) ^ m := rfl

/-- At `n = 0`, `berGeo11Marginal p γ 0 = 0`. -/
@[simp]
lemma berGeo11Marginal_zero (p γ : ℝ) :
    berGeo11Marginal p γ 0 = 0 := by
  simp [berGeo11Marginal_def]

/-- Evaluation of `berGeo11Marginal p γ n` for `n ≥ 1`. -/
lemma berGeo11Marginal_of_one_le (p γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    berGeo11Marginal p γ n =
      let c := p * γ ^ 2 / (p + γ - p * γ)
      let conv (k : ℕ) := ∑ j ∈ Finset.range k, (1 - p) ^ j * (1 - γ) ^ (k - 1 - j)
      c * conv n + c * p * ∑ m ∈ Finset.Icc 1 (n - 1), conv (n - m) * (1 - γ) ^ m := by
  rw [berGeo11Marginal_def]
  simp [show n ≠ 0 by omega]

/-- Slice summation identity: for every `n ≥ 1` and all `p, γ : ℝ`, summing
`berGeo11Stationary p γ` over all service ages `0 ≤ m < n` equals `berGeo11Marginal p γ n`. -/
theorem sum_fin_berGeo11Stationary_eq_berGeo11Marginal (p γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ m : Fin n, berGeo11Stationary p γ ⟨n, m.val, m.isLt⟩) = berGeo11Marginal p γ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  rw [berGeo11Stationary_empty p γ (k + 1) (by omega), berGeo11Marginal_of_one_le p γ (by omega)]
  dsimp only
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  congr 1
  have hstep : (∑ m : Fin k, berGeo11Stationary p γ ⟨k + 1, m.val + 1, by omega⟩) =
      ∑ m : Fin k, (p * γ ^ 2 / (p + γ - p * γ)) * p *
        ((∑ j ∈ Finset.range (k + 1 - (m.val + 1)),
          (1 - p) ^ j * (1 - γ) ^ (k + 1 - (m.val + 1) - 1 - j)) * (1 - γ) ^ (m.val + 1)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [berGeo11Stationary_busy p γ (by omega) (by omega)]
    ring
  rw [hstep, ← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
    (∑ j ∈ Finset.range (k + 1 - (m + 1)),
      (1 - p) ^ j * (1 - γ) ^ (k + 1 - (m + 1) - 1 - j)) * (1 - γ) ^ (m + 1)),
    Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun m : ℕ ↦
      (∑ j ∈ Finset.range (k + 1 - m),
        (1 - p) ^ j * (1 - γ) ^ (k + 1 - m - 1 - j)) * (1 - γ) ^ m) 0 k 1,
    zero_add, ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]

private lemma sub_mul_sum_Icc_one_sub_pow (p γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (γ - p) * ∑ m ∈ Finset.Icc 1 (n - 1), (1 - p) ^ (n - m) * (1 - γ) ^ m =
      (1 - p) ^ n * (1 - γ) - (1 - p) * (1 - γ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : k + 1 + 1 - 1 = k + 1 := by omega
    rw [hsub, Finset.sum_Icc_succ_top (by omega), mul_add]
    have hshift : (∑ m ∈ Finset.Icc 1 k, (1 - p) ^ (k + 1 + 1 - m) * (1 - γ) ^ m) =
        (1 - p) * ∑ m ∈ Finset.Icc 1 k, (1 - p) ^ (k + 1 - m) * (1 - γ) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      rw [show k + 1 + 1 - m = (k + 1 - m) + 1 by omega, pow_succ']
      ring
    rw [hshift]
    have ih' : (γ - p) * ∑ m ∈ Finset.Icc 1 k, (1 - p) ^ (k + 1 - m) * (1 - γ) ^ m =
        (1 - p) ^ (k + 1) * (1 - γ) - (1 - p) * (1 - γ) ^ (k + 1) := by
      simpa using ih (by omega)
    have hlast : k + 1 + 1 - (k + 1) = 1 := by omega
    rw [hlast, pow_one, pow_succ (1 - p) (k + 1), pow_succ (1 - γ) (k + 1)]
    linear_combination (1 - p) * ih'

/-- Closed-form marginal stationary AoI distribution when `γ ≠ p`: for `1 ≤ n` and `γ ≠ p`,
`berGeo11Marginal p γ n` equals the two-term rational geometric expression of `(p, γ)`. -/
theorem berGeo11Marginal_eq_of_ne {p γ : ℝ} (hgp : γ ≠ p) {n : ℕ} (hn : 1 ≤ n) :
    berGeo11Marginal p γ n =
      p * (1 - p) * γ ^ 3 * ((1 - p) ^ n - (1 - γ) ^ n) / ((p + γ - p * γ) * (γ - p) ^ 2) -
        (p * γ) ^ 2 * (n : ℝ) * (1 - γ) ^ n / ((p + γ - p * γ) * (γ - p)) := by
  have hgp' : γ - p ≠ 0 := sub_ne_zero.mpr hgp
  rw [berGeo11Marginal_of_one_le p γ hn]
  dsimp only
  have hsum_inner :
      (γ - p) ^ 2 * ∑ m ∈ Finset.Icc 1 (n - 1),
        (∑ j ∈ Finset.range (n - m), (1 - p) ^ j * (1 - γ) ^ (n - m - 1 - j)) * (1 - γ) ^ m =
      (1 - p) ^ n * (1 - γ) - (1 - p) * (1 - γ) ^ n -
        ((n - 1 : ℕ) : ℝ) * (γ - p) * (1 - γ) ^ n := by
    have hfirst :
        (γ - p) * ∑ m ∈ Finset.Icc 1 (n - 1),
          (∑ j ∈ Finset.range (n - m), (1 - p) ^ j * (1 - γ) ^ (n - m - 1 - j)) * (1 - γ) ^ m =
        (∑ m ∈ Finset.Icc 1 (n - 1), (1 - p) ^ (n - m) * (1 - γ) ^ m) -
          ∑ m ∈ Finset.Icc 1 (n - 1), (1 - γ) ^ n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := by have := (Finset.mem_Icc.mp hm).2; omega
      have hid := sub_mul_sum_range_one_sub_pow p γ (n - m)
      have hpow : (1 - γ) ^ (n - m) * (1 - γ) ^ m = (1 - γ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hmn]
      linear_combination (1 - γ) ^ m * hid - hpow
    have hsecond : (γ - p) ^ 2 * ∑ m ∈ Finset.Icc 1 (n - 1),
        (∑ j ∈ Finset.range (n - m), (1 - p) ^ j * (1 - γ) ^ (n - m - 1 - j)) * (1 - γ) ^ m =
        (γ - p) * ((γ - p) * ∑ m ∈ Finset.Icc 1 (n - 1),
          (∑ j ∈ Finset.range (n - m), (1 - p) ^ j * (1 - γ) ^ (n - m - 1 - j)) * (1 - γ) ^ m) := by
      ring
    rw [hsecond, hfirst, mul_sub, Finset.sum_const, Nat.card_Icc,
      show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul]
    have htel := sub_mul_sum_Icc_one_sub_pow p γ hn
    linear_combination htel
  have hid_n := sub_mul_sum_range_one_sub_pow p γ n
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast] at hsum_inner
  by_cases hden : p + γ - p * γ = 0
  · simp [hden]
  · field_simp [hden, hgp']
    linear_combination p * γ ^ 2 * (γ - p) * hid_n + p ^ 2 * γ ^ 2 * hsum_inner

/-- Strict positivity of `berGeo11Marginal p γ n` for all `n ≥ 1` when `0 < p < 1` and
`0 < γ < 1`. -/
theorem berGeo11Marginal_pos {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < berGeo11Marginal p γ n := by
  rw [← sum_fin_berGeo11Stationary_eq_berGeo11Marginal p γ hn]
  exact Finset.sum_pos
    (fun m _ ↦ berGeo11Stationary_pos hp0 hp1 hq0 hq1 ⟨n, m.val, m.isLt⟩)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Nonnegativity of `berGeo11Marginal p γ n` for all `n : ℕ` when `0 < p < 1` and `0 < γ < 1`. -/
theorem berGeo11Marginal_nonneg {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1)
    (n : ℕ) :
    0 ≤ berGeo11Marginal p γ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact (berGeo11Marginal_pos hp0 hp1 hq0 hq1 (Nat.pos_of_ne_zero hn0)).le

private def discreteAoIFiberEquiv (n : ℕ) : Fin n ≃ { x : DiscreteAoIState // x.aoi = n } where
  toFun m := ⟨⟨n, m.val, m.isLt⟩, rfl⟩
  invFun x := ⟨x.val.serviceAge, x.val.serviceAge_lt_aoi.trans_eq x.property⟩
  left_inv m := by ext; rfl
  right_inv x := by
    rcases x with ⟨⟨xa, xm, hxm⟩, rfl⟩
    rfl

/-- Pushforward of `berGeo11StationaryPMF` along `DiscreteAoIState.aoi` evaluates at `n` to
`ENNReal.ofReal (berGeo11Marginal p γ n)`. -/
theorem map_aoi_berGeo11StationaryPMF_apply {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) (n : ℕ) :
    ((berGeo11StationaryPMF hp0 hp1 hq0 hq1).map DiscreteAoIState.aoi) n =
      ENNReal.ofReal (berGeo11Marginal p γ n) := by
  rw [PMF.map_apply]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [berGeo11Marginal_zero, ENNReal.ofReal_zero]
    rw [tsum_eq_zero_iff]
    intro x
    have hx1 : 1 ≤ x.aoi := x.one_le_aoi
    simp [show 0 ≠ x.aoi by omega]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hsupp : Function.support
        (fun x : DiscreteAoIState ↦
          if n = x.aoi then (berGeo11StationaryPMF hp0 hp1 hq0 hq1) x else 0) ⊆
        Set.range (fun y : { x : DiscreteAoIState // x.aoi = n } ↦ y.val) := by
      intro x hx
      rw [Function.mem_support, ne_eq, ite_eq_right_iff] at hx
      push Not at hx
      exact ⟨⟨x, hx.1.symm⟩, rfl⟩
    have htsum : (∑' x : DiscreteAoIState,
          if n = x.aoi then (berGeo11StationaryPMF hp0 hp1 hq0 hq1) x else 0) =
        ∑' y : { x : DiscreteAoIState // x.aoi = n },
          (berGeo11StationaryPMF hp0 hp1 hq0 hq1) y.val := by
      rw [← Subtype.coe_injective.tsum_eq hsupp]
      refine tsum_congr fun y ↦ ?_
      simp [y.property]
    have hdec : (∑' a : DiscreteAoIState,
          @ite ℝ≥0∞ (n = a.aoi) (Classical.propDecidable (n = a.aoi))
            ((berGeo11StationaryPMF hp0 hp1 hq0 hq1) a) 0) =
        ∑' x : DiscreteAoIState,
          if n = x.aoi then (berGeo11StationaryPMF hp0 hp1 hq0 hq1) x else 0 := by
      refine tsum_congr fun x ↦ ?_
      split_ifs <;> rfl
    rw [hdec, htsum, ← (discreteAoIFiberEquiv n).tsum_eq, tsum_fintype]
    have hcongr :
        (∑ m : Fin n, (berGeo11StationaryPMF hp0 hp1 hq0 hq1) (discreteAoIFiberEquiv n m).val) =
        ∑ m : Fin n, ENNReal.ofReal (berGeo11Stationary p γ ⟨n, m.val, m.isLt⟩) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [berGeo11StationaryPMF_apply]
      rfl
    rw [hcongr,
      ← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ berGeo11Stationary_nonneg hp0 hp1 hq0 hq1 _),
      sum_fin_berGeo11Stationary_eq_berGeo11Marginal p γ hn1]

/-- Total probability mass of `berGeo11Marginal` over `ℕ` equals `1` (`HasSum`). -/
theorem hasSum_berGeo11Marginal {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    HasSum (berGeo11Marginal p γ) 1 := by
  have hpmf : (∑' n : ℕ, ENNReal.ofReal (berGeo11Marginal p γ n)) = 1 := by
    have h := PMF.tsum_coe ((berGeo11StationaryPMF hp0 hp1 hq0 hq1).map DiscreteAoIState.aoi)
    simpa [map_aoi_berGeo11StationaryPMF_apply hp0 hp1 hq0 hq1] using h
  have hne_top : (∑' n : ℕ, ENNReal.ofReal (berGeo11Marginal p γ n)) ≠ ⊤ := by
    rw [hpmf]
    exact ENNReal.one_ne_top
  have h := ENNReal.hasSum_toReal
    (f := fun n : ℕ ↦ ENNReal.ofReal (berGeo11Marginal p γ n)) hne_top
  have hfn : (fun n : ℕ ↦ (ENNReal.ofReal (berGeo11Marginal p γ n)).toReal) =
      berGeo11Marginal p γ := by
    ext n
    exact ENNReal.toReal_ofReal (berGeo11Marginal_nonneg hp0 hp1 hq0 hq1 n)
  have htsum : (∑' n : ℕ, berGeo11Marginal p γ n) = 1 := by
    rw [← hfn, ← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), hpmf, ENNReal.toReal_one]
  rwa [hfn, htsum] at h

/-- Total probability mass of `berGeo11Marginal` over `ℕ` equals `1` (`tsum`). -/
theorem tsum_berGeo11Marginal {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    (∑' n : ℕ, berGeo11Marginal p γ n) = 1 :=
  (hasSum_berGeo11Marginal hp0 hp1 hq0 hq1).tsum_eq

/-- Canonical marginal `PMF ℕ` of the stationary Age of Information $\Delta_{Ber/Geo/1/1}$. -/
@[expose] noncomputable def berGeo11MarginalPMF {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (berGeo11Marginal p γ n),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (berGeo11Marginal_nonneg hp0 hp1 hq0 hq1)
        (hasSum_berGeo11Marginal hp0 hp1 hq0 hq1).summable,
        tsum_berGeo11Marginal hp0 hp1 hq0 hq1, ENNReal.ofReal_one])⟩

/-- Underlying function of `berGeo11MarginalPMF`. -/
lemma berGeo11MarginalPMF_def {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    (berGeo11MarginalPMF hp0 hp1 hq0 hq1 : ℕ → ℝ≥0∞) =
      fun n ↦ ENNReal.ofReal (berGeo11Marginal p γ n) := rfl

/-- Pointwise evaluation of `berGeo11MarginalPMF`. -/
@[simp, grind =]
lemma berGeo11MarginalPMF_apply {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (n : ℕ) :
    berGeo11MarginalPMF hp0 hp1 hq0 hq1 n = ENNReal.ofReal (berGeo11Marginal p γ n) := rfl

/-- Exact `PMF` pushforward identity: `(berGeo11StationaryPMF hp0 hp1 hq0 hq1).map
DiscreteAoIState.aoi` equals `berGeo11MarginalPMF hp0 hp1 hq0 hq1`. -/
@[simp, grind =]
theorem map_aoi_berGeo11StationaryPMF {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    (berGeo11StationaryPMF hp0 hp1 hq0 hq1).map DiscreteAoIState.aoi =
      berGeo11MarginalPMF hp0 hp1 hq0 hq1 := by
  ext n
  exact map_aoi_berGeo11StationaryPMF_apply hp0 hp1 hq0 hq1 n

/-- Canonical marginal stationary probability `Measure ℕ` of $\Delta_{Ber/Geo/1/1}$. -/
@[expose] noncomputable def berGeo11MarginalMeasure {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    Measure ℕ :=
  (berGeo11MarginalPMF hp0 hp1 hq0 hq1).toMeasure

/-- Definitional equation for `berGeo11MarginalMeasure`. -/
lemma berGeo11MarginalMeasure_def {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    berGeo11MarginalMeasure hp0 hp1 hq0 hq1 =
      (berGeo11MarginalPMF hp0 hp1 hq0 hq1).toMeasure := rfl

/-- `berGeo11MarginalMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureBerGeo11MarginalMeasure {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) :
    IsProbabilityMeasure (berGeo11MarginalMeasure hp0 hp1 hq0 hq1) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

/-- Singleton extended-real mass of `berGeo11MarginalMeasure`. -/
@[simp, grind =]
theorem berGeo11MarginalMeasure_apply_singleton {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) (n : ℕ) :
    berGeo11MarginalMeasure hp0 hp1 hq0 hq1 {n} = ENNReal.ofReal (berGeo11Marginal p γ n) := by
  rw [berGeo11MarginalMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
    berGeo11MarginalPMF_apply]

/-- Singleton real mass of `berGeo11MarginalMeasure`. -/
@[simp, grind =]
theorem berGeo11MarginalMeasure_real_singleton {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) (n : ℕ) :
    (berGeo11MarginalMeasure hp0 hp1 hq0 hq1).real {n} = berGeo11Marginal p γ n := by
  rw [measureReal_def, berGeo11MarginalMeasure_apply_singleton,
    ENNReal.toReal_ofReal (berGeo11Marginal_nonneg hp0 hp1 hq0 hq1 n)]

/-- Exact measure pushforward identity: `(berGeo11StationaryMeasure hp0 hp1 hq0 hq1).map
DiscreteAoIState.aoi` equals `berGeo11MarginalMeasure hp0 hp1 hq0 hq1`. -/
theorem map_aoi_berGeo11StationaryMeasure {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    (berGeo11StationaryMeasure hp0 hp1 hq0 hq1).map DiscreteAoIState.aoi =
      berGeo11MarginalMeasure hp0 hp1 hq0 hq1 := by
  rw [berGeo11StationaryMeasure_def, berGeo11MarginalMeasure_def,
    PMF.toMeasure_map DiscreteAoIState.aoi (berGeo11StationaryPMF hp0 hp1 hq0 hq1)
      (measurable_of_countable DiscreteAoIState.aoi),
    map_aoi_berGeo11StationaryPMF]

/-- Time-slot stationarity of the two-dimensional age process started from
`berGeo11StationaryMeasure`: the time-`k` marginal of `berGeo11PathLaw` equals
`berGeo11StationaryMeasure` for every `k : ℕ`. -/
theorem map_eval_berGeo11PathLaw_stationary {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) (k : ℕ) :
    (berGeo11PathLaw (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) p γ).map
        (fun x : ℕ → DiscreteAoIState ↦ x k) =
      berGeo11StationaryMeasure hp0 hp1 hq0 hq1 := by
  induction k with
  | zero =>
    rw [berGeo11PathLaw_def, markovChainLaw_map_eval_zero]
  | succ k ih =>
    rw [berGeo11PathLaw_def, markovChainLaw_map_eval_succ, ← berGeo11PathLaw_def, ih]
    exact (invariant_berGeo11Kernel hp0 hp1 hq0 hq1).def

/-- Time-slot stationarity of the scalar AoI coordinate along `berGeo11PathLaw`: started from
`berGeo11StationaryMeasure`, the time-`k` AoI `(x k).aoi` has distribution
`berGeo11MarginalMeasure` for every `k : ℕ`. -/
theorem map_aoi_eval_berGeo11PathLaw_stationary {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) (k : ℕ) :
    (berGeo11PathLaw (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) p γ).map
        (fun x : ℕ → DiscreteAoIState ↦ (x k).aoi) =
      berGeo11MarginalMeasure hp0 hp1 hq0 hq1 := by
  have hcomp : (fun x : ℕ → DiscreteAoIState ↦ (x k).aoi) =
      DiscreteAoIState.aoi ∘ (fun x : ℕ → DiscreteAoIState ↦ x k) := rfl
  rw [hcomp,
    ← Measure.map_map (measurable_of_countable DiscreteAoIState.aoi) (measurable_pi_apply k),
    map_eval_berGeo11PathLaw_stationary hp0 hp1 hq0 hq1 k,
    map_aoi_berGeo11StationaryMeasure hp0 hp1 hq0 hq1]

end MarginalDistribution

section AverageAoIAndErgodicity

/-- Closed-form stationary average AoI `overline{Δ}_{Ber/Geo/1/1}` expressed in `(p, γ)`. -/
@[expose] noncomputable def berGeo11AverageAoI (p γ : ℝ) : ℝ :=
  (1 - γ) / γ + 1 / p + p * (1 - γ) / (γ * (p + γ - p * γ))

/-- Definitional equation for `berGeo11AverageAoI`. -/
lemma berGeo11AverageAoI_def (p γ : ℝ) :
    berGeo11AverageAoI p γ = (1 - γ) / γ + 1 / p + p * (1 - γ) / (γ * (p + γ - p * γ)) := rfl

/-- Closed-form stationary average AoI `overline{Δ}_{Ber/Geo/1/1}` expressed in `(γ, ρ_d)` where
`ρ_d = p / γ` is the discrete traffic intensity. -/
@[expose] noncomputable def berGeo11AverageAoIByLoad (γ ρ : ℝ) : ℝ :=
  1 / γ * ((1 - γ) + 1 / ρ + ρ / (1 / (1 - γ) + ρ))

/-- Definitional equation for `berGeo11AverageAoIByLoad`. -/
lemma berGeo11AverageAoIByLoad_def (γ ρ : ℝ) :
    berGeo11AverageAoIByLoad γ ρ = 1 / γ * ((1 - γ) + 1 / ρ + ρ / (1 / (1 - γ) + ρ)) := rfl

/-- Equivalence of `(p, γ)` and `(γ, ρ_d)` closed-form expressions for the bufferless
$Ber/Geo/1/1$ average AoI whenever `p ≠ 0`, `γ ≠ 0`, `γ ≠ 1`, and `p + γ - p * γ ≠ 0`. -/
theorem berGeo11AverageAoI_eq_berGeo11AverageAoIByLoad {p γ : ℝ} (hp0 : p ≠ 0) (hq0 : γ ≠ 0)
    (hq1 : γ ≠ 1) (hden : p + γ - p * γ ≠ 0) :
    berGeo11AverageAoI p γ = berGeo11AverageAoIByLoad γ (berGeo11TrafficIntensity p γ) := by
  rw [berGeo11AverageAoI_def, berGeo11AverageAoIByLoad_def, berGeo11TrafficIntensity_def]
  have h1q : 1 - γ ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hden2 : 1 / (1 - γ) + p / γ ≠ 0 := by
    intro h
    have hmul : (1 / (1 - γ) + p / γ) * ((1 - γ) * γ) = 0 := by rw [h, zero_mul]
    have hexp : (1 / (1 - γ) + p / γ) * ((1 - γ) * γ) = p + γ - p * γ := by
      field_simp [h1q, hq0]
      ring
    exact hden (hexp ▸ hmul)
  field_simp [hp0, hq0, h1q, hden, hden2]
  ring

private lemma add_sub_mul_pos_of_lt {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) :
    0 < p + γ - p * γ := by
  nlinarith

private def antidiagSigmaEquiv' : (ℕ × ℕ) ≃ Σ k : ℕ, Fin (k + 1) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
  invFun s := ⟨s.2.val, s.1 - s.2.val⟩
  left_inv p := by
    rcases p with ⟨j, i⟩
    simp only [Nat.add_sub_cancel_left]
  right_inv s := by
    rcases s with ⟨k, ⟨j, hj⟩⟩
    refine Sigma.ext (by dsimp only; omega) ?_
    exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl

private lemma hasSum_succ_mul_one_sub_pow_of_lt {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 - ξ) ^ n) (1 / ξ ^ 2) := by
  have hnorm : ‖1 - ξ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hξ1)]
    linarith
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm
  have hfn : (fun n : ℕ ↦ (((n + 1).choose 1 : ℝ) * (1 - ξ) ^ n)) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 - ξ) ^ n := by
    ext n; simp
  rw [hfn, sub_sub_cancel, pow_two] at h
  simpa [one_div, pow_two] using h

private lemma hasSum_nat_mul_one_sub_pow_of_lt {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (1 - ξ) ^ n) ((1 - ξ) / ξ ^ 2) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  have h := (hasSum_succ_mul_one_sub_pow_of_lt hξ0 hξ1).mul_left (1 - ξ)
  have hfn : (fun n : ℕ ↦ (1 - ξ) * (((n + 1 : ℕ) : ℝ) * (1 - ξ) ^ n)) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 - ξ) ^ (n + 1) := by
    ext n
    rw [pow_succ]
    ring
  rw [hfn] at h
  simpa [div_eq_mul_inv] using h

private lemma hasSum_succ_mul_conv_one_sub {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (k + 1), (1 - p) ^ j * (1 - γ) ^ (k - j))
      ((p + γ - p * γ) / (p ^ 2 * γ ^ 2)) := by
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have h1p1 : 1 - p < 1 := sub_lt_self 1 hp0
  have h1q0 : 0 ≤ 1 - γ := sub_nonneg.mpr hq1.le
  have h1q1 : 1 - γ < 1 := sub_lt_self 1 hq0
  have h1 := (hasSum_succ_mul_one_sub_pow_of_lt hp0 hp1).mul
    (hasSum_geometric_of_lt_one h1q0 h1q1)
    ((hasSum_succ_mul_one_sub_pow_of_lt hp0 hp1).summable.mul_of_nonneg
      (summable_geometric_of_lt_one h1q0 h1q1)
      (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1p0 _))
      (fun _ ↦ pow_nonneg h1q0 _))
  have h2 := (hasSum_geometric_of_lt_one h1p0 h1p1).mul
    (hasSum_nat_mul_one_sub_pow_of_lt hq0 hq1)
    ((summable_geometric_of_lt_one h1p0 h1p1).mul_of_nonneg
      (hasSum_nat_mul_one_sub_pow_of_lt hq0 hq1).summable
      (fun _ ↦ pow_nonneg h1p0 _)
      (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1q0 _)))
  have hprod : HasSum (fun ab : ℕ × ℕ ↦
      ((ab.1 + ab.2 + 1 : ℕ) : ℝ) * (1 - p) ^ ab.1 * (1 - γ) ^ ab.2)
      ((p + γ - p * γ) / (p ^ 2 * γ ^ 2)) := by
    have hsum := h1.add h2
    have hfn : (fun ab : ℕ × ℕ ↦
          ((ab.1 + 1 : ℕ) : ℝ) * (1 - p) ^ ab.1 * (1 - γ) ^ ab.2 +
            (1 - p) ^ ab.1 * ((ab.2 : ℝ) * (1 - γ) ^ ab.2)) =
        fun ab : ℕ × ℕ ↦ ((ab.1 + ab.2 + 1 : ℕ) : ℝ) * (1 - p) ^ ab.1 * (1 - γ) ^ ab.2 := by
      ext ⟨j, i⟩
      push_cast
      ring
    have hval : (1 / p ^ 2) * (1 - (1 - γ))⁻¹ + (1 - (1 - p))⁻¹ * ((1 - γ) / γ ^ 2) =
        (p + γ - p * γ) / (p ^ 2 * γ ^ 2) := by
      rw [sub_sub_cancel, sub_sub_cancel]
      field_simp [hp0.ne', hq0.ne']
      ring
    rwa [hfn, hval] at hsum
  rw [← antidiagSigmaEquiv'.symm.hasSum_iff] at hprod
  have hsigma := hprod.sigma fun k ↦ hasSum_fintype _
  refine hsigma.congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply, antidiagSigmaEquiv', Equiv.coe_fn_symm_mk]
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjk : j.val + (k - j.val) = k := by omega
  rw [hjk]
  ring

private lemma hasSum_berGeo11Stationary_mul_aoi_col {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (m : ℕ) :
    HasSum (fun k : ℕ ↦
        berGeo11Stationary p γ ⟨k + m + 1, m, by omega⟩ * ((k + m + 1 : ℕ) : ℝ))
      (if m = 0 then 1 / p
       else (1 - γ) ^ m + p * γ * (1 - γ) ^ m / (p + γ - p * γ) * (m : ℝ)) := by
  have hden : p + γ - p * γ ≠ 0 := (add_sub_mul_pos_of_lt hp0 hp1 hq0).ne'
  have hconv0 := hasSum_conv_one_sub_pow hp0 hp1 hq0 hq1
  have hconv1 := hasSum_succ_mul_conv_one_sub hp0 hp1 hq0 hq1
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [↓reduceIte]
    have hmul := hconv1.mul_left (p * γ ^ 2 / (p + γ - p * γ))
    have hfn : (fun k : ℕ ↦ (p * γ ^ 2 / (p + γ - p * γ)) *
          (((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), (1 - p) ^ j * (1 - γ) ^ (k - j))) =
        fun k : ℕ ↦ berGeo11Stationary p γ ⟨k + 0 + 1, 0, by omega⟩ * ((k + 0 + 1 : ℕ) : ℝ) := by
      ext k
      have hst : (⟨k + 0 + 1, 0, by omega⟩ : DiscreteAoIState) = ⟨k + 1, 0, by omega⟩ :=
        DiscreteAoIState.ext (show k + 0 + 1 = k + 1 by omega) rfl
      rw [hst, berGeo11Stationary_empty]
      simp only [Nat.add_sub_cancel]
      ring
    have hval : (p * γ ^ 2 / (p + γ - p * γ)) * ((p + γ - p * γ) / (p ^ 2 * γ ^ 2)) = 1 / p := by
      field_simp [hp0.ne', hq0.ne', hden]
    rwa [hfn, hval] at hmul
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    simp only [hm0, ↓reduceIte]
    let c : ℝ := p * γ ^ 2 / (p + γ - p * γ)
    have h1 := hconv1.mul_left (c * (p * (1 - γ) ^ m))
    have h2 := hconv0.mul_left (c * (p * (1 - γ) ^ m) * (m : ℝ))
    have htot := h1.add h2
    have hfn : (fun k : ℕ ↦
          c * (p * (1 - γ) ^ m) *
            (((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), (1 - p) ^ j * (1 - γ) ^ (k - j)) +
          c * (p * (1 - γ) ^ m) * (m : ℝ) *
            ∑ j ∈ Finset.range (k + 1), (1 - p) ^ j * (1 - γ) ^ (k - j)) =
        fun k : ℕ ↦ berGeo11Stationary p γ ⟨k + m + 1, m, by omega⟩ * ((k + m + 1 : ℕ) : ℝ) := by
      ext k
      rw [berGeo11Stationary_busy p γ hm1 (by omega)]
      have hexp1 : k + m + 1 - m = k + 1 := by omega
      rw [hexp1, Nat.add_sub_cancel]
      dsimp only [c]
      push_cast
      ring
    have hval : c * (p * (1 - γ) ^ m) * ((p + γ - p * γ) / (p ^ 2 * γ ^ 2)) +
        c * (p * (1 - γ) ^ m) * (m : ℝ) * (1 / (p * γ)) =
        (1 - γ) ^ m + p * γ * (1 - γ) ^ m / (p + γ - p * γ) * (m : ℝ) := by
      dsimp only [c]
      field_simp [hp0.ne', hq0.ne', hden]
    rwa [hfn, hval] at htot

private lemma hasSum_berGeo11Stationary_mul_aoi {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    HasSum (fun x : DiscreteAoIState ↦ berGeo11Stationary p γ x * (x.aoi : ℝ))
      (berGeo11AverageAoI p γ) := by
  have hden : p + γ - p * γ ≠ 0 := (add_sub_mul_pos_of_lt hp0 hp1 hq0).ne'
  rw [← discreteAoIStateSigmaEquiv.symm.hasSum_iff]
  let colMean : ℕ → ℝ := fun m ↦
    if m = 0 then 1 / p else (1 - γ) ^ m + p * γ * (1 - γ) ^ m / (p + γ - p * γ) * (m : ℝ)
  have hcol_has : ∀ m : ℕ,
      HasSum (fun k : ℕ ↦
          ((fun x : DiscreteAoIState ↦ berGeo11Stationary p γ x * (x.aoi : ℝ)) ∘
            discreteAoIStateSigmaEquiv.symm) ⟨m, k⟩)
        (colMean m) := fun m ↦ by
    simpa [Function.comp_def, colMean] using
      hasSum_berGeo11Stationary_mul_aoi_col hp0 hp1 hq0 hq1 m
  have hgeom1 : HasSum (fun m : ℕ ↦ (1 - γ) ^ (m + 1)) ((1 - γ) / γ) := by
    have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hq1.le) (sub_lt_self 1 hq0)).mul_left
      (1 - γ)
    have hfn : (fun m : ℕ ↦ (1 - γ) * (1 - γ) ^ m) = fun m : ℕ ↦ (1 - γ) ^ (m + 1) := by
      ext m; rw [← pow_succ']
    rw [hfn, sub_sub_cancel] at h
    simpa [div_eq_mul_inv] using h
  have hgeom2 : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (1 - γ) ^ (m + 1))
      ((1 - γ) / γ ^ 2) := by
    have h := (hasSum_succ_mul_one_sub_pow_of_lt hq0 hq1).mul_left (1 - γ)
    have hfn : (fun m : ℕ ↦ (1 - γ) * (((m + 1 : ℕ) : ℝ) * (1 - γ) ^ m)) =
        fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (1 - γ) ^ (m + 1) := by
      ext m; rw [pow_succ]; ring
    rw [hfn] at h
    simpa [div_eq_mul_inv] using h
  have houter : HasSum colMean (berGeo11AverageAoI p γ) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    have h0 : colMean 0 = 1 / p := by simp [colMean]
    rw [h0]
    have hshift := hgeom1.add (hgeom2.mul_left (p * γ / (p + γ - p * γ)))
    have hfn : (fun m : ℕ ↦
          (1 - γ) ^ (m + 1) +
            (p * γ / (p + γ - p * γ)) * (((m + 1 : ℕ) : ℝ) * (1 - γ) ^ (m + 1))) =
        fun m : ℕ ↦ colMean (m + 1) := by
      ext m
      dsimp only [colMean]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
      ring
    have hval : berGeo11AverageAoI p γ - 1 / p =
        (1 - γ) / γ + (p * γ / (p + γ - p * γ)) * ((1 - γ) / γ ^ 2) := by
      rw [berGeo11AverageAoI_def]
      field_simp [hp0.ne', hq0.ne', hden]
      ring
    rwa [hfn, ← hval] at hshift
  have hcol_tsum :
      (fun m : ℕ ↦ ∑' k : ℕ,
        ((fun x : DiscreteAoIState ↦ berGeo11Stationary p γ x * (x.aoi : ℝ)) ∘
          discreteAoIStateSigmaEquiv.symm) ⟨m, k⟩) = colMean :=
    funext fun m ↦ (hcol_has m).tsum_eq
  have hsumm : Summable
      ((fun x : DiscreteAoIState ↦ berGeo11Stationary p γ x * (x.aoi : ℝ)) ∘
        discreteAoIStateSigmaEquiv.symm) :=
    (summable_sigma_of_nonneg (fun _ ↦
      mul_nonneg (berGeo11Stationary_nonneg hp0 hp1 hq0 hq1 _) (Nat.cast_nonneg _))).mpr
      ⟨fun m ↦ (hcol_has m).summable, hcol_tsum ▸ houter.summable⟩
  exact houter.sigma_of_hasSum hcol_has hsumm

/-- Integrability of `x ↦ (x.aoi : ℝ)` under `berGeo11StationaryMeasure`. -/
theorem integrable_aoi_berGeo11StationaryMeasure {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) :
    Integrable (fun x : DiscreteAoIState ↦ (x.aoi : ℝ))
      (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) := by
  set μ := berGeo11StationaryMeasure hp0 hp1 hq0 hq1
  have hsumm := (hasSum_berGeo11Stationary_mul_aoi hp0 hp1 hq0 hq1).summable
  have hint_dirac : Integrable (fun x : DiscreteAoIState ↦ (x.aoi : ℝ))
      (Measure.sum fun x : DiscreteAoIState ↦ μ {x} • Measure.dirac x) := by
    refine integrable_sum_dirac (fun x ↦ measure_ne_top μ {x}) ?_
    have heq : (fun x : DiscreteAoIState ↦ (μ {x}).toReal * ‖(x.aoi : ℝ)‖) =
        fun x : DiscreteAoIState ↦ berGeo11Stationary p γ x * (x.aoi : ℝ) := by
      ext x
      rw [← measureReal_def, berGeo11StationaryMeasure_real_singleton,
        Real.norm_of_nonneg (Nat.cast_nonneg x.aoi)]
    rwa [heq]
  rwa [Measure.sum_smul_dirac μ] at hint_dirac

/-- Closed-form Bochner expectation of AoI under `berGeo11StationaryMeasure`, equal to
`berGeo11AverageAoI p γ`. -/
theorem integral_aoi_berGeo11StationaryMeasure {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) :
    ∫ x : DiscreteAoIState, (x.aoi : ℝ) ∂(berGeo11StationaryMeasure hp0 hp1 hq0 hq1) =
      berGeo11AverageAoI p γ := by
  have hint := integrable_aoi_berGeo11StationaryMeasure hp0 hp1 hq0 hq1
  rw [integral_countable hint]
  have hfn : (fun x : DiscreteAoIState ↦
        (berGeo11StationaryMeasure hp0 hp1 hq0 hq1).real {x} • (x.aoi : ℝ)) =
      fun x : DiscreteAoIState ↦ berGeo11Stationary p γ x * (x.aoi : ℝ) := by
    ext x
    rw [berGeo11StationaryMeasure_real_singleton, smul_eq_mul]
  rw [hfn, (hasSum_berGeo11Stationary_mul_aoi hp0 hp1 hq0 hq1).tsum_eq]

/-- Closed-form Bochner expectation of AoI expressed in terms of discrete traffic intensity
`ρ_d = p / γ`. -/
theorem integral_aoi_berGeo11StationaryMeasure_eq_byLoad {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) :
    ∫ x : DiscreteAoIState, (x.aoi : ℝ) ∂(berGeo11StationaryMeasure hp0 hp1 hq0 hq1) =
      berGeo11AverageAoIByLoad γ (berGeo11TrafficIntensity p γ) := by
  rw [integral_aoi_berGeo11StationaryMeasure hp0 hp1 hq0 hq1,
    berGeo11AverageAoI_eq_berGeo11AverageAoIByLoad hp0.ne' hq0.ne' hq1.ne
      (add_sub_mul_pos_of_lt hp0 hp1 hq0).ne']

/-- Closed-form Bochner expectation of the marginal AoI measure `berGeo11MarginalMeasure`. -/
theorem integral_berGeo11MarginalMeasure {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) :
    ∫ n : ℕ, (n : ℝ) ∂(berGeo11MarginalMeasure hp0 hp1 hq0 hq1) = berGeo11AverageAoI p γ := by
  rw [← map_aoi_berGeo11StationaryMeasure hp0 hp1 hq0 hq1,
    integral_map (measurable_of_countable DiscreteAoIState.aoi).aemeasurable
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable]
  exact integral_aoi_berGeo11StationaryMeasure hp0 hp1 hq0 hq1

/-- **Almost-sure Cesàro Strong Law of Large Numbers** for the bufferless $Ber/Geo/1/1$ age
process: along `berGeo11PathLaw` started from `berGeo11StationaryMeasure`, the empirical time
average of AoI converges almost surely to `berGeo11AverageAoI p γ`. -/
theorem ae_tendsto_cesaro_aoi_berGeo11PathLaw {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) :
    ∀ᵐ ω ∂berGeo11PathLaw (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) p γ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((ω k).aoi : ℝ)) atTop
        (𝓝 (berGeo11AverageAoI p γ)) := by
  have : (berGeo11Kernel p γ).IsIrreducible Measure.count :=
    isIrreducible_berGeo11Kernel hp0 hp1 hq0 hq1
  have hces := (invariant_berGeo11Kernel hp0 hp1 hq0 hq1).ae_tendsto_cesaro_of_isIrreducible
    (integrable_aoi_berGeo11StationaryMeasure hp0 hp1 hq0 hq1)
  rwa [integral_aoi_berGeo11StationaryMeasure hp0 hp1 hq0 hq1] at hces

/-- **$L^1$ Cesàro Strong Law of Large Numbers** for the bufferless $Ber/Geo/1/1$ age process:
the expected $L^1$ deviation of the empirical time-average AoI from `berGeo11AverageAoI p γ`
converges to `0`. -/
theorem tendsto_integral_abs_cesaro_aoi_berGeo11PathLaw {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((ω k).aoi : ℝ) - berGeo11AverageAoI p γ|
        ∂berGeo11PathLaw (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) p γ)
      atTop (𝓝 0) := by
  have : (berGeo11Kernel p γ).IsIrreducible Measure.count :=
    isIrreducible_berGeo11Kernel hp0 hp1 hq0 hq1
  have hces :=
    (invariant_berGeo11Kernel hp0 hp1 hq0 hq1).tendsto_integral_abs_cesaro_of_isIrreducible
      (integrable_aoi_berGeo11StationaryMeasure hp0 hp1 hq0 hq1)
  rwa [integral_aoi_berGeo11StationaryMeasure hp0 hp1 hq0 hq1] at hces

end AverageAoIAndErgodicity

end ProbabilityTheory
