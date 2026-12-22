module

public import PaperLib.Probability.ExtremeValue.MaxStability
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import PaperLib.Probability.ExtremeValue.ThresholdExcess
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Max
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Quantile
import TauCeti.Probability.Distributions.Poisson.Tail
import TauCeti.Probability.Independence.InfinitePi

/-!
# Upper Order Statistics, Erlang-GEV Laws, and Leadbetter's Extremal Index

Smirnov–Dwass limit laws for normalized `(k + 1)`-st largest order statistics, Erlang-GEV upper
extremal measures `upperExtremalMeasure`, and Leadbetter's extremal index `HasExtremalIndex` for
dependent real-valued sequences: uniqueness under asymptotic tail continuity (including atomless
laws and GEV domains of attraction), independent, constant, and `m`-dependent moving-maximum Fréchet
realizations, and stationary GEV location-scale deformation preserving the tail shape `ξ`.

## Main declarations
* `ProbabilityTheory.upperExtremalMeasure`, `ProbabilityTheory.HasExtremalIndex`.
* `ProbabilityTheory.cdf_upperExtremalMeasure`,
  `ProbabilityTheory.cdf_upperExtremalMeasure_eq_poissonMeasure`,
  `ProbabilityTheory.tendsto_cdf_orderStatistic_of_inMaxDomainOfAttractionAlong`,
  `ProbabilityTheory.tendsto_map_orderStatistic_generalizedExtremeValueMeasure`.
* `ProbabilityTheory.eq_of_hasExtremalIndex`, `ProbabilityTheory.hasExtremalIndex_one_of_iIndepFun`,
  `ProbabilityTheory.hasExtremalIndex_zero_const`,
  `ProbabilityTheory.hasExtremalIndex_movingMax_frechet`,
  `ProbabilityTheory.cdf_generalizedExtremeValueMeasure_rpow`,
  `ProbabilityTheory.tendstoInDistribution_blockMax_generalizedExtremeValueMeasure`,
  `ProbabilityTheory.tendsto_map_blockMax_generalizedExtremeValueMeasure`.
-/

public section
open Filter MeasureTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Upper Extremal Measures and Leadbetter's Extremal Index -/
/-- The *`k`-th upper extremal measure* `GEV^{(k)}(m, s, ξ)` on `ℝ`: for `0 < s`, the pushforward
of `gammaMeasure (k + 1) 1` under `generalizedExtremeValueMap m s ξ`, and `0` when `s ≤ 0`. -/
noncomputable def upperExtremalMeasure (k : ℕ) (m s ξ : ℝ) : Measure ℝ :=
  if 0 < s then (gammaMeasure ((k : ℝ) + 1) 1).map (generalizedExtremeValueMap m s ξ) else 0

/-- Definitional unfolding of `upperExtremalMeasure`. -/
theorem upperExtremalMeasure_def (k : ℕ) (m s ξ : ℝ) : upperExtremalMeasure k m s ξ =
    if 0 < s then (gammaMeasure ((k : ℝ) + 1) 1).map (generalizedExtremeValueMap m s ξ) else 0 :=
  (rfl)

/-- For `0 < s`, `upperExtremalMeasure k m s ξ` pushes `gammaMeasure (k + 1) 1` forward along
`generalizedExtremeValueMap m s ξ`. -/
@[simp, grind =] theorem upperExtremalMeasure_of_pos {s : ℝ} (hs : 0 < s) (k : ℕ) (m ξ : ℝ) :
    upperExtremalMeasure k m s ξ =
      (gammaMeasure ((k : ℝ) + 1) 1).map (generalizedExtremeValueMap m s ξ) := ite_eq_left hs

/-- For `s ≤ 0`, `upperExtremalMeasure k m s ξ` is the zero measure. -/
@[simp, grind =] theorem upperExtremalMeasure_of_nonpos {s : ℝ} (hs : s ≤ 0) (k : ℕ) (m ξ : ℝ) :
    upperExtremalMeasure k m s ξ = 0 := ite_eq_right (not_lt.mpr hs)

/-- At rank `k = 0`, `upperExtremalMeasure 0 m s ξ = generalizedExtremeValueMeasure m s ξ`. -/
@[simp, grind =] theorem upperExtremalMeasure_zero (m s ξ : ℝ) :
    upperExtremalMeasure 0 m s ξ = generalizedExtremeValueMeasure m s ξ := by
  rcases le_or_gt s 0 with hs | hs
  · rw [upperExtremalMeasure_of_nonpos hs, generalizedExtremeValueMeasure_of_nonpos hs]
  · rw [upperExtremalMeasure_of_pos hs, generalizedExtremeValueMeasure_of_pos hs, Nat.cast_zero,
      zero_add]; rfl

/-- For `0 < s`, `upperExtremalMeasure k m s ξ` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_upperExtremalMeasure {s : ℝ} (hs : 0 < s) (k : ℕ) (m ξ : ℝ) :
    IsProbabilityMeasure (upperExtremalMeasure k m s ξ) := by
  rw [upperExtremalMeasure_of_pos hs]
  let _ : IsProbabilityMeasure (gammaMeasure ((k : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  infer_instance

/-- Every `upperExtremalMeasure k m s ξ` is atomless (`NullSingletonClass`). -/
instance nullSingletonClass_upperExtremalMeasure (k : ℕ) (m s ξ : ℝ) :
    NullSingletonClass (upperExtremalMeasure k m s ξ) := by
  refine ⟨fun y ↦ ?_⟩; rcases le_or_gt s 0 with hs | hs
  · rw [upperExtremalMeasure_of_nonpos hs]; simp
  · rw [upperExtremalMeasure_of_pos hs, Measure.map_apply
      (measurable_generalizedExtremeValueMap_right m s ξ) (measurableSet_singleton y)]
    have hsub : (generalizedExtremeValueMap m s ξ ⁻¹' {y} ∩ Ioi (0 : ℝ)).Subsingleton := by
      intro e₁ ⟨he₁, h₁⟩ e₂ ⟨he₂, h₂⟩; simp only [mem_preimage, mem_singleton_iff] at he₁ he₂
      have heq := he₁.trans he₂.symm
      by_cases hξ : ξ = 0
      · simp only [hξ, generalizedExtremeValueMap_zero] at heq
        exact log_injOn_pos h₁ h₂ (mul_left_cancel₀ hs.ne' (by linarith : s * log e₁ = s * log e₂))
      · rw [generalizedExtremeValueMap_eq_rpow h₁ hξ,
          generalizedExtremeValueMap_eq_rpow h₂ hξ] at heq
        have hrpow : e₁ ^ (-ξ) = e₂ ^ (-ξ) := by
          have h1 : s * (e₁ ^ (-ξ) - 1) / ξ = s * (e₂ ^ (-ξ) - 1) / ξ := by linarith
          linarith [mul_left_cancel₀ hs.ne' ((div_left_inj₀ hξ).mp h1)]
        have hinv := congrArg (fun z : ℝ ↦ z ^ (-1 / ξ)) hrpow
        simp only [← rpow_mul h₁.le, ← rpow_mul h₂.le,
          show -ξ * (-1 / ξ) = 1 by field_simp [hξ], rpow_one] at hinv; exact hinv
    have hae : (generalizedExtremeValueMap m s ξ ⁻¹' {y} : Set ℝ) =ᵐ[gammaMeasure ((k : ℝ) + 1) 1]
        (generalizedExtremeValueMap m s ξ ⁻¹' {y} ∩ Ioi (0 : ℝ)) :=
      (ae_pos_gammaMeasure ((k : ℝ) + 1) 1).mono fun _ he ↦ ⟨fun h ↦ ⟨h, he⟩, fun h ↦ h.1⟩
    rw [measure_congr hae]; exact hsub.measure_zero _

/-- Leadbetter's *extremal index* `θ ∈ [0, 1]` for `X : ℕ → Ω → ℝ` with common marginal law `μ` on
`(Ω, P)`: whenever `n * survivalFun μ (u n) → τ` (`0 < τ`), the sample maximum probability
`P.real {ω | max_{0 ≤ i < n} X i ω ≤ u n}` (`n ≥ 1`) converges to `exp (-θ * τ)`. -/
def HasExtremalIndex {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω)
    (μ : Measure ℝ) (θ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i : ℕ, HasLaw (X i) μ P) ∧ θ ∈ Icc (0 : ℝ) 1 ∧
    ∀ ⦃τ : ℝ⦄, 0 < τ → ∀ u : ℕ → ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (u n)) atTop
      (𝓝 τ) → Tendsto (fun n : ℕ ↦ P.real {ω | (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun i ↦ X i ω) ≤ u (n + 1)}) atTop (𝓝 (exp (-θ * τ)))

/-- Unpacks `HasExtremalIndex` into its probability, marginal-law, range, and limit clauses. -/
@[simp, grind =] theorem hasExtremalIndex_iff {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} {μ : Measure ℝ} {θ : ℝ} : HasExtremalIndex X P μ θ ↔ IsProbabilityMeasure P ∧
    (∀ i : ℕ, HasLaw (X i) μ P) ∧ θ ∈ Icc (0 : ℝ) 1 ∧ ∀ ⦃τ : ℝ⦄, 0 < τ → ∀ u : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (u n)) atTop (𝓝 τ) →
      Tendsto (fun n : ℕ ↦ P.real {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ X i ω) ≤ u (n + 1)}) atTop (𝓝 (exp (-θ * τ))) := Iff.rfl

/-- Coordinatewise characterization of `HasExtremalIndex` via `{ω | ∀ i < n, X i ω ≤ u n}`. -/
theorem hasExtremalIndex_iff_forall_lt {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} {μ : Measure ℝ} {θ : ℝ} : HasExtremalIndex X P μ θ ↔ IsProbabilityMeasure P ∧
    (∀ i : ℕ, HasLaw (X i) μ P) ∧ θ ∈ Icc (0 : ℝ) 1 ∧ ∀ ⦃τ : ℝ⦄, 0 < τ → ∀ u : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (u n)) atTop (𝓝 τ) →
      Tendsto (fun n : ℕ ↦ P.real {ω | ∀ i < n, X i ω ≤ u n}) atTop (𝓝 (exp (-θ * τ))) := by
  have heq (u : ℕ → ℝ) (n : ℕ) :
      {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ X i ω) ≤ u (n + 1)} =
        {ω | ∀ i < n + 1, X i ω ≤ u (n + 1)} := by ext ω; simp [Finset.sup'_le_iff]
  refine hasExtremalIndex_iff.trans (and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun u _ ↦ ?_)
  simp_rw [heq u]
  exact tendsto_add_atTop_iff_nat (f := fun m : ℕ ↦ P.real {ω | ∀ i < m, X i ω ≤ u m}) 1

/-! ### 2. Smirnov–Dwass Theorem for Upper Order Statistics -/
/-- Reindexing `r = n - j` identifies the upper binomial tail sum over `Icc (n - k) n` with the
exceedance-count sum over `range (k + 1)` whenever `k ≤ n`. -/
theorem sum_Icc_choose_eq_sum_range {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    ∑ j ∈ Finset.Icc (n - k) n, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) =
      ∑ r ∈ Finset.range (k + 1), (n.choose r : ℝ) * (1 - p) ^ r * p ^ (n - r) := by
  refine Finset.sum_bij (fun j _ ↦ n - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    (fun r hr ↦ ?_) (fun j hj ↦ ?_)
  · rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · rw [Finset.mem_Icc] at hj₁ hj₂; omega
  · rw [Finset.mem_range] at hr; exact ⟨n - r, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n r⟩,
      by omega⟩
  · rw [Finset.mem_Icc] at hj; rw [Nat.choose_symm hj.2, show n - (n - j) = j by omega]; ring

private theorem tendsto_choose_mul_pow_div (r : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose r : ℝ) / (n : ℝ) ^ r) atTop (𝓝 (1 / (r.factorial : ℝ))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep (n : ℕ) (hn : r < n) : (n.choose (r + 1) : ℝ) / (n : ℝ) ^ (r + 1) =
        ((n.choose r : ℝ) / (n : ℝ) ^ r) * (((n : ℝ) - (r : ℝ)) / (n : ℝ)) *
          (1 / ((r : ℝ) + 1)) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((n.choose (r + 1) * (r + 1) : ℕ) : ℝ) = ((n.choose r * (n - r) : ℕ) : ℝ) :=
        congrArg Nat.cast (Nat.choose_succ_right_eq n r)
      have hch : (n.choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
          (n.choose r : ℝ) * ((n : ℝ) - (r : ℝ)) := by simpa [Nat.cast_sub hn.le] using hcast
      rw [pow_succ]; field_simp [hn0, (by positivity : (r : ℝ) + 1 ≠ 0)]; linarith
    have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) - (r : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 - (r : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 (1 - (r : ℝ) * 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      rw [mul_zero, sub_zero] at h0
      exact h0.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
        field_simp [Nat.cast_ne_zero.mpr hn.ne'])
    have hprod := (ih.mul hrat).mul (tendsto_const_nhds (x := 1 / ((r : ℝ) + 1)))
    rw [show (1 / (r.factorial : ℝ)) * 1 * (1 / ((r : ℝ) + 1)) = 1 / ((r + 1).factorial : ℝ) by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r),
        (by positivity : (r : ℝ) + 1 ≠ 0)]] at hprod
    exact hprod.congr' ((eventually_gt_atTop r).mono fun n hn ↦ (hstep n hn).symm)

private theorem tendsto_zero_of_tendsto_natCast_mul {v : ℕ → ℝ} {τ : ℝ}
    (hv : Tendsto (fun n : ℕ ↦ (n : ℝ) * v n) atTop (𝓝 τ)) : Tendsto v atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * v n) * (n : ℝ)⁻¹) atTop (𝓝 (τ * 0)) :=
    hv.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h0; exact h0.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
    field_simp [Nat.cast_ne_zero.mpr hn.ne'])

/-- Binomial-to-Poisson exceedance-sum limit when `(n : ℝ) * (1 - p n) → τ`. -/
theorem tendsto_sum_range_choose_of_tendsto_mul_one_sub {p : ℕ → ℝ} {τ : ℝ} (k : ℕ)
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0 : ℝ) 1)
    (hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - p n)) atTop (𝓝 τ)) :
    Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range (k + 1), (n.choose r : ℝ) * (1 - p n) ^ r *
      p n ^ (n - r)) atTop (𝓝 (exp (-τ) * ∑ r ∈ Finset.range (k + 1), τ ^ r / r.factorial)) := by
  have hpow : Tendsto (fun n : ℕ ↦ p n ^ n) atTop (𝓝 (exp (-τ))) :=
    (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub hp).mpr hmul
  have hp1 : Tendsto p atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_zero_of_tendsto_natCast_mul hmul)
  rw [Finset.mul_sum]; refine tendsto_finsetSum _ fun r _ ↦ ?_
  have hterm : Tendsto (fun n : ℕ ↦
      ((n.choose r : ℝ) / (n : ℝ) ^ r) * ((n : ℝ) * (1 - p n)) ^ r * p n ^ n * (p n ^ r)⁻¹)
      atTop (𝓝 ((1 / (r.factorial : ℝ)) * τ ^ r * exp (-τ) * (1 ^ r)⁻¹)) :=
    (((tendsto_choose_mul_pow_div r).mul (hmul.pow r)).mul hpow).mul ((hp1.pow r).inv₀ (by simp))
  rw [show (1 / (r.factorial : ℝ)) * τ ^ r * exp (-τ) * (1 ^ r)⁻¹ =
      exp (-τ) * (τ ^ r / r.factorial) by simp only [one_pow, inv_one, mul_one]; ring] at hterm
  refine hterm.congr' ?_
  filter_upwards [eventually_gt_atTop r, hp1.eventually (Ioi_mem_nhds zero_lt_one)] with n hn hpn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : p n ≠ 0 := hpn.ne'
  have hp_sub : p n ^ n * (p n ^ r)⁻¹ = p n ^ (n - r) := by
    rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero r hp0), ← pow_add, Nat.sub_add_cancel hn.le]
  rw [mul_pow, ← hp_sub]; field_simp [hn0, hp0]

/-- Binomial-to-Poisson exceedance-sum limit when `p n ^ n → exp (-τ)`. -/
theorem tendsto_sum_range_choose_of_tendsto_pow {p : ℕ → ℝ} {τ : ℝ} (k : ℕ)
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0 : ℝ) 1)
    (hpow : Tendsto (fun n : ℕ ↦ p n ^ n) atTop (𝓝 (exp (-τ)))) :
    Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range (k + 1), (n.choose r : ℝ) * (1 - p n) ^ r *
      p n ^ (n - r)) atTop (𝓝 (exp (-τ) * ∑ r ∈ Finset.range (k + 1), τ ^ r / r.factorial)) :=
  tendsto_sum_range_choose_of_tendsto_mul_one_sub k hp
    ((tendsto_pow_exp_neg_iff_tendsto_mul_one_sub hp).mp hpow)

/-- Binomial-to-Poisson upper-tail limit over `Icc (n - k) n` when `(n : ℝ) * (1 - p n) → τ`. -/
theorem tendsto_sum_Icc_choose_of_tendsto_mul_one_sub {p : ℕ → ℝ} {τ : ℝ} (k : ℕ)
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0 : ℝ) 1)
    (hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - p n)) atTop (𝓝 τ)) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (n - k) n, (n.choose j : ℝ) * p n ^ j *
      (1 - p n) ^ (n - j)) atTop (𝓝 (exp (-τ) * ∑ r ∈ Finset.range (k + 1), τ ^ r / r.factorial)) :=
  (tendsto_sum_range_choose_of_tendsto_mul_one_sub k hp hmul).congr'
    ((eventually_ge_atTop k).mono fun n hn ↦ (sum_Icc_choose_eq_sum_range hn (p n)).symm)

/-- Binomial-to-Poisson upper-tail limit over `Icc (n - k) n` when `p n ^ n → exp (-τ)`. -/
theorem tendsto_sum_Icc_choose_of_tendsto_pow {p : ℕ → ℝ} {τ : ℝ} (k : ℕ)
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0 : ℝ) 1)
    (hpow : Tendsto (fun n : ℕ ↦ p n ^ n) atTop (𝓝 (exp (-τ)))) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (n - k) n, (n.choose j : ℝ) * p n ^ j *
      (1 - p n) ^ (n - j)) atTop (𝓝 (exp (-τ) * ∑ r ∈ Finset.range (k + 1), τ ^ r / r.factorial)) :=
  tendsto_sum_Icc_choose_of_tendsto_mul_one_sub k hp
    ((tendsto_pow_exp_neg_iff_tendsto_mul_one_sub hp).mp hpow)

/-- Boundary vanishing of the binomial exceedance sum when `(n : ℝ) * (1 - p n) → +∞`. -/
theorem tendsto_sum_range_choose_zero_of_tendsto_mul_one_sub_atTop {p : ℕ → ℝ} (k : ℕ)
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0 : ℝ) 1)
    (hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - p n)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range (k + 1), (n.choose r : ℝ) * (1 - p n) ^ r *
      p n ^ (n - r)) atTop (𝓝 0) := by
  suffices hterm : ∀ r : ℕ, Tendsto (fun n : ℕ ↦ (n.choose r : ℝ) * (1 - p n) ^ r * p n ^ (n - r))
      atTop (𝓝 0) by simpa using tendsto_finsetSum (Finset.range (k + 1)) fun r _ ↦ hterm r
  intro r
  have hub : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ r * (x ^ r * exp (-x))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r)
  have hx_top : Tendsto (fun n : ℕ ↦ ((n - r : ℕ) : ℝ) * (1 - p n)) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ by
      filter_upwards [hp, eventually_ge_atTop r, hmul.eventually_ge_atTop (max b 0 + r)]
        with n hn hnr hnm
      rw [Nat.cast_sub hnr]
      have hsub : (r : ℝ) * (1 - p n) ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg r)
        (by linarith [hn.1])
      linarith [le_max_left b 0]
  refine squeeze_zero' (hp.mono fun n hn ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (sub_nonneg.mpr hn.2) r)) (pow_nonneg hn.1 _)) ?_ (hub.comp hx_top)
  filter_upwards [hp, eventually_ge_atTop (2 * r + 1)] with n hn hnr
  have h1_nn : 0 ≤ 1 - p n := sub_nonneg.mpr hn.2
  have hch : (n.choose r : ℝ) ≤ (2 * ((n - r : ℕ) : ℝ)) ^ r := by
    refine (by exact_mod_cast Nat.choose_le_pow n r : (n.choose r : ℝ) ≤ (n : ℝ) ^ r).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg n) ?_ r)
    rw [Nat.cast_sub (by omega : r ≤ n)]; linarith [(by exact_mod_cast hnr : (2 * r + 1 : ℝ) ≤ n)]
  have hp_exp : p n ^ (n - r) ≤ exp (-(((n - r : ℕ) : ℝ) * (1 - p n))) := by
    have hle := pow_le_pow_left₀ hn.1
      (by simpa using add_one_le_exp (-(1 - p n)) : p n ≤ exp (-(1 - p n))) (n - r)
    rwa [← exp_natCast_mul, mul_neg] at hle
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hch (pow_nonneg h1_nn r)) hp_exp
    (pow_nonneg hn.1 _) (by positivity)).trans_eq
    (by dsimp only [Function.comp_apply]; rw [mul_pow, mul_pow]; ring)

/-- Boundary vanishing of the binomial exceedance sum when `p n ^ n → 0`. -/
theorem tendsto_sum_range_choose_zero_of_tendsto_pow_zero {p : ℕ → ℝ} (k : ℕ)
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0 : ℝ) 1) (hpow : Tendsto (fun n : ℕ ↦ p n ^ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range (k + 1), (n.choose r : ℝ) * (1 - p n) ^ r *
      p n ^ (n - r)) atTop (𝓝 0) := tendsto_sum_range_choose_zero_of_tendsto_mul_one_sub_atTop k hp
  ((tendsto_pow_zero_iff_tendsto_mul_one_sub_atTop hp).mp hpow)

/-- Boundary vanishing of the upper binomial tail sum when `(n : ℝ) * (1 - p n) → +∞`. -/
theorem tendsto_sum_Icc_choose_zero_of_tendsto_mul_one_sub_atTop {p : ℕ → ℝ} (k : ℕ)
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0 : ℝ) 1)
    (hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - p n)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (n - k) n, (n.choose j : ℝ) * p n ^ j *
      (1 - p n) ^ (n - j)) atTop (𝓝 0) :=
  (tendsto_sum_range_choose_zero_of_tendsto_mul_one_sub_atTop k hp hmul).congr'
    ((eventually_ge_atTop k).mono fun _ hn ↦ (sum_Icc_choose_eq_sum_range hn _).symm)

/-- Boundary vanishing of the upper binomial tail sum over `Icc (n - k) n` when `p n ^ n → 0`. -/
theorem tendsto_sum_Icc_choose_zero_of_tendsto_pow_zero {p : ℕ → ℝ} (k : ℕ)
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0 : ℝ) 1) (hpow : Tendsto (fun n : ℕ ↦ p n ^ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (n - k) n, (n.choose j : ℝ) * p n ^ j *
      (1 - p n) ^ (n - j)) atTop (𝓝 0) := tendsto_sum_Icc_choose_zero_of_tendsto_mul_one_sub_atTop k
  hp ((tendsto_pow_zero_iff_tendsto_mul_one_sub_atTop hp).mp hpow)

/-- For `0 < s`, `cdf (upperExtremalMeasure k m s ξ)` is continuous everywhere on `ℝ`. -/
theorem continuous_cdf_upperExtremalMeasure {s : ℝ} (hs : 0 < s) (k : ℕ) (m ξ : ℝ) :
    Continuous (cdf (upperExtremalMeasure k m s ξ)) := by
  let _ := isProbabilityMeasure_upperExtremalMeasure hs k m ξ
  exact Measure.continuous_cdf_of_noAtoms _

/-- Closed-form Erlang-GEV cumulative distribution of `upperExtremalMeasure k m s ξ` (`0 < s`). -/
theorem cdf_upperExtremalMeasure {s : ℝ} (hs : 0 < s) (k : ℕ) (m ξ x : ℝ) :
    cdf (upperExtremalMeasure k m s ξ) x = if 0 < cdf (generalizedExtremeValueMeasure m s ξ) x then
      cdf (generalizedExtremeValueMeasure m s ξ) x * ∑ r ∈ Finset.range (k + 1),
        (-log (cdf (generalizedExtremeValueMeasure m s ξ) x)) ^ r / r.factorial else 0 := by
  let γ := gammaMeasure ((k : ℝ) + 1) 1
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  let _ := isProbabilityMeasure_upperExtremalMeasure hs k m ξ
  rw [upperExtremalMeasure_of_pos hs,
    Measure.cdf_map _ _ (measurable_generalizedExtremeValueMap_right m s ξ).aemeasurable]
  have htail (τ : ℝ) (hτ : 0 ≤ τ) : γ.real (Ici τ) =
      exp (-τ) * ∑ r ∈ Finset.range (k + 1), τ ^ r / r.factorial := by
    rw [← measureReal_congr (Ioi_ae_eq_Ici' (measure_singleton τ)),
      measureReal_Ioi_gammaMeasure (by positivity) one_pos, one_mul,
      show ((k : ℝ) + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      regularizedGamma_natCast (Nat.succ_ne_zero k) hτ]; ring
  by_cases hξ : ξ = 0
  · subst hξ; rw [ite_eq_left (by rw [cdf_generalizedExtremeValueMeasure_zero hs]; exact exp_pos _),
      cdf_generalizedExtremeValueMeasure_zero hs, log_exp, neg_neg]
    set τ : ℝ := exp (-((x - m) / s))
    have hpre : (generalizedExtremeValueMap m s 0 ⁻¹' Iic x : Set ℝ) =ᵐ[γ] Ici τ :=
      (ae_pos_gammaMeasure _ 1).mono fun e he ↦ by
        simp only [mem_preimage, mem_Iic, mem_Ici, generalizedExtremeValueMap_zero, τ]
        rw [← le_log_iff_exp_le he, show -((x - m) / s) = (m - x) / s by ring, div_le_iff₀ hs]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [measureReal_congr hpre, htail τ (exp_pos _).le]
  · by_cases hw : 0 < 1 + ξ * ((x - m) / s)
    · have hF : cdf (generalizedExtremeValueMeasure m s ξ) x =
          exp (-((1 + ξ * ((x - m) / s)) ^ (-1 / ξ))) := by
        rw [cdf_generalizedExtremeValueMeasure_eq hs hξ, ite_eq_left hw]
      rw [ite_eq_left (by rw [hF]; exact exp_pos _), hF, log_exp, neg_neg]
      have hpre : (generalizedExtremeValueMap m s ξ ⁻¹' Iic x : Set ℝ) =ᵐ[γ]
          Ici ((1 + ξ * ((x - m) / s)) ^ (-1 / ξ)) := (ae_pos_gammaMeasure _ 1).mono fun _ he ↦
        generalizedExtremeValueMap_le_iff hs hξ he hw
      rw [measureReal_congr hpre, htail _ (rpow_pos_of_pos hw _).le]
    · rcases lt_or_gt_of_ne hξ with hneg | hpos_ξ
      · rw [cdf_generalizedExtremeValueMeasure_eq hs hξ, ite_eq_right hw,
          ite_eq_right (not_lt.mpr hneg.le), ite_eq_left zero_lt_one, log_one, neg_zero, one_mul]
        have hpre : (generalizedExtremeValueMap m s ξ ⁻¹' Iic x : Set ℝ) =ᵐ[γ] univ :=
          (ae_pos_gammaMeasure _ 1).mono fun _ _ ↦ ⟨fun _ ↦ trivial,
            fun _ ↦ generalizedExtremeValueMap_le_of_shape_neg_of_nonpos hs hneg hw⟩
        rw [measureReal_congr hpre, probReal_univ, Finset.sum_eq_single 0] <;>
          simp +contextual [zero_pow]
      · rw [cdf_generalizedExtremeValueMeasure_eq hs hξ, ite_eq_right hw, ite_eq_left hpos_ξ,
          ite_eq_right (lt_irrefl 0)]
        have hpre : (generalizedExtremeValueMap m s ξ ⁻¹' Iic x : Set ℝ) =ᵐ[γ] ∅ :=
          (ae_pos_gammaMeasure _ 1).mono fun _ _ ↦ ⟨fun hle ↦
            not_generalizedExtremeValueMap_le_of_shape_pos_of_nonpos hs hpos_ξ hw hle,
            False.elim⟩
        rw [measureReal_congr hpre, measureReal_empty]

/-- Poisson cumulative-mass representation of `cdf (upperExtremalMeasure k m s ξ) x` whenever
`0 < s` and `0 < cdf (generalizedExtremeValueMeasure m s ξ) x`. -/
theorem cdf_upperExtremalMeasure_eq_poissonMeasure {s : ℝ} (hs : 0 < s) (k : ℕ) (m ξ x : ℝ)
    (hpos : 0 < cdf (generalizedExtremeValueMeasure m s ξ) x) :
    cdf (upperExtremalMeasure k m s ξ) x =
      (poissonMeasure
        (Real.toNNReal (-log (cdf (generalizedExtremeValueMeasure m s ξ) x)))).real (Iic k) := by
  let _ := isProbabilityMeasure_generalizedExtremeValueMeasure hs m ξ
  have hlog_nn : 0 ≤ -log (cdf (generalizedExtremeValueMeasure m s ξ) x) :=
    neg_nonneg.mpr (log_nonpos hpos.le (cdf_le_one _ x))
  rw [cdf_upperExtremalMeasure hs, ite_eq_left hpos, poissonMeasure_real_Iic,
    Real.coe_toNNReal _ hlog_nn, show ((k : ℝ) + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    regularizedGamma_natCast (Nat.succ_ne_zero k) hlog_nn, neg_neg, exp_log hpos]; ring

/-- Pointwise cumulative distribution limit of the normalized `(k + 1)`-st largest order statistic
under `Measure.pi` when `InMaxDomainOfAttractionAlong μ ν a b`. -/
theorem tendsto_cdf_orderStatistic_of_inMaxDomainOfAttractionAlong {μ ν : Measure ℝ}
    {a b : ℕ → ℝ} (h : InMaxDomainOfAttractionAlong μ ν a b) (k : ℕ) {x : ℝ}
    (hx : ContinuousAt (cdf ν) x) :
    Tendsto (fun n : ℕ ↦ cdf ((Measure.pi fun _ : Fin (n + k + 1) ↦ μ).map
      (fun y ↦ (orderStatistic ⟨n, Nat.lt_add_of_pos_right (Nat.succ_pos k)⟩ y -
        b (n + k + 1)) / a (n + k + 1))) x) atTop
      (𝓝 (if 0 < cdf ν x then
        cdf ν x * ∑ r ∈ Finset.range (k + 1), (-log (cdf ν x)) ^ r / r.factorial else 0)) := by
  obtain ⟨hμ, _, ha_pos, hlim⟩ := inMaxDomainOfAttractionAlong_iff.mp h
  let _ : IsProbabilityMeasure μ := hμ
  let p : ℕ → ℝ := fun m ↦ cdf μ (b m + a m * x)
  have hp_mem : ∀ᶠ m in atTop, p m ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun _ ↦ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩
  suffices hseq : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.Icc (m - k) m,
      (m.choose j : ℝ) * p m ^ j * (1 - p m) ^ (m - j)) atTop
      (𝓝 (if 0 < cdf ν x then
        cdf ν x * ∑ r ∈ Finset.range (k + 1), (-log (cdf ν x)) ^ r / r.factorial else 0)) by
    refine ((tendsto_add_atTop_iff_nat (k + 1)).mpr hseq).congr fun n ↦ Eq.symm ?_
    let k_idx : Fin (n + k + 1) := ⟨n, Nat.lt_add_of_pos_right (Nat.succ_pos k)⟩
    have hmap : (Measure.pi fun _ : Fin (n + k + 1) ↦ μ).map
        (fun y ↦ (orderStatistic k_idx y - b (n + k + 1)) / a (n + k + 1)) =
        ((Measure.pi fun _ : Fin (n + k + 1) ↦ μ).map (orderStatistic k_idx)).map
          (fun z ↦ (z - b (n + k + 1)) / a (n + k + 1)) :=
      (Measure.map_map ((measurable_id.sub_const _).div_const _)
        (measurable_orderStatistic k_idx)).symm
    refine (congrArg (fun ρ : Measure ℝ ↦ cdf ρ x) hmap).trans ?_
    rw [cdf_map_sub_div_of_pos _ (ha_pos _ (by omega)), cdf_map_orderStatistic_pi,
      show n + 1 = n + (k + 1) - k by omega, show n + (k + 1) = n + k + 1 by omega]
  rcases (cdf_nonneg ν x).eq_or_lt with h0 | hpos
  · rw [ite_eq_right (by linarith)]
    exact tendsto_sum_Icc_choose_zero_of_tendsto_pow_zero k hp_mem (h0 ▸ hlim x hx)
  · rw [ite_eq_left hpos]
    have hexp : cdf ν x = exp (-(-log (cdf ν x))) := by rw [neg_neg, exp_log hpos]
    simpa only [← hexp] using tendsto_sum_Icc_choose_of_tendsto_pow (τ := -log (cdf ν x)) k hp_mem
      (hexp ▸ hlim x hx)

/-- Random-variable form of `tendsto_cdf_orderStatistic_of_inMaxDomainOfAttractionAlong` for an
independent sequence `X : ℕ → Ω → ℝ` with common law `μ`. -/
theorem tendsto_prob_orderStatistic_of_inMaxDomainOfAttractionAlong {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} {a b : ℕ → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i : ℕ, HasLaw (X i) μ P)
    (h : InMaxDomainOfAttractionAlong μ ν a b) (k : ℕ) {x : ℝ} (hx : ContinuousAt (cdf ν) x) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      (orderStatistic ⟨n, Nat.lt_add_of_pos_right (Nat.succ_pos k)⟩
        (fun i : Fin (n + k + 1) ↦ X i ω) - b (n + k + 1)) / a (n + k + 1) ≤ x}) atTop
      (𝓝 (if 0 < cdf ν x then
        cdf ν x * ∑ r ∈ Finset.range (k + 1), (-log (cdf ν x)) ^ r / r.factorial else 0)) := by
  refine (tendsto_cdf_orderStatistic_of_inMaxDomainOfAttractionAlong h k hx).congr fun n ↦ ?_
  obtain ⟨hμ, _, ha_pos, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h
  let _ : IsProbabilityMeasure μ := hμ
  have ha' : 0 < a (n + k + 1) := ha_pos _ (by omega)
  let k_idx : Fin (n + k + 1) := ⟨n, Nat.lt_add_of_pos_right (Nat.succ_pos k)⟩
  have hev : {ω | (orderStatistic k_idx (fun i : Fin (n + k + 1) ↦ X i ω) - b (n + k + 1)) /
      a (n + k + 1) ≤ x} =
      {ω | orderStatistic k_idx (fun i : Fin (n + k + 1) ↦ X i ω) ≤
        b (n + k + 1) + a (n + k + 1) * x} := by
    ext ω; simp only [mem_ofPred_eq, div_le_iff₀ ha']
    exact ⟨fun hz ↦ by linarith, fun hz ↦ by linarith⟩
  have hmap : (Measure.pi fun _ : Fin (n + k + 1) ↦ μ).map
      (fun y ↦ (orderStatistic k_idx y - b (n + k + 1)) / a (n + k + 1)) =
      ((Measure.pi fun _ : Fin (n + k + 1) ↦ μ).map (orderStatistic k_idx)).map
        (fun z ↦ (z - b (n + k + 1)) / a (n + k + 1)) :=
    (Measure.map_map ((measurable_id.sub_const _).div_const _)
      (measurable_orderStatistic k_idx)).symm
  rw [hev, measureReal_setOf_orderStatistic_le_iid (hindep.precomp Fin.val_injective)
      (fun i ↦ hlaw i) k_idx, ← cdf_map_orderStatistic_pi,
    ← cdf_map_sub_div_of_pos _ ha', ← hmap]; rfl

/-- Weak convergence in `ProbabilityMeasure ℝ` of normalized `(k + 1)`-st largest order statistics
to `upperExtremalMeasure k m s ξ` under `InMaxDomainOfAttractionAlong` (`0 < s`). -/
theorem tendsto_map_orderStatistic_generalizedExtremeValueMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {a b : ℕ → ℝ} {m s ξ : ℝ} (hs : 0 < s)
    (h : InMaxDomainOfAttractionAlong μ (generalizedExtremeValueMeasure m s ξ) a b) (k : ℕ) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ ↦ ⟨(Measure.pi fun _ : Fin (n + k + 1) ↦ μ).map
      (fun y ↦ (orderStatistic ⟨n, Nat.lt_add_of_pos_right (Nat.succ_pos k)⟩ y -
        b (n + k + 1)) / a (n + k + 1)), inferInstance⟩) atTop
      (𝓝 ⟨upperExtremalMeasure k m s ξ, isProbabilityMeasure_upperExtremalMeasure hs k m ξ⟩) := by
  let νP : ProbabilityMeasure ℝ := ⟨upperExtremalMeasure k m s ξ,
    isProbabilityMeasure_upperExtremalMeasure hs k m ξ⟩
  let _ : NullSingletonClass (νP : Measure ℝ) := nullSingletonClass_upperExtremalMeasure k m s ξ
  refine (ProbabilityMeasure.tendsto_iff_tendsto_cdf (μ := νP)).mpr fun x ↦ ?_
  change Tendsto _ atTop (𝓝 (cdf (upperExtremalMeasure _ _ _ _) _))
  rw [cdf_upperExtremalMeasure hs]
  exact tendsto_cdf_orderStatistic_of_inMaxDomainOfAttractionAlong h k
    (continuous_cdf_generalizedExtremeValueMeasure hs m ξ).continuousAt

/-! ### 3. Uniqueness, Clustering Realizations, and Stationary GEV Deformation -/
/-- Direct uniqueness of Leadbetter's extremal index whenever a threshold sequence `(u n)` satisfies
`(n : ℝ) * survivalFun μ (u n) → τ` for some `0 < τ`. -/
theorem eq_of_hasExtremalIndex {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {μ : Measure ℝ} {θ₁ θ₂ : ℝ}
    (hex : ∃ τ > 0, ∃ u : ℕ → ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (u n)) atTop (𝓝 τ))
    (h₁ : HasExtremalIndex X P μ θ₁) (h₂ : HasExtremalIndex X P μ θ₂) : θ₁ = θ₂ := by
  obtain ⟨τ, hτ, u, hu⟩ := hex
  have hlin := exp_injective (tendsto_nhds_unique (h₁.2.2.2 hτ u hu) (h₂.2.2.2 hτ u hu))
  linarith [mul_right_cancel₀ hτ.ne' hlin]

/-- Asymptotic tail continuity `μ.real (Ici u) / survivalFun μ u → 1` together with
`survivalFun μ u → 0` as `u → rightEndpoint μ⁻` yields canonical quantile thresholds
`u n = μ.quantile (1 - τ / n)` satisfying `(n : ℝ) * survivalFun μ (u n) → τ` for every `0 < τ`. -/
theorem tendsto_mul_survivalFun_quantile_of_tail_continuous {μ : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hcont : Tendsto (fun u ↦ μ.real (Ici u) / survivalFun μ u)
      (rightEndpointLeftFilter μ) (𝓝 1))
    (hzero : Tendsto (survivalFun μ) (rightEndpointLeftFilter μ) (𝓝 0))
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (μ.quantile (1 - τ / n))) atTop (𝓝 τ) := by
  have hlevel : Tendsto (fun n : ℕ ↦ 1 - τ / (n : ℝ)) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_gt_atTop 0).mono fun n hn ↦
      mem_Iio.mpr (by linarith [div_pos hτ (Nat.cast_pos.mpr hn)])⟩
    have h0 : Tendsto (fun n : ℕ ↦ τ * (n : ℝ)⁻¹) atTop (𝓝 (τ * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h0; simpa only [sub_zero, div_eq_mul_inv] using tendsto_const_nhds.sub h0
  have hp_mem : ∀ᶠ n : ℕ in atTop, 0 < 1 - τ / (n : ℝ) ∧ 1 - τ / (n : ℝ) < 1 := by
    filter_upwards [eventually_gt_atTop (⌈τ⌉₊ + 1)] with n hn
    have hn_gt : τ < (n : ℝ) := by
      linarith [Nat.le_ceil τ, (by exact_mod_cast hn.le : (⌈τ⌉₊ : ℝ) + 1 ≤ n)]
    have hn_pos : (0 : ℝ) < n := by linarith
    exact ⟨by linarith [(div_lt_one hn_pos).mpr hn_gt], by linarith [div_pos hτ hn_pos]⟩
  have hcdf_lt1 : ∀ᶠ n : ℕ in atTop, cdf μ (μ.quantile (1 - τ / n)) < 1 := by
    filter_upwards [hp_mem, eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    obtain ⟨u, hu_lt1, hu_small⟩ := ((eventually_cdf_lt_one_rightEndpointLeftFilter μ).and
      (hzero.eventually (Iio_mem_nhds (div_pos hτ (by positivity : 0 < 2 * (n : ℝ)))))).exists
    have hhalf : τ / (2 * (n : ℝ)) ≤ τ / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hnR]; nlinarith
    exact (monotone_cdf μ ((Measure.quantile_le_iff μ hn.1 hn.2).mpr
      (by rw [survivalFun_def] at hu_small; linarith))).trans_lt hu_lt1
  have hq_end : Tendsto (fun n : ℕ ↦ μ.quantile (1 - τ / n)) atTop (rightEndpointLeftFilter μ) :=
    tendsto_rightEndpointLeftFilter_of_tendsto_lt
      ((tendsto_quantile_nhdsLT_one_rightEndpoint μ).comp hlevel) hcdf_lt1
  have h_hi : ∀ᶠ n : ℕ in atTop, (n : ℝ) * survivalFun μ (μ.quantile (1 - τ / n)) ≤ τ := by
    filter_upwards [hp_mem, eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hS_le : survivalFun μ (μ.quantile (1 - τ / n)) ≤ τ / n := by
      rw [survivalFun_def]; linarith [Measure.le_cdf_quantile μ hn.2]
    exact (mul_le_mul_of_nonneg_left hS_le hnR.le).trans_eq (mul_div_cancel₀ τ hnR.ne')
  have h_lo_fun : Tendsto (fun n : ℕ ↦ τ / (μ.real (Ici (μ.quantile (1 - τ / n))) /
      survivalFun μ (μ.quantile (1 - τ / n)))) atTop (𝓝 τ) := by
    have hd := (tendsto_const_nhds (x := τ)).div (hcont.comp hq_end) one_ne_zero
    rwa [div_one] at hd
  have h_lo : ∀ᶠ n : ℕ in atTop, τ / (μ.real (Ici (μ.quantile (1 - τ / n))) /
      survivalFun μ (μ.quantile (1 - τ / n))) ≤
      (n : ℝ) * survivalFun μ (μ.quantile (1 - τ / n)) := by
    filter_upwards [hp_mem, hcdf_lt1, eventually_gt_atTop 0] with n hn hlt1 hn0
    have hIci_ge : τ / (n : ℝ) ≤ μ.real (Ici (μ.quantile (1 - τ / n))) := by
      rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
      linarith [Measure.measureReal_Iio_quantile_le μ hn.1]
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hIci_pos := lt_of_lt_of_le (div_pos hτ hnR) hIci_ge
    have hS_pos := survivalFun_pos_iff_cdf_lt_one.mpr hlt1
    rw [div_div_eq_mul_div, div_le_iff₀ hIci_pos]; nlinarith [(div_le_iff₀' hnR).mp hIci_ge]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_fun tendsto_const_nhds h_lo h_hi

/-- Every atomless Borel probability measure `μ` on `ℝ` admits threshold sequences satisfying
`(n : ℝ) * survivalFun μ (u n) → τ` for every `0 < τ`. -/
theorem tendsto_mul_survivalFun_quantile_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (μ.quantile (1 - τ / n))) atTop (𝓝 τ) := by
  refine tendsto_mul_survivalFun_quantile_of_tail_continuous ?_ ?_ hτ
  · refine tendsto_const_nhds.congr'
      ((eventually_cdf_lt_one_rightEndpointLeftFilter μ).mono fun u hu ↦ ?_)
    have hS := survivalFun_pos_iff_cdf_lt_one.mpr hu
    have hIci : μ.real (Ici u) = survivalFun μ u := by
      linarith [measureReal_singleton_eq_sub_survivalFun μ u,
        show μ.real {u} = 0 by simp [measureReal_def, measure_singleton u]]
    dsimp only; rw [hIci, div_self hS.ne']
  · rcases eq_or_ne (rightEndpoint μ) ⊤ with htop | hntop
    · rw [rightEndpointLeftFilter_of_eq_top htop]; exact tendsto_survivalFun_atTop μ
    · lift rightEndpoint μ to ℝ using ⟨hntop, (bot_lt_rightEndpoint μ).ne'⟩ with x₀ hx₀
      rw [rightEndpointLeftFilter_of_eq_coe hx₀.symm]
      have hc1 : cdf μ x₀ = 1 := (rightEndpoint_le_coe_iff μ).mp hx₀.symm.le
      rw [← show survivalFun μ x₀ = 0 by rw [survivalFun_def, hc1, sub_self]]
      exact (continuous_survivalFun_of_noAtoms μ).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds

/-- Uniqueness of Leadbetter's extremal index for any atomless marginal law `μ`. -/
theorem eq_of_hasExtremalIndex_of_noAtoms {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {θ₁ θ₂ : ℝ}
    (h₁ : HasExtremalIndex X P μ θ₁) (h₂ : HasExtremalIndex X P μ θ₂) : θ₁ = θ₂ :=
  eq_of_hasExtremalIndex ⟨1, zero_lt_one, _,
    tendsto_mul_survivalFun_quantile_of_noAtoms μ zero_lt_one⟩ h₁ h₂

/-- Every law `μ` in `InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure m s ξ)` (`0 < s`)
admits threshold sequences satisfying `(n : ℝ) * survivalFun μ (u n) → τ` for every `0 < τ`. -/
theorem exists_tendsto_mul_survivalFun_of_inMaxDomainOfAttraction {μ : Measure ℝ} {m s ξ : ℝ}
    (hs : 0 < s) (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure m s ξ))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ u : ℕ → ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (u n)) atTop (𝓝 τ) := by
  obtain ⟨a, b, halong⟩ := inMaxDomainOfAttraction_iff.mp
    ((inMaxDomainOfAttraction_generalizedExtremeValueMeasure_iff μ hs m ξ).mp hdoa)
  obtain ⟨_, _, _, hlim⟩ := inMaxDomainOfAttractionAlong_iff.mp halong
  have hcont := continuous_cdf_generalizedExtremeValueMeasure zero_lt_one 0 ξ
  let x₀ : ℝ := (generalizedExtremeValueMeasure 0 1 ξ).quantile (exp (-τ))
  have hpow := hlim x₀ hcont.continuousAt
  rw [Measure.cdf_quantile _ hcont (exp_pos _) (exp_lt_one_iff.mpr (by linarith))] at hpow
  exact ⟨fun n ↦ b n + a n * x₀, ((tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
    (Eventually.of_forall fun _ ↦ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩)).mp hpow).congr fun _ ↦ by
    rw [survivalFun_def]⟩

/-- Uniqueness of Leadbetter's extremal index for any marginal law `μ` in a positive-scale GEV
maximum domain of attraction. -/
theorem eq_of_hasExtremalIndex_of_inMaxDomainOfAttraction {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {μ : Measure ℝ} {m s ξ θ₁ θ₂ : ℝ} (hs : 0 < s)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure m s ξ))
    (h₁ : HasExtremalIndex X P μ θ₁) (h₂ : HasExtremalIndex X P μ θ₂) : θ₁ = θ₂ := by
  obtain ⟨u, hu⟩ := exists_tendsto_mul_survivalFun_of_inMaxDomainOfAttraction hs hdoa zero_lt_one
  exact eq_of_hasExtremalIndex ⟨1, zero_lt_one, u, hu⟩ h₁ h₂

/-- Every independent sequence `X : ℕ → Ω → ℝ` with common marginal law `μ` on a probability space
`(Ω, P)` has extremal index `θ = 1`. -/
theorem hasExtremalIndex_one_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} {μ : Measure ℝ} [hP : IsProbabilityMeasure P]
    (hindep : iIndepFun X P) (hlaw : ∀ i : ℕ, HasLaw (X i) μ P) :
    HasExtremalIndex X P μ 1 := by
  refine ⟨hP, hlaw, ⟨zero_le_one, le_rfl⟩, fun τ _ u hu ↦ ?_⟩
  have hpow : Tendsto (fun n : ℕ ↦ cdf μ (u n) ^ n) atTop (𝓝 (exp (-1 * τ))) := by
    rw [neg_one_mul]
    exact (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun _ ↦ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩)).mpr
      (hu.congr fun _ ↦ by rw [survivalFun_def])
  refine ((tendsto_add_atTop_iff_nat 1).mpr hpow).congr fun n ↦ ?_
  have hev : {ω | (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦ X i ω) ≤ u (n + 1)} =
      {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ X i ω) ≤
        u (n + 1)} := by ext ω; simp [Finset.sup'_le_iff, Fin.forall_iff]
  rw [← hev, measureReal_setOf_max_le_iid (hindep.precomp Fin.val_injective)
    (fun i : Fin (n + 1) ↦ hlaw i) (u (n + 1)), Fintype.card_fin]

/-- A completely dependent constant sequence `X i ω = Z₀ ω` with `HasLaw Z₀ μ P` has extremal index
`θ = 0`. -/
theorem hasExtremalIndex_zero_const {Ω : Type*} [MeasurableSpace Ω] {Z₀ : Ω → ℝ}
    {P : Measure Ω} {μ : Measure ℝ} [hP : IsProbabilityMeasure P] (hlaw : HasLaw Z₀ μ P) :
    HasExtremalIndex (fun _ ω ↦ Z₀ ω) P μ 0 := by
  let _ : IsProbabilityMeasure μ := hlaw.isProbabilityMeasure_iff.mp hP
  refine ⟨hP, fun _ ↦ hlaw, ⟨le_rfl, zero_le_one⟩, fun τ _ u hu ↦ ?_⟩
  rw [neg_zero, zero_mul, exp_zero]
  have hcdf1 : Tendsto (fun n : ℕ ↦ cdf μ (u n)) atTop (𝓝 1) := by
    simpa [survivalFun_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_zero_of_tendsto_natCast_mul hu)
  refine ((tendsto_add_atTop_iff_nat 1).mpr hcdf1).congr fun n ↦ ?_
  have hev : {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun _ ↦ Z₀ ω) ≤ u (n + 1)} = {ω | Z₀ ω ≤ u (n + 1)} := by ext ω; simp [Finset.sup'_const]
  rw [hev, hlaw.measureReal_eq (p := fun y ↦ y ≤ u (n + 1)) measurableSet_Iic, Iic_def, cdf_eq_real]

private theorem cdf_canonical_frechet {α : ℝ} (hα : 0 < α) (u : ℝ) :
    cdf (generalizedExtremeValueMeasure 1 α⁻¹ α⁻¹) u =
      if 0 < u then exp (-(u ^ (-α))) else 0 := by
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα
  rw [cdf_generalizedExtremeValueMeasure_eq hinv_pos hinv_pos.ne',
    show 1 + α⁻¹ * ((u - 1) / α⁻¹) = u by field_simp [hinv_pos.ne']; ring,
    show -1 / α⁻¹ = -α by field_simp [hα.ne'], ite_eq_left hinv_pos]

/-- Marginal canonical Fréchet invariance of the `m`-dependent moving-maximum process
`X i ω = m ^ (-α⁻¹) * max_{0 ≤ j < m} Z (i + j) ω` for `0 < α` and `1 ≤ m`. -/
theorem hasLaw_movingMax_frechet {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℝ}
    {P : Measure Ω} {α : ℝ} {m : ℕ} (hα : 0 < α) (hm : 1 ≤ m) (hindep : iIndepFun Z P)
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (generalizedExtremeValueMeasure 1 α⁻¹ α⁻¹) P) (i : ℕ) :
    HasLaw (fun ω ↦ (m : ℝ) ^ (-α⁻¹) * (Finset.range m).sup'
      (Finset.nonempty_range_iff.mpr (by omega)) (fun j ↦ Z (i + j) ω))
      (generalizedExtremeValueMeasure 1 α⁻¹ α⁻¹) P := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hind_fin : iIndepFun (fun j : Fin m ↦ Z (i + j)) P :=
    hindep.precomp fun j₁ j₂ h ↦ Fin.ext (Nat.add_left_cancel h)
  have hscaled := hasLaw_affine_generalizedExtremeValueMeasure (rpow_pos_of_pos hm_pos (-α⁻¹)) 0
    (hasLaw_max_iid_generalizedExtremeValueMeasure hind_fin fun j ↦ hlaw (i + j))
  have hfun : (fun ω ↦ 0 + (m : ℝ) ^ (-α⁻¹) *
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ Z (i + j) ω)) =
      fun ω ↦ (m : ℝ) ^ (-α⁻¹) * (Finset.range m).sup'
        (Finset.nonempty_range_iff.mpr (by omega)) (fun j ↦ Z (i + j) ω) := by
    ext ω; rw [zero_add]; congr 1; refine le_antisymm ?_ ?_ <;> rw [Finset.sup'_le_iff]
    · intro j _; exact Finset.le_sup' (f := fun k ↦ Z (i + k) ω) (Finset.mem_range.mpr j.isLt)
    · intro j hj; exact Finset.le_sup' (f := fun k : Fin m ↦ Z (i + k) ω)
        (Finset.mem_univ ⟨j, Finset.mem_range.mp hj⟩)
  have hloc : 0 + (m : ℝ) ^ (-α⁻¹) * (if α⁻¹ = (0 : ℝ) then 1 + α⁻¹ * log (Fintype.card (Fin m))
      else 1 + α⁻¹ * ((Fintype.card (Fin m) : ℝ) ^ α⁻¹ - 1) / α⁻¹) = 1 := by
    rw [Fintype.card_fin, ite_eq_right (inv_pos.mpr hα).ne', zero_add,
      mul_div_cancel_left₀ _ (inv_pos.mpr hα).ne', add_sub_cancel, ← rpow_add hm_pos,
      neg_add_cancel, rpow_zero]
  have hscale : (m : ℝ) ^ (-α⁻¹) * (α⁻¹ * (Fintype.card (Fin m) : ℝ) ^ α⁻¹) = α⁻¹ := by
    rw [Fintype.card_fin,
      show (m : ℝ) ^ (-α⁻¹) * (α⁻¹ * (m : ℝ) ^ α⁻¹) = α⁻¹ * ((m : ℝ) ^ (-α⁻¹) * (m : ℝ) ^ α⁻¹)
        by ring, ← rpow_add hm_pos, neg_add_cancel, rpow_zero, mul_one]
  rwa [hfun, hloc, hscale] at hscaled

/-- Exact extremal index `θ = (m : ℝ)⁻¹` of the `m`-dependent moving-maximum Fréchet process
`X i ω = m ^ (-α⁻¹) * max_{0 ≤ j < m} Z (i + j) ω` (`0 < α`, `1 ≤ m`). -/
theorem hasExtremalIndex_movingMax_frechet {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℝ}
    {P : Measure Ω} {α : ℝ} {m : ℕ} [hP : IsProbabilityMeasure P] (hα : 0 < α) (hm : 1 ≤ m)
    (hindep : iIndepFun Z P)
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (generalizedExtremeValueMeasure 1 α⁻¹ α⁻¹) P) :
    HasExtremalIndex (fun i ω ↦ (m : ℝ) ^ (-α⁻¹) * (Finset.range m).sup'
      (Finset.nonempty_range_iff.mpr (by omega)) (fun j ↦ Z (i + j) ω))
      P (generalizedExtremeValueMeasure 1 α⁻¹ α⁻¹) (m : ℝ)⁻¹ := by
  let μ := generalizedExtremeValueMeasure 1 α⁻¹ α⁻¹
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine ⟨hP, hasLaw_movingMax_frechet hα hm hindep hlaw,
    ⟨inv_nonneg.mpr hm_pos.le, inv_le_one_of_one_le₀ (by exact_mod_cast hm)⟩, fun τ _ u hu ↦ ?_⟩
  have hpow_F : Tendsto (fun n : ℕ ↦ cdf μ (u n) ^ n) atTop (𝓝 (exp (-τ))) :=
    (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun _ ↦ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩)).mpr
      (hu.congr fun _ ↦ by rw [survivalFun_def])
  have hu_pos : ∀ᶠ n : ℕ in atTop, 0 < u n := by
    filter_upwards [(tendsto_zero_of_tendsto_natCast_mul hu).eventually
      (Iio_mem_nhds zero_lt_one)] with n hn
    by_contra! hle
    have hc0 : cdf μ (u n) = 0 := by rw [cdf_canonical_frechet hα, ite_eq_right hle.not_gt]
    rw [survivalFun_def, hc0, sub_zero] at hn; exact lt_irrefl 1 hn
  have hn_u : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n ^ (-α)) atTop (𝓝 τ) := by
    have hlog := ((continuousAt_log (exp_pos (-τ)).ne').tendsto.comp hpow_F).neg
    rw [log_exp, neg_neg] at hlog; refine hlog.congr' (hu_pos.mono fun n hn ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [cdf_canonical_frechet hα, ite_eq_left hn, ← exp_natCast_mul, log_exp]; ring
  have hshift_nu : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * u (n + 1) ^ (-α)) atTop (𝓝 τ) :=
    (tendsto_add_atTop_iff_nat 1).mpr hn_u
  have hratio : Tendsto (fun n : ℕ ↦ ((n + m : ℕ) : ℝ) / ((m : ℝ) * ((n + 1 : ℕ) : ℝ))) atTop
      (𝓝 ((m : ℝ)⁻¹)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (m : ℝ)⁻¹ * (1 + ((m : ℝ) - 1) * ((n + 1 : ℕ) : ℝ)⁻¹)) atTop
        (𝓝 ((m : ℝ)⁻¹ * (1 + ((m : ℝ) - 1) * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))))
    rw [mul_zero, add_zero, mul_one] at h1; refine h1.congr fun n ↦ ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hm_pos.ne', hn1]; ring
  have hexp_lim : Tendsto (fun n : ℕ ↦ exp (-((((n + m : ℕ) : ℝ) /
      ((m : ℝ) * ((n + 1 : ℕ) : ℝ))) * (((n + 1 : ℕ) : ℝ) * u (n + 1) ^ (-α))))) atTop
      (𝓝 (exp (-(m : ℝ)⁻¹ * τ))) := by
    have hneg_lim : Tendsto (fun n : ℕ ↦ -((((n + m : ℕ) : ℝ) /
        ((m : ℝ) * ((n + 1 : ℕ) : ℝ))) * (((n + 1 : ℕ) : ℝ) * u (n + 1) ^ (-α)))) atTop
        (𝓝 (-(m : ℝ)⁻¹ * τ)) := by rw [neg_mul]; exact (hratio.mul hshift_nu).neg
    exact ((continuous_exp.tendsto _).comp hneg_lim).congr fun _ ↦ rfl
  obtain ⟨N₀, hN₀⟩ := hu_pos.exists_forall_of_atTop
  refine hexp_lim.congr' ((eventually_ge_atTop N₀).mono fun n hn ↦ ?_)
  have hun_pos : 0 < u (n + 1) := hN₀ (n + 1) (by omega)
  have hc_pos : 0 < (m : ℝ) ^ (-α⁻¹) := rpow_pos_of_pos hm_pos _
  have hc_inv : ((m : ℝ) ^ (-α⁻¹))⁻¹ = (m : ℝ) ^ α⁻¹ := by rw [← rpow_neg hm_pos.le, neg_neg]
  let _ : Nonempty (Fin (n + m)) := ⟨⟨0, by omega⟩⟩
  have hev_block : {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun i ↦ (m : ℝ) ^ (-α⁻¹) * (Finset.range m).sup'
        (Finset.nonempty_range_iff.mpr (by omega)) (fun j ↦ Z (i + j) ω)) ≤ u (n + 1)} =
      {ω | (Finset.univ.sup' Finset.univ_nonempty
        fun r : Fin (n + m) ↦ Z r ω) ≤ (m : ℝ) ^ α⁻¹ * u (n + 1)} := by
    ext ω; simp only [mem_ofPred_eq, Finset.sup'_le_iff, Finset.mem_range, Finset.mem_univ,
      forall_true_left, Fin.forall_iff]; constructor
    · intro h r hr; by_cases hrn : r ≤ n
      · have hle := (le_inv_mul_iff₀ hc_pos).mpr (h r (Nat.lt_succ_of_le hrn))
        rw [hc_inv, Finset.sup'_le_iff] at hle
        simpa using hle 0 (Finset.mem_range.mpr (by omega))
      · have hle := (le_inv_mul_iff₀ hc_pos).mpr (h n (Nat.lt_succ_self n))
        rw [hc_inv, Finset.sup'_le_iff] at hle
        simpa [show n + (r - n) = r by omega] using hle (r - n) (Finset.mem_range.mpr (by omega))
    · intro h i hi; rw [← le_inv_mul_iff₀ hc_pos, hc_inv, Finset.sup'_le_iff]
      intro j hj; rw [Finset.mem_range] at hj; exact h (i + j) (by omega)
  dsimp only; rw [hev_block, measureReal_setOf_max_le_iid (hindep.precomp Fin.val_injective)
      (fun r : Fin (n + m) ↦ hlaw r), Fintype.card_fin, cdf_canonical_frechet hα,
    ite_eq_left (mul_pos (rpow_pos_of_pos hm_pos _) hun_pos), ← exp_natCast_mul]; congr 1
  rw [mul_rpow (rpow_nonneg hm_pos.le _) hun_pos.le, ← rpow_mul hm_pos.le,
    show α⁻¹ * -α = -1 by field_simp [hα.ne'], rpow_neg_one]
  field_simp [hm_pos.ne', (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]

/-- Any parameter `θ ∉ Icc 0 1` cannot be an extremal index. -/
theorem not_hasExtremalIndex_of_notMem_Icc {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} {μ : Measure ℝ} {θ : ℝ} (hθ : θ ∉ Icc (0 : ℝ) 1) :
    ¬ HasExtremalIndex X P μ θ := fun h ↦ hθ h.2.2.1

/-- Non-vacuity and non-tautology witness on `ℕ → ℝ` under `Measure.infinitePi`: coordinate
evaluations of `expMeasure 1` have extremal index `1` and fail `HasExtremalIndex` at every
`θ ≠ 1`. -/
theorem exists_hasExtremalIndex_and_not_of_ne {θ : ℝ} (hθ : θ ≠ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧
        HasExtremalIndex X P (expMeasure 1) 1 ∧ ¬ HasExtremalIndex X P (expMeasure 1) θ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have h1 : HasExtremalIndex X P (expMeasure 1) 1 := hasExtremalIndex_one_of_iIndepFun
    (iIndepFun_eval_infinitePi _) fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hnoAtoms : NullSingletonClass (expMeasure 1) := by
    change NullSingletonClass (gammaMeasure 1 1); infer_instance
  exact ⟨ℕ → ℝ, inferInstance, P, X, ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h 0)⟩,
    inferInstance, h1, fun hθ' ↦ hθ (eq_of_hasExtremalIndex_of_noAtoms hθ' h1)⟩

/-- Pointwise almost-everywhere measurability of prefix sample maxima of a sequence with `HasLaw`
marginals. -/
theorem aemeasurable_sup'_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ : Measure ℝ} (hlaw : ∀ i : ℕ, HasLaw (X i) μ P) (n : ℕ) :
    AEMeasurable (fun ω ↦
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ X i ω)) P := by
  have hrec : ∀ (t : Finset ℕ) (ht : t.Nonempty),
      AEMeasurable (fun ω ↦ t.sup' ht (fun i ↦ X i ω)) P := fun t ht ↦ by
    induction ht using Finset.Nonempty.cons_induction with
    | singleton j => simpa using (hlaw j).aemeasurable
    | cons j u _ hne ih => simp_rw [Finset.sup'_cons hne]; exact (hlaw j).aemeasurable.sup ih
  exact hrec _ _

/-- Stationary GEV pointwise limit deformation: if `HasExtremalIndex X P μ θ` and
`InMaxDomainOfAttractionAlong μ ν a b`, then at every continuity point `x` of `cdf ν` with
`0 < cdf ν x`, the normalized sample maximum probability converges to `(cdf ν x) ^ θ`. -/
theorem tendsto_prob_blockMax_of_hasExtremalIndex {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {μ ν : Measure ℝ} {a b : ℕ → ℝ} {θ : ℝ}
    (hθ : HasExtremalIndex X P μ θ) (hdoa : InMaxDomainOfAttractionAlong μ ν a b)
    {x : ℝ} (hx : ContinuousAt (cdf ν) x) (hpos : 0 < cdf ν x) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ X i ω) -
        b (n + 1)) / a (n + 1) ≤ x}) atTop (𝓝 ((cdf ν x) ^ θ)) := by
  obtain ⟨hP, hlaw, _, hextr⟩ := hasExtremalIndex_iff.mp hθ
  obtain ⟨hμ, _, ha_pos, hlim⟩ := inMaxDomainOfAttractionAlong_iff.mp hdoa
  let _ : IsProbabilityMeasure P := hP; let _ : IsProbabilityMeasure μ := hμ
  let u : ℕ → ℝ := fun n ↦ b n + a n * x
  have hev_eq (n : ℕ) :
      {ω | ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ X i ω) -
        b (n + 1)) / a (n + 1) ≤ x} =
        {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ X i ω) ≤
          u (n + 1)} := by
    have ha1 : 0 < a (n + 1) := ha_pos _ (by omega)
    ext ω; simp only [mem_ofPred_eq, div_le_iff₀ ha1, u]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [hev_eq]
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (u n)) atTop (𝓝 (-log (cdf ν x))) :=
    ((tendsto_cdf_pow_iff_tendsto_mul_one_sub_cdf a b hpos).mp (hlim x hx)).congr fun _ ↦ by
      rw [survivalFun_def]
  rcases (cdf_le_one ν x).eq_or_lt with hc1 | hlt1
  · rw [hc1, one_rpow]; rw [hc1, log_one, neg_zero] at hmul
    have hcomp_zero : Tendsto (fun n : ℕ ↦
        P.real {ω | u (n + 1) < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun i ↦ X i ω)}) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
        ((tendsto_add_atTop_iff_nat 1).mpr hmul)
      have hset : {ω | u (n + 1) < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun i ↦ X i ω)} = ⋃ i ∈ Finset.range (n + 1), {ω | u (n + 1) < X i ω} := by
        ext ω; simp [Finset.lt_sup'_iff]
      rw [hset]
      refine (measureReal_biUnion_finset_le (Finset.range (n + 1))
        fun i ↦ {ω | u (n + 1) < X i ω}).trans_eq ?_
      have hterm (i : ℕ) : P.real {ω | u (n + 1) < X i ω} = survivalFun μ (u (n + 1)) := by
        rw [(hlaw i).measureReal_eq (p := fun y ↦ u (n + 1) < y) measurableSet_Ioi,
          Ioi_def, ← survivalFun_eq_measureReal_Ioi]
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hcomp_zero
    rw [sub_zero] at h1; refine h1.congr fun n ↦ ?_
    have hnull : NullMeasurableSet {ω | u (n + 1) < (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun i ↦ X i ω)} P :=
      (aemeasurable_sup'_range hlaw n).nullMeasurableSet_preimage measurableSet_Ioi
    have hcompl : {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ X i ω) ≤
        u (n + 1)} = {ω | u (n + 1) < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun i ↦ X i ω)}ᶜ := by ext ω; simp
    rw [hcompl, measureReal_compl₀ hnull, probReal_univ]
  · have hlim_extr := hextr (neg_pos.mpr (log_neg hpos hlt1)) u hmul
    rwa [rpow_def_of_pos hpos, show log (cdf ν x) * θ = -θ * (-log (cdf ν x)) by ring]

/-- Power-distortion closure of generalized extreme-value cumulative distribution functions:
for `0 < s` and `0 < θ`, `(cdf (generalizedExtremeValueMeasure m s ξ) x) ^ θ` equals the cumulative
distribution function of `generalizedExtremeValueMeasure m_θ (s * θ ^ ξ) ξ` with
`m_θ = if ξ = 0 then m + s * log θ else m + s * (θ ^ ξ - 1) / ξ`. -/
theorem cdf_generalizedExtremeValueMeasure_rpow {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) (m ξ x : ℝ) :
    (cdf (generalizedExtremeValueMeasure m s ξ) x) ^ θ =
      cdf (generalizedExtremeValueMeasure
        (if ξ = 0 then m + s * log θ else m + s * (θ ^ ξ - 1) / ξ) (s * θ ^ ξ) ξ) x := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [ite_eq_left rfl, rpow_zero, mul_one, cdf_generalizedExtremeValueMeasure_zero hs,
      cdf_generalizedExtremeValueMeasure_zero hs, ← exp_mul,
      show -((x - (m + s * log θ)) / s) = -((x - m) / s) + log θ by field_simp [hs.ne']; ring,
      exp_add, exp_log hθ]; congr 1; ring
  · rw [ite_eq_right hξ]
    have hθξ_pos : 0 < θ ^ ξ := rpow_pos_of_pos hθ ξ
    have hsθ_pos : 0 < s * θ ^ ξ := mul_pos hs hθξ_pos
    have hsupp : 1 + ξ * ((x - (m + s * (θ ^ ξ - 1) / ξ)) / (s * θ ^ ξ)) =
        (1 + ξ * ((x - m) / s)) / θ ^ ξ := by field_simp [hs.ne', hθξ_pos.ne', hξ]; ring
    rw [cdf_generalizedExtremeValueMeasure_eq hs hξ,
      cdf_generalizedExtremeValueMeasure_eq hsθ_pos hξ, hsupp]
    simp only [div_pos_iff_of_pos_right hθξ_pos]
    split_ifs with hw
    · rw [← exp_mul, div_rpow hw.le hθξ_pos.le, ← rpow_mul hθ.le,
        show ξ * (-1 / ξ) = -1 by field_simp [hξ], rpow_neg_one, div_inv_eq_mul]; congr 1; ring
    · exact zero_rpow hθ.ne'
    · exact one_rpow θ

/-- Full pointwise convergence on `ℝ` of normalized sample maxima under `HasExtremalIndex X P μ θ`
(`0 < θ`) and `InMaxDomainOfAttractionAlong μ (generalizedExtremeValueMeasure m s ξ) a b`. -/
theorem tendsto_prob_blockMax_generalizedExtremeValueMeasure {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {μ : Measure ℝ} {a b : ℕ → ℝ} {m s ξ θ : ℝ}
    (hs : 0 < s) (hθ_pos : 0 < θ) (hθ : HasExtremalIndex X P μ θ)
    (hdoa : InMaxDomainOfAttractionAlong μ (generalizedExtremeValueMeasure m s ξ) a b) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ X i ω) -
        b (n + 1)) / a (n + 1) ≤ x}) atTop
      (𝓝 (cdf (generalizedExtremeValueMeasure
        (if ξ = 0 then m + s * log θ else m + s * (θ ^ ξ - 1) / ξ) (s * θ ^ ξ) ξ) x)) := by
  rw [← cdf_generalizedExtremeValueMeasure_rpow hs hθ_pos m ξ x]
  let ν := generalizedExtremeValueMeasure m s ξ
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_generalizedExtremeValueMeasure hs m ξ
  have hcont : Continuous (cdf ν) := continuous_cdf_generalizedExtremeValueMeasure hs m ξ
  rcases (cdf_nonneg ν x).eq_or_lt with h0 | hpos
  · rw [← h0, zero_rpow hθ_pos.ne']
    let _ : IsProbabilityMeasure P := (hasExtremalIndex_iff.mp hθ).1
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let η : ℝ := min (ε / 2) (1 / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
    have hη_pow_mem : η ^ θ⁻¹ ∈ Ioo (0 : ℝ) 1 :=
      ⟨rpow_pos_of_pos hη_pos _,
        rpow_lt_one hη_pos.le ((min_le_right _ _).trans_lt (by norm_num)) (inv_pos.mpr hθ_pos)⟩
    let y : ℝ := ν.quantile (η ^ θ⁻¹)
    have hcdf_y : cdf ν y = η ^ θ⁻¹ := Measure.cdf_quantile ν hcont hη_pow_mem.1 hη_pow_mem.2
    have hxy : x < y := by
      by_contra! hyx; linarith [(monotone_cdf ν hyx).trans h0.symm.le, hcdf_y ▸ hη_pow_mem.1]
    have hlim_y := tendsto_prob_blockMax_of_hasExtremalIndex hθ hdoa hcont.continuousAt
      (hcdf_y ▸ hη_pow_mem.1)
    rw [hcdf_y, ← rpow_mul hη_pos.le, inv_mul_cancel₀ hθ_pos.ne', rpow_one] at hlim_y
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_y (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hmono : P.real {ω | ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ X i ω) - b (n + 1)) / a (n + 1) ≤ x} ≤
        P.real {ω | ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun i ↦ X i ω) - b (n + 1)) / a (n + 1) ≤ y} :=
      measureReal_mono fun _ hω ↦ le_trans hω hxy.le
    have hclose := hN n hn; rw [Real.dist_eq] at hclose
    have hlt_eps : η + ε / 2 ≤ ε := by dsimp [η]; linarith [min_le_left (ε / 2) (1 / 2)]
    linarith [abs_lt.mp hclose]
  · exact tendsto_prob_blockMax_of_hasExtremalIndex hθ hdoa hcont.continuousAt hpos

/-- Convergence in distribution (`MeasureTheory.TendstoInDistribution`) of normalized sample maxima
to `generalizedExtremeValueMeasure m_θ (s * θ ^ ξ) ξ` under `HasExtremalIndex X P μ θ` (`0 < θ`) and
`InMaxDomainOfAttractionAlong μ (generalizedExtremeValueMeasure m s ξ) a b` (`0 < s`). -/
theorem tendstoInDistribution_blockMax_generalizedExtremeValueMeasure {Ω : Type*}
    [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    {a b : ℕ → ℝ} {m s ξ θ : ℝ} (hs : 0 < s) (hθ_pos : 0 < θ) (hθ : HasExtremalIndex X P μ θ)
    (hdoa : InMaxDomainOfAttractionAlong μ (generalizedExtremeValueMeasure m s ξ) a b) :
    let mθ := if ξ = 0 then m + s * log θ else m + s * (θ ^ ξ - 1) / ξ
    let _ : IsProbabilityMeasure (generalizedExtremeValueMeasure mθ (s * θ ^ ξ) ξ) :=
      isProbabilityMeasure_generalizedExtremeValueMeasure
        (mul_pos hs (rpow_pos_of_pos hθ_pos ξ)) mθ ξ
    TendstoInDistribution (fun n ω ↦ ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun i ↦ X i ω) - b (n + 1)) / a (n + 1)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (generalizedExtremeValueMeasure mθ (s * θ ^ ξ) ξ) := by
  dsimp only
  let mθ : ℝ := if ξ = 0 then m + s * log θ else m + s * (θ ^ ξ - 1) / ξ
  let _ : IsProbabilityMeasure (generalizedExtremeValueMeasure mθ (s * θ ^ ξ) ξ) :=
    isProbabilityMeasure_generalizedExtremeValueMeasure (mul_pos hs (rpow_pos_of_pos hθ_pos ξ)) mθ ξ
  have hX_ae (n : ℕ) : AEMeasurable (fun ω ↦ ((Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun i ↦ X i ω) - b (n + 1)) / a (n + 1)) P :=
    ((aemeasurable_sup'_range (hasExtremalIndex_iff.mp hθ).2.1 n).sub_const _).div_const _
  refine TendstoInDistribution.of_tendsto_cdf hX_ae aemeasurable_id fun x ↦ ?_
  rw [Measure.map_id]; exact (tendsto_prob_blockMax_generalizedExtremeValueMeasure hs hθ_pos hθ
    hdoa x).congr fun n ↦ (Measure.cdf_map P _ (hX_ae n) x).symm

/-- Weak convergence in `ProbabilityMeasure ℝ` of normalized sample maxima to the deformed GEV law
`generalizedExtremeValueMeasure m_θ (s * θ ^ ξ) ξ` under `HasExtremalIndex X P μ θ` (`0 < θ`) and
`InMaxDomainOfAttractionAlong μ (generalizedExtremeValueMeasure m s ξ) a b` (`0 < s`). -/
theorem tendsto_map_blockMax_generalizedExtremeValueMeasure {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [hP : IsProbabilityMeasure P] {μ : Measure ℝ} {a b : ℕ → ℝ}
    {m s ξ θ : ℝ} (hs : 0 < s) (hθ_pos : 0 < θ) (hθ : HasExtremalIndex X P μ θ)
    (hdoa : InMaxDomainOfAttractionAlong μ (generalizedExtremeValueMeasure m s ξ) a b) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ ↦ ⟨P.map (fun ω ↦ ((Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun i ↦ X i ω) - b (n + 1)) / a (n + 1)),
      (Measure.isProbabilityMeasure_map_iff (((aemeasurable_sup'_range
        (hasExtremalIndex_iff.mp hθ).2.1 n).sub_const _).div_const _)).mpr hP⟩) atTop
      (𝓝 ⟨generalizedExtremeValueMeasure (if ξ = 0 then m + s * log θ else m + s * (θ ^ ξ - 1) / ξ)
        (s * θ ^ ξ) ξ, isProbabilityMeasure_generalizedExtremeValueMeasure
          (mul_pos hs (rpow_pos_of_pos hθ_pos ξ)) _ ξ⟩) := by
  let mθ : ℝ := if ξ = 0 then m + s * log θ else m + s * (θ ^ ξ - 1) / ξ
  let νθP : ProbabilityMeasure ℝ := ⟨generalizedExtremeValueMeasure mθ (s * θ ^ ξ) ξ,
    isProbabilityMeasure_generalizedExtremeValueMeasure
      (mul_pos hs (rpow_pos_of_pos hθ_pos ξ)) mθ ξ⟩
  let _ : NullSingletonClass (νθP : Measure ℝ) :=
    nullSingletonClass_generalizedExtremeValueMeasure mθ (s * θ ^ ξ) ξ
  refine (ProbabilityMeasure.tendsto_iff_tendsto_cdf (μ := νθP)).mpr fun x ↦ ?_
  have hX_ae (n : ℕ) :=
    ((aemeasurable_sup'_range (hasExtremalIndex_iff.mp hθ).2.1 n).sub_const (b (n + 1))).div_const
      (a (n + 1))
  exact (tendsto_prob_blockMax_generalizedExtremeValueMeasure hs hθ_pos hθ hdoa x).congr fun n ↦
    (Measure.cdf_map P _ (hX_ae n) x).symm

end ProbabilityTheory
