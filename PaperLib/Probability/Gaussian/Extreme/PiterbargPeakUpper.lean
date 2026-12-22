module

public import PaperLib.Probability.ExtremeValue.PickandsConstant
public import PaperLib.Probability.Gaussian.Extreme.PickandsConstant
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Probability.Gaussian.Extreme.GaussianPeakReduction
import PaperLib.Probability.Gaussian.Extreme.LocalComparisonBounds
import PaperLib.Probability.Gaussian.Extreme.LocalPowerStationary
import PaperLib.Probability.Gaussian.Extreme.VariancePeakLocalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Piterbarg Variance-Peak Upper Tail Bound

Develops the non-asymptotic and asymptotic upper tail bound for a centered almost-surely continuous
Gaussian process attaining a unique interior unit variance peak, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Peak-constant normalization (`PaperLib.ProbabilityTheory.piterbarg_peak_const_eq`)** and
   **rescaled Pickands window limit
   (`PaperLib.ProbabilityTheory.tendsto_pickandsConstWindow_mul_div`)**.
2. **Symmetric half-interval inner-region upper bound
   (`PaperLib.ProbabilityTheory.piterbarg_peak_upper_bound`)**: combining Borell–TIS outside-peak
   negligibility, Piterbarg's collar bound, Slepian short-interval stationary comparison,
   inner-region `gaussianQ` estimates, and stretched-exponential Riemann sums to bound
   $\mathbb{P}(u \le \sup_{[a, b]} X_t)$ above by $(1 + \varepsilon)$ times Piterbarg's exact
   asymptotic leading term for large $u$.

## Main results

* `PaperLib.ProbabilityTheory.piterbarg_peak_const_eq`
* `PaperLib.ProbabilityTheory.tendsto_pickandsConstWindow_mul_div`
* `PaperLib.ProbabilityTheory.piterbarg_peak_upper_bound`

## References

* V. I. Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*,
  Translations of Mathematical Monographs, Vol. 148, Amer. Math. Soc., 1996, Theorem D.3,
  pp. 87–88, ISBN 0-8218-0423-5.
* V. I. Piterbarg, *Twenty Lectures About Gaussian Processes*, Atlantic Financial Press, 2015,
  Lecture 10, Theorem 10.1, ISBN 978-1-907213-30-4.
* Krzysztof Bisewski, Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*,
  arXiv:2209.13972 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace PaperLib.ProbabilityTheory

section PeakConstHelpers

/-- Equivalence between the Pickands–Piterbarg variance-peak constant in original coordinates
`(A, B)` and the rescaled peak-decay form with `lam = A ^ (-(1 / α))` and `B' = B * lam ^ β`. -/
theorem piterbarg_peak_const_eq {α β A B : ℝ}
    (hα0 : 0 < α) (hαβ : α < β) (hA : 0 < A) (hB : 0 < B) :
    let lam : ℝ := A ^ (-(1 / α))
    let B' : ℝ := B * lam ^ β
    pickandsConst α * (2 * Real.Gamma (1 / β + 1)) * (A ^ (1 / α) / B ^ (1 / β)) =
      2 * pickandsConst α * (Real.Gamma (1 / β + 1) / B' ^ (1 / β)) := by
  intro lam B'
  have hβ0 : 0 < β := hα0.trans hαβ
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hA _
  have hB'_pow : B' ^ (1 / β) = B ^ (1 / β) * lam := by
    dsimp only [B']
    rw [Real.mul_rpow hB.le (Real.rpow_nonneg hlam_pos.le _),
      ← Real.rpow_mul hlam_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one]
  have hlam_inv : lam⁻¹ = A ^ (1 / α) := by
    dsimp only [lam]
    rw [← Real.rpow_neg hA.le, neg_neg]
  rw [hB'_pow, div_mul_eq_div_div, div_eq_mul_inv (Real.Gamma (1 / β + 1) / B ^ (1 / β)),
    hlam_inv]
  ring

/-- Limit of the linearly rescaled Pickands window ratio `pickandsConstWindow α (c * S) / S` as
`S → ∞` for `0 < α ≤ 2` and `c > 0`. -/
theorem tendsto_pickandsConstWindow_mul_div {α c : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hc : 0 < c) :
    Tendsto (fun S : ℝ ↦ pickandsConstWindow α (c * S) / S) atTop (𝓝 (c * pickandsConst α)) := by
  have ht := ((tendsto_pickandsConstWindow_div hα0 hα2).comp
    (tendsto_id.const_mul_atTop hc)).const_mul c
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  dsimp only [Function.comp_apply, id_eq]
  field_simp [hc.ne', hS.ne']

end PeakConstHelpers

section UpperBoundHelpers

private lemma piterbarg_one_side_inner_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℝ → Ω → ℝ} {σ : ℝ → ℝ} {δ α β B' η M S ε_p : ℝ}
    (hδ : 0 < δ) (hα0 : 0 < α) (hα2 : α ≤ 2) (hαβ : α < β) (hB' : 0 < B')
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hM : 0 < M) (hS : 0 < S) (hε_p : 0 < ε_p)
    (hY_gp : IsGaussianProcess Y P)
    (hY_mean : ∀ τ ∈ Set.Icc 0 (2 * δ), ∫ ω, Y τ ω ∂P = 0)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc 0 (2 * δ)))
    (hY_unit : ∀ τ ∈ Set.Icc 0 (2 * δ), Var[Y τ; P] = 1)
    (hY_ub : ∀ τ₁ ∈ Set.Icc 0 (2 * δ), ∀ τ₂ ∈ Set.Icc 0 (2 * δ),
      1 - cov[Y τ₁, Y τ₂; P] ≤ (1 + η) * |τ₁ - τ₂| ^ α)
    (hσ_decay : ∀ τ ∈ Set.Icc 0 (2 * δ),
      (1 - η) * B' * τ ^ β ≤ 1 - σ τ ∧ 1 - σ τ ≤ (1 + η) * B' * τ ^ β)
    (hX_eq : ∀ τ ∈ Set.Icc 0 (2 * δ), ∀ ω, X τ ω = σ τ * Y τ ω) :
    let η₁ : ℝ := η / (1 - η)
    let C_lo : ℝ := (1 - η / 2) * (1 - η) * B'
    let A_S : ℝ :=
      (pickandsConstWindow α ((1 + 2 * η) ^ (1 / α) * (S * (1 + η₁) ^ (2 / α))) + ε_p) / S
    ∀ᶠ u : ℝ in atTop,
      P.real {ω | u ≤ sSup ((X · ω) '' Set.Icc 0 (M * u ^ (-(2 / β))))} ≤
        (1 + u⁻¹ ^ 2) * A_S *
          (Real.Gamma (1 / β + 1) / C_lo ^ (1 / β) + S * u ^ (2 / β - 2 / α)) *
          u ^ (2 / α - 2 / β) * gaussianQ u := by
  intro η₁ C_lo A_S
  have : IsProbabilityMeasure P := hY_gp.isProbabilityMeasure
  have hβ0 : 0 < β := hα0.trans hαβ
  have hB_lo_pos : 0 < (1 - η) * B' := mul_pos (by linarith only [hη1]) hB'
  have hC_lo_pos : 0 < C_lo :=
    mul_pos (mul_pos (by linarith only [hη1]) (by linarith only [hη1])) hB'
  have hη₁_nn : 0 ≤ η₁ := div_nonneg hη0.le (by linarith)
  have hshort_up := slepian_short_interval_stationary_upper hY_gp hY_mean hY_cont hY_unit
    hα0 hα2 hη0 hS hY_ub hε_p hη₁_nn
  have hlim_M : Tendsto (fun u : ℝ ↦ M * u ^ (-(2 / β))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (div_pos two_pos hβ0)).const_mul M
  have hlim_Δ : Tendsto (fun u : ℝ ↦ S * u ^ (-(2 / α))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (div_pos two_pos hα0)).const_mul S
  have hlim_sum : Tendsto (fun u : ℝ ↦ M * u ^ (-(2 / β)) + S * u ^ (-(2 / α))) atTop (𝓝 0) := by
    simpa only [add_zero] using hlim_M.add hlim_Δ
  let hσ_thresh : ℝ := (η / ((1 + η) * B')) ^ (1 / β)
  have hσ_thresh_pos : 0 < hσ_thresh :=
    Real.rpow_pos_of_pos (div_pos hη0 (mul_pos (by linarith) hB')) _
  filter_upwards [eventually_ge_atTop (1 : ℝ), hshort_up,
    hlim_sum.eventually (gt_mem_nhds (lt_min (mul_pos two_pos hδ) hσ_thresh_pos))] with
      u hu1 hup hsum_lt
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  let d₀ : ℝ := M * u ^ (-(2 / β))
  let Δ : ℝ := S * u ^ (-(2 / α))
  let h_step : ℝ := S * u ^ (2 / β - 2 / α)
  have hd₀_pos : 0 < d₀ := mul_pos hM (Real.rpow_pos_of_pos hu_pos _)
  have hΔ_pos : 0 < Δ := mul_pos hS (Real.rpow_pos_of_pos hu_pos _)
  have hstep_pos : 0 < h_step := mul_pos hS (Real.rpow_pos_of_pos hu_pos _)
  let K : ℕ := Nat.ceil (d₀ / Δ)
  have hK_pos : 0 < K := Nat.ceil_pos.mpr (div_pos hd₀_pos hΔ_pos)
  have hK_lt : (K : ℝ) < d₀ / Δ + 1 := Nat.ceil_lt_add_one (div_pos hd₀_pos hΔ_pos).le
  have hKΔ_lt : (K : ℝ) * Δ < d₀ + Δ := by
    calc (K : ℝ) * Δ < (d₀ / Δ + 1) * Δ := mul_lt_mul_of_pos_right hK_lt hΔ_pos
      _ = d₀ + Δ := by rw [add_mul, div_mul_cancel₀ _ hΔ_pos.ne', one_mul]
  have hd₀_le_KΔ : d₀ ≤ (K : ℝ) * Δ := (div_le_iff₀ hΔ_pos).mp (Nat.le_ceil _)
  have hKΔ_le_2δ : (K : ℝ) * Δ ≤ 2 * δ :=
    hKΔ_lt.le.trans (hsum_lt.le.trans (min_le_left _ _))
  have hKΔ_le_thresh : (K : ℝ) * Δ ≤ hσ_thresh :=
    hKΔ_lt.le.trans (hsum_lt.le.trans (min_le_right _ _))
  let d : ℕ → ℝ := fun k ↦ (k : ℝ) * Δ
  let σ_hi : ℕ → ℝ := fun k ↦ 1 - (1 - η) * B' * d k ^ β
  let v : ℕ → ℝ := fun k ↦ u / σ_hi k
  have hk_mem : ∀ k < K, d k ∈ Set.Icc 0 (2 * δ) ∧ d k + Δ ∈ Set.Icc 0 (2 * δ) := by
    intro k hk
    have hk1 : ((k : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast hk
    have hdk1_le : d k + Δ ≤ (K : ℝ) * Δ := by
      dsimp [d]; rw [← add_one_mul]; exact mul_le_mul_of_nonneg_right hk1 hΔ_pos.le
    have hdk_nn : 0 ≤ d k := mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le
    exact ⟨⟨hdk_nn, (hdk1_le.trans hKΔ_le_2δ).trans' (by linarith)⟩,
      ⟨by linarith, hdk1_le.trans hKΔ_le_2δ⟩⟩
  have hthresh_pow : hσ_thresh ^ β = η / ((1 + η) * B') := by
    dsimp only [hσ_thresh]
    rw [← Real.rpow_mul (div_pos hη0 (mul_pos (by linarith) hB')).le,
      one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hσ_hi_bounds : ∀ k < K, 1 - η ≤ σ_hi k ∧ σ_hi k ≤ 1 ∧ u ≤ v k ∧ v k ≤ (1 + η₁) * u := by
    intro k hk
    have hdk := (hk_mem k hk).1
    have hdk_le : d k ≤ hσ_thresh := by
      have hk_le_K : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.le
      exact (mul_le_mul_of_nonneg_right hk_le_K hΔ_pos.le).trans hKΔ_le_thresh
    have hpow_le : d k ^ β ≤ hσ_thresh ^ β := Real.rpow_le_rpow hdk.1 hdk_le hβ0.le
    have hB_dk : (1 - η) * B' * d k ^ β ≤ η := by
      have h1 : (1 - η) * B' * d k ^ β ≤ (1 + η) * B' * d k ^ β :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB'.le)
          (Real.rpow_nonneg hdk.1 _)
      have h2 : (1 + η) * B' * d k ^ β ≤ (1 + η) * B' * (η / ((1 + η) * B')) :=
        mul_le_mul_of_nonneg_left (hpow_le.trans_eq hthresh_pow) (by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at h2
      exact h1.trans h2
    have h1η_pos : 0 < 1 - η := by linarith
    have hσ_lo : 1 - η ≤ σ_hi k := by dsimp [σ_hi]; linarith
    have hσ_pos : 0 < σ_hi k := lt_of_lt_of_le h1η_pos hσ_lo
    have hσ_le1 : σ_hi k ≤ 1 := by
      dsimp [σ_hi]; linarith [mul_nonneg hB_lo_pos.le (Real.rpow_nonneg hdk.1 β)]
    have hv_ub : v k ≤ (1 + η₁) * u := by
      dsimp [v, η₁]
      rw [div_le_iff₀ hσ_pos, show (1 + η / (1 - η)) * u * σ_hi k =
        u * (σ_hi k / (1 - η)) by field_simp [h1η_pos.ne']; ring]
      nlinarith [(one_le_div h1η_pos).mpr hσ_lo]
    exact ⟨hσ_lo, hσ_le1, (le_div_iff₀ hσ_pos).mpr (by nlinarith), hv_ub⟩
  have hcov : ∀ τ ∈ Set.Icc 0 d₀, ∃ k ∈ Finset.range K, τ ∈ Set.Icc (d k) (d k + Δ) := by
    intro τ ⟨hτ0, hτd⟩
    by_cases hτ_end : τ = (K : ℝ) * Δ
    · refine ⟨K - 1, Finset.mem_range.mpr (Nat.sub_lt hK_pos zero_lt_one), ?_, ?_⟩
      · dsimp [d]
        rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, hτ_end]
        nlinarith [hΔ_pos]
      · dsimp [d]
        rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        nlinarith [hτ_end]
    · have hτ_lt : τ < (K : ℝ) * Δ := lt_of_le_of_ne (hτd.trans hd₀_le_KΔ) hτ_end
      let k : ℕ := Nat.floor (τ / Δ)
      have hq_nn : 0 ≤ τ / Δ := div_nonneg hτ0 hΔ_pos.le
      have hk_lt : k < K :=
        by exact_mod_cast (Nat.floor_le hq_nn).trans_lt ((div_lt_iff₀ hΔ_pos).mpr hτ_lt)
      refine ⟨k, Finset.mem_range.mpr hk_lt, ?_, ?_⟩
      · dsimp [d, k]; exact (le_div_iff₀ hΔ_pos).mp (Nat.floor_le hq_nn)
      · dsimp [d, k]
        have hlt := (div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one (τ / Δ))
        linarith
  have hsub_ae :
      P.real {ω | u ≤ sSup ((X · ω) '' Set.Icc 0 d₀)} ≤
        ∑ k ∈ Finset.range K, P.real {ω | v k ≤ sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))} := by
    refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans
      (measureReal_biUnion_finset_le (Finset.range K)
        (fun k ↦ {ω | v k ≤ sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))}))
    filter_upwards [hY_cont] with ω hω (hu_le : u ≤ sSup ((X · ω) '' Set.Icc 0 d₀))
    by_contra hnot
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_exists, not_le] at hnot
    have hK_ne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK_pos⟩
    let M' : ℝ := (Finset.range K).sup' hK_ne
      (fun k ↦ max 0 (σ_hi k * sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))))
    have hM'_lt : M' < u := by
      refine (Finset.sup'_lt_iff hK_ne).mpr fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hσ_pos : 0 < σ_hi k := by linarith [(hσ_hi_bounds k hk).1]
      refine max_lt (by linarith) ?_
      have hmul := mul_lt_mul_of_pos_left (hnot k hk) hσ_pos
      rwa [show σ_hi k * v k = u by dsimp [v]; field_simp [hσ_pos.ne']] at hmul
    have hX_le : sSup ((X · ω) '' Set.Icc 0 d₀) ≤ M' := by
      refine csSup_le ((nonempty_Icc.mpr hd₀_pos.le).image _) ?_
      rintro _ ⟨τ, hτ, rfl⟩
      obtain ⟨k, hk_in, hτk⟩ := hcov τ hτ
      have hk := Finset.mem_range.mp hk_in
      have hdk := hk_mem k hk
      have hτ_mem : τ ∈ Set.Icc 0 (2 * δ) := ⟨hdk.1.1.trans hτk.1, hτk.2.trans hdk.2.2⟩
      have hle_M' : max 0 (σ_hi k * sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))) ≤ M' :=
        Finset.le_sup' (fun j ↦ max 0 (σ_hi j * sSup ((Y · ω) '' Set.Icc (d j) (d j + Δ)))) hk_in
      dsimp only
      rw [hX_eq τ hτ_mem ω]
      rcases le_or_gt (Y τ ω) 0 with hY_le0 | hY_pos
      · have hσ_nn : 0 ≤ σ τ := by
          have hσ_up := (hσ_decay τ hτ_mem).2
          have hτ_le : τ ≤ hσ_thresh := by
            have hk_le : d k + Δ ≤ (K : ℝ) * Δ := by
              have : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk
              dsimp [d]; rw [← add_one_mul]; exact mul_le_mul_of_nonneg_right this hΔ_pos.le
            exact (hτk.2.trans hk_le).trans hKΔ_le_thresh
          have hpow : τ ^ β ≤ hσ_thresh ^ β := Real.rpow_le_rpow hτ_mem.1 hτ_le hβ0.le
          have h1 : (1 + η) * B' * τ ^ β ≤ η := by
            have h2 := mul_le_mul_of_nonneg_left (hpow.trans_eq hthresh_pow)
              (by positivity : 0 ≤ (1 + η) * B')
            rwa [mul_div_cancel₀ _ (by positivity)] at h2
          linarith
        exact (mul_nonpos_of_nonneg_of_nonpos hσ_nn hY_le0).trans ((le_max_left _ _).trans hle_M')
      · have hσ_le : σ τ ≤ σ_hi k := by
          have hpow : d k ^ β ≤ τ ^ β := Real.rpow_le_rpow hdk.1.1 hτk.1 hβ0.le
          have hmul := mul_le_mul_of_nonneg_left hpow hB_lo_pos.le
          linarith [(hσ_decay τ hτ_mem).1]
        have hY_le : Y τ ω ≤ sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ)) :=
          le_csSup (isCompact_Icc.image_of_continuousOn
            (hω.mono (Icc_subset_Icc hdk.1.1 hdk.2.2))).bddAbove ⟨τ, hτk, rfl⟩
        have hσ_nn : 0 ≤ σ_hi k := by linarith [(hσ_hi_bounds k hk).1]
        calc σ τ * Y τ ω ≤ σ_hi k * Y τ ω := mul_le_mul_of_nonneg_right hσ_le hY_pos.le
          _ ≤ σ_hi k * sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ)) :=
              mul_le_mul_of_nonneg_left hY_le hσ_nn
          _ ≤ max 0 (σ_hi k * sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))) := le_max_right _ _
          _ ≤ M' := hle_M'
    linarith
  have hterm_le : ∀ k ∈ Finset.range K,
      P.real {ω | v k ≤ sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))} ≤
        ((1 + u⁻¹ ^ 2) * A_S * gaussianQ u) *
          (h_step * Real.exp (-C_lo * ((k : ℝ) * h_step) ^ β)) * u ^ (2 / α - 2 / β) := by
    intro k hk_in
    have hk := Finset.mem_range.mp hk_in
    have hdk := hk_mem k hk
    obtain ⟨hσ_lo_k, hσ_le1_k, hv_ge, hv_le⟩ := hσ_hi_bounds k hk
    have hslep := hup (d k) (d k + Δ) (v k) (Icc_subset_Icc hdk.1.1 hdk.2.2)
      (by dsimp [d, Δ]; ring) hv_ge hv_le
    have hQ := gaussianQ_div_sigma_inner_upper (B_lo := (1 - η) * B') hu1 hσ_lo_k hσ_le1_k hη0
      hη1.le hβ0 hdk.1.1 (le_of_eq (by dsimp [σ_hi]; ring))
    have hmul_step : u ^ (2 / β) * d k = (k : ℝ) * h_step := by
      calc u ^ (2 / β) * d k = (k : ℝ) * (S * (u ^ (2 / β) * u ^ (-(2 / α)))) := by
            dsimp [d, Δ]; ring
        _ = (k : ℝ) * h_step := by
            dsimp [h_step]; rw [← Real.rpow_add hu_pos, ← sub_eq_add_neg]
    have hcancel : h_step * u ^ (2 / α - 2 / β) = S := by
      dsimp [h_step]
      rw [mul_assoc, ← Real.rpow_add hu_pos,
        show (2 / β - 2 / α) + (2 / α - 2 / β) = 0 by ring, Real.rpow_zero, mul_one]
    have hprod_ge : 0 ≤ pickandsConstWindow α ((1 + 2 * η) ^ (1 / α) *
        (S * (1 + η₁) ^ (2 / α))) + ε_p := by
      have hp := one_le_pickandsConstWindow hα0 hα2
        (T := (1 + 2 * η) ^ (1 / α) * (S * (1 + η₁) ^ (2 / α))) (by positivity)
      linarith only [hp, hε_p]
    have h1 := hslep.trans (mul_le_mul_of_nonneg_left hQ hprod_ge)
    rw [hmul_step] at h1
    refine h1.trans_eq ?_
    have hS_eq :
        (pickandsConstWindow α ((1 + 2 * η) ^ (1 / α) * (S * (1 + η₁) ^ (2 / α))) + ε_p) =
          A_S * (h_step * u ^ (2 / α - 2 / β)) := by
      rw [hcancel]; dsimp [A_S]; field_simp [hS.ne']
    rw [hS_eq]
    dsimp [C_lo]
    ring_nf
  have hriem := inner_riemann_sum_upper_le hC_lo_pos hβ0 hstep_pos K
  have hpref_nn : 0 ≤ (1 + u⁻¹ ^ 2) * A_S * gaussianQ u := by
    have hA_nn : 0 ≤ A_S := by
      have hp := one_le_pickandsConstWindow hα0 hα2
        (T := (1 + 2 * η) ^ (1 / α) * (S * (1 + η₁) ^ (2 / α))) (by positivity)
      exact div_nonneg (by linarith only [hp, hε_p]) hS.le
    exact mul_nonneg (mul_nonneg (by positivity) hA_nn) (gaussianQ_nonneg u)
  calc P.real {ω | u ≤ sSup ((X · ω) '' Set.Icc 0 d₀)}
      ≤ ∑ k ∈ Finset.range K, P.real {ω | v k ≤ sSup ((Y · ω) '' Set.Icc (d k) (d k + Δ))} :=
          hsub_ae
    _ ≤ ∑ k ∈ Finset.range K,
          ((1 + u⁻¹ ^ 2) * A_S * gaussianQ u) *
            (h_step * Real.exp (-C_lo * ((k : ℝ) * h_step) ^ β)) * u ^ (2 / α - 2 / β) :=
          Finset.sum_le_sum hterm_le
    _ = ((1 + u⁻¹ ^ 2) * A_S * gaussianQ u * u ^ (2 / α - 2 / β)) *
          ∑ k ∈ Finset.range K, h_step * Real.exp (-C_lo * ((k : ℝ) * h_step) ^ β) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    _ ≤ ((1 + u⁻¹ ^ 2) * A_S * gaussianQ u * u ^ (2 / α - 2 / β)) *
          (Real.Gamma (1 / β + 1) / C_lo ^ (1 / β) + h_step) :=
          mul_le_mul_of_nonneg_left hriem (mul_nonneg hpref_nn (Real.rpow_nonneg hu_pos.le _))
    _ = (1 + u⁻¹ ^ 2) * A_S *
          (Real.Gamma (1 / β + 1) / C_lo ^ (1 / β) + S * u ^ (2 / β - 2 / α)) *
          u ^ (2 / α - 2 / β) * gaussianQ u := by
          dsimp [h_step]; ring

private lemma sSup_Icc_five_split {f : ℝ → ℝ} {a t₀ b lam δ' d₀ u : ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hat₀ : a < t₀ - lam * δ') (ht₀b : t₀ + lam * δ' < b)
    (hlam : 0 < lam) (hd₀0 : 0 < d₀) (hd₀δ : d₀ < δ')
    (h : u ≤ sSup (f '' Set.Icc a b)) :
    u ≤ sSup (f '' (Set.Icc a (t₀ - lam * δ') ∪ Set.Icc (t₀ + lam * δ') b)) ∨
    u ≤ sSup ((fun τ : ℝ ↦ f (t₀ + lam * τ)) '' Set.Icc d₀ δ') ∨
    u ≤ sSup ((fun τ : ℝ ↦ f (t₀ + lam * (-τ))) '' Set.Icc d₀ δ') ∨
    u ≤ sSup ((fun τ : ℝ ↦ f (t₀ + lam * τ)) '' Set.Icc 0 d₀) ∨
    u ≤ sSup ((fun τ : ℝ ↦ f (t₀ + lam * (-τ))) '' Set.Icc 0 d₀) := by
  have hδ'0 : 0 < δ' := hd₀0.trans hd₀δ
  have hab : a ≤ b := by nlinarith
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf
  have hut : u ≤ f t := h.trans (csSup_le ((nonempty_Icc.mpr hab).image _)
    fun _ ⟨s, hs, hs_eq⟩ ↦ hs_eq ▸ hmax hs)
  have hcont_t : ContinuousOn (fun τ : ℝ ↦ f (t₀ + lam * τ)) (Set.Icc (-δ') δ') := by
    refine hf.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn ?_
    intro τ hτ
    exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hcont_neg : ContinuousOn (fun τ : ℝ ↦ f (t₀ + lam * (-τ))) (Set.Icc 0 δ') :=
    hcont_t.comp continuous_neg.continuousOn fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  rcases le_or_gt t (t₀ - lam * δ') with h1 | h1
  · refine Or.inl (hut.trans (le_csSup ?_ ⟨t, Or.inl ⟨ht.1, h1⟩, rfl⟩))
    exact ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
      (hf.mono (union_subset (Icc_subset_Icc_right (by nlinarith))
        (Icc_subset_Icc_left (by nlinarith))))).bddAbove
  · rcases le_or_gt (t₀ + lam * δ') t with h2 | h2
    · refine Or.inl (hut.trans (le_csSup ?_ ⟨t, Or.inr ⟨h2, ht.2⟩, rfl⟩))
      exact ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
        (hf.mono (union_subset (Icc_subset_Icc_right (by nlinarith))
          (Icc_subset_Icc_left (by nlinarith))))).bddAbove
    · let τ : ℝ := (t - t₀) / lam
      have ht_eq : t₀ + lam * τ = t := by dsimp [τ]; rw [mul_div_cancel₀ _ hlam.ne']; ring
      have hτ_ge : -δ' ≤ τ := by
        dsimp [τ]; rw [le_div_iff₀ hlam]; linarith
      have hτ_le : τ ≤ δ' := by
        dsimp [τ]; rw [div_le_iff₀ hlam]; linarith
      rcases le_or_gt 0 τ with hτ0 | hτ0
      · rcases le_or_gt d₀ τ with hdτ | hdτ
        · refine Or.inr (Or.inl (hut.trans (ht_eq ▸ le_csSup ?_ ⟨τ, ⟨hdτ, hτ_le⟩, rfl⟩)))
          exact (isCompact_Icc.image_of_continuousOn
            (hcont_t.mono (Icc_subset_Icc (by linarith) le_rfl))).bddAbove
        · refine Or.inr (Or.inr (Or.inr (Or.inl (hut.trans
            (ht_eq ▸ le_csSup ?_ ⟨τ, ⟨hτ0, hdτ.le⟩, rfl⟩)))))
          exact (isCompact_Icc.image_of_continuousOn
            (hcont_t.mono (Icc_subset_Icc (by linarith) hd₀δ.le))).bddAbove
      · have ht_neg : t₀ + lam * (-(-τ)) = t := by rw [neg_neg]; exact ht_eq
        rcases le_or_gt d₀ (-τ) with hdτ | hdτ
        · refine Or.inr (Or.inr (Or.inl (hut.trans (ht_neg ▸ le_csSup ?_
            ⟨-τ, ⟨hdτ, by linarith⟩, rfl⟩))))
          exact (isCompact_Icc.image_of_continuousOn
            (hcont_neg.mono (Icc_subset_Icc hd₀0.le le_rfl))).bddAbove
        · refine Or.inr (Or.inr (Or.inr (Or.inr (hut.trans
            (ht_neg ▸ le_csSup ?_ ⟨-τ, ⟨by linarith, hdτ.le⟩, rfl⟩)))))
          exact (isCompact_Icc.image_of_continuousOn
            (hcont_neg.mono (Icc_subset_Icc le_rfl hd₀δ.le))).bddAbove

end UpperBoundHelpers

/-- **Asymptotic upper bound at an interior unit variance peak**: under the hypotheses of
Piterbarg's variance-peak theorem, for every `ε > 0`, eventually as `u → ∞`,
`P.real {ω | u ≤ sup_{[a, b]} X} ≤ (1 + ε) * pickandsConst α * (2 * Gamma (1 / β + 1)) *
(A ^ (1 / α) / B ^ (1 / β)) * u ^ (2 / α - 2 / β) * gaussianQ u`. -/
theorem piterbarg_peak_upper_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {a t₀ b α β A B G γ ε : ℝ}
    (hgp : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Set.Icc a b, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Set.Icc a b))
    (hat₀ : a < t₀) (ht₀b : t₀ < b)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαβ : α < β)
    (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hγ : 0 < γ)
    (hvar_peak : Var[X t₀; P] = 1)
    (hvar_lt : ∀ t ∈ Set.Icc a b, t ≠ t₀ → Var[X t; P] < 1)
    (hstd_asymp : Tendsto (fun t : ℝ ↦ (1 - √(Var[X t; P])) / |t - t₀| ^ β) (𝓝[≠] t₀) (𝓝 B))
    (hcorr_asymp : Tendsto
      (fun p : ℝ × ℝ ↦
        (1 - cov[X p.1, X p.2; P] / (√(Var[X p.1; P]) * √(Var[X p.2; P]))) / |p.1 - p.2| ^ α)
      ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 A))
    (hinc_holder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      Var[X t - X s; P] ≤ G * |t - s| ^ γ)
    (hε : 0 < ε) :
    let L_target : ℝ :=
      pickandsConst α * (2 * Real.Gamma (1 / β + 1)) * (A ^ (1 / α) / B ^ (1 / β))
    ∀ᶠ u : ℝ in atTop,
      P.real {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} ≤
        (1 + ε) * L_target * u ^ (2 / α - 2 / β) * gaussianQ u := by
  intro L_target
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hβ0 : 0 < β := hα0.trans hαβ
  have hpick_pos : 0 < pickandsConst α := zero_lt_pickandsConst hα0 hα2
  have hgam_pos : 0 < Real.Gamma (1 / β + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hL_pos : 0 < L_target := by dsimp [L_target]; positivity
  let lam : ℝ := A ^ (-(1 / α))
  let B' : ℝ := B * lam ^ β
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hA _
  have hB'_pos : 0 < B' := mul_pos hB (Real.rpow_pos_of_pos hlam_pos _)
  have hL_eq : L_target = 2 * pickandsConst α * (Real.Gamma (1 / β + 1) / B' ^ (1 / β)) :=
    piterbarg_peak_const_eq hα0 hαβ hA hB
  let φ_up : ℝ → ℝ := fun η ↦
    2 * ((1 + 2 * η) ^ (1 / α) * (1 + η / (1 - η)) ^ (2 / α) * pickandsConst α) *
      (Real.Gamma (1 / β + 1) / ((1 - η / 2) * (1 - η) * B') ^ (1 / β))
  have hφ_cont : ContinuousAt φ_up 0 := by
    refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) ?_
    · refine ((ContinuousAt.mul ?_ ?_).mul continuousAt_const)
      · exact (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
          (Or.inl (by norm_num))
      · have hrat : ContinuousAt (fun η : ℝ ↦ 1 + η / (1 - η)) 0 :=
          continuousAt_const.add (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
            (by norm_num))
        exact hrat.rpow_const (Or.inl (by norm_num))
    · refine continuousAt_const.div ?_ (by positivity)
      have hbase : ContinuousAt (fun η : ℝ ↦ (1 - η / 2) * (1 - η) * B') 0 :=
        ((continuousAt_const.sub (continuousAt_id.div_const 2)).mul
          (continuousAt_const.sub continuousAt_id)).mul continuousAt_const
      exact hbase.rpow_const (Or.inl (by simp [hB'_pos.ne']))
  have hφ_zero : φ_up 0 = L_target := by
    simp only [φ_up, mul_zero, add_zero, zero_div, sub_zero, Real.one_rpow, one_mul, hL_eq]
  have hφ_ev := hφ_cont.tendsto.eventually
    (gt_mem_nhds (by rw [hφ_zero]; nlinarith [hL_pos, hε] : φ_up 0 < (1 + ε / 4) * L_target))
  obtain ⟨δ_η, hδη, hη_ball⟩ := Metric.mem_nhds_iff.mp hφ_ev
  let η : ℝ := min (δ_η / 2) (1 / 4)
  have hη0 : 0 < η := lt_min (half_pos hδη) (by norm_num)
  have hη1 : η < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hφ_η : φ_up η < (1 + ε / 4) * L_target :=
    hη_ball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδη)))
  obtain ⟨δ', hδ'_pos, ha_lt, hb_lt, _, _, _,
      hYtilde_gp, hYtilde_mean, hYtilde_cont, hYtilde_var, hsigma_band, hX_eq, hsigma_decay,
      hYtilde_cov⟩ := local_variance_peak_normalization hgp hmean hcont hat₀ ht₀b hα0 hαβ
        hA hB hG hγ hvar_peak hstd_asymp hcorr_asymp hinc_holder hη0 hη1
  let Xtilde : ℝ → Ω → ℝ := fun τ ω ↦ X (t₀ + lam * τ) ω
  let sigma : ℝ → ℝ := fun τ ↦ √(Var[Xtilde τ; P])
  let Ytilde : ℝ → Ω → ℝ := fun τ ω ↦ (sigma τ)⁻¹ * Xtilde τ ω
  let Xl : ℝ → Ω → ℝ := fun τ ω ↦ Xtilde (-τ) ω
  let σl : ℝ → ℝ := fun τ ↦ sigma (-τ)
  let Yl : ℝ → Ω → ℝ := fun τ ω ↦ Ytilde (-τ) ω
  have hsub_r : Set.Icc 0 (2 * δ') ⊆ Set.Icc (-(2 * δ')) (2 * δ') :=
    Icc_subset_Icc_left (by linarith only [hδ'_pos])
  have hsub_l : ∀ τ ∈ Set.Icc 0 (2 * δ'), -τ ∈ Set.Icc (-(2 * δ')) (2 * δ') :=
    fun τ hτ ↦ ⟨by linarith only [hτ.2], by linarith only [hτ.1, hδ'_pos]⟩
  have hYl_gp : IsGaussianProcess Yl P := hYtilde_gp.comp_right Neg.neg
  have hYl_mean : ∀ τ ∈ Set.Icc 0 (2 * δ'), ∫ ω, Yl τ ω ∂P = 0 :=
    fun τ hτ ↦ hYtilde_mean (-τ) (hsub_l τ hτ)
  have hYl_cont : ∀ᵐ ω ∂P, ContinuousOn (Yl · ω) (Set.Icc 0 (2 * δ')) :=
    hYtilde_cont.mono fun _ hω ↦ hω.comp continuous_neg.continuousOn hsub_l
  have hYl_unit : ∀ τ ∈ Set.Icc 0 (2 * δ'), Var[Yl τ; P] = 1 :=
    fun τ hτ ↦ hYtilde_var (-τ) (hsub_l τ hτ)
  have hYl_ub : ∀ τ₁ ∈ Set.Icc 0 (2 * δ'), ∀ τ₂ ∈ Set.Icc 0 (2 * δ'),
      1 - cov[Yl τ₁, Yl τ₂; P] ≤ (1 + η) * |τ₁ - τ₂| ^ α := fun τ₁ hτ₁ τ₂ hτ₂ ↦ by
    simpa only [Yl, abs_neg, show (-τ₁) - (-τ₂) = -(τ₁ - τ₂) by ring] using
      (hYtilde_cov (-τ₁) (hsub_l τ₁ hτ₁) (-τ₂) (hsub_l τ₂ hτ₂)).2
  have hσl_band : ∀ τ ∈ Set.Icc 0 (2 * δ'), 1 / 2 ≤ σl τ ∧ σl τ ≤ 1 :=
    fun τ hτ ↦ hsigma_band (-τ) (hsub_l τ hτ)
  have hσl_decay : ∀ τ ∈ Set.Icc 0 (2 * δ'),
      (1 - η) * B' * τ ^ β ≤ 1 - σl τ ∧ 1 - σl τ ≤ (1 + η) * B' * τ ^ β := fun τ hτ ↦ by
    have h := hsigma_decay (-τ) (hsub_l τ hτ)
    rw [abs_neg, abs_of_nonneg hτ.1] at h
    exact h
  have hXl_eq : ∀ τ ∈ Set.Icc 0 (2 * δ'), ∀ ω, Xl τ ω = σl τ * Yl τ ω :=
    fun τ hτ ω ↦ hX_eq (-τ) (hsub_l τ hτ) ω
  have hYr_ub2 : ∀ τ₁ ∈ Set.Icc 0 (2 * δ'), ∀ τ₂ ∈ Set.Icc 0 (2 * δ'),
      1 - cov[Ytilde τ₁, Ytilde τ₂; P] ≤ 2 * |τ₁ - τ₂| ^ α := fun τ₁ hτ₁ τ₂ hτ₂ ↦ by
    have h1 := (hYtilde_cov τ₁ (hsub_r hτ₁) τ₂ (hsub_r hτ₂)).2
    have hnn : 0 ≤ |τ₁ - τ₂| ^ α := Real.rpow_nonneg (abs_nonneg _) _
    nlinarith only [h1, hnn, hη1]
  have hYl_ub2 : ∀ τ₁ ∈ Set.Icc 0 (2 * δ'), ∀ τ₂ ∈ Set.Icc 0 (2 * δ'),
      1 - cov[Yl τ₁, Yl τ₂; P] ≤ 2 * |τ₁ - τ₂| ^ α := fun τ₁ hτ₁ τ₂ hτ₂ ↦ by
    have h1 := hYl_ub τ₁ hτ₁ τ₂ hτ₂
    have hnn : 0 ≤ |τ₁ - τ₂| ^ α := Real.rpow_nonneg (abs_nonneg _) _
    nlinarith only [h1, hnn, hη1]
  let B_lo : ℝ := (1 - η) * B'
  have hB_lo_pos : 0 < B_lo := mul_pos (by linarith only [hη1]) hB'_pos
  obtain ⟨Cr, hCr_pos, hcol_r⟩ := piterbarg_collar_tail_bound hδ'_pos hα0 hαβ hB_lo_pos
    hYtilde_gp (fun τ hτ ↦ hYtilde_mean τ (hsub_r hτ))
    (hYtilde_cont.mono fun _ hω ↦ hω.mono hsub_r)
    (fun τ hτ ↦ hYtilde_var τ (hsub_r hτ)) hYr_ub2
    (fun τ hτ ↦ (hsigma_band τ (hsub_r hτ)).1)
    (fun τ hτ ↦ by simpa only [B_lo, B', lam, abs_of_nonneg hτ.1] using
      (hsigma_decay τ (hsub_r hτ)).1)
    (fun τ hτ ω ↦ hX_eq τ (hsub_r hτ) ω)
  obtain ⟨Cl, hCl_pos, hcol_l⟩ := piterbarg_collar_tail_bound hδ'_pos hα0 hαβ hB_lo_pos
    hYl_gp hYl_mean hYl_cont hYl_unit hYl_ub2 (fun τ hτ ↦ (hσl_band τ hτ).1)
    (fun τ hτ ↦ (hσl_decay τ hτ).1) hXl_eq
  have hcol_lim := (tendsto_integral_Ioi_exp_neg_mul_rpow_atTop hB_lo_pos hβ0).const_mul (Cr + Cl)
  rw [mul_zero] at hcol_lim
  obtain ⟨M, hM_pos, hM_col⟩ :
      ∃ M > 0, (Cr + Cl) * ∫ x in Set.Ioi (M / 2), Real.exp (-B_lo * x ^ β) ≤
        (ε / 4) * L_target := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hcol_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 4) * L_target)))
    have hM_le : M₀ ≤ max 2 (2 * M₀) / 2 := by linarith only [le_max_right (2 : ℝ) (2 * M₀)]
    exact ⟨max 2 (2 * M₀), by positivity, (hM₀ (max 2 (2 * M₀) / 2) hM_le).le⟩
  let η₁ : ℝ := η / (1 - η)
  let c_η : ℝ := (1 + 2 * η) ^ (1 / α) * (1 + η₁) ^ (2 / α)
  let C_lo : ℝ := (1 - η / 2) * (1 - η) * B'
  let I_η : ℝ := Real.Gamma (1 / β + 1) / C_lo ^ (1 / β)
  have h1η_pos : 0 < 1 - η := by linarith only [hη1]
  have h1η2_pos : 0 < 1 - η / 2 := by linarith only [hη1]
  have hη₁_nn : 0 ≤ η₁ := div_nonneg hη0.le h1η_pos.le
  have hc_η_pos : 0 < c_η := by
    have h1 : 0 < 1 + η₁ := by linarith only [hη₁_nn]
    exact mul_pos (Real.rpow_pos_of_pos (by linarith only [hη0]) _) (Real.rpow_pos_of_pos h1 _)
  have hC_lo_pos : 0 < C_lo := mul_pos (mul_pos h1η2_pos h1η_pos) hB'_pos
  have hI_η_pos : 0 < I_η := div_pos hgam_pos (Real.rpow_pos_of_pos hC_lo_pos _)
  have hφ_lim : 2 * (c_η * pickandsConst α) * I_η = φ_up η := rfl
  have hlim_pick := tendsto_pickandsConstWindow_mul_div hα0 hα2 hc_η_pos
  have hlim_prod := (hlim_pick.const_mul (2 * I_η)).congr fun _ ↦ rfl
  have htarget_lt : 2 * I_η * (c_η * pickandsConst α) < (1 + ε / 4) * L_target := by
    calc 2 * I_η * (c_η * pickandsConst α) = φ_up η := by rw [← hφ_lim]; ring
      _ < (1 + ε / 4) * L_target := hφ_η
  obtain ⟨S, hS_ge1, hS_lt⟩ :
      ∃ S ≥ (1 : ℝ), 2 * I_η * (pickandsConstWindow α (c_η * S) / S) < (1 + ε / 3) * L_target := by
    have hlt_tar : 2 * I_η * (c_η * pickandsConst α) < (1 + ε / 3) * L_target :=
      htarget_lt.trans (mul_lt_mul_of_pos_right (by linarith only [hε]) hL_pos)
    have hlt_ev := hlim_prod.eventually (gt_mem_nhds hlt_tar)
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hlt_ev
    exact ⟨max 1 S₀, le_max_left _ _, hS₀ _ (le_max_right _ _)⟩
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  let ε_p : ℝ := ((ε / 12) * L_target * S) / (2 * I_η)
  have hε_p_pos : 0 < ε_p := by positivity
  let A_S : ℝ := (pickandsConstWindow α (c_η * S) + ε_p) / S
  have hA_S_pos : 0 < A_S := by
    have hp := one_le_pickandsConstWindow hα0 hα2 (T := c_η * S) (mul_pos hc_η_pos hS_pos).le
    exact div_pos (by linarith only [hp, hε_p_pos]) hS_pos
  have hA_S_lt : 2 * A_S * I_η < (1 + ε / 2) * L_target := by
    have hid : 2 * A_S * I_η =
        2 * I_η * (pickandsConstWindow α (c_η * S) / S) + (ε / 12) * L_target := by
      dsimp [A_S, ε_p]; field_simp [hS_pos.ne', hI_η_pos.ne']
    calc 2 * A_S * I_η
        = 2 * I_η * (pickandsConstWindow α (c_η * S) / S) + (ε / 12) * L_target := hid
      _ < (1 + ε / 3) * L_target + (ε / 12) * L_target := by linarith only [hS_lt]
      _ < (1 + ε / 2) * L_target := by
          have hadd : (1 + ε / 3) * L_target + (ε / 12) * L_target =
              (1 + (ε / 3 + ε / 12)) * L_target := by ring
          rw [hadd]
          exact mul_lt_mul_of_pos_right (by linarith only [hε]) hL_pos
  have hinner_r := piterbarg_one_side_inner_upper hδ'_pos hα0 hα2 hαβ hB'_pos hη0 hη1 hM_pos
    hS_pos hε_p_pos hYtilde_gp (fun τ hτ ↦ hYtilde_mean τ (hsub_r hτ))
    (hYtilde_cont.mono fun _ hω ↦ hω.mono hsub_r)
    (fun τ hτ ↦ hYtilde_var τ (hsub_r hτ))
    (fun τ₁ hτ₁ τ₂ hτ₂ ↦ (hYtilde_cov τ₁ (hsub_r hτ₁) τ₂ (hsub_r hτ₂)).2)
    (fun τ hτ ↦ by simpa only [B', lam, abs_of_nonneg hτ.1] using hsigma_decay τ (hsub_r hτ))
    (fun τ hτ ω ↦ hX_eq τ (hsub_r hτ) ω)
  have hinner_l := piterbarg_one_side_inner_upper hδ'_pos hα0 hα2 hαβ hB'_pos hη0 hη1 hM_pos
    hS_pos hε_p_pos hYl_gp hYl_mean hYl_cont hYl_unit hYl_ub hσl_decay hXl_eq
  let δ_out : ℝ := lam * δ'
  have hδ_out_pos : 0 < δ_out := mul_pos hlam_pos hδ'_pos
  have ha_in_lt : a < t₀ - lam * δ' := by
    have hlt : a < t₀ - 2 * δ_out := by
      calc a < t₀ - A ^ (-(1 / α)) * (2 * δ') := ha_lt
        _ = t₀ - 2 * δ_out := by dsimp [δ_out, lam]; ring
    change a < t₀ - δ_out
    linarith only [hlt, hδ_out_pos]
  have hb_in_lt : t₀ + lam * δ' < b := by
    have hlt : t₀ + 2 * δ_out < b := by
      calc t₀ + 2 * δ_out = t₀ + A ^ (-(1 / α)) * (2 * δ') := by dsimp [δ_out, lam]; ring
        _ < b := hb_lt
    change t₀ + δ_out < b
    linarith only [hlt, hδ_out_pos]
  have ha_out : a ≤ t₀ - δ_out := ha_in_lt.le
  have hb_out : t₀ + δ_out ≤ b := hb_in_lt.le
  have hout := piterbarg_outside_peak_tail_negligible hgp hmean hcont hvar_lt
    hδ_out_pos ha_out hb_out (p := 2 / α - 2 / β)
  have hout_ev := hout.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 4) * L_target))
  have hM_lt_δ' : Tendsto (fun u : ℝ ↦ M * u ^ (-(2 / β))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (div_pos two_pos hβ0)).const_mul M
  have hgap_pos : 0 < 2 / α - 2 / β := sub_pos.mpr (div_lt_div_of_pos_left two_pos hα0 hαβ)
  have hstep_lim : Tendsto (fun u : ℝ ↦ S * u ^ (2 / β - 2 / α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop hgap_pos).congr fun u ↦ by rw [neg_sub]).const_mul S
  have hfac_lim : Tendsto
      (fun u : ℝ ↦ 2 * ((1 + u⁻¹ ^ 2) * A_S * (I_η + S * u ^ (2 / β - 2 / α))))
      atTop (𝓝 (2 * ((1 + 0 ^ 2) * A_S * (I_η + 0)))) :=
    tendsto_const_nhds.mul
      (((tendsto_const_nhds.add (tendsto_inv_atTop_zero.pow 2)).mul_const A_S).mul
        (tendsto_const_nhds.add hstep_lim))
  rw [zero_pow two_ne_zero, add_zero, add_zero] at hfac_lim
  have hfac_ev := hfac_lim.eventually (gt_mem_nhds
    (by
      calc 2 * (1 * A_S * I_η) = 2 * A_S * I_η := by ring
        _ < (1 + ε / 2) * L_target := hA_S_lt))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hout_ev, hcol_r M hM_pos, hcol_l M hM_pos,
    hinner_r, hinner_l, hM_lt_δ'.eventually (gt_mem_nhds hδ'_pos), hfac_ev] with
      u hu_pos hout_u hcr_u hcl_u hir_u hil_u hd₀_lt_δ' hfac_u
  have hden_pos : 0 < u ^ (2 / α - 2 / β) * gaussianQ u :=
    mul_pos (Real.rpow_pos_of_pos hu_pos _) (gaussianQ_pos u)
  have hout_le :
      P.real {ω | u ≤ sSup ((X · ω) '' (Set.Icc a (t₀ - δ_out) ∪ Set.Icc (t₀ + δ_out) b))} ≤
        (ε / 4) * L_target * u ^ (2 / α - 2 / β) * gaussianQ u := by
    have h1 := ((div_lt_iff₀ hden_pos).mp hout_u).le
    linarith only [h1]
  have hd₀_pos : 0 < M * u ^ (-(2 / β)) := mul_pos hM_pos (Real.rpow_pos_of_pos hu_pos _)
  have hunion_sub :
      {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} ≤ᵐ[P]
        {ω | u ≤ sSup ((X · ω) '' (Set.Icc a (t₀ - δ_out) ∪ Set.Icc (t₀ + δ_out) b))} ∪
        ({ω | u ≤ sSup ((Xtilde · ω) '' Set.Icc (M * u ^ (-(2 / β))) δ')} ∪
         ({ω | u ≤ sSup ((Xl · ω) '' Set.Icc (M * u ^ (-(2 / β))) δ')} ∪
          ({ω | u ≤ sSup ((Xtilde · ω) '' Set.Icc 0 (M * u ^ (-(2 / β))))} ∪
           {ω | u ≤ sSup ((Xl · ω) '' Set.Icc 0 (M * u ^ (-(2 / β))))}))) := by
    filter_upwards [hcont] with ω hω hu_le
    simpa only [Xtilde, Xl, δ_out, mem_union, mem_ofPred_eq] using
      sSup_Icc_five_split hω ha_in_lt hb_in_lt hlam_pos hd₀_pos hd₀_lt_δ' hu_le
  have hsum_prob :
      P.real {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} ≤
        P.real {ω | u ≤ sSup ((X · ω) '' (Set.Icc a (t₀ - δ_out) ∪ Set.Icc (t₀ + δ_out) b))} +
        (P.real {ω | u ≤ sSup ((Xtilde · ω) '' Set.Icc (M * u ^ (-(2 / β))) δ')} +
         P.real {ω | u ≤ sSup ((Xl · ω) '' Set.Icc (M * u ^ (-(2 / β))) δ')}) +
        (P.real {ω | u ≤ sSup ((Xtilde · ω) '' Set.Icc 0 (M * u ^ (-(2 / β))))} +
         P.real {ω | u ≤ sSup ((Xl · ω) '' Set.Icc 0 (M * u ^ (-(2 / β))))}) := by
    let S0 := {ω | u ≤ sSup ((X · ω) '' (Set.Icc a (t₀ - δ_out) ∪ Set.Icc (t₀ + δ_out) b))}
    let S1 := {ω | u ≤ sSup ((Xtilde · ω) '' Set.Icc (M * u ^ (-(2 / β))) δ')}
    let S2 := {ω | u ≤ sSup ((Xl · ω) '' Set.Icc (M * u ^ (-(2 / β))) δ')}
    let S3 := {ω | u ≤ sSup ((Xtilde · ω) '' Set.Icc 0 (M * u ^ (-(2 / β))))}
    let S4 := {ω | u ≤ sSup ((Xl · ω) '' Set.Icc 0 (M * u ^ (-(2 / β))))}
    have h1 : P.real {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} ≤
        P.real (S0 ∪ (S1 ∪ (S2 ∪ (S3 ∪ S4)))) :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hunion_sub)
    have h2 : P.real (S0 ∪ (S1 ∪ (S2 ∪ (S3 ∪ S4)))) ≤
        P.real S0 + (P.real S1 + (P.real S2 + (P.real S3 + P.real S4))) :=
      (measureReal_union_le S0 (S1 ∪ (S2 ∪ (S3 ∪ S4)))).trans (add_le_add le_rfl
        ((measureReal_union_le S1 (S2 ∪ (S3 ∪ S4))).trans (add_le_add le_rfl
          ((measureReal_union_le S2 (S3 ∪ S4)).trans (add_le_add le_rfl
            (measureReal_union_le S3 S4))))))
    change P.real {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} ≤
      P.real S0 + (P.real S1 + P.real S2) + (P.real S3 + P.real S4)
    linarith only [h1, h2]
  have hcol_both :
      P.real {ω | u ≤ sSup ((Xtilde · ω) '' Set.Icc (M * u ^ (-(2 / β))) δ')} +
        P.real {ω | u ≤ sSup ((Xl · ω) '' Set.Icc (M * u ^ (-(2 / β))) δ')} ≤
        (ε / 4) * L_target * u ^ (2 / α - 2 / β) * gaussianQ u := by
    have h1 : (Cr + Cl) * (∫ x in Set.Ioi (M / 2), Real.exp (-B_lo * x ^ β)) *
        u ^ (2 / α - 2 / β) * gaussianQ u ≤
        (ε / 4) * L_target * u ^ (2 / α - 2 / β) * gaussianQ u := by
      have hnn := mul_nonneg (Real.rpow_nonneg hu_pos.le (2 / α - 2 / β)) (gaussianQ_nonneg u)
      calc (Cr + Cl) * (∫ x in Set.Ioi (M / 2), Real.exp (-B_lo * x ^ β)) *
            u ^ (2 / α - 2 / β) * gaussianQ u
          = ((Cr + Cl) * ∫ x in Set.Ioi (M / 2), Real.exp (-B_lo * x ^ β)) *
              (u ^ (2 / α - 2 / β) * gaussianQ u) := by ring
        _ ≤ ((ε / 4) * L_target) * (u ^ (2 / α - 2 / β) * gaussianQ u) :=
              mul_le_mul_of_nonneg_right hM_col hnn
        _ = (ε / 4) * L_target * u ^ (2 / α - 2 / β) * gaussianQ u := by ring
    linarith only [hcr_u, hcl_u, h1]
  have hinner_both :
      P.real {ω | u ≤ sSup ((Xtilde · ω) '' Set.Icc 0 (M * u ^ (-(2 / β))))} +
        P.real {ω | u ≤ sSup ((Xl · ω) '' Set.Icc 0 (M * u ^ (-(2 / β))))} ≤
        (1 + ε / 2) * L_target * u ^ (2 / α - 2 / β) * gaussianQ u := by
    have hnn := mul_nonneg (Real.rpow_nonneg hu_pos.le (2 / α - 2 / β)) (gaussianQ_nonneg u)
    have h2 : 2 * ((1 + u⁻¹ ^ 2) * A_S * (I_η + S * u ^ (2 / β - 2 / α))) *
        u ^ (2 / α - 2 / β) * gaussianQ u ≤
        (1 + ε / 2) * L_target * u ^ (2 / α - 2 / β) * gaussianQ u := by
      calc 2 * ((1 + u⁻¹ ^ 2) * A_S * (I_η + S * u ^ (2 / β - 2 / α))) *
            u ^ (2 / α - 2 / β) * gaussianQ u
          = (2 * ((1 + u⁻¹ ^ 2) * A_S * (I_η + S * u ^ (2 / β - 2 / α)))) *
              (u ^ (2 / α - 2 / β) * gaussianQ u) := by ring
        _ ≤ ((1 + ε / 2) * L_target) * (u ^ (2 / α - 2 / β) * gaussianQ u) :=
              mul_le_mul_of_nonneg_right hfac_u.le hnn
        _ = (1 + ε / 2) * L_target * u ^ (2 / α - 2 / β) * gaussianQ u := by ring
    have hc_eq : (1 + 2 * η) ^ (1 / α) * (S * (1 + η / (1 - η)) ^ (2 / α)) = c_η * S := by
      dsimp [c_η, η₁]; ring
    have hir' : P.real {ω | u ≤ sSup ((Xtilde · ω) '' Set.Icc 0 (M * u ^ (-(2 / β))))} ≤
        (1 + u⁻¹ ^ 2) * A_S * (I_η + S * u ^ (2 / β - 2 / α)) *
          u ^ (2 / α - 2 / β) * gaussianQ u := by
      rw [hc_eq] at hir_u
      exact hir_u
    have hil' : P.real {ω | u ≤ sSup ((Xl · ω) '' Set.Icc 0 (M * u ^ (-(2 / β))))} ≤
        (1 + u⁻¹ ^ 2) * A_S * (I_η + S * u ^ (2 / β - 2 / α)) *
          u ^ (2 / α - 2 / β) * gaussianQ u := by
      rw [hc_eq] at hil_u
      exact hil_u
    linarith only [hir', hil', h2]
  linarith only [hsum_prob, hout_le, hcol_both, hinner_both]

end PaperLib.ProbabilityTheory

end
