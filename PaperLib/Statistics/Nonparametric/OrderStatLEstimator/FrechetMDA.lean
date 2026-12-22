/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.LogLogistic.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Cauchy.Affine

/-!
# Fréchet Maximum and Minimum Domains of Attraction and Fractional Moments

Reflection-based minimum domain of attraction `ProbabilityTheory.InMinDomainOfAttraction`,
block-minimum characterization of `InMinDomainOfAttraction μ (frechetMeasure β)`,
fractional-moment integrability from Fréchet maximum/minimum domain-of-attraction membership,
and concrete heavy-tail witnesses for the log-logistic and Cauchy families, all proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.InMinDomainOfAttraction`: reflection-based minimum domain of attraction
  `InMaxDomainOfAttraction (μ.map Neg.neg) ν`.

## Main results

* `ProbabilityTheory.inMinDomainOfAttraction_def`,
  `ProbabilityTheory.inMinDomainOfAttraction_iff`: unfolding and equivalence characterizations of
  `InMinDomainOfAttraction`.
* `ProbabilityTheory.inMinDomainOfAttraction_frechetMeasure_iff_min`: block-minimum characterization
  of `InMinDomainOfAttraction μ (frechetMeasure β)` for `0 < β`.
* `ProbabilityTheory.integrable_posPart_rpow_of_inMaxDomainOfAttraction_frechetMeasure`,
  `ProbabilityTheory.integrable_negPart_rpow_of_inMinDomainOfAttraction_frechetMeasure`:
  fractional-moment integrability of `(max x 0) ^ γ` (`0 < γ < α`) and `(max (-x) 0) ^ δ`
  (`0 < δ < α`) under Fréchet maximum and minimum domain-of-attraction membership.
* `ProbabilityTheory.inMaxDomainOfAttraction_logLogisticMeasure_frechetMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttraction_cauchyMeasure_frechetMeasure`,
  `ProbabilityTheory.inMinDomainOfAttraction_cauchyMeasure_frechetMeasure`: concrete Fréchet
  domain-of-attraction witnesses for the log-logistic and Cauchy laws.

## References

* S. I. Resnick, *Extreme Values, Regular Variation and Point Processes*, Springer-Verlag,
  New York, 1987, ISBN 978-0-387-75952-4, doi:10.1007/978-0-387-75953-1.
* H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed., Wiley, 2003,
  ISBN 978-0-471-38926-2, doi:10.1002/0471722162.
* Tommaso Lando, Mohammed Es-Salih Benjrada, *A new class of tests for convex-ordered families
  based on expected order statistics*, arXiv:2501.14075 (2025) (source licensed under CC BY
  4.0).

## Tags

extreme value theory, Fréchet domain of attraction, order statistics, fractional moments
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.Probability
open scoped Asymptotics ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Minimum Domain of Attraction and Reflection Bridges -/

section MinDomainOfAttraction

/-- Membership of a Borel measure `μ` on `ℝ` in the minimum domain of attraction of `ν`, defined
by reflection as `InMaxDomainOfAttraction (μ.map Neg.neg) ν`. -/
@[expose] def InMinDomainOfAttraction (μ ν : Measure ℝ) : Prop :=
  InMaxDomainOfAttraction (μ.map Neg.neg) ν

/-- Definitional unfolding of `InMinDomainOfAttraction`. -/
lemma inMinDomainOfAttraction_def (μ ν : Measure ℝ) :
    InMinDomainOfAttraction μ ν = InMaxDomainOfAttraction (μ.map Neg.neg) ν := rfl

/-- Characterization of `InMinDomainOfAttraction` via reflection to `InMaxDomainOfAttraction`. -/
@[simp, grind =]
lemma inMinDomainOfAttraction_iff {μ ν : Measure ℝ} :
    InMinDomainOfAttraction μ ν ↔ InMaxDomainOfAttraction (μ.map Neg.neg) ν := Iff.rfl

end MinDomainOfAttraction

/-! ### 2. Block-Minimum Characterization for Fréchet Laws -/

section BlockMinimumCharacterization

private lemma measurable_sup'_univ (n : ℕ) :
    Measurable (fun w : Fin (n + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty w) := by
  simp_rw [Finset.sup'_univ_eq_ciSup]
  exact Measurable.iSup fun i ↦ measurable_pi_apply i

private lemma sup'_univ_neg_eq_neg_orderStatistic_zero (n : ℕ) (v : Fin (n + 1) → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -v i) = -TauCeti.orderStatistic 0 v := by
  rw [TauCeti.orderStatistic_zero]
  refine le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ neg_le_neg (Finset.inf'_le _ (Finset.mem_univ i))) ?_
  rw [neg_le, Finset.le_inf'_iff]
  intro i _
  exact neg_le.mp (Finset.le_sup' (fun j ↦ -v j) (Finset.mem_univ i))

private lemma map_neg_orderStatistic_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (fun v ↦ -TauCeti.orderStatistic 0 v) =
      (Measure.pi fun _ : Fin (n + 1) ↦ μ.map Neg.neg).map
        (fun w ↦ Finset.univ.sup' Finset.univ_nonempty w) := by
  have hmeas_neg_pi : Measurable (fun v : Fin (n + 1) → ℝ ↦ fun i ↦ -v i) :=
    Measurable.of_eval fun i ↦ measurable_neg.comp (measurable_pi_apply i)
  have hpi_neg : Measure.pi (fun _ : Fin (n + 1) ↦ μ.map Neg.neg) =
      (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (fun v i ↦ -v i) := by
    rw [Measure.pi_map_pi fun _ ↦ measurable_neg.aemeasurable]
  rw [hpi_neg, Measure.map_map (measurable_sup'_univ n) hmeas_neg_pi]
  congr 1
  ext v
  exact (sup'_univ_neg_eq_neg_orderStatistic_zero n v).symm

private lemma cdf_map_orderStatistic_zero_neg_scale (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    cdf ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map
      (fun v ↦ (-a)⁻¹ * (TauCeti.orderStatistic 0 v - (-b)))) x =
      cdf (μ.map Neg.neg) (b + a * x) ^ (n + 1) := by
  have hfun : (fun v : Fin (n + 1) → ℝ ↦ (-a)⁻¹ * (TauCeti.orderStatistic 0 v - (-b))) =
      (fun z : ℝ ↦ (z - b) / a) ∘ (fun v : Fin (n + 1) → ℝ ↦ -TauCeti.orderStatistic 0 v) := by
    ext v
    simp only [Function.comp_apply]
    field_simp [ha.ne']
    ring
  have hmeas_neg : Measurable (fun v : Fin (n + 1) → ℝ ↦ -TauCeti.orderStatistic 0 v) :=
    (TauCeti.measurable_orderStatistic 0).neg
  rw [hfun, ← Measure.map_map (by fun_prop : Measurable fun z : ℝ ↦ (z - b) / a) hmeas_neg,
    map_neg_orderStatistic_zero μ n, cdf_map_sub_div_of_pos _ ha b x]
  exact (cdf_max_iid
    (iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ μ.map Neg.neg) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ.map Neg.neg) i).hasLaw)
    (b + a * x)).trans (by simp)

private lemma cdf_frechetMeasure_neg {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    cdf ((frechetMeasure β).map Neg.neg) y = 1 - cdf (frechetMeasure β) (-y) := by
  let _ : IsProbabilityMeasure (frechetMeasure β) := isProbabilityMeasure_frechetMeasure hβ
  exact Measure.cdf_neg_of_measure_singleton_eq_zero ((Measure.continuousAt_cdf_iff _ _).mp
    (continuous_cdf_frechetMeasure hβ).continuousAt)

private lemma not_isMaxStable_frechet_neg {β : ℝ} (hβ : 0 < β) :
    ¬ IsMaxStable ((frechetMeasure β).map Neg.neg) := by
  let _ : IsProbabilityMeasure (frechetMeasure β) := isProbabilityMeasure_frechetMeasure hβ
  intro hms
  obtain ⟨_, hpow⟩ := isMaxStable_iff.mp hms
  obtain ⟨a, ha, b, hb⟩ := hpow 2 two_pos
  -- Step 1: Rule out nonzero shift `b ≠ 0` by comparing values at `0` and `-b / (2 * a)`.
  have hb0 : b = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := hb 0
      simp only [cdf_frechetMeasure_neg hβ, neg_zero, cdf_frechetMeasure hβ,
        lt_irrefl, ↓reduceIte, sub_zero, mul_zero, add_zero] at h0
      have hpos : 0 < -b := neg_pos.mpr hlt
      rw [ite_eq_left hpos] at h0
      have hp := Real.exp_pos (-((-b) ^ (-β)))
      have hl1 : Real.exp (-((-b) ^ (-β))) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos hpos _))
      nlinarith
    · have h0 := hb (-b / (2 * a))
      have hneg : -b / (2 * a) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hgt) (by positivity)
      have hpos : 0 < b + a * (-b / (2 * a)) := by field_simp [ha.ne']; linarith
      simp only [cdf_frechetMeasure_neg hβ, cdf_frechetMeasure hβ,
        ite_eq_right (not_lt.mpr (neg_nonpos.mpr hpos.le)),
        sub_zero, one_pow, ite_eq_left (neg_pos.mpr hneg)] at h0
      linarith [Real.exp_pos (-((-(-b / (2 * a))) ^ (-β)))]
  -- Step 2: Evaluate the max-stability identity at `x = -(t ^ (-β⁻¹))` for `t > 0`.
  have hpow2 : ∀ t > 0, (1 - Real.exp (-(a ^ (-β) * t))) ^ 2 = 1 - Real.exp (-t) := fun t ht ↦ by
    have hx_pos : 0 < t ^ (-β⁻¹) := Real.rpow_pos_of_pos ht _
    have h1 := hb (-(t ^ (-β⁻¹)))
    rw [hb0, zero_add, cdf_frechetMeasure_neg hβ, cdf_frechetMeasure_neg hβ, mul_neg, neg_neg,
      neg_neg, cdf_frechetMeasure hβ, cdf_frechetMeasure hβ, ite_eq_left (mul_pos ha hx_pos),
      ite_eq_left hx_pos, Real.mul_rpow ha.le hx_pos.le, ← Real.rpow_mul ht.le,
      show -β⁻¹ * -β = 1 by field_simp [hβ.ne'], Real.rpow_one] at h1
    exact h1
  -- Step 3: Contrast `t → 0+` asymptotics (`O(t)` vs `1`).
  have h1m : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 := by
      simpa using ((Real.hasDerivAt_exp (-0 : ℝ)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).const_sub 1
    exact (show Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) (𝓝[≠] 0) (𝓝 1) by
      simpa [smul_eq_mul, inv_mul_eq_div] using hd.tendsto_slope_zero).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hrat_lhs : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-(a ^ (-β) * t))) ^ 2 / t)
      (𝓝[>] 0) (𝓝 0) := by
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (1 - Real.exp (-(a ^ (-β) * t))) ^ 2 / t ∧
        (1 - Real.exp (-(a ^ (-β) * t))) ^ 2 / t ≤ (a ^ (-β)) ^ 2 * t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h1 : 1 - Real.exp (-(a ^ (-β) * t)) ≤ a ^ (-β) * t := by
        linarith [Real.add_one_le_exp (-(a ^ (-β) * t))]
      have h2 : 0 ≤ 1 - Real.exp (-(a ^ (-β) * t)) := sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.rpow_pos_of_pos ha _).le ht.le)))
      refine ⟨div_nonneg (sq_nonneg _) ht.le, (div_le_iff₀ ht).mpr ?_⟩
      calc (1 - Real.exp (-(a ^ (-β) * t))) ^ 2 ≤ (a ^ (-β) * t) ^ 2 := by nlinarith
        _ = (a ^ (-β)) ^ 2 * t * t := by ring
    exact squeeze_zero' (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)
      (by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) :
        Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0)).const_mul ((a ^ (-β)) ^ 2))
  have hcongr : (fun t : ℝ ↦ (1 - Real.exp (-(a ^ (-β) * t))) ^ 2 / t) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ (1 - Real.exp (-t)) / t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hpow2 t ht]
  exact zero_ne_one (tendsto_nhds_unique (hrat_lhs.congr' hcongr) h1m)

private lemma not_samePosAffineType_frechet_neg {β : ℝ} (hβ : 0 < β) :
    ¬ SamePosAffineType (frechetMeasure β) ((frechetMeasure β).map Neg.neg) := by
  let _ : IsProbabilityMeasure (frechetMeasure β) := isProbabilityMeasure_frechetMeasure hβ
  intro htype
  obtain ⟨a, ha, b, heq⟩ := samePosAffineType_iff.mp htype
  have hcdf : cdf ((frechetMeasure β).map Neg.neg) (max 0 (b + a)) =
      cdf (frechetMeasure β) ((max 0 (b + a) - b) / a) := by
    rw [← heq, cdf_map_affine_of_pos ha]
  have h1 : cdf ((frechetMeasure β).map Neg.neg) (max 0 (b + a)) = 1 := by
    rw [cdf_frechetMeasure_neg hβ, cdf_frechetMeasure hβ,
      ite_eq_right (not_lt.mpr (neg_nonpos.mpr (le_max_left 0 (b + a)))), sub_zero]
  have h2 : cdf (frechetMeasure β) ((max 0 (b + a) - b) / a) < 1 := by
    rw [cdf_frechetMeasure hβ]
    split_ifs with hp
    · exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos hp _))
    · exact zero_lt_one
  linarith

private lemma tendsto_pow_pred_of_tendsto_pow_succ {p : ℕ → ℝ} {l : ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (hl0 : 0 ≤ l)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k ↦ p k ^ (φ k + 2)) atTop (𝓝 l)) :
    Tendsto (fun k ↦ p k ^ (φ k + 1)) atTop (𝓝 l) := by
  rcases eq_or_lt_of_le hl0 with rfl | hpos
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hε2 : 0 < min (ε ^ 2) 1 := lt_min (sq_pos_of_pos hε) zero_lt_one
    filter_upwards [hlim.eventually (Iio_mem_nhds hε2)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (hp0 k) _)]
    have hpow_le : (p k ^ (φ k + 1)) ^ 2 ≤ p k ^ (φ k + 2) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (hp0 k) (hp1 k) (by omega)
    have hlt_sq := hpow_le.trans_lt (hk.trans_le (min_le_left _ _))
    nlinarith [pow_nonneg (hp0 k) (φ k + 1)]
  · have hrat : Tendsto (fun k : ℕ ↦ ((φ k + 1 : ℕ) : ℝ) / ((φ k + 2 : ℕ) : ℝ))
        atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 - (((φ k + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
          ((tendsto_add_atTop_nat 2).comp hφ.tendsto_atTop)))
      rw [sub_zero] at h0
      exact h0.congr fun k ↦ by
        have hne : ((φ k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne]
        ring
    have hpow := (ContinuousAt.rpow continuousAt_fst continuousAt_snd
      (Or.inl hpos.ne')).tendsto.comp (hlim.prodMk_nhds hrat)
    rw [Real.rpow_one] at hpow
    refine hpow.congr' ((hlim.eventually (Ioi_mem_nhds hpos)).mono fun k _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_natCast _ (φ k + 2), ← Real.rpow_mul (hp0 k),
      mul_div_cancel₀ _ (by positivity : ((φ k + 2 : ℕ) : ℝ) ≠ 0), Real.rpow_natCast]

private lemma eventually_neg_of_tendsto_blockMin_frechetMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {β : ℝ} (hβ : 0 < β) {c d : ℕ → ℝ} (hc_ne : ∀ n, c n ≠ 0)
    (hlim : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      cdf ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map
        (fun v ↦ (c n)⁻¹ * (TauCeti.orderStatistic 0 v - d n))) x)
      atTop (𝓝 (cdf (frechetMeasure β) x))) :
    ∀ᶠ n in atTop, c n < 0 := by
  let _ : IsProbabilityMeasure (frechetMeasure β) := isProbabilityMeasure_frechetMeasure hβ
  have hnd_f : IsNonDegenerateLaw (frechetMeasure β) := isNonDegenerateLaw_frechetMeasure hβ
  have hnd_neg : IsNonDegenerateLaw ((frechetMeasure β).map Neg.neg) :=
    isNonDegenerateLaw_iff_exists_cdf_mem_Ioo.mpr ⟨-1, by
      rw [cdf_frechetMeasure_neg hβ, neg_neg, cdf_frechetMeasure hβ,
        ite_eq_left zero_lt_one, Real.one_rpow]
      exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)), sub_lt_self 1 (Real.exp_pos _)⟩⟩
  let M : ℕ → Measure ℝ := fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ.map Neg.neg).map
    (fun w ↦ Finset.univ.sup' Finset.univ_nonempty w)
  have hM_prob (n : ℕ) : IsProbabilityMeasure (M n) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sup'_univ n).aemeasurable).mpr inferInstance
  have hM_map_neg (n : ℕ) (r s : ℝ) :
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map
        (fun v ↦ r⁻¹ * (TauCeti.orderStatistic 0 v - s))).map Neg.neg =
        (M n).map (fun z ↦ (z - (-s)) / r) := by
    have hfun : Neg.neg ∘ (fun v : Fin (n + 1) → ℝ ↦
          r⁻¹ * (TauCeti.orderStatistic 0 v - s)) =
        (fun z : ℝ ↦ (z - (-s)) / r) ∘ (fun v : Fin (n + 1) → ℝ ↦ -TauCeti.orderStatistic 0 v) := by
      ext v
      simp only [Function.comp_apply]
      rw [div_eq_inv_mul]
      ring
    have hmeas_neg : Measurable (fun v : Fin (n + 1) → ℝ ↦ -TauCeti.orderStatistic 0 v) :=
      (TauCeti.measurable_orderStatistic 0).neg
    rw [Measure.map_map measurable_neg
      (((TauCeti.measurable_orderStatistic 0).sub_const s).const_mul r⁻¹), hfun,
      ← Measure.map_map (by fun_prop : Measurable fun z : ℝ ↦ (z - (-s)) / r) hmeas_neg]
    dsimp [M]
    rw [map_neg_orderStatistic_zero μ n]
  -- Step 1: Obtain weak convergence of reflected block minima to `(frechetMeasure β).neg`.
  have hweak_all : Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ ↦
      (⟨(Measure.pi fun _ : Fin (n + 1) ↦ μ).map
        (fun v ↦ (c n)⁻¹ * (TauCeti.orderStatistic 0 v - d n)),
        (Measure.isProbabilityMeasure_map_iff
          (((TauCeti.measurable_orderStatistic 0).sub_const _).const_mul _).aemeasurable).mpr
          inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (𝓝 (⟨frechetMeasure β, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
    (ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf (l := atTop)
      (μ := (⟨frechetMeasure β, inferInstance⟩ : ProbabilityMeasure ℝ))).mpr fun x _ ↦ hlim x
  have hweak_neg : Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ ↦
      (⟨(M n).map (fun z ↦ (z - (-d n)) / c n),
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr (hM_prob n)⟩ :
        ProbabilityMeasure ℝ))
      atTop (𝓝 (⟨(frechetMeasure β).map Neg.neg, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
    ((ProbabilityMeasure.continuous_map (f := (Neg.neg : ℝ → ℝ)) continuous_neg).tendsto
      ⟨frechetMeasure β, inferInstance⟩ |>.comp hweak_all).congr fun n ↦
      Subtype.ext (hM_map_neg n (c n) (d n))
  -- Step 2: Rule out `∀ᶠ n, 0 < c n` since `(frechetMeasure β).map Neg.neg` is not max-stable.
  have hnot_all_pos : ¬ ∀ᶠ n in atTop, 0 < c n := by
    intro hall
    let a : ℕ → ℝ := fun n ↦ if 0 < c (n - 1) then c (n - 1) else 1
    let b : ℕ → ℝ := fun n ↦ -d (n - 1)
    have ha_pos : ∀ n ≥ 1, 0 < a n := fun n _ ↦ by
      dsimp [a]
      split_ifs with h
      · exact h
      · exact zero_lt_one
    have hdoa : InMaxDomainOfAttraction (μ.map Neg.neg) ((frechetMeasure β).map Neg.neg) := by
      rw [inMaxDomainOfAttraction_iff]
      refine ⟨a, b, (inMaxDomainOfAttractionAlong_iff_tendsto_blockMax ha_pos).mpr
        (hweak_neg.congr' (hall.mono fun n hn ↦ Subtype.ext ?_))⟩
      have han : a (n + 1) = c n := by dsimp [a]; simp [hn]
      change (M n).map (fun z ↦ (z - (-d n)) / c n) = _
      dsimp [M]
      rw [Measure.map_map (by fun_prop) (measurable_sup'_univ n), han]
      rfl
    exact not_isMaxStable_frechet_neg hβ
      ((isMaxStable_iff_exists_inMaxDomainOfAttraction (ν := (frechetMeasure β).map Neg.neg)).mpr
        ⟨μ.map Neg.neg, hdoa⟩)
  -- Step 3: Rule out sign oscillation via convergence of types.
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hpos_freq : ∃ᶠ n in atTop, 0 < c n :=
    hnot.mono fun n hn ↦ lt_of_le_of_ne (not_lt.mp hn) (hc_ne n).symm
  have hneg_freq : ∃ᶠ n in atTop, c n < 0 := by
    by_contra hnot_neg
    rw [Filter.not_frequently] at hnot_neg
    exact hnot_all_pos (hnot_neg.mono fun n hn ↦ lt_of_le_of_ne (not_lt.mp hn) (hc_ne n).symm)
  have htrans_freq : ∃ᶠ n in atTop, 0 < c n ∧ c (n + 1) < 0 := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n₀, hn₀_ge, hn₀_pos⟩ := Filter.frequently_atTop.mp hpos_freq N
    obtain ⟨n₁, _, hn₁_neg⟩ := Filter.frequently_atTop.mp hneg_freq (n₀ + 1)
    classical
    have hex : ∃ m : ℕ, n₀ < m ∧ c m < 0 := ⟨n₁, by omega, hn₁_neg⟩
    let m := Nat.find hex
    have hm_spec : n₀ < m ∧ c m < 0 := Nat.find_spec hex
    have hm_pos : 0 < c (m - 1) := by
      have hnot_lt : ¬ c (m - 1) < 0 := by
        rcases eq_or_lt_of_le (show n₀ ≤ m - 1 by omega) with heq | hgt
        · rw [← heq]; exact hn₀_pos.not_gt
        · intro hlt; exact Nat.find_min hex (by omega) ⟨hgt, hlt⟩
      exact lt_of_le_of_ne (not_lt.mp hnot_lt) (hc_ne (m - 1)).symm
    exact ⟨m - 1, by omega, hm_pos,
      by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact hm_spec.2⟩
  obtain ⟨φ, hφ_mono, hφ_spec⟩ := Filter.extraction_of_frequently_atTop htrans_freq
  let νP : ProbabilityMeasure ℝ := ⟨frechetMeasure β, inferInstance⟩
  let ν'P : ProbabilityMeasure ℝ := ⟨(frechetMeasure β).map Neg.neg, inferInstance⟩
  have _ : IsNonDegenerateLaw νP.toMeasure := hnd_f
  have _ : IsNonDegenerateLaw ν'P.toMeasure := hnd_neg
  have hlim1 : Tendsto (β := ProbabilityMeasure ℝ) (fun k : ℕ ↦
      (⟨(M (φ k)).map (fun z ↦ (z - (-d (φ k))) / c (φ k)),
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr (hM_prob (φ k))⟩ :
        ProbabilityMeasure ℝ)) atTop (𝓝 ν'P) := hweak_neg.comp hφ_mono.tendsto_atTop
  have hlim2 : Tendsto (β := ProbabilityMeasure ℝ) (fun k : ℕ ↦
      (⟨(M (φ k)).map (fun z ↦ (z - (-d (φ k + 1))) / (-c (φ k + 1))),
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr (hM_prob (φ k))⟩ :
        ProbabilityMeasure ℝ)) atTop (𝓝 νP) := by
    refine (ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf (l := atTop)
      (μ := νP)).mpr fun x _ ↦ ?_
    have hM_cdf (n : ℕ) (y : ℝ) : cdf (M n) y = cdf (μ.map Neg.neg) y ^ (n + 1) :=
      (cdf_max_iid
        (iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ μ.map Neg.neg) (X := fun _ ↦ id)
          fun _ ↦ aemeasurable_id)
        (fun i ↦ (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ.map Neg.neg) i).hasLaw)
        y).trans (by simp)
    have hlim_succ : Tendsto (fun k ↦ cdf (μ.map Neg.neg)
        (-d (φ k + 1) + (-c (φ k + 1)) * x) ^ (φ k + 2))
        atTop (𝓝 (cdf (frechetMeasure β) x)) :=
      ((hlim x).comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)).congr fun k ↦ by
        simpa only [Function.comp_apply, neg_neg] using
          cdf_map_orderStatistic_zero_neg_scale μ (φ k + 1) (neg_pos.mpr (hφ_spec k).2)
            (-d (φ k + 1)) x
    have hgoal := tendsto_pow_pred_of_tendsto_pow_succ
      (fun _ ↦ cdf_nonneg _ _) (fun _ ↦ cdf_le_one _ _) (cdf_nonneg _ _) hφ_mono hlim_succ
    exact hgoal.congr fun k ↦ by
      change cdf (μ.map Neg.neg) (-d (φ k + 1) + (-c (φ k + 1)) * x) ^ (φ k + 1) =
        cdf ((M (φ k)).map (fun z ↦ (z - (-d (φ k + 1))) / (-c (φ k + 1)))) x
      rw [cdf_map_sub_div_of_pos _ (neg_pos.mpr (hφ_spec k).2), hM_cdf]
  obtain ⟨⟨p1, p2⟩, ⟨hp1, _, _, heq⟩, _⟩ := existsUnique_tendsto_ratio_of_tendsto_map_sub_div
    (μ := fun k ↦ M (φ k)) (ν := νP) (ν' := ν'P)
    (fun k ↦ neg_pos.mpr (hφ_spec k).2) (fun k ↦ (hφ_spec k).1) hlim2 hlim1
  change (frechetMeasure β).map Neg.neg = (frechetMeasure β).map (fun y ↦ (y - p2) / p1) at heq
  exact not_samePosAffineType_frechet_neg hβ (samePosAffineType_iff.mpr
    ⟨p1⁻¹, inv_pos.mpr hp1, -p2 / p1, by rw [heq]; congr 1; ext y; field_simp [hp1.ne']; ring⟩)

/-- Block-minimum characterization of `InMinDomainOfAttraction μ (frechetMeasure β)` for `0 < β`:
`μ` lies in the minimum domain of attraction of `frechetMeasure β` if and only if there exist
sequences `c, d : ℕ → ℝ` with `∀ n, c n ≠ 0` such that the normalized block minima
`(c n)⁻¹ * (orderStatistic 0 v - d n)` converge in CDF everywhere to `frechetMeasure β`. -/
theorem inMinDomainOfAttraction_frechetMeasure_iff_min (μ : Measure ℝ) [hμ : IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 < β) :
    InMinDomainOfAttraction μ (frechetMeasure β) ↔
      ∃ c d : ℕ → ℝ, (∀ n, c n ≠ 0) ∧ ∀ x : ℝ,
        Tendsto (fun n : ℕ ↦
          cdf ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map
            (fun v ↦ (c n)⁻¹ * (TauCeti.orderStatistic 0 v - d n))) x)
          atTop (𝓝 (cdf (frechetMeasure β) x)) := by
  let _ : IsProbabilityMeasure (frechetMeasure β) := isProbabilityMeasure_frechetMeasure hβ
  constructor
  -- Step 1: Reflect positive max-domain-of-attraction normalizers `(a, b)` into `(-a, -b)`.
  · intro hmin
    obtain ⟨a, b, hdoa⟩ := inMaxDomainOfAttraction_iff.mp (inMinDomainOfAttraction_iff.mp hmin)
    obtain ⟨_, _, ha_pos, hlim⟩ := inMaxDomainOfAttractionAlong_iff.mp hdoa
    refine ⟨fun n ↦ -a (n + 1), fun n ↦ -b (n + 1),
      fun n ↦ neg_ne_zero.mpr (ha_pos (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).ne', fun x ↦ ?_⟩
    exact ((hlim x (continuous_cdf_frechetMeasure hβ).continuousAt).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦
        (cdf_map_orderStatistic_zero_neg_scale μ n (ha_pos (n + 1) (by omega)) (b (n + 1)) x).symm
  -- Step 2: Any convergent normalizer `c n` is eventually negative, yielding reflected attraction.
  · rintro ⟨c, d, hc_ne, hlim⟩
    have hev_neg := eventually_neg_of_tendsto_blockMin_frechetMeasure hβ hc_ne hlim
    rw [inMinDomainOfAttraction_iff, inMaxDomainOfAttraction_iff]
    let a : ℕ → ℝ := fun n ↦ if 0 < -c (n - 1) then -c (n - 1) else 1
    let b : ℕ → ℝ := fun n ↦ -d (n - 1)
    refine ⟨a, b, inMaxDomainOfAttractionAlong_iff.mpr ⟨inferInstance, inferInstance,
      fun n _ ↦ by dsimp [a]; split_ifs with h <;> first | exact h | exact zero_lt_one,
      fun x _ ↦ ?_⟩⟩
    rw [← tendsto_add_atTop_iff_nat 1]
    refine (hlim x).congr' (hev_neg.mono fun n hn ↦ ?_)
    have hpos : 0 < -c n := neg_pos.mpr hn
    have han : a (n + 1) = -c n := by
      change (if 0 < -c (n + 1 - 1) then -c (n + 1 - 1) else 1) = -c n
      rw [Nat.add_sub_cancel, ite_eq_left hpos]
    dsimp only
    rw [han, show b (n + 1) = -d n from rfl,
      ← cdf_map_orderStatistic_zero_neg_scale μ n hpos (-d n) x, neg_neg, neg_neg]

end BlockMinimumCharacterization

/-! ### 3. Fractional-Moment Integrability and Heavy-Tail Witnesses -/

section FractionalMomentsAndWitnesses

/-- If `μ` lies in `InMaxDomainOfAttraction μ (frechetMeasure α)` (`0 < α`), then for every
`0 < γ < α`, the positive-part fractional moment `(max x 0) ^ γ` is `μ`-integrable. -/
theorem integrable_posPart_rpow_of_inMaxDomainOfAttraction_frechetMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {α γ : ℝ} (hα : 0 < α)
    (hdoa : InMaxDomainOfAttraction μ (frechetMeasure α)) (hγ : 0 < γ) (hγα : γ < α) :
    Integrable (fun x : ℝ ↦ (max x 0) ^ γ) μ := by
  -- Step 1: Extract a polynomial tail bound on `survivalFun μ` from regular variation.
  have hrv := ((inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying μ hα).mp hdoa).2
  let L : ℝ → ℝ := fun x ↦ x ^ α * survivalFun μ x
  have hL : Asymptotics.IsSlowlyVarying L := by
    simpa only [neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv
  have hL_meas : Measurable L := (measurable_id.pow_const α).mul (by
    rw [show survivalFun μ = fun x ↦ 1 - cdf μ x from funext (survivalFun_def μ)]
    exact measurable_const.sub (monotone_cdf μ).measurable)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((hL.tendsto_rpow_neg_mul_nhds_zero hL_meas (half_pos (sub_pos.mpr hγα))).eventually
      (Iio_mem_nhds zero_lt_one))
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail_bound : ∀ t ≥ T, survivalFun μ t ≤ t ^ (-(α + γ) / 2) := fun t ht ↦ by
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have hlt := hT₀ t ((le_max_left _ _).trans ht)
    dsimp only [L] at hlt
    rw [← mul_assoc, ← Real.rpow_add ht_pos, show -((α - γ) / 2) + α = (α + γ) / 2 by ring] at hlt
    have h1 : survivalFun μ t < 1 / t ^ ((α + γ) / 2) :=
      (lt_div_iff₀' (Real.rpow_pos_of_pos ht_pos ((α + γ) / 2))).mpr hlt
    rw [one_div, ← Real.rpow_neg ht_pos.le, show -((α + γ) / 2) = -(α + γ) / 2 by ring] at h1
    exact h1.le
  -- Step 2: Reduce to finite layer-cake Lebesgue integral split across `(0, T]` and `(T, ∞)`.
  refine ⟨((measurable_id.max measurable_const).pow_const γ).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral,
    show (fun x : ℝ ↦ ‖(max x 0) ^ γ‖ₑ) = fun x ↦ ENNReal.ofReal ((max x 0) ^ γ) from
      funext fun x ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (le_max_right x 0) γ),
    lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun x ↦ le_max_right x 0)
      (measurable_id.max measurable_const).aemeasurable hγ]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [(Set.Ioc_union_Ioi_eq_Ioi hT_pos.le).symm,
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  -- Step 3: Bound the compact integral on `(0, T]` and the power-decaying tail on `(T, ∞)`.
  · have h1 : ∫⁻ t in Set.Ioc (0 : ℝ) T, μ {a : ℝ | t < max a 0} * ENNReal.ofReal (t ^ (γ - 1)) ≤
        ∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ (γ - 1)) :=
      setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun _ _ ↦
        (mul_le_mul_left prob_le_one _).trans_eq (one_mul _))
    have hint_loc : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1)) (Set.Ioc (0 : ℝ) T) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hfin := hint_loc.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    exact h1.trans_lt ((lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun t ht ↦ (Real.eNorm_eq_ofReal (Real.rpow_nonneg ht.1.le _)).symm))).trans_lt
      hfin)
  · have h2 : ∫⁻ t in Set.Ioi T, μ {a : ℝ | t < max a 0} * ENNReal.ofReal (t ^ (γ - 1)) ≤
        ∫⁻ t in Set.Ioi T, ENNReal.ofReal (t ^ (-(α - γ) / 2 - 1)) := by
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht ↦ ?_)
      have ht_pos : 0 < t := hT_pos.trans ht
      have hset : {a : ℝ | t < max a 0} = Set.Ioi t := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_max_iff]
        exact ⟨fun h ↦ h.elim id fun h0 ↦ (ht_pos.not_gt h0).elim, Or.inl⟩
      rw [hset, show μ (Set.Ioi t) = ENNReal.ofReal (survivalFun μ t) by
          rw [survivalFun_def, ← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top μ _)],
        ← ENNReal.ofReal_mul (survivalFun_nonneg μ t)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := mul_le_mul_of_nonneg_right (htail_bound t ht.le)
        (Real.rpow_nonneg ht_pos.le (γ - 1))
      rwa [← Real.rpow_add ht_pos, show -(α + γ) / 2 + (γ - 1) = -(α - γ) / 2 - 1 by ring] at hle
    have hfin :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(α - γ) / 2 - 1 < -1) hT_pos).hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    exact h2.trans_lt ((lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun t ht ↦
        (Real.eNorm_eq_ofReal (Real.rpow_nonneg (hT_pos.trans ht).le _)).symm))).trans_lt hfin)

/-- If `μ` lies in `InMinDomainOfAttraction μ (frechetMeasure α)` (`0 < α`), then for every
`0 < δ < α`, the negative-part fractional moment `(max (-x) 0) ^ δ` is `μ`-integrable. -/
theorem integrable_negPart_rpow_of_inMinDomainOfAttraction_frechetMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {α δ : ℝ} (hα : 0 < α)
    (hdoa : InMinDomainOfAttraction μ (frechetMeasure α)) (hδ : 0 < δ) (hδα : δ < α) :
    Integrable (fun x : ℝ ↦ (max (-x) 0) ^ δ) μ :=
  (integrable_map_measure ((measurable_id.max measurable_const).pow_const δ).aestronglyMeasurable
    measurable_neg.aemeasurable).mp
    (integrable_posPart_rpow_of_inMaxDomainOfAttraction_frechetMeasure hα hdoa hδ hδα)

/-- For `0 < s` and `0 < a`, the log-logistic law `logLogisticMeasure s a` lies in
`InMaxDomainOfAttraction (logLogisticMeasure s a) (frechetMeasure a)`. -/
theorem inMaxDomainOfAttraction_logLogisticMeasure_frechetMeasure {s a : ℝ}
    (hs : 0 < s) (ha : 0 < a) :
    InMaxDomainOfAttraction (logLogisticMeasure s a) (frechetMeasure a) := by
  let _ : IsProbabilityMeasure (logLogisticMeasure s a) :=
    isProbabilityMeasure_logLogisticMeasure hs ha
  rw [inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying _ ha]
  refine ⟨(rightEndpoint_eq_top_iff _).mpr fun x ↦ ?_, ?_⟩
  · rw [cdf_logLogisticMeasure_eq hs ha]
    split_ifs with hx
    · exact zero_lt_one
    · have hpos := Real.rpow_pos_of_pos (div_pos (lt_of_not_ge hx) hs) (-a)
      exact inv_lt_one_of_one_lt₀ (by linarith)
  · have hsurv : survivalFun (logLogisticMeasure s a) =ᶠ[atTop] fun x : ℝ ↦ (1 + (x / s) ^ a)⁻¹ :=
      (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
        rw [survivalFun_def, one_sub_cdf_logLogisticMeasure hs ha hx]
    have heq : (fun x : ℝ ↦ (1 + (x / s) ^ a)⁻¹) ~[atTop] fun x : ℝ ↦ s ^ a * x ^ (-a) := by
      rw [Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
        (mul_pos (Real.rpow_pos_of_pos hs a) (Real.rpow_pos_of_pos hx (-a))).ne')]
      have h0 : Tendsto (fun x : ℝ ↦ s ^ a * x ^ (-a)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop ha).const_mul (s ^ a)
      have hlim : Tendsto (fun x : ℝ ↦ (s ^ a * x ^ (-a) + 1)⁻¹) atTop (𝓝 (0 + 1)⁻¹) :=
        (h0.add tendsto_const_nhds).inv₀ (by norm_num)
      rw [zero_add, inv_one] at hlim
      refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      rw [Pi.div_apply, Real.div_rpow hx.le hs.le, Real.rpow_neg hx.le]
      field_simp [(Real.rpow_pos_of_pos hx a).ne', (Real.rpow_pos_of_pos hs a).ne']
    exact (((Asymptotics.isSlowlyVarying_const (Real.rpow_pos_of_pos hs a)).rpow_mul (-a)).congr
      (Eventually.of_forall fun _ ↦ by ring)).of_isEquivalent heq |>.congr hsurv.symm

/-- For every location `m : ℝ` and positive scale `γ : ℝ≥0` (`0 < γ`), the Cauchy law
`cauchyMeasure m γ` lies in `InMaxDomainOfAttraction (cauchyMeasure m γ) (frechetMeasure 1)`. -/
theorem inMaxDomainOfAttraction_cauchyMeasure_frechetMeasure (m : ℝ) {γ : ℝ≥0} (hγ : 0 < γ) :
    InMaxDomainOfAttraction (cauchyMeasure m γ) (frechetMeasure 1) := by
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  rw [inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying _ one_pos]
  refine ⟨(rightEndpoint_eq_top_iff _).mpr fun x ↦ ?_, ?_⟩
  · rw [cdf_cauchyMeasure_of_scale_ne_zero m hγ_ne]
    have hlt := Real.arctan_lt_pi_div_two ((x - m) / (γ : ℝ))
    have hdiv : Real.arctan ((x - m) / (γ : ℝ)) / Real.pi < 1 / 2 := by
      rw [div_lt_div_iff₀ Real.pi_pos two_pos]
      linarith
    linarith
  · have hsurv : survivalFun (cauchyMeasure m γ) =ᶠ[atTop]
        fun x : ℝ ↦ Real.arctan ((γ : ℝ) / (x - m)) / Real.pi := by
      filter_upwards [eventually_gt_atTop m] with x hx
      rw [survivalFun_def, cdf_cauchyMeasure_of_scale_ne_zero m hγ_ne]
      have hinv := Real.arctan_inv_of_pos (div_pos (sub_pos.mpr hx) hγ_pos)
      rw [inv_div] at hinv
      rw [hinv]
      field_simp [Real.pi_ne_zero]
      ring
    have heq : (fun x : ℝ ↦ Real.arctan ((γ : ℝ) / (x - m)) / Real.pi) ~[atTop]
        fun x : ℝ ↦ ((γ : ℝ) / Real.pi) * x ^ (-1 : ℝ) := by
      rw [Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
        (mul_pos (div_pos hγ_pos Real.pi_pos) (Real.rpow_pos_of_pos hx (-1))).ne')]
      have hslope : Tendsto (fun t : ℝ ↦ Real.arctan t / t) (𝓝[≠] 0) (𝓝 1) := by
        simpa [Real.arctan_zero, smul_eq_mul, inv_mul_eq_div] using
          (Real.hasDerivAt_arctan 0).tendsto_slope_zero
      have harg : Tendsto (fun x : ℝ ↦ (γ : ℝ) / (x - m)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds),
            (eventually_gt_atTop m).mono fun _ hx ↦
              Set.mem_compl_singleton_iff.mpr (div_pos hγ_pos (sub_pos.mpr hx)).ne'⟩
      have hratio : Tendsto (fun x : ℝ ↦ x / (x - m)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun x : ℝ ↦ 1 - m / x) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
        rw [sub_zero] at h0
        have hinv := h0.inv₀ one_ne_zero
        rw [inv_one] at hinv
        refine hinv.congr' ((eventually_gt_atTop (max m 0)).mono fun x hx ↦ ?_)
        have hx0 : 0 < x := (le_max_right m 0).trans_lt hx
        have hxm : 0 < x - m := sub_pos.mpr ((le_max_left m 0).trans_lt hx)
        field_simp [hx0.ne', hxm.ne']
      have hprod := (hslope.comp harg).mul hratio
      rw [one_mul] at hprod
      refine hprod.congr' ((eventually_gt_atTop (max m 0)).mono fun x hx ↦ ?_)
      have hx0 : 0 < x := (le_max_right m 0).trans_lt hx
      have hxm : 0 < x - m := sub_pos.mpr ((le_max_left m 0).trans_lt hx)
      dsimp only [Function.comp_apply]
      rw [Pi.div_apply, Real.rpow_neg_one]
      field_simp [hx0.ne', hxm.ne', hγ_pos.ne', Real.pi_ne_zero]
    exact (((Asymptotics.isSlowlyVarying_const (div_pos hγ_pos Real.pi_pos)).rpow_mul (-1)).congr
      (Eventually.of_forall fun _ ↦ by ring)).of_isEquivalent heq |>.congr hsurv.symm

/-- For every location `m : ℝ` and positive scale `γ : ℝ≥0` (`0 < γ`), the Cauchy law
`cauchyMeasure m γ` lies in `InMinDomainOfAttraction (cauchyMeasure m γ) (frechetMeasure 1)`. -/
theorem inMinDomainOfAttraction_cauchyMeasure_frechetMeasure (m : ℝ) {γ : ℝ≥0} (hγ : 0 < γ) :
    InMinDomainOfAttraction (cauchyMeasure m γ) (frechetMeasure 1) := by
  rw [inMinDomainOfAttraction_iff, show (cauchyMeasure m γ).map Neg.neg = cauchyMeasure (-m) γ by
    rw [show (Neg.neg : ℝ → ℝ) = fun x : ℝ ↦ 0 + (-1 : ℝ) * x from funext fun _ ↦ by ring,
      cauchyMeasure_map_affine]
    simp]
  exact inMaxDomainOfAttraction_cauchyMeasure_frechetMeasure (-m) hγ

end FractionalMomentsAndWitnesses

end ProbabilityTheory

end
