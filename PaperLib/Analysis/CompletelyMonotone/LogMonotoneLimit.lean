/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompletelyMonotone.LogCompletelyMonotone

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.CompletelyMonotone.Closure
import TauCeti.Analysis.CompletelyMonotone.Limits
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Pointwise Limit Closure of Logarithmically Completely Monotone Functions

This module establishes pointwise limit closure for logarithmically completely monotone functions
($\mathcal{LCM}$) on $(0, \infty)$, strict positivity of nonvanishing generalized Stieltjes
functions, and finite-mixture approximation of order-2 generalized Stieltjes functions
($\mathcal{S}_2$) by positive linear combinations of shifted inverse squares $(t + a_k)^{-2}$
with pairwise distinct positive shifts.

All proofs use standard Lean axioms only.

## Main declarations

* `CompletelyMonotone.isLogCompletelyMonotone_of_tendsto_of_contDiffOn`: pointwise limits of
  $\mathcal{LCM}$ functions that are strictly positive and smooth on $(0, \infty)$ belong to
  $\mathcal{LCM}$.
* `CompletelyMonotone.isLogCompletelyMonotone_of_tendsto`: pointwise limits of $\mathcal{LCM}$
  functions that are strictly positive on $(0, \infty)$ automatically belong to $\mathcal{LCM}$.
* `CompletelyMonotone.IsGenStieltjesFunction.pos_of_exists_ne_zero`: every generalized Stieltjes
  function that does not vanish identically on $(0, \infty)$ is strictly positive everywhere on
  $(0, \infty)$.
* `CompletelyMonotone.exists_tendsto_fin_sum_inv_add_sq_of_isGenStieltjesFunction_two`: every
  nonvanishing order-2 generalized Stieltjes function is a pointwise limit on $(0, \infty)$ of
  nonempty finite mixtures $\sum_k p_k (t + a_k)^{-2}$ with $p_k > 0$ and pairwise distinct
  $a_k > 0$.

## References

* Christian Berg, *A complete Bernstein function related to the fractal dimension of Pascal's
  pyramid modulo a prime*, arXiv:2402.08378 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal
open TauCeti

namespace CompletelyMonotone

/-! ### Pointwise limit closure of $\mathcal{LCM}$ -/

private lemma isCompletelyMonotoneOnIoi_neg_deriv {g : ℝ → ℝ}
    (hg : IsCompletelyMonotoneOnIoi g) :
    IsCompletelyMonotoneOnIoi (fun t ↦ -deriv g t) := by
  refine isCompletelyMonotoneOnIoi_of_forall_comp_add_const fun a ha ↦ ?_
  have hshift : IsCompletelyMonotone (fun s ↦ g (s + a)) :=
    hg.isCompletelyMonotone_comp_add_const ha
  refine hshift.neg_derivWithin.isCompletelyMonotoneOnIoi.congr fun s hs ↦ ?_
  have hsa : 0 < s + a := by linarith [mem_Ioi.mp hs]
  have hd : HasDerivAt g (deriv g (s + a)) (s + a) :=
    ((hg.contDiffOn.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds hsa)).hasDerivAt
  have hcomp : HasDerivAt (fun u : ℝ ↦ g (u + a)) (deriv g (s + a)) s := by
    simpa [Function.comp_def] using hd.comp s ((hasDerivAt_id s).add_const a)
  dsimp only
  rw [hcomp.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s (mem_Ioi.mp hs).le)]

/-- A strictly positive smooth pointwise limit on $(0, \infty)$ of logarithmically completely
monotone functions is logarithmically completely monotone. -/
theorem isLogCompletelyMonotone_of_tendsto_of_contDiffOn {ι : Type*} {L : Filter ι} [L.NeBot]
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ᶠ i in L, IsLogCompletelyMonotone (F i))
    (hlim : ∀ t : ℝ, 0 < t → Tendsto (fun i ↦ F i t) L (𝓝 (f t)))
    (hf_pos : ∀ t : ℝ, 0 < t → 0 < f t)
    (hf_smooth : ContDiffOn ℝ ∞ f (Ioi 0)) :
    IsLogCompletelyMonotone f := by
  refine isLogCompletelyMonotone_iff.mpr ⟨hf_pos, hf_smooth, ?_⟩
  have hpow_cm : ∀ α : ℝ, 0 < α →
      IsCompletelyMonotoneOnIoi (fun t ↦ -(deriv f t) * f t ^ (α - 1)) := by
    intro α hα
    have hFα : ∀ᶠ i in L, IsCompletelyMonotoneOnIoi (fun t ↦ F i t ^ α) :=
      hF.mono fun _ hi ↦ (hi.rpow_const hα.le).isCompletelyMonotoneOnIoi
    have hlimα : ∀ t : ℝ, 0 < t → Tendsto (fun i ↦ F i t ^ α) L (𝓝 (f t ^ α)) := by
      intro t ht
      exact (Real.continuousAt_rpow_const (f t) α (Or.inl (hf_pos t ht).ne')).tendsto.comp
        (hlim t ht)
    have hfα : IsCompletelyMonotoneOnIoi (fun t ↦ f t ^ α) :=
      isCompletelyMonotoneOnIoi_of_tendsto hFα hlimα
    refine ((isCompletelyMonotoneOnIoi_neg_deriv hfα).smul (inv_nonneg.mpr hα.le)).congr
      fun t ht ↦ ?_
    have hdf : HasDerivAt f (deriv f t) t :=
      ((hf_smooth.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds ht)).hasDerivAt
    have hdrpow : HasDerivAt (fun u ↦ f u ^ α) (deriv f t * α * f t ^ (α - 1)) t :=
      hdf.rpow_const (Or.inl (hf_pos t ht).ne')
    simp only [Pi.smul_apply, smul_eq_mul, hdrpow.deriv]
    field_simp [hα.ne']
  have hseq : ∀ k : ℕ,
      IsCompletelyMonotoneOnIoi (fun t ↦ -(deriv f t) * f t ^ (1 / ((k : ℝ) + 1) - 1)) :=
    fun k ↦ hpow_cm (1 / ((k : ℝ) + 1)) (by positivity)
  refine isCompletelyMonotoneOnIoi_of_tendsto (L := (atTop : Filter ℕ))
    (F := fun (k : ℕ) t ↦ -(deriv f t) * f t ^ (1 / ((k : ℝ) + 1) - 1))
    (Eventually.of_forall hseq) fun t ht ↦ ?_
  have hexp : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1) atTop (𝓝 (-1 : ℝ)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.sub_const (1 : ℝ)
  have hrpow : Tendsto (fun k : ℕ ↦ f t ^ (1 / ((k : ℝ) + 1) - 1)) atTop
      (𝓝 (f t ^ (-1 : ℝ))) :=
    (Real.continuousAt_const_rpow (hf_pos t ht).ne').tendsto.comp hexp
  have hmul := hrpow.const_mul (-(deriv f t))
  simpa [Real.rpow_neg_one, div_eq_mul_inv] using hmul

/-- A strictly positive pointwise limit on $(0, \infty)$ of logarithmically completely monotone
functions is automatically smooth and logarithmically completely monotone. -/
theorem isLogCompletelyMonotone_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ᶠ i in L, IsLogCompletelyMonotone (F i))
    (hlim : ∀ t : ℝ, 0 < t → Tendsto (fun i ↦ F i t) L (𝓝 (f t)))
    (hf_pos : ∀ t : ℝ, 0 < t → 0 < f t) :
    IsLogCompletelyMonotone f := by
  have hf_cm : IsCompletelyMonotoneOnIoi f :=
    isCompletelyMonotoneOnIoi_of_tendsto (hF.mono fun _ hi ↦ hi.isCompletelyMonotoneOnIoi) hlim
  exact isLogCompletelyMonotone_of_tendsto_of_contDiffOn hF hlim hf_pos hf_cm.contDiffOn

/-! ### Strict positivity of nonvanishing generalized Stieltjes functions -/

/-- Every generalized Stieltjes function that does not vanish identically on $(0, \infty)$ is
strictly positive everywhere on $(0, \infty)$. -/
theorem IsGenStieltjesFunction.pos_of_exists_ne_zero {lam : ℝ} {f : ℝ → ℝ}
    (hf : IsGenStieltjesFunction lam f) (hne : ∃ t : ℝ, 0 < t ∧ f t ≠ 0) :
    ∀ t : ℝ, 0 < t → 0 < f t := by
  obtain ⟨t₀, ht₀, hft₀⟩ := hne
  obtain ⟨c, μ, hrep⟩ := isGenStieltjesFunction_iff.mp hf
  intro t ht
  refine (hrep.nonneg ht).lt_of_ne' fun hft ↦ ?_
  have heq := hrep.eq_const_add_integral ht
  rw [hft] at heq
  have hk_pos : ∀ x : ℝ≥0, 0 < ((t + (x : ℝ)) ^ lam)⁻¹ := fun x ↦
    inv_pos.mpr (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg ht x.coe_nonneg) lam)
  have hint : Integrable (fun x : ℝ≥0 ↦ ((t + (x : ℝ)) ^ lam)⁻¹) μ :=
    integrable_genStieltjesKernel_of_integrable_weight hrep.integrable_weight ht
  have hint_nn : 0 ≤ ∫ x : ℝ≥0, ((t + (x : ℝ)) ^ lam)⁻¹ ∂μ :=
    integral_nonneg fun x ↦ (hk_pos x).le
  have hc0_real : (c : ℝ) = 0 := by linarith [c.coe_nonneg]
  have hint0 : ∫ x : ℝ≥0, ((t + (x : ℝ)) ^ lam)⁻¹ ∂μ = 0 := by linarith [c.coe_nonneg]
  have hμ0 : μ = 0 := MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos
    (Eventually.of_forall hk_pos) hint hint0
  have hft₀_eq := hrep.eq_const_add_integral ht₀
  rw [hc0_real, hμ0, integral_zero_measure, add_zero] at hft₀_eq
  exact hft₀ hft₀_eq

/-! ### Finite-mixture approximation of order-2 generalized Stieltjes functions -/

private def partitionInterval (n k : ℕ) : Set ℝ≥0 :=
  Set.Ico ((k : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) (((k + 1 : ℕ) : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))

private lemma measurableSet_partitionInterval (n k : ℕ) :
    MeasurableSet (partitionInterval n k) :=
  measurableSet_Ico

private lemma measure_partitionInterval_lt_top {μ : Measure ℝ≥0}
    (hμ : Integrable (genStieltjesWeight 2) μ) {n k : ℕ} (hk : k < (n + 1) * (n + 1)) :
    μ (partitionInterval n k) < ⊤ := by
  let δ : ℝ := ((1 + ((n + 1 : ℕ) : ℝ)) ^ (2 : ℝ))⁻¹
  have hδ : 0 < δ := by positivity
  have hle : ∀ x ∈ partitionInterval n k, δ ≤ genStieltjesWeight 2 x := by
    intro x hx
    have hlt : (x : ℝ) < ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast hx.2
    have hnum : ((k + 1 : ℕ) : ℝ) ≤ (((n + 1) * (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hk
    have hMpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hdiv : ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hMpos]
      simpa [Nat.cast_mul] using hnum
    have hxle : (x : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := le_trans hlt.le hdiv
    rw [genStieltjesWeight_apply]
    have hbase : 1 + (x : ℝ) ≤ 1 + ((n + 1 : ℕ) : ℝ) := by linarith
    have hbase_pos : 0 < 1 + (x : ℝ) := by positivity
    exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos 2)
      (Real.rpow_le_rpow hbase_pos.le hbase (by norm_num))
  have hlint : ENNReal.ofReal δ * μ (partitionInterval n k) < ⊤ := by
    calc ENNReal.ofReal δ * μ (partitionInterval n k)
        = ∫⁻ _ in partitionInterval n k, ENNReal.ofReal δ ∂μ := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ x in partitionInterval n k, ENNReal.ofReal (genStieltjesWeight 2 x) ∂μ :=
            setLIntegral_mono' (measurableSet_partitionInterval n k) fun x hx ↦
              ENNReal.ofReal_le_ofReal (hle x hx)
      _ ≤ ∫⁻ x, ENNReal.ofReal (genStieltjesWeight 2 x) ∂μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, ‖genStieltjesWeight 2 x‖ₑ ∂μ := by
            refine lintegral_congr fun x ↦ ?_
            rw [Real.eNorm_eq_ofReal (genStieltjesWeight_pos 2 x).le]
      _ < ⊤ := hμ.hasFiniteIntegral
  rcases ENNReal.mul_lt_top_iff.mp hlint with ⟨_, hlt⟩ | h0 | h0
  · exact hlt
  · exact False.elim ((ENNReal.ofReal_pos.mpr hδ).ne' h0)
  · rw [h0]
    exact ENNReal.zero_lt_top

private lemma mem_partitionInterval_iff_floor {n k : ℕ} {x : ℝ≥0} :
    x ∈ partitionInterval n k ↔ k = ⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ := by
  have hMpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hle_iff : (k : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0) ≤ x ↔
      (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (x : ℝ) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      div_le_iff₀ hMpos, mul_comm]
  have hlt_iff : x < ((k + 1 : ℕ) : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0) ↔
      ((n + 1 : ℕ) : ℝ) * (x : ℝ) < (k : ℝ) + 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      lt_div_iff₀ hMpos, mul_comm]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [partitionInterval, mem_Ico, hle_iff, hlt_iff, eq_comm,
    Nat.floor_eq_iff (mul_nonneg hMpos.le x.coe_nonneg)]

private lemma partition_step_eq_ite (n : ℕ) (t : ℝ) (x : ℝ≥0) :
    (∑ k ∈ Finset.range ((n + 1) * (n + 1)),
      (partitionInterval n k).indicator
        (fun _ ↦ ((t + ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹) x) =
      if ⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ < (n + 1) * (n + 1) then
        ((t + ((⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹
      else 0 := by
  set k₀ := ⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊
  split_ifs with hk₀
  · rw [Finset.sum_eq_single k₀]
    · rw [indicator_of_mem (mem_partitionInterval_iff_floor.mpr rfl)]
    · intro k _ hne
      exact indicator_of_notMem (by rwa [mem_partitionInterval_iff_floor]) _
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hk₀))
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    refine indicator_of_notMem ?_ _
    rw [mem_partitionInterval_iff_floor]
    intro heq
    exact hk₀ (by dsimp only [k₀]; rw [← heq]; exact Finset.mem_range.mp hk)

private lemma tendsto_partition_integral {μ : Measure ℝ≥0}
    (hμ : Integrable (genStieltjesWeight 2) μ) {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range ((n + 1) * (n + 1)),
        μ.real (partitionInterval n k) *
          ((t + ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹)
      atTop (𝓝 (∫ x : ℝ≥0, ((t + (x : ℝ)) ^ 2)⁻¹ ∂μ)) := by
  let g : ℕ → ℝ≥0 → ℝ := fun n x ↦
    ∑ k ∈ Finset.range ((n + 1) * (n + 1)),
      (partitionInterval n k).indicator
        (fun _ ↦ ((t + ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹) x
  have hint_eq : ∀ n : ℕ,
      ∫ x : ℝ≥0, g n x ∂μ =
        ∑ k ∈ Finset.range ((n + 1) * (n + 1)),
          μ.real (partitionInterval n k) *
            ((t + ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
    intro n
    dsimp only [g]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_indicator_const _ (measurableSet_partitionInterval n k), smul_eq_mul]
    · intro k hk
      refine (integrable_indicator_iff (measurableSet_partitionInterval n k)).mpr ?_
      exact integrableOn_const (measure_partitionInterval_lt_top hμ (Finset.mem_range.mp hk)).ne
  simp_rw [← hint_eq]
  have hbound_int : Integrable (fun x : ℝ≥0 ↦ ((t + (x : ℝ)) ^ 2)⁻¹) μ := by
    have h := integrable_genStieltjesKernel_of_integrable_weight hμ ht
    exact h.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.rpow_two])
  refine tendsto_integral_of_dominated_convergence (fun x : ℝ≥0 ↦ ((t + (x : ℝ)) ^ 2)⁻¹)
    ?_ hbound_int ?_ ?_
  · intro n
    have hm : Measurable (g n) := Finset.measurable_sum _ fun k _ ↦
      measurable_const.indicator (measurableSet_partitionInterval n k)
    exact hm.aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun x ↦ ?_
    rw [show g n x = _ from partition_step_eq_ite n t x]
    split_ifs with hk₀
    · have hMpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hfloor : ((n + 1 : ℕ) : ℝ) * (x : ℝ) <
          ((⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * (x : ℝ))
      have hxle : (x : ℝ) ≤
          ((⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hMpos, mul_comm]
        exact hfloor.le
      have hpos1 : 0 < t + (x : ℝ) := add_pos_of_pos_of_nonneg ht x.coe_nonneg
      have hpos2 : 0 < t +
          ((⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (sq_pos_of_pos hpos1) (pow_le_pow_left₀ hpos1.le (by linarith) 2)
    · rw [norm_zero]
      positivity
  · refine Eventually.of_forall fun x ↦ ?_
    have hshift_tend : Tendsto
        (fun n : ℕ ↦ ((⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (x : ℝ)) := by
      have hup : Tendsto (fun n : ℕ ↦ (x : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x : ℝ)) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (x : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
      · have hMpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ hMpos, mul_comm]
        simpa [Nat.cast_add, Nat.cast_one] using
          (Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * (x : ℝ))).le
      · have hMpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hfl : (⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (x : ℝ) :=
          Nat.floor_le (mul_nonneg hMpos.le x.coe_nonneg)
        have hdiv : ((⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
            (x : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hMpos, add_mul, div_mul_cancel₀ _ hMpos.ne', Nat.cast_add, Nat.cast_one]
          linarith
        simpa [Nat.cast_add, Nat.cast_one] using hdiv
    have hcont : ContinuousAt (fun u : ℝ ↦ ((t + u) ^ 2)⁻¹) (x : ℝ) := by
      have hne : (t + (x : ℝ)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (add_pos_of_pos_of_nonneg ht x.coe_nonneg).ne'
      exact ((continuousAt_const.add continuousAt_id).pow 2).inv₀ hne
    have hmain : Tendsto
        (fun n : ℕ ↦
          ((t + ((⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹)
        atTop (𝓝 (((t + (x : ℝ)) ^ 2)⁻¹)) :=
      hcont.tendsto.comp hshift_tend
    refine hmain.congr' ?_
    filter_upwards [eventually_ge_atTop ⌊(x : ℝ)⌋₊] with n hn
    have hxlt : (x : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      have h1 : (x : ℝ) < (⌊(x : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x : ℝ)
      have h2 : (⌊(x : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast
      linarith
    have hMpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hfl_lt : ⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ < (n + 1) * (n + 1) := by
      rw [Nat.floor_lt (mul_nonneg hMpos.le x.coe_nonneg), Nat.cast_mul]
      exact mul_lt_mul_of_pos_left hxlt hMpos
    rw [show g n x =
      _ from partition_step_eq_ite n t x, ite_eq_left_iff.mpr (fun h ↦ (h hfl_lt).elim)]

private lemma tendsto_const_term_inv_add_sq (c : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ (c : ℝ) * ((n + 2 : ℝ) ^ 2) * ((t + (n + 2 : ℝ)) ^ 2)⁻¹)
      atTop (𝓝 (c : ℝ)) := by
  have hdiv : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp := h0.comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      push_cast
      ring_nf
    simpa [div_eq_mul_inv] using h1.const_mul t
  have hdenom : Tendsto (fun n : ℕ ↦ (t / ((n : ℝ) + 2) + 1) ^ 2) atTop (𝓝 1) := by
    simpa using (hdiv.add_const (1 : ℝ)).pow 2
  have hinv : Tendsto (fun n : ℕ ↦ (c : ℝ) * ((t / ((n : ℝ) + 2) + 1) ^ 2)⁻¹)
      atTop (𝓝 (c : ℝ)) := by
    simpa using (hdenom.inv₀ one_ne_zero).const_mul (c : ℝ)
  refine hinv.congr fun n ↦ ?_
  have hnpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have htn : t + ((n : ℝ) + 2) ≠ 0 := by linarith
  have hquot : t / ((n : ℝ) + 2) + 1 = (t + ((n : ℝ) + 2)) / ((n : ℝ) + 2) := by
    field_simp [hnpos.ne']
  rw [hquot, div_pow, inv_div, mul_assoc, div_eq_mul_inv, mul_comm (((n : ℝ) + 2) ^ 2)]

/-- Every nonvanishing order-2 generalized Stieltjes function is a pointwise limit on $(0, \infty)$
of nonempty finite positive mixtures of shifted inverse squares $(t + a_k)^{-2}$ with pairwise
distinct positive shifts $a_k > 0$. -/
theorem exists_tendsto_fin_sum_inv_add_sq_of_isGenStieltjesFunction_two {f : ℝ → ℝ}
    (hf : IsGenStieltjesFunction 2 f) (hne : ∃ t : ℝ, 0 < t ∧ f t ≠ 0) :
    ∃ (m : ℕ → ℕ) (a p : ∀ n, Fin (m n + 1) → ℝ),
      (∀ n, Function.Injective (a n)) ∧
      (∀ n k, 0 < a n k) ∧
      (∀ n k, 0 < p n k) ∧
      ∀ t : ℝ, 0 < t →
        Tendsto (fun n ↦ ∑ k : Fin (m n + 1), p n k * ((t + a n k) ^ 2)⁻¹)
          atTop (𝓝 (f t)) := by
  obtain ⟨c, μ, hrep⟩ := isGenStieltjesFunction_iff.mp hf
  let N : ℕ → ℕ := fun n ↦ (n + 1) * (n + 1)
  let A : ∀ n, Fin (N n + 1) → ℝ := fun n j ↦
    if h : j.val < N n then ((j.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) else (n : ℝ) + 2
  let P : ∀ n, Fin (N n + 1) → ℝ := fun n j ↦
    if h : j.val < N n then μ.real (partitionInterval n j.val) else (c : ℝ) * ((n : ℝ) + 2) ^ 2
  have hA_strict : ∀ n, StrictMono (A n) := by
    intro n i j hij
    have hi_lt : i.val < j.val := hij
    have hMpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    by_cases hj : j.val < N n
    · have hi : i.val < N n := lt_trans hi_lt hj
      simp only [A, hi, hj, ↓reduceDIte]
      refine div_lt_div_of_pos_right ?_ hMpos
      exact_mod_cast Nat.succ_lt_succ hi_lt
    · have hj_eq : j.val = N n := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.not_lt.mp hj)
      have hi : i.val < N n := by omega
      simp only [A, hi, hj, ↓reduceDIte]
      have hnum : ((i.val + 1 : ℕ) : ℝ) ≤ ((N n : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hi
      have hdiv : ((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hMpos]
        simpa [N, Nat.cast_mul] using hnum
      have : ((n + 1 : ℕ) : ℝ) < (n : ℝ) + 2 := by push_cast; linarith
      linarith
  have hA_pos : ∀ n j, 0 < A n j := by
    intro n j
    dsimp only [A]
    split_ifs <;> positivity
  have hP_nn : ∀ n j, 0 ≤ P n j := by
    intro n j
    dsimp only [P]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · positivity
  have hsum_eq : ∀ n t,
      (∑ j : Fin (N n + 1), P n j * ((t + A n j) ^ 2)⁻¹) =
        (∑ k ∈ Finset.range (N n),
          μ.real (partitionInterval n k) *
            ((t + ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹) +
          (c : ℝ) * ((n : ℝ) + 2) ^ 2 * ((t + ((n : ℝ) + 2)) ^ 2)⁻¹ := by
    intro n t
    rw [Fin.sum_univ_castSucc]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range (fun k ↦
        μ.real (partitionInterval n k) *
          ((t + ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹) (N n)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [A, P, Fin.val_castSucc, j.isLt, ↓reduceDIte]
    · simp only [A, P, Fin.val_last, lt_irrefl, ↓reduceDIte]
  have hfull_tend : ∀ t : ℝ, 0 < t →
      Tendsto (fun n : ℕ ↦ ∑ j : Fin (N n + 1), P n j * ((t + A n j) ^ 2)⁻¹)
        atTop (𝓝 (f t)) := by
    intro t ht
    have hft : f t = (∫ x : ℝ≥0, ((t + (x : ℝ)) ^ 2)⁻¹ ∂μ) + (c : ℝ) := by
      rw [hrep.eq_const_add_integral ht, add_comm]
      congr 2
      ext x
      rw [Real.rpow_two]
    rw [hft]
    simp_rw [hsum_eq]
    exact (tendsto_partition_integral hrep.integrable_weight ht).add
      (tendsto_const_term_inv_add_sq c ht)
  let S : ∀ n, Finset (Fin (N n + 1)) := fun n ↦ Finset.univ.filter fun j ↦ 0 < P n j
  have hfilter_eq : ∀ n t,
      (∑ j ∈ S n, P n j * ((t + A n j) ^ 2)⁻¹) =
        ∑ j : Fin (N n + 1), P n j * ((t + A n j) ^ 2)⁻¹ := by
    intro n t
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hnot : ¬ (0 < P n j) := by simpa [S] using hj
    have hzero : P n j = 0 := le_antisymm (not_lt.mp hnot) (hP_nn n j)
    rw [hzero, zero_mul]
  have hf1_pos : 0 < f 1 := hf.pos_of_exists_ne_zero hne 1 one_pos
  have hev_pos : ∀ᶠ n in atTop, 0 < ∑ j ∈ S n, P n j * ((1 + A n j) ^ 2)⁻¹ := by
    have ht1 := (hfull_tend 1 one_pos).congr fun n ↦ (hfilter_eq n 1).symm
    exact ht1.eventually (Ioi_mem_nhds hf1_pos)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_pos
  have hcard_pos : ∀ n : ℕ, 0 < (S (n + N₀)).card := by
    intro n
    by_contra h0
    have hemp : S (n + N₀) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    have hpos := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    rw [hemp, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  let m : ℕ → ℕ := fun n ↦ (S (n + N₀)).card - 1
  have hm_eq : ∀ n : ℕ, m n + 1 = (S (n + N₀)).card := fun n ↦
    Nat.sub_add_cancel (hcard_pos n)
  let e : ∀ n, Fin (m n + 1) ≃ S (n + N₀) := fun n ↦
    (finCongr (hm_eq n)).trans (S (n + N₀)).equivFin.symm
  refine ⟨m, fun n k ↦ A (n + N₀) (e n k).val, fun n k ↦ P (n + N₀) (e n k).val,
    ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hA_strict (n + N₀)).injective.comp (Subtype.val_injective.comp (e n).injective)
  · intro n k
    exact hA_pos (n + N₀) (e n k).val
  · intro n k
    exact (Finset.mem_filter.mp (e n k).property).2
  · intro t ht
    have hreindex : ∀ n : ℕ,
        (∑ k : Fin (m n + 1), P (n + N₀) (e n k).val * ((t + A (n + N₀) (e n k).val) ^ 2)⁻¹) =
          ∑ j : Fin (N (n + N₀) + 1), P (n + N₀) j * ((t + A (n + N₀) j) ^ 2)⁻¹ := by
      intro n
      rw [← hfilter_eq (n + N₀) t, ← Finset.sum_attach (S (n + N₀))]
      exact Fintype.sum_equiv (e n) _ _ fun _ ↦ rfl
    simp_rw [hreindex]
    exact (hfull_tend t ht).comp (tendsto_add_atTop_nat N₀)

end CompletelyMonotone
