/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.QuotientHaar
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Weil's Quotient Integral Formula on `L¹(G)` and Tonelli Criterion

Given a locally compact Hausdorff abelian topological group `G`, a closed subgroup `H ≤ G`, and
regular Haar measures `μG` on `G` and `μH` on `H`, this file extends Weil's quotient integral
formula from `C_c(G)` to `L¹(G, E)` for any real Banach space `E` (without requiring
σ-finiteness or second-countability of `G`), and develops the full σ-finite Tonelli theory and
converse integrability criterion.

## Main declarations

- `MeasureTheory.quotientLIntegral`: the orbit-averaged Lebesgue integral
  `x ↦ ∫⁻ h : H, f (Quotient.out x * (h : G)) ∂μH` on `G ⧸ H`.
- `MeasureTheory.lintegral_iSup_of_directed_lowerSemicontinuous` and
  `MeasureTheory.lintegral_iSup_of_directed_continuous`: directed monotone convergence for regular
  measures on lower semicontinuous and continuous `ℝ≥0∞`-valued families.
- `MeasureTheory.lowerSemicontinuous_quotientLIntegral_indicator_isOpen` and
  `MeasureTheory.lintegral_quotientLIntegral_indicator_isOpen`: lower semicontinuity and Weil's
  formula for indicator functions of open sets.
- `MeasureTheory.ae_measure_preimage_eq_zero_of_measure_eq_zero` and
  `MeasureTheory.ae_of_ae_weilQuotientMeasure`: transfer of `μG`-null sets and `μG`-a.e.
  properties to `weilQuotientMeasure`-a.e. `H`-cosets.
- `MeasureTheory.integral_quotientIntegral_eq_of_hasCompactSupport_vector`: Weil's formula on
  `C_c(G, E)` for any real Banach space `E`.
- `MeasureTheory.Integrable.ae_integrable_mul_subtype`,
  `MeasureTheory.Integrable.integrable_quotientIntegral`, and
  `MeasureTheory.Integrable.integral_quotientIntegral_eq`: Weil's `L¹` quotient integral formula
  for `E`-valued integrable functions without σ-finiteness assumptions.
- `MeasureTheory.sigmaCompactSpace_of_isHaarMeasure_sigmaFinite`: a locally compact Hausdorff
  group with a regular σ-finite Haar measure is σ-compact.
- `MeasureTheory.aemeasurable_quotientLIntegral` and `MeasureTheory.lintegral_quotientLIntegral_eq`:
  Tonelli's theorem for `AEMeasurable` `ℝ≥0∞`-valued functions under `[SigmaFinite μG]`.
- `MeasureTheory.measure_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero` and
  `MeasureTheory.Integrable.ae_integrable_mul_subtype_group`: pullback of quotient null sets to
  `G` and `μG`-a.e. fiber integrability under `[SigmaFinite μG]`.
- `MeasureTheory.aestronglyMeasurable_quotientIntegral` and
  `MeasureTheory.aestronglyMeasurable_quotientIntegral_of_measurable`: a.e. strong measurability
  of the orbit average of any measurable function under `[SigmaFinite μG]`.
- `MeasureTheory.integrable_of_lintegral_quotientLIntegral_lt_top`,
  `MeasureTheory.integral_quotientIntegral_eq_of_lintegral_quotientLIntegral_lt_top`,
  `MeasureTheory.integrable_of_integrable_quotientIntegral_norm`, and
  `MeasureTheory.integral_quotientIntegral_eq_of_integrable_quotientIntegral_norm`: converse
  Tonelli integrability criteria for measurable functions under `[SigmaFinite μG]`.

## Source correspondence

- `L¹` extension of Weil's quotient integral formula and σ-finite Tonelli converse criterion for
  locally compact abelian groups.
-/

open Set Filter Function TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace MeasureTheory

@[expose] public section

/-! ### Orbit-averaged Lebesgue integral `quotientLIntegral` -/

section QuotientLIntegral

variable {G : Type*} [CommGroup G] [MeasurableSpace G] {H : Subgroup G}

/-- The orbit-averaged Lebesgue integral on `G ⧸ H` obtained by integrating an `ℝ≥0∞`-valued
function `f` along the coset `x * H` with respect to a measure `μH` on `H`. -/
noncomputable def quotientLIntegral (μH : Measure H) (f : G → ℝ≥0∞) (x : G ⧸ H) : ℝ≥0∞ :=
  ∫⁻ h : H, f (Quotient.out x * (h : G)) ∂μH

lemma quotientLIntegral_def (μH : Measure H) (f : G → ℝ≥0∞) (x : G ⧸ H) :
    quotientLIntegral μH f x = ∫⁻ h : H, f (Quotient.out x * (h : G)) ∂μH :=
  rfl

@[simp, grind =]
lemma quotientLIntegral_zero (μH : Measure H) (x : G ⧸ H) :
    quotientLIntegral μH (0 : G → ℝ≥0∞) x = 0 := by
  simp [quotientLIntegral_def]

lemma quotientLIntegral_mono (μH : Measure H) {f₁ f₂ : G → ℝ≥0∞} (hle : ∀ g, f₁ g ≤ f₂ g)
    (x : G ⧸ H) :
    quotientLIntegral μH f₁ x ≤ quotientLIntegral μH f₂ x :=
  lintegral_mono fun h ↦ hle (Quotient.out x * (h : G))

lemma quotientLIntegral_const_mul (μH : Measure H) (c : ℝ≥0∞) {f : G → ℝ≥0∞} {x : G ⧸ H}
    (hf : AEMeasurable (fun h : H ↦ f (Quotient.out x * (h : G))) μH) :
    quotientLIntegral μH (fun g ↦ c * f g) x = c * quotientLIntegral μH f x := by
  simpa [quotientLIntegral_def] using lintegral_const_mul'' c hf

lemma quotientLIntegral_add (μH : Measure H) {f₁ f₂ : G → ℝ≥0∞} {x : G ⧸ H}
    (hf₁ : AEMeasurable (fun h : H ↦ f₁ (Quotient.out x * (h : G))) μH) :
    quotientLIntegral μH (f₁ + f₂) x =
      quotientLIntegral μH f₁ x + quotientLIntegral μH f₂ x := by
  simpa [quotientLIntegral_def, Pi.add_apply] using
    lintegral_add_left' hf₁ (fun h : H ↦ f₂ (Quotient.out x * (h : G)))

lemma quotientLIntegral_tsum {ι : Type*} [Countable ι] (μH : Measure H) {f : ι → G → ℝ≥0∞}
    {x : G ⧸ H} (hf : ∀ i, AEMeasurable (fun h : H ↦ f i (Quotient.out x * (h : G))) μH) :
    quotientLIntegral μH (fun g ↦ ∑' i, f i g) x = ∑' i, quotientLIntegral μH (f i) x := by
  simpa [quotientLIntegral_def] using lintegral_tsum hf

lemma quotientLIntegral_iSup (μH : Measure H) {f : ℕ → G → ℝ≥0∞} {x : G ⧸ H}
    (hf : ∀ n, AEMeasurable (fun h : H ↦ f n (Quotient.out x * (h : G))) μH)
    (hmono : Monotone f) :
    quotientLIntegral μH (fun g ↦ ⨆ n, f n g) x = ⨆ n, quotientLIntegral μH (f n) x := by
  simpa [quotientLIntegral_def] using
    lintegral_iSup' hf (ae_of_all _ fun h _ _ hnm ↦ hmono hnm (Quotient.out x * (h : G)))

lemma quotientLIntegral_indicator_one [MeasurableMul G] (μH : Measure H) {s : Set G}
    (hs : MeasurableSet s) (x : G ⧸ H) :
    quotientLIntegral μH (s.indicator 1) x = μH {h : H | Quotient.out x * (h : G) ∈ s} := by
  rw [quotientLIntegral_def]
  have hmeas : MeasurableSet {h : H | Quotient.out x * (h : G) ∈ s} :=
    hs.preimage ((measurable_const_mul (Quotient.out x)).comp measurable_subtypeVal)
  have hind : (fun h : H ↦ s.indicator (1 : G → ℝ≥0∞) (Quotient.out x * (h : G))) =
      {h : H | Quotient.out x * (h : G) ∈ s}.indicator 1 := by
    ext h
    by_cases hh : Quotient.out x * (h : G) ∈ s <;> simp [hh]
  rw [hind, lintegral_indicator_one hmeas]

@[simp, grind =]
lemma quotientLIntegral_mk [MeasurableMul H] (μH : Measure H) [μH.IsMulLeftInvariant]
    (f : G → ℝ≥0∞) (g : G) :
    quotientLIntegral μH f (g : G ⧸ H) = ∫⁻ h : H, f (g * (h : G)) ∂μH := by
  rw [quotientLIntegral_def]
  have hrel : g⁻¹ * Quotient.out (g : G ⧸ H) ∈ H := by
    rw [← QuotientGroup.eq]
    exact (QuotientGroup.out_eq' (g : G ⧸ H)).symm
  let h₀ : H := ⟨g⁻¹ * Quotient.out (g : G ⧸ H), hrel⟩
  have hmul : ∀ h : H, Quotient.out (g : G ⧸ H) * (h : G) = g * ((h₀ * h : H) : G) := by
    intro h
    simp [h₀, mul_assoc]
  simp_rw [hmul]
  exact lintegral_mul_left_eq_self (fun h : H ↦ f (g * (h : G))) h₀

end QuotientLIntegral

/-! ### Directed monotone convergence for regular measures -/

section DirectedLIntegral

private lemma finset_sum_iSup_le_iSup_sum {α ι : Type*} [Nonempty ι] (s : Finset α)
    (φ : α → ι → ℝ≥0∞)
    (hdir : ∀ i j : ι, ∃ k : ι, ∀ a ∈ s, φ a i ≤ φ a k ∧ φ a j ≤ φ a k) :
    ∑ a ∈ s, ⨆ i, φ a i ≤ ⨆ i, ∑ a ∈ s, φ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdir_s : ∀ i j : ι, ∃ k : ι, ∀ b ∈ s, φ b i ≤ φ b k ∧ φ b j ≤ φ b k := by
      intro i j
      obtain ⟨k, hk⟩ := hdir i j
      exact ⟨k, fun b hb ↦ hk b (Finset.mem_insert_of_mem hb)⟩
    calc
      ∑ b ∈ insert a s, ⨆ i, φ b i
          = (⨆ i, φ a i) + ∑ b ∈ s, ⨆ i, φ b i := Finset.sum_insert ha
      _ ≤ (⨆ i, φ a i) + ⨆ j, ∑ b ∈ s, φ b j := add_le_add_right (ih hdir_s) _
      _ = ⨆ i, (φ a i + ⨆ j, ∑ b ∈ s, φ b j) := ENNReal.iSup_add _
      _ = ⨆ i, ⨆ j, (φ a i + ∑ b ∈ s, φ b j) := by
            congr 1 with i
            exact ENNReal.add_iSup _
      _ ≤ ⨆ k, ∑ b ∈ insert a s, φ b k := by
            refine iSup_le fun i ↦ iSup_le fun j ↦ ?_
            obtain ⟨k, hk⟩ := hdir i j
            refine le_iSup_of_le k ?_
            rw [Finset.sum_insert ha]
            refine add_le_add (hk a (Finset.mem_insert_self a s)).1 ?_
            exact Finset.sum_le_sum fun b hb ↦ (hk b (Finset.mem_insert_of_mem hb)).2

private noncomputable def lscStepApprox {Y : Type*} (n : ℕ) (f : Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Ico 1 (n * 2 ^ n + 1),
    ((2 : ℝ≥0∞) ^ n)⁻¹ * Set.indicator {z : Y | ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < f z} 1 y

private lemma lscStepApprox_le {Y : Type*} (n : ℕ) (f : Y → ℝ≥0∞) (y : Y) :
    lscStepApprox n f y ≤ f y := by
  classical
  let c : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ n)⁻¹
  let S : Finset ℕ :=
    (Finset.Ico 1 (n * 2 ^ n + 1)).filter fun k ↦ ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < f y
  have hsum : lscStepApprox n f y = (S.card : ℝ≥0∞) * c := by
    have hterm : ∀ k ∈ Finset.Ico 1 (n * 2 ^ n + 1),
        c * Set.indicator {z : Y | ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < f z} 1 y =
          if ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < f y then c else 0 := by
      intro k _
      by_cases hk : ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < f y <;> simp [hk]
    rw [lscStepApprox, Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    simp [S]
  rw [hsum]
  by_cases hS : S.Nonempty
  · let m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hsub : S ⊆ Finset.Icc 1 m := by
      intro k hk
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1, Finset.le_max' S k hk⟩
    have hcard : S.card ≤ m := by
      simpa using Finset.card_le_card hsub
    have hlt : ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < f y := (Finset.mem_filter.mp hm_mem).2
    calc
      (S.card : ℝ≥0∞) * c ≤ (m : ℝ≥0∞) * c :=
        mul_le_mul_left (Nat.cast_le.mpr hcard) c
      _ = (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by rw [div_eq_mul_inv]
      _ ≤ f y := hlt.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

private lemma le_liminf_lscStepApprox {Y : Type*} (f : Y → ℝ≥0∞) (y : Y) :
    f y ≤ liminf (fun n ↦ lscStepApprox n f y) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hr_ne : r ≠ ∞ := hr.ne_top
  obtain ⟨b, hrb, hbf⟩ : ∃ b : ℝ≥0, r < (b : ℝ≥0∞) ∧ (b : ℝ≥0∞) < f y := by
    by_cases hfy : f y = ∞
    · refine ⟨r.toNNReal + 1, ?_, ?_⟩
      · rw [← ENNReal.coe_toNNReal hr_ne]
        exact ENNReal.coe_lt_coe.mpr (lt_add_one _)
      · simp [hfy]
    · refine ⟨(r.toNNReal + (f y).toNNReal) / 2, ?_, ?_⟩
      · have hlt : r.toNNReal < (f y).toNNReal :=
          (ENNReal.toNNReal_lt_toNNReal hr_ne hfy).mpr hr
        rw [← ENNReal.coe_toNNReal hr_ne, ENNReal.coe_lt_coe]
        exact left_lt_add_div_two.mpr hlt
      · have hlt : r.toNNReal < (f y).toNNReal :=
          (ENNReal.toNNReal_lt_toNNReal hr_ne hfy).mpr hr
        rw [← ENNReal.coe_toNNReal hfy, ENNReal.coe_lt_coe]
        exact add_div_two_lt_right.mpr hlt
  let a : ℝ≥0 := r.toNNReal
  have ha_eq : (a : ℝ≥0∞) = r := ENNReal.coe_toNNReal hr_ne
  have hab : (a : ℝ) < (b : ℝ) := by
    have : (a : ℝ≥0∞) < (b : ℝ≥0∞) := ha_eq ▸ hrb
    exact_mod_cast ENNReal.coe_lt_coe.mp this
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt a.coe_nonneg hab
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (b : ℝ)
  obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hab) (by norm_num : (1 / 2 : ℝ) < 1)
  have hev : ∀ᶠ n in atTop, r ≤ lscStepApprox n f y := by
    filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
    have hn₁ : (b : ℝ) < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have hpow : (1 / 2 : ℝ) ^ n < (b : ℝ) - (a : ℝ) := by
      refine lt_of_le_of_lt ?_ hN₂
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (le_trans (le_max_right _ _) hn)
    let m : ℕ := ⌊(a : ℝ) * (2 : ℝ) ^ n⌋₊ + 1
    have hm_ge : (a : ℝ) < (m : ℝ) / (2 : ℝ) ^ n := by
      rw [lt_div_iff₀ (by positivity)]
      have hm_cast : (m : ℝ) = (⌊(a : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) + 1 := by push_cast [m]; rfl
      rw [hm_cast]
      exact Nat.lt_floor_add_one ((a : ℝ) * (2 : ℝ) ^ n)
    have hm_le_b : (m : ℝ) / (2 : ℝ) ^ n < (b : ℝ) := by
      have hfl : (⌊(a : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ (a : ℝ) * (2 : ℝ) ^ n :=
        Nat.floor_le (by positivity)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc
        (m : ℝ) / (2 : ℝ) ^ n
            = ((⌊(a : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n := by push_cast [m]; rfl
        _ ≤ ((a : ℝ) * (2 : ℝ) ^ n + 1) / (2 : ℝ) ^ n := by gcongr
        _ = (a : ℝ) + (1 / 2 : ℝ) ^ n := by
              rw [add_div, mul_div_cancel_right₀ _ h2pos.ne', one_div, ← inv_pow, ← one_div]
        _ < (a : ℝ) + ((b : ℝ) - (a : ℝ)) := by linarith
        _ = (b : ℝ) := by ring
    have hm_le_bound : m ≤ n * 2 ^ n := by
      have h1 : (m : ℝ) < (n : ℝ) * (2 : ℝ) ^ n := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp (hm_le_b.trans hn₁)
        linarith
      exact_mod_cast h1.le
    have hsub : Finset.Icc 1 m ⊆ Finset.Ico 1 (n * 2 ^ n + 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ico]
      exact ⟨hk.1, Nat.lt_succ_of_le (hk.2.trans hm_le_bound)⟩
    have hterm : ∀ k ∈ Finset.Icc 1 m,
        ((2 : ℝ≥0∞) ^ n)⁻¹ ≤
          ((2 : ℝ≥0∞) ^ n)⁻¹ *
            Set.indicator {z : Y | ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < f z} 1 y := by
      intro k hk
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hk_lt : ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < f y := by
        have hk_real : ((k : ℝ) / (2 : ℝ) ^ n) < (b : ℝ) :=
          lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkm) (by positivity)) hm_le_b
        have hk_enn : ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < (b : ℝ≥0∞) := by
          have hconv : ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) =
              ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n) := by
            rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
              ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
          rw [hconv, ← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr hk_real
        exact hk_enn.trans hbf
      simp [hk_lt]
    have hlow : (m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ ≤ lscStepApprox n f y := by
      calc
        (m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹
            = ∑ _k ∈ Finset.Icc 1 m, ((2 : ℝ≥0∞) ^ n)⁻¹ := by simp
        _ ≤ ∑ k ∈ Finset.Icc 1 m,
              ((2 : ℝ≥0∞) ^ n)⁻¹ *
                Set.indicator {z : Y | ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < f z} 1 y :=
              Finset.sum_le_sum hterm
        _ ≤ lscStepApprox n f y :=
              Finset.sum_le_sum_of_subset hsub
    have hr_le : r ≤ (m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
      rw [← ha_eq, ← div_eq_mul_inv]
      have hconv : ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) = ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      rw [hconv, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hm_ge.le
    exact hr_le.trans hlow
  exact le_liminf_of_le (by isBoundedDefault) hev

/-- **Directed monotone convergence for regular measures** (lower semicontinuous form): if `μ` is a
regular Borel measure on `Y` and `g : ι → Y → ℝ≥0∞` is a nonempty directed family of lower
semicontinuous functions, then the Lebesgue integral of `⨆ i, g i` equals `⨆ i, ∫⁻ y, g i y ∂μ`. -/
theorem lintegral_iSup_of_directed_lowerSemicontinuous {Y ι : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} [μ.Regular] [Nonempty ι]
    {g : ι → Y → ℝ≥0∞} (hg : ∀ i, LowerSemicontinuous (g i)) (hdir : Directed (· ≤ ·) g) :
    ∫⁻ y : Y, (⨆ i, g i y) ∂μ = ⨆ i, ∫⁻ y : Y, g i y ∂μ := by
  let F : Y → ℝ≥0∞ := fun y ↦ ⨆ i, g i y
  have hF_lsc : LowerSemicontinuous F := lowerSemicontinuous_iSup hg
  refine le_antisymm ?_ (iSup_le fun i ↦ lintegral_mono fun y ↦ le_iSup (fun j ↦ g j y) i)
  have hmeas_lt : ∀ t : ℝ≥0∞, μ {y : Y | t < F y} = ⨆ i, μ {y : Y | t < g i y} := by
    intro t
    have hU_open : IsOpen {y : Y | t < F y} := hF_lsc.isOpen_preimage t
    have hU_eq : {y : Y | t < F y} = ⋃ i, {y : Y | t < g i y} := by
      ext y
      simp [F, lt_iSup_iff]
    refine le_antisymm ?_ (iSup_le fun i ↦ measure_mono fun y hy ↦ lt_of_lt_of_le hy
      (le_iSup (fun j ↦ g j y) i))
    rw [hU_open.measure_eq_iSup_isCompact μ]
    refine iSup_le fun K ↦ iSup_le fun hKU ↦ iSup_le fun hKc ↦ ?_
    rw [hU_eq] at hKU
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun i ↦ {y : Y | t < g i y})
      (fun i ↦ (hg i).isOpen_preimage t) hKU
    obtain ⟨i₀, hi₀⟩ := hdir.finset_le s
    refine le_iSup_of_le i₀ (measure_mono fun y hy ↦ ?_)
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (hs hy)
    exact lt_of_lt_of_le hyi (hi₀ i hi y)
  have hlintegral_step : ∀ {h : Y → ℝ≥0∞} (_ : LowerSemicontinuous h) (n : ℕ),
      ∫⁻ y : Y, lscStepApprox n h y ∂μ =
        ∑ k ∈ Finset.Ico 1 (n * 2 ^ n + 1),
          ((2 : ℝ≥0∞) ^ n)⁻¹ * μ {y : Y | ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < h y} := by
    intro h hh n
    have hmeas_h : ∀ k ∈ Finset.Ico 1 (n * 2 ^ n + 1),
        Measurable fun y : Y ↦ ((2 : ℝ≥0∞) ^ n)⁻¹ *
          Set.indicator {z : Y | ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < h z} 1 y := fun k _ ↦
      (measurable_const.indicator (hh.isOpen_preimage _).measurableSet).const_mul _
    simp_rw [lscStepApprox]
    rw [lintegral_finsetSum _ hmeas_h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hopen : IsOpen {z : Y | ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < h z} := hh.isOpen_preimage _
    rw [lintegral_const_mul _ (f := {z : Y | ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < h z}.indicator 1)
      (measurable_const.indicator hopen.measurableSet),
      lintegral_indicator_one hopen.measurableSet]
  have hstep_le : ∀ n : ℕ, ∫⁻ y : Y, lscStepApprox n F y ∂μ ≤ ⨆ i, ∫⁻ y : Y, g i y ∂μ := by
    intro n
    calc
      ∫⁻ y : Y, lscStepApprox n F y ∂μ
          = ∑ k ∈ Finset.Ico 1 (n * 2 ^ n + 1),
              ((2 : ℝ≥0∞) ^ n)⁻¹ * μ {y : Y | ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < F y} :=
            hlintegral_step hF_lsc n
      _ = ∑ k ∈ Finset.Ico 1 (n * 2 ^ n + 1),
            ⨆ i, ((2 : ℝ≥0∞) ^ n)⁻¹ * μ {y : Y | ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < g i y} := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hmeas_lt, ENNReal.mul_iSup]
      _ ≤ ⨆ i, ∑ k ∈ Finset.Ico 1 (n * 2 ^ n + 1),
            ((2 : ℝ≥0∞) ^ n)⁻¹ * μ {y : Y | ((k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) < g i y} := by
            refine finset_sum_iSup_le_iSup_sum _ _ fun i j ↦ ?_
            obtain ⟨m, him, hjm⟩ := hdir i j
            refine ⟨m, fun k _ ↦ ⟨?_, ?_⟩⟩
            · exact mul_le_mul_right (measure_mono fun y hy ↦ lt_of_lt_of_le hy (him y)) _
            · exact mul_le_mul_right (measure_mono fun y hy ↦ lt_of_lt_of_le hy (hjm y)) _
      _ ≤ ⨆ i, ∫⁻ y : Y, g i y ∂μ := by
            refine iSup_le fun i ↦ le_iSup_of_le i ?_
            rw [← hlintegral_step (hg i) n]
            exact lintegral_mono (lscStepApprox_le n (g i))
  have hstep_meas : ∀ n : ℕ, Measurable (lscStepApprox n F) := fun n ↦
    Finset.measurable_sum _ fun k _ ↦
      (measurable_const.indicator (hF_lsc.isOpen_preimage _).measurableSet).const_mul _
  calc
    ∫⁻ y : Y, F y ∂μ
        ≤ ∫⁻ y : Y, liminf (fun n ↦ lscStepApprox n F y) atTop ∂μ :=
          lintegral_mono (le_liminf_lscStepApprox F)
    _ ≤ liminf (fun n ↦ ∫⁻ y : Y, lscStepApprox n F y ∂μ) atTop :=
          lintegral_liminf_le hstep_meas
    _ ≤ ⨆ i, ∫⁻ y : Y, g i y ∂μ :=
          liminf_le_of_le (by isBoundedDefault) fun b hb ↦
            hb.exists.elim fun n hn ↦ hn.trans (hstep_le n)

/-- **Directed monotone convergence for regular measures** (continuous form): if `μ` is a regular
Borel measure on `Y` and `g : ι → Y → ℝ≥0∞` is a nonempty directed family of continuous functions,
then `∫⁻ y, (⨆ i, g i y) ∂μ = ⨆ i, ∫⁻ y, g i y ∂μ`. -/
theorem lintegral_iSup_of_directed_continuous {Y ι : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} [μ.Regular] [Nonempty ι]
    {g : ι → Y → ℝ≥0∞} (hg : ∀ i, Continuous (g i)) (hdir : Directed (· ≤ ·) g) :
    ∫⁻ y : Y, (⨆ i, g i y) ∂μ = ⨆ i, ∫⁻ y : Y, g i y ∂μ :=
  lintegral_iSup_of_directed_lowerSemicontinuous (fun i ↦ (hg i).lowerSemicontinuous) hdir

end DirectedLIntegral

/-! ### Open-set Weil formula and null-set transfer -/

section OpenAndNull

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G}

private lemma quotientLIntegral_indicator_isOpen_eq_iSup (hH : IsClosed (H : Set G))
    (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular] {U : Set G} (hU : IsOpen U) (x : G ⧸ H) :
    quotientLIntegral μH (U.indicator 1) x =
      ⨆ φ : {φ : C_c(G, ℝ) // ∀ g : G, 0 ≤ φ g ∧ φ g ≤ U.indicator 1 g},
        ENNReal.ofReal (quotientIntegral μH (⇑φ.val) x) := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [quotientLIntegral_mk]
    let W : Set H := {h : H | g * (h : G) ∈ U}
    have hW_open : IsOpen W := hU.preimage (continuous_const.mul continuous_subtypeVal)
    have hW_eq : ∫⁻ h : H, U.indicator (1 : G → ℝ≥0∞) (g * (h : G)) ∂μH = μH W := by
      have hind : (fun h : H ↦ U.indicator (1 : G → ℝ≥0∞) (g * (h : G))) = W.indicator 1 := by
        ext h
        by_cases hh : g * (h : G) ∈ U <;> simp [W, hh]
      rw [hind, lintegral_indicator_one hW_open.measurableSet]
    rw [hW_eq]
    refine le_antisymm ?_ ?_
    · rw [hW_open.measure_eq_iSup_isCompact μH]
      refine iSup_le fun K ↦ iSup_le fun hKW ↦ iSup_le fun hKc ↦ ?_
      let KG : Set G := (fun h : H ↦ g * (h : G)) '' K
      have hKGc : IsCompact KG := hKc.image (continuous_const.mul continuous_subtypeVal)
      have hKG_sub : KG ⊆ U := by
        rintro _ ⟨h, hh, rfl⟩
        exact hKW hh
      obtain ⟨f, hf_one, hf_zero, hf_supp, hf_Icc⟩ :=
        exists_continuous_one_zero_of_isCompact hKGc hU.isClosed_compl
          (Set.disjoint_compl_right_iff_subset.mpr hKG_sub)
      let φ : {φ : C_c(G, ℝ) // ∀ a : G, 0 ≤ φ a ∧ φ a ≤ U.indicator 1 a} :=
        ⟨⟨f, hf_supp⟩, fun a ↦ by
          refine ⟨(hf_Icc a).1, ?_⟩
          by_cases ha : a ∈ U
          · simp [ha, (hf_Icc a).2]
          · simp [ha, hf_zero ha]⟩
      refine le_iSup_of_le φ ?_
      have hint : Integrable (fun h : H ↦ f (g * (h : G))) μH :=
        integrable_comp_mul_subtype hH μH f.continuous hf_supp g
      rw [quotientIntegral_mk]
      change μH K ≤ ENNReal.ofReal (∫ h : H, f (g * (h : G)) ∂μH)
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun h ↦ (hf_Icc _).1),
        ← lintegral_indicator_one hKc.isClosed.measurableSet]
      refine lintegral_mono fun h ↦ ?_
      by_cases hh : h ∈ K
      · simp [hh, hf_one ⟨h, hh, rfl⟩]
      · simp [hh]
    · refine iSup_le fun φ ↦ ?_
      have hint : Integrable (fun h : H ↦ φ.val (g * (h : G))) μH :=
        integrable_comp_mul_subtype hH μH φ.val.continuous φ.val.hasCompactSupport g
      rw [quotientIntegral_mk,
        ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun h ↦ (φ.property _).1),
        ← lintegral_indicator_one hW_open.measurableSet]
      refine lintegral_mono fun h ↦ ?_
      by_cases hh : g * (h : G) ∈ U
      · have hle : φ.val (g * (h : G)) ≤ 1 := by simpa [hh] using (φ.property (g * (h : G))).2
        simpa [W, hh] using ENNReal.ofReal_le_one.mpr hle
      · have hle : φ.val (g * (h : G)) ≤ 0 := by simpa [hh] using (φ.property (g * (h : G))).2
        simpa [W, hh] using ENNReal.ofReal_le_ofReal hle

/-- The orbit-averaged indicator of any open set `U ⊆ G` is lower semicontinuous on `G ⧸ H`. -/
theorem lowerSemicontinuous_quotientLIntegral_indicator_isOpen (hH : IsClosed (H : Set G))
    (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular] {U : Set G} (hU : IsOpen U) :
    LowerSemicontinuous (quotientLIntegral μH (U.indicator 1)) := by
  have heq : quotientLIntegral μH (U.indicator 1) =
      fun x ↦ ⨆ φ : {φ : C_c(G, ℝ) // ∀ g : G, 0 ≤ φ g ∧ φ g ≤ U.indicator 1 g},
        ENNReal.ofReal (quotientIntegral μH (⇑φ.val) x) :=
    funext (quotientLIntegral_indicator_isOpen_eq_iSup hH μH hU)
  rw [heq]
  exact lowerSemicontinuous_iSup fun φ ↦
    (ENNReal.continuous_ofReal.comp
      (continuous_quotientIntegral_of_hasCompactSupport hH μH φ.val.continuous
        φ.val.hasCompactSupport)).lowerSemicontinuous

variable [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- **Open-set Weil formula**: for every open set `U ⊆ G`, integrating `quotientLIntegral μH` of
`U.indicator 1` against `weilQuotientMeasure` yields `μG U`. -/
theorem lintegral_quotientLIntegral_indicator_isOpen (hH : IsClosed (H : Set G))
    (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular]
    [μH.IsHaarMeasure] [μH.Regular] {U : Set G} (hU : IsOpen U) :
    ∫⁻ x : G ⧸ H, quotientLIntegral μH (U.indicator 1) x ∂(weilQuotientMeasure hH μG μH) =
      μG U := by
  have : IsClosed (H : Set G) := hH
  have : (weilQuotientMeasure hH μG μH).Regular := weilQuotientMeasure_regular hH μG μH
  let I := {φ : C_c(G, ℝ) // ∀ g : G, 0 ≤ φ g ∧ φ g ≤ U.indicator 1 g}
  have : Nonempty I := ⟨⟨0, fun g ↦ ⟨le_rfl, Set.indicator_nonneg (fun _ _ ↦ zero_le_one) g⟩⟩⟩
  let q : I → G ⧸ H → ℝ≥0∞ := fun φ x ↦ ENNReal.ofReal (quotientIntegral μH (⇑φ.val) x)
  have hq_cont : ∀ φ : I, Continuous (q φ) := fun φ ↦
    ENNReal.continuous_ofReal.comp
      (continuous_quotientIntegral_of_hasCompactSupport hH μH φ.val.continuous
          φ.val.hasCompactSupport)
  have hq_dir : Directed (· ≤ ·) q := by
    intro φ₁ φ₂
    let fFun : G → ℝ := fun g ↦ max (φ₁.val g) (φ₂.val g)
    have hf_cont : Continuous fFun := φ₁.val.continuous.max φ₂.val.continuous
    have hf_supp : HasCompactSupport fFun := by
      refine HasCompactSupport.intro' (φ₁.val.hasCompactSupport.union φ₂.val.hasCompactSupport)
        ((isClosed_tsupport _).union (isClosed_tsupport _)) fun g hg ↦ ?_
      have h1 : φ₁.val g = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hg (Or.inl h)
      have h2 : φ₂.val g = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hg (Or.inr h)
      simp [fFun, h1, h2]
    let ψ : I := ⟨⟨⟨fFun, hf_cont⟩, hf_supp⟩, fun g ↦
      ⟨le_max_of_le_left (φ₁.property g).1, max_le (φ₁.property g).2 (φ₂.property g).2⟩⟩
    refine ⟨ψ, ?_, ?_⟩
    · intro x
      refine ENNReal.ofReal_le_ofReal ?_
      rw [quotientIntegral_def, quotientIntegral_def]
      exact integral_mono
        (integrable_comp_mul_subtype hH μH φ₁.val.continuous φ₁.val.hasCompactSupport _)
        (integrable_comp_mul_subtype hH μH hf_cont hf_supp _)
        fun h ↦ le_max_left _ _
    · intro x
      refine ENNReal.ofReal_le_ofReal ?_
      rw [quotientIntegral_def, quotientIntegral_def]
      exact integral_mono
        (integrable_comp_mul_subtype hH μH φ₂.val.continuous φ₂.val.hasCompactSupport _)
        (integrable_comp_mul_subtype hH μH hf_cont hf_supp _)
        fun h ↦ le_max_right _ _
  have hpoint : ∀ x : G ⧸ H, quotientLIntegral μH (U.indicator 1) x = ⨆ φ : I, q φ x :=
    quotientLIntegral_indicator_isOpen_eq_iSup hH μH hU
  calc
    ∫⁻ x : G ⧸ H, quotientLIntegral μH (U.indicator 1) x ∂(weilQuotientMeasure hH μG μH)
        = ∫⁻ x : G ⧸ H, (⨆ φ : I, q φ x) ∂(weilQuotientMeasure hH μG μH) :=
          lintegral_congr hpoint
    _ = ⨆ φ : I, ∫⁻ x : G ⧸ H, q φ x ∂(weilQuotientMeasure hH μG μH) :=
          lintegral_iSup_of_directed_continuous hq_cont hq_dir
    _ = ⨆ φ : I, ∫⁻ g : G, ENNReal.ofReal (φ.val g) ∂μG := by
          refine iSup_congr fun φ ↦ ?_
          have hq_int : Integrable (quotientIntegral μH (⇑φ.val)) (weilQuotientMeasure hH μG μH) :=
            (continuous_quotientIntegral_of_hasCompactSupport hH μH φ.val.continuous
              φ.val.hasCompactSupport).integrable_of_hasCompactSupport
              (hasCompactSupport_quotientIntegral hH μH φ.val.hasCompactSupport)
          have hq_nn : ∀ x, 0 ≤ quotientIntegral μH (⇑φ.val) x :=
            quotientIntegral_nonneg μH fun g ↦ (φ.property g).1
          rw [← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nn),
            integral_quotientIntegral_eq_of_hasCompactSupport hH μG μH (f := ⇑φ.val)
              φ.val.continuous φ.val.hasCompactSupport]
          exact ofReal_integral_eq_lintegral_ofReal (f := ⇑φ.val)
            (φ.val.continuous.integrable_of_hasCompactSupport φ.val.hasCompactSupport)
            (ae_of_all _ fun g ↦ (φ.property g).1)
    _ = μG U := by
          refine le_antisymm ?_ ?_
          · refine iSup_le fun φ ↦ ?_
            rw [← lintegral_indicator_one hU.measurableSet]
            refine lintegral_mono fun g ↦ ?_
            by_cases hg : g ∈ U
            · have hle : φ.val g ≤ 1 := by simpa [hg] using (φ.property g).2
              simpa [hg] using ENNReal.ofReal_le_one.mpr hle
            · have hle : φ.val g ≤ 0 := by simpa [hg] using (φ.property g).2
              simpa [hg] using ENNReal.ofReal_le_ofReal hle
          · rw [hU.measure_eq_iSup_isCompact μG]
            refine iSup_le fun K ↦ iSup_le fun hKU ↦ iSup_le fun hKc ↦ ?_
            obtain ⟨f, hf_one, hf_zero, hf_supp, hf_Icc⟩ :=
              exists_continuous_one_zero_of_isCompact hKc hU.isClosed_compl
                (Set.disjoint_compl_right_iff_subset.mpr hKU)
            let φ : I := ⟨⟨f, hf_supp⟩, fun g ↦ by
              refine ⟨(hf_Icc g).1, ?_⟩
              by_cases hg : g ∈ U
              · simp [hg, (hf_Icc g).2]
              · simp [hg, hf_zero hg]⟩
            refine le_iSup_of_le φ ?_
            rw [← lintegral_indicator_one hKc.isClosed.measurableSet]
            refine lintegral_mono fun g ↦ ?_
            by_cases hg : g ∈ K
            · rw [Set.indicator_of_mem hg, Pi.one_apply]
              change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (f g)
              simp [hf_one hg]
            · simp [hg]

/-- **Null-set transfer**: if `N ⊆ G` has `μG N = 0`, then for `weilQuotientMeasure`-a.e.
`x : G ⧸ H`, the fiber `{h : H | Quotient.out x * (h : G) ∈ N}` has `μH`-measure zero. -/
theorem ae_measure_preimage_eq_zero_of_measure_eq_zero (hH : IsClosed (H : Set G))
    (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular]
    [μH.IsHaarMeasure] [μH.Regular] {N : Set G} (hN : μG N = 0) :
    ∀ᵐ x ∂(weilQuotientMeasure hH μG μH),
      μH {h : H | Quotient.out x * (h : G) ∈ N} = 0 := by
  have hU_exists : ∀ n : ℕ, ∃ U : Set G, N ⊆ U ∧ IsOpen U ∧ μG U < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    refine Set.exists_isOpen_lt_of_lt N _ ?_
    rw [hN]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  choose U hNU hU_open hU_lt using hU_exists
  let F : ℕ → G ⧸ H → ℝ≥0∞ := fun n ↦ quotientLIntegral μH ((U n).indicator 1)
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦
    (lowerSemicontinuous_quotientLIntegral_indicator_isOpen hH μH (hU_open n)).measurable
  let Ginf : G ⧸ H → ℝ≥0∞ := fun x ↦ ⨅ n, F n x
  have hGinf_meas : Measurable Ginf := Measurable.iInf hF_meas
  have hGinf_zero : ∫⁻ x : G ⧸ H, Ginf x ∂(weilQuotientMeasure hH μG μH) = 0 := by
    refine le_antisymm ?_ zero_le
    have hbound : ∀ n : ℕ,
        ∫⁻ x : G ⧸ H, Ginf x ∂(weilQuotientMeasure hH μG μH) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      intro n
      calc
        ∫⁻ x : G ⧸ H, Ginf x ∂(weilQuotientMeasure hH μG μH)
            ≤ ∫⁻ x : G ⧸ H, F n x ∂(weilQuotientMeasure hH μG μH) :=
              lintegral_mono fun x ↦ iInf_le (fun k ↦ F k x) n
        _ = μG (U n) := lintegral_quotientLIntegral_indicator_isOpen hH μG μH (hU_open n)
        _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := (hU_lt n).le
    have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    exact ge_of_tendsto htend (Eventually.of_forall hbound)
  have hae_zero : ∀ᵐ x ∂(weilQuotientMeasure hH μG μH), Ginf x = 0 :=
    (lintegral_eq_zero_iff hGinf_meas).mp hGinf_zero
  filter_upwards [hae_zero] with x hx
  refine le_antisymm ?_ zero_le
  rw [← hx]
  refine le_iInf fun n ↦ ?_
  rw [show F n x = μH {h : H | Quotient.out x * (h : G) ∈ U n} from
    quotientLIntegral_indicator_one μH (hU_open n).measurableSet x]
  exact measure_mono fun h hh ↦ hNU n hh

/-- Transfer of `μG`-almost-everywhere properties to `weilQuotientMeasure`-almost every
`H`-coset. -/
theorem ae_of_ae_weilQuotientMeasure (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {P : G → Prop} (hP : ∀ᵐ g ∂μG, P g) :
    ∀ᵐ x ∂(weilQuotientMeasure hH μG μH), ∀ᵐ h : H ∂μH, P (Quotient.out x * (h : G)) := by
  have hnull : μG {g : G | ¬ P g} = 0 := ae_iff.mp hP
  filter_upwards [ae_measure_preimage_eq_zero_of_measure_eq_zero hH μG μH hnull] with x hx
  rw [ae_iff]
  exact hx

end OpenAndNull

/-! ### Weil's `L¹` quotient integral formula (no σ-finiteness required) -/

section WeilL1Helpers

private lemma tendsto_of_tsum_enorm_sub_lt_top {E : Type*} [NormedAddCommGroup E] {u : ℕ → E}
    {v : E} (hsum : ∑' n, ‖v - u n‖ₑ < ∞) :
    Tendsto u atTop (𝓝 v) := by
  have hen : Tendsto (fun n ↦ ‖v - u n‖ₑ) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum.ne
  have hreal : Tendsto (fun n ↦ ‖v - u n‖) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hen
    simpa [Function.comp_def, toReal_eNorm] using hcomp
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_order.mp hreal).2 ε hε] with n hn
  rwa [dist_comm, dist_eq_norm]

private lemma ae_tendsto_of_lintegral_sub_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E}
    (hf : Integrable f μ) {φ : ℕ → α → E} (hφ_int : ∀ n, Integrable (φ n) μ)
    (hφ_err : ∀ n, ∫⁻ g, ‖f g - φ n g‖ₑ ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    ∀ᵐ g ∂μ, Tendsto (fun n ↦ φ n g) atTop (𝓝 (f g)) := by
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n < ∞ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (by norm_num)
  have hsub_meas : ∀ n, AEMeasurable (fun g ↦ ‖f g - φ n g‖ₑ) μ := fun n ↦
    (hf.aestronglyMeasurable.sub (hφ_int n).aestronglyMeasurable).eNorm
  have hsum_int : ∫⁻ g, (∑' n, ‖f g - φ n g‖ₑ) ∂μ < ∞ := by
    rw [lintegral_tsum hsub_meas]
    exact lt_of_le_of_lt (tsum_le_tsum hφ_err) hgeom
  have hae_fin : ∀ᵐ g ∂μ, ∑' n, ‖f g - φ n g‖ₑ < ∞ :=
    ae_lt_top' (AEMeasurable.tsum hsub_meas) hsum_int.ne
  filter_upwards [hae_fin] with g hg using tendsto_of_tsum_enorm_sub_lt_top hg

end WeilL1Helpers

section WeilL1

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Weil's quotient integral formula on `C_c(G, E)`** for any real Banach space `E`. -/
theorem integral_quotientIntegral_eq_of_hasCompactSupport_vector (hH : IsClosed (H : Set G))
    (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μH.IsHaarMeasure] {f : G → E}
    (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ∫ x : G ⧸ H, quotientIntegral μH f x ∂(weilQuotientMeasure hH μG μH) =
      ∫ g : G, f g ∂μG := by
  have : (weilQuotientMeasure hH μG μH).Regular := weilQuotientMeasure_regular hH μG μH
  have hq_int : Integrable (quotientIntegral μH f) (weilQuotientMeasure hH μG μH) :=
    (continuous_quotientIntegral_of_hasCompactSupport hH μH hfc hfs).integrable_of_hasCompactSupport
      (hasCompactSupport_quotientIntegral hH μH hfs)
  have hf_int : Integrable f μG := hfc.integrable_of_hasCompactSupport hfs
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro L
  rw [← L.integral_comp_comm hq_int, ← L.integral_comp_comm hf_int]
  have hcomm : ∀ x : G ⧸ H,
      L (quotientIntegral μH f x) = quotientIntegral μH (fun g : G ↦ L (f g)) x := fun x ↦ by
    rw [quotientIntegral_def, quotientIntegral_def]
    exact (L.integral_comp_comm (integrable_comp_mul_subtype hH μH hfc hfs (Quotient.out x))).symm
  simp_rw [hcomm]
  exact integral_quotientIntegral_eq_of_hasCompactSupport hH μG μH (L.continuous.comp hfc)
    (hfs.comp_left L.map_zero)

omit [T2Space G] [CompleteSpace E] in
private lemma exists_hasCompactSupport_lintegral_sub_le_locallyCompact {μG : Measure G}
    [μG.Regular] {f : G → E} (hf : Integrable f μG) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ : G → E, HasCompactSupport φ ∧ ∫⁻ g, ‖f g - φ g‖ₑ ∂μG ≤ ε ∧
      Continuous φ ∧ Integrable φ μG := by
  obtain ⟨φ, hφ_supp, hφ_lp, hφ_cont, hφ_mem⟩ :=
    (memLp_one_iff_integrable.mpr hf).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
      ENNReal.one_ne_top hε
  refine ⟨φ, hφ_supp, ?_, hφ_cont, memLp_one_iff_integrable.mp hφ_mem⟩
  rwa [eLpNorm_one_eq_lintegral_eNorm
    ((memLp_one_iff_integrable.mpr hf).sub hφ_mem).aestronglyMeasurable] at hφ_lp

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma exists_quotientLIntegral_majorant {μG : Measure G} {f : G → E}
    (hf : Integrable f μG) (hH : IsClosed (H : Set G)) (μH : Measure H)
    [μG.IsHaarMeasure] [μH.IsHaarMeasure]
    {φ : ℕ → G → E} (hφ_cont : ∀ n, Continuous (φ n))
    (hφ_supp : ∀ n, HasCompactSupport (φ n)) (hφ_int : ∀ n, Integrable (φ n) μG)
    (hφ_err : ∀ n, ∫⁻ g, ‖f g - φ n g‖ₑ ∂μG ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    ∃ M : G → ℝ≥0∞, Measurable M ∧ (∀ n g, ‖φ n g‖ₑ ≤ M g) ∧
      Measurable (quotientLIntegral μH M) ∧
      ∫⁻ x, quotientLIntegral μH M x ∂(weilQuotientMeasure hH μG μH) < ∞ := by
  have : (weilQuotientMeasure hH μG μH).Regular := weilQuotientMeasure_regular hH μG μH
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n < ∞ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (by norm_num)
  let ψ : ℕ → G → E := fun k ↦ match k with
    | 0 => φ 0
    | n + 1 => φ (n + 1) - φ n
  have hψ_cont : ∀ k, Continuous (ψ k) := fun k ↦ by
    cases k with
    | zero => exact hφ_cont 0
    | succ n => exact (hφ_cont (n + 1)).sub (hφ_cont n)
  have hψ_supp : ∀ k, HasCompactSupport (ψ k) := fun k ↦ by
    cases k with
    | zero => exact hφ_supp 0
    | succ n => exact (hφ_supp (n + 1)).sub (hφ_supp n)
  let M : G → ℝ≥0∞ := fun g ↦ ∑' k, ‖ψ k g‖ₑ
  have hφ_le_M : ∀ (n : ℕ) (g : G), ‖φ n g‖ₑ ≤ M g := by
    intro n g
    have htele : φ n g = ∑ k ∈ Finset.range (n + 1), ψ k g := by
      induction n with
      | zero => simp [ψ]
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        simp [ψ]
    rw [htele]
    exact (eNorm_sum_le _ _).trans (sum_le_tsum _)
  have hM_meas : Measurable M :=
    Measurable.tsum fun k ↦ (hψ_cont k).eNorm.measurable
  have hψ_sum_lt_top : ∑' k, ∫⁻ g, ‖ψ k g‖ₑ ∂μG < ∞ := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    refine ENNReal.add_lt_top.mpr ⟨(hφ_int 0).hasFiniteIntegral, ?_⟩
    have hstep : ∀ n : ℕ, ∫⁻ g, ‖ψ (n + 1) g‖ₑ ∂μG ≤
        (2⁻¹ : ℝ≥0∞) ^ n + (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      intro n
      have htri : ∀ g, ‖ψ (n + 1) g‖ₑ ≤ ‖f g - φ n g‖ₑ + ‖f g - φ (n + 1) g‖ₑ := fun g ↦ by
        have hrew : ψ (n + 1) g = (f g - φ n g) - (f g - φ (n + 1) g) := by
          simp [ψ]
        rw [hrew]
        exact eNorm_sub_le
      calc
        ∫⁻ g, ‖ψ (n + 1) g‖ₑ ∂μG
            ≤ ∫⁻ g, (‖f g - φ n g‖ₑ + ‖f g - φ (n + 1) g‖ₑ) ∂μG := lintegral_mono htri
        _ = ∫⁻ g, ‖f g - φ n g‖ₑ ∂μG + ∫⁻ g, ‖f g - φ (n + 1) g‖ₑ ∂μG :=
              lintegral_add_left'
                (hf.aestronglyMeasurable.sub (hφ_int n).aestronglyMeasurable).eNorm _
        _ ≤ (2⁻¹ : ℝ≥0∞) ^ n + (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
              add_le_add (hφ_err n) (hφ_err (n + 1))
    refine lt_of_le_of_lt (tsum_le_tsum hstep) ?_
    rw [tsum_add]
    refine ENNReal.add_lt_top.mpr ⟨hgeom, ?_⟩
    rw [ENNReal.tsum_geometric_add_one]
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.inv_lt_top.mpr (by norm_num))
  let qψ : ℕ → G ⧸ H → ℝ≥0∞ :=
    fun k x ↦ ENNReal.ofReal (quotientIntegral μH (fun g ↦ ‖ψ k g‖) x)
  have hqψ_meas : ∀ k, Measurable (qψ k) := fun k ↦
    (ENNReal.continuous_ofReal.comp
      (continuous_quotientIntegral_of_hasCompactSupport hH μH (hψ_cont k).norm
        (hψ_supp k).norm)).measurable
  have hqM_eq : ∀ x : G ⧸ H, quotientLIntegral μH M x = ∑' k, qψ k x := by
    intro x
    rw [quotientLIntegral_tsum μH fun k ↦
      ((hψ_cont k).comp
        (continuous_const.mul continuous_subtypeVal)).eNorm.measurable.aemeasurable]
    refine tsum_congr fun k ↦ ?_
    have hint :=
      integrable_comp_mul_subtype hH μH (hψ_cont k).norm (hψ_supp k).norm (Quotient.out x)
    dsimp only [qψ]
    rw [quotientIntegral_def,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _)]
    simp [quotientLIntegral_def, ofReal_norm]
  have hqM_meas : Measurable (quotientLIntegral μH M) := by
    rw [funext hqM_eq]
    exact Measurable.tsum hqψ_meas
  have hqM_int : ∫⁻ x, quotientLIntegral μH M x ∂(weilQuotientMeasure hH μG μH) < ∞ := by
    rw [lintegral_congr hqM_eq, lintegral_tsum fun k ↦ (hqψ_meas k).aemeasurable]
    have hterm : ∀ k, ∫⁻ x, qψ k x ∂(weilQuotientMeasure hH μG μH) = ∫⁻ g, ‖ψ k g‖ₑ ∂μG := by
      intro k
      have hq_int := (continuous_quotientIntegral_of_hasCompactSupport hH μH (hψ_cont k).norm
        (hψ_supp k).norm).integrable_of_hasCompactSupport (μ := weilQuotientMeasure hH μG μH)
        (hasCompactSupport_quotientIntegral hH μH (hψ_supp k).norm)
      dsimp only [qψ]
      rw [← ofReal_integral_eq_lintegral_ofReal hq_int
        (ae_of_all _ (quotientIntegral_nonneg μH fun _ ↦ norm_nonneg _)),
        integral_quotientIntegral_eq_of_hasCompactSupport hH μG μH (hψ_cont k).norm
          (hψ_supp k).norm,
        ofReal_integral_eq_lintegral_ofReal
          ((hψ_cont k).norm.integrable_of_hasCompactSupport (hψ_supp k).norm)
          (ae_of_all _ fun _ ↦ norm_nonneg _)]
      simp [ofReal_norm]
    simp_rw [hterm]
    exact hψ_sum_lt_top
  exact ⟨M, hM_meas, hφ_le_M, hqM_meas, hqM_int⟩

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [BorelSpace G] [CompleteSpace E] in
private lemma tendsto_integral_of_lintegral_sub_le {μG : Measure G} {f : G → E}
    (hf : Integrable f μG) {φ : ℕ → G → E} (hφ_int : ∀ n, Integrable (φ n) μG)
    (hφ_err : ∀ n, ∫⁻ g, ‖f g - φ n g‖ₑ ∂μG ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    Tendsto (fun n ↦ ∫ g, φ n g ∂μG) atTop (𝓝 (∫ g, f g ∂μG)) := by
  have hnorm : Tendsto (fun n ↦ ‖∫ g, (f g - φ n g) ∂μG‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
    calc
      ‖∫ g, (f g - φ n g) ∂μG‖
          ≤ (∫⁻ g, ‖f g - φ n g‖ₑ ∂μG).toReal := by
            rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
            exact ENNReal.toReal_mono ((hf.sub (hφ_int n)).hasFiniteIntegral.ne)
              (eNorm_integral_le_lintegral_eNorm _)
      _ ≤ ((2⁻¹ : ℝ≥0∞) ^ n).toReal :=
            ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num)) (hφ_err n)
      _ = (2⁻¹ : ℝ) ^ n := by
            rw [ENNReal.toReal_pow]
            norm_num
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_order.mp hnorm).2 ε hε] with n hn
  rwa [dist_comm, dist_eq_norm, ← integral_sub hf (hφ_int n)]

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
  [CompleteSpace E] in
private lemma integrable_and_tendsto_integral_of_enorm_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → E} {f : α → E} {B : α → ℝ≥0∞}
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hB_meas : Measurable B) (hB_fin : ∫⁻ a, B a ∂μ < ∞)
    (hF_le : ∀ n a, ‖F n a‖ₑ ≤ B a)
    (h_conv : ∀ᵐ a ∂μ, Tendsto (fun n ↦ F n a) atTop (𝓝 (f a))) :
    Integrable f μ ∧ Tendsto (fun n ↦ ∫ a, F n a ∂μ) atTop (𝓝 (∫ a, f a ∂μ)) := by
  have hB_int : Integrable (fun a ↦ (B a).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hB_meas.aemeasurable hB_fin.ne
  have hae_B_fin : ∀ᵐ a ∂μ, B a < ∞ := ae_lt_top hB_meas hB_fin.ne
  have hbound : ∀ n, ∀ᵐ a ∂μ, ‖F n a‖ ≤ (B a).toReal := by
    intro n
    filter_upwards [hae_B_fin] with a ha
    rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    exact ENNReal.toReal_mono ha.ne (hF_le n a)
  have hf_meas : AEStronglyMeasurable f μ := aestronglyMeasurable_of_tendsto_ae atTop hF_meas h_conv
  have hf_bound : ∀ᵐ a ∂μ, ‖f a‖ ≤ (B a).toReal := by
    filter_upwards [h_conv, hae_B_fin] with a hlim ha
    refine le_of_tendsto hlim.norm (Eventually.of_forall fun n ↦ ?_)
    rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    exact ENNReal.toReal_mono ha.ne (hF_le n a)
  exact ⟨hB_int.mono' hf_meas hf_bound,
    tendsto_integral_of_dominated_convergence (fun a ↦ (B a).toReal) hF_meas hB_int hbound h_conv⟩

private lemma integrable_weil_step {μG : Measure G} {f : G → E} (hf : Integrable f μG)
    (hH : IsClosed (H : Set G)) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular]
    [μH.IsHaarMeasure] [μH.Regular]
    (ν : Measure (G ⧸ H)) (hν : ν = weilQuotientMeasure hH μG μH) [ν.Regular] :
    (∀ᵐ x ∂ν, Integrable (fun h : H ↦ f (Quotient.out x * (h : G))) μH) ∧
      Integrable (quotientIntegral μH f) ν ∧
      ∫ x : G ⧸ H, quotientIntegral μH f x ∂ν = ∫ g : G, f g ∂μG := by
  have h2_ne : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have hex : ∀ n : ℕ, ∃ φ : G → E, HasCompactSupport φ ∧
      ∫⁻ g, ‖f g - φ g‖ₑ ∂μG ≤ (2⁻¹ : ℝ≥0∞) ^ n ∧ Continuous φ ∧ Integrable φ μG := fun n ↦
    exists_hasCompactSupport_lintegral_sub_le_locallyCompact hf (pow_ne_zero n h2_ne)
  choose φ hφ_supp hφ_err hφ_cont hφ_int using hex
  have hae_conv_fiber : ∀ᵐ x ∂ν, ∀ᵐ h : H ∂μH,
      Tendsto (fun n ↦ φ n (Quotient.out x * (h : G))) atTop
        (𝓝 (f (Quotient.out x * (h : G)))) := by
    rw [hν]
    exact ae_of_ae_weilQuotientMeasure hH μG μH
      (P := fun g ↦ Tendsto (fun n ↦ φ n g) atTop (𝓝 (f g)))
      (ae_tendsto_of_lintegral_sub_le hf hφ_int hφ_err)
  obtain ⟨M, hM_meas, hφ_le_M, hqM_meas, hqM_int⟩ :=
    exists_quotientLIntegral_majorant hf hH μH hφ_cont hφ_supp hφ_int hφ_err
  rw [← hν] at hqM_int
  have hae_qM_fin : ∀ᵐ x ∂ν, quotientLIntegral μH M x < ∞ := ae_lt_top hqM_meas hqM_int.ne
  have hfiber_both : ∀ᵐ x ∂ν,
      Integrable (fun h : H ↦ f (Quotient.out x * (h : G))) μH ∧
        Tendsto (fun n ↦ quotientIntegral μH (φ n) x) atTop (𝓝 (quotientIntegral μH f x)) := by
    filter_upwards [hae_conv_fiber, hae_qM_fin] with x hx_conv hx_fin
    exact integrable_and_tendsto_integral_of_enorm_le
      (fun n ↦ (integrable_comp_mul_subtype hH μH (hφ_cont n) (hφ_supp n)
        (Quotient.out x)).aestronglyMeasurable)
      (hM_meas.comp (continuous_const.mul continuous_subtypeVal).measurable) hx_fin
      (fun n _ ↦ hφ_le_M n _) hx_conv
  have hqφ_meas : ∀ n, AEStronglyMeasurable (quotientIntegral μH (φ n)) ν := fun n ↦
    ((continuous_quotientIntegral_of_hasCompactSupport hH μH (hφ_cont n)
      (hφ_supp n)).integrable_of_hasCompactSupport
      (hasCompactSupport_quotientIntegral hH μH (hφ_supp n))).aestronglyMeasurable
  have hqφ_le : ∀ n x, ‖quotientIntegral μH (φ n) x‖ₑ ≤ quotientLIntegral μH M x := fun n x ↦
    (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun _ ↦ hφ_le_M n _)
  obtain ⟨hqf_int, htend_quot⟩ := integrable_and_tendsto_integral_of_enorm_le hqφ_meas hqM_meas
    hqM_int hqφ_le (hfiber_both.mono fun _ h ↦ h.2)
  have htend_G : Tendsto (fun n ↦ ∫ g, φ n g ∂μG) atTop (𝓝 (∫ g, f g ∂μG)) :=
    tendsto_integral_of_lintegral_sub_le hf hφ_int hφ_err
  have heq_n : ∀ n, ∫ x, quotientIntegral μH (φ n) x ∂ν = ∫ g, φ n g ∂μG := fun n ↦ by
    rw [hν]
    exact integral_quotientIntegral_eq_of_hasCompactSupport_vector hH μG μH (hφ_cont n) (hφ_supp n)
  simp_rw [heq_n] at htend_quot
  exact ⟨hfiber_both.mono fun _ h ↦ h.1, hqf_int, tendsto_nhds_unique htend_quot htend_G⟩

private theorem integrable_weil_aux {μG : Measure G} {f : G → E} (hf : Integrable f μG)
    (hH : IsClosed (H : Set G)) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular]
    [μH.IsHaarMeasure] [μH.Regular] :
    (∀ᵐ x ∂(weilQuotientMeasure hH μG μH),
        Integrable (fun h : H ↦ f (Quotient.out x * (h : G))) μH) ∧
      Integrable (quotientIntegral μH f) (weilQuotientMeasure hH μG μH) ∧
      ∫ x : G ⧸ H, quotientIntegral μH f x ∂(weilQuotientMeasure hH μG μH) =
        ∫ g : G, f g ∂μG := by
  have : (weilQuotientMeasure hH μG μH).Regular := weilQuotientMeasure_regular hH μG μH
  exact integrable_weil_step hf hH μH (weilQuotientMeasure hH μG μH) rfl

/-- For any `f ∈ L¹(G, E)`, the fiber restriction `h ↦ f (Quotient.out x * h)` is `μH`-integrable
for `weilQuotientMeasure`-almost every `x : G ⧸ H`. -/
theorem Integrable.ae_integrable_mul_subtype {μG : Measure G} {f : G → E} (hf : Integrable f μG)
    (hH : IsClosed (H : Set G)) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular]
    [μH.IsHaarMeasure] [μH.Regular] :
    ∀ᵐ x ∂(weilQuotientMeasure hH μG μH),
      Integrable (fun h : H ↦ f (Quotient.out x * (h : G))) μH :=
  (integrable_weil_aux hf hH μH).1

/-- For any `f ∈ L¹(G, E)`, its orbit average `quotientIntegral μH f` is integrable with respect
to `weilQuotientMeasure`. -/
theorem Integrable.integrable_quotientIntegral {μG : Measure G} {f : G → E} (hf : Integrable f μG)
    (hH : IsClosed (H : Set G)) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular]
    [μH.IsHaarMeasure] [μH.Regular] :
    Integrable (quotientIntegral μH f) (weilQuotientMeasure hH μG μH) :=
  (integrable_weil_aux hf hH μH).2.1

/-- **Weil's `L¹` quotient integral formula**: for any real Banach space `E` and any
`f ∈ L¹(G, E)`, integrating `quotientIntegral μH f` against `weilQuotientMeasure` yields
`∫ g, f g ∂μG`. -/
theorem Integrable.integral_quotientIntegral_eq {μG : Measure G} {f : G → E} (hf : Integrable f μG)
    (hH : IsClosed (H : Set G)) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular]
    [μH.IsHaarMeasure] [μH.Regular] :
    ∫ x : G ⧸ H, quotientIntegral μH f x ∂(weilQuotientMeasure hH μG μH) =
      ∫ g : G, f g ∂μG :=
  (integrable_weil_aux hf hH μH).2.2

end WeilL1

/-! ### σ-Finite theory: Tonelli's theorem, measurability, and converse criterion -/

section SigmaFiniteWeil

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- A locally compact Hausdorff abelian topological group carrying a σ-finite regular Haar measure
is σ-compact. -/
theorem sigmaCompactSpace_of_isHaarMeasure_sigmaFinite (μG : Measure G) [μG.IsHaarMeasure]
    [μG.Regular] [SigmaFinite μG] : SigmaCompactSpace G := by
  have hex : ∀ p : ℕ × ℕ, ∃ C : Set G, C ⊆ spanningSets μG p.1 ∧ IsCompact C ∧
      μG (spanningSets μG p.1 \ C) < ((p.2 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro p
    exact (measurableSet_spanningSets μG p.1).exists_isCompact_sdiff_lt
      (measure_spanningSets_lt_top μG p.1).ne
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  choose C hC_sub hC_comp hC_lt using hex
  let U : Set G := ⋃ p : ℕ × ℕ, C p
  have hUc_null : μG Uᶜ = 0 := by
    have hsub : Uᶜ ⊆ ⋃ n : ℕ, (spanningSets μG n \ ⋃ m : ℕ, C (n, m)) := by
      intro g hg
      obtain ⟨n, hn⟩ : ∃ n, g ∈ spanningSets μG n := by
        have hmem : g ∈ ⋃ i, spanningSets μG i := (iUnion_spanningSets μG).symm ▸ Set.mem_univ g
        exact Set.mem_iUnion.mp hmem
      refine Set.mem_iUnion.mpr ⟨n, hn, fun hmem ↦ hg ?_⟩
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hmem
      exact Set.mem_iUnion.mpr ⟨(n, m), hm⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
    refine le_antisymm ?_ zero_le
    have hbound : ∀ m : ℕ,
        μG (spanningSets μG n \ ⋃ k : ℕ, C (n, k)) ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun m ↦
      (measure_mono (Set.sdiff_subset_sdiff_right (Set.subset_iUnion (fun k ↦ C (n, k)) m))).trans
        (hC_lt (n, m)).le
    have htend : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    exact ge_of_tendsto htend (Eventually.of_forall hbound)
  obtain ⟨V, hVc, hVnhds⟩ := exists_compact_mem_nhds (1 : G)
  have hcover : (⋃ p : ℕ × ℕ, C p * V⁻¹) = Set.univ := by
    ext g
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    let W : Set G := g • interior V
    have hW_open : IsOpen W := isOpen_interior.smul g
    have hW_ne : W.Nonempty := ⟨g, 1, mem_interior_iff_mem_nhds.mpr hVnhds, by simp⟩
    have hW_pos : μG W ≠ 0 := hW_open.measure_ne_zero μG hW_ne
    have hinter : (W ∩ U).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hsub : W ⊆ Uᶜ := Set.subset_compl_iff_disjoint_right.mpr
        (Set.disjoint_iff_inter_eq_empty.mpr h)
      exact hW_pos (measure_mono_null hsub hUc_null)
    obtain ⟨y, ⟨v, hv, rfl⟩, hyU⟩ := hinter
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hyU
    refine ⟨p, g * v, hp, v⁻¹, Set.inv_mem_inv.mpr (interior_subset hv), by simp⟩
  let e : ℕ ≃ ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ)).symm
  refine ⟨⟨fun k ↦ C (e k) * V⁻¹, fun k ↦ (hC_comp (e k)).mul hVc.inv, ?_⟩⟩
  rw [← hcover]
  ext g
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨p, hp⟩ ↦ ⟨e.symm p, by simpa using hp⟩⟩

variable {H : Subgroup G} [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

private lemma quotientLIntegral_indicator_inter_open (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular] [μH.IsHaarMeasure] [μH.Regular]
    {W : Set G} (hW : IsOpen W) (hW_fin : μG W < ∞) {A : Set G} (hA : MeasurableSet A) :
    AEMeasurable (quotientLIntegral μH ((A ∩ W).indicator 1)) (weilQuotientMeasure hH μG μH) ∧
      ∫⁻ x : G ⧸ H, quotientLIntegral μH ((A ∩ W).indicator 1) x
          ∂(weilQuotientMeasure hH μG μH) = μG (A ∩ W) := by
  let ν := weilQuotientMeasure hH μG μH
  have hW_lsc := lowerSemicontinuous_quotientLIntegral_indicator_isOpen hH μH hW
  have hW_int : ∫⁻ x, quotientLIntegral μH (W.indicator 1) x ∂ν = μG W :=
    lintegral_quotientLIntegral_indicator_isOpen hH μG μH hW
  have hae_W_fin : ∀ᵐ x ∂ν, quotientLIntegral μH (W.indicator 1) x < ∞ :=
    ae_lt_top hW_lsc.measurable (hW_int.trans_lt hW_fin).ne
  refine MeasurableSpace.induction_on_inter BorelSpace.measurable_eq isPiSystem_isOpen
    (C := fun A _ ↦ AEMeasurable (quotientLIntegral μH ((A ∩ W).indicator 1)) ν ∧
      ∫⁻ x : G ⧸ H, quotientLIntegral μH ((A ∩ W).indicator 1) x ∂ν = μG (A ∩ W))
    ?_ ?_ ?_ ?_ A hA
  · have hzero : quotientLIntegral μH ((∅ ∩ W).indicator 1) = fun _ ↦ 0 := by
      ext x
      simp [quotientLIntegral_def]
    rw [hzero]
    exact ⟨aemeasurable_const, by simp⟩
  · intro U hU
    exact ⟨(lowerSemicontinuous_quotientLIntegral_indicator_isOpen hH μH
      (hU.inter hW)).measurable.aemeasurable,
      lintegral_quotientLIntegral_indicator_isOpen hH μG μH (hU.inter hW)⟩
  · intro A hA ih
    have hsum_pt : ∀ x : G ⧸ H,
        quotientLIntegral μH ((Aᶜ ∩ W).indicator 1) x +
          quotientLIntegral μH ((A ∩ W).indicator 1) x =
          quotientLIntegral μH (W.indicator 1) x := by
      intro x
      have hmeas_AcW : Measurable fun h : H ↦
          ((Aᶜ ∩ W).indicator (1 : G → ℝ≥0∞)) (Quotient.out x * (h : G)) :=
        (measurable_const.indicator (hA.compl.inter hW.measurableSet)).comp
          (continuous_const.mul continuous_subtypeVal).measurable
      rw [← quotientLIntegral_add μH hmeas_AcW.aemeasurable]
      congr 1
      ext g
      by_cases hgW : g ∈ W <;> by_cases hgA : g ∈ A <;> simp [hgW, hgA]
    have hae_sub : quotientLIntegral μH ((Aᶜ ∩ W).indicator 1) =ᵐ[ν]
        fun x ↦ quotientLIntegral μH (W.indicator 1) x -
          quotientLIntegral μH ((A ∩ W).indicator 1) x := by
      filter_upwards [hae_W_fin] with x hx
      have hA_ne : quotientLIntegral μH ((A ∩ W).indicator 1) x ≠ ∞ := by
        refine ne_top_of_le_ne_top hx.ne ?_
        rw [← hsum_pt x]
        exact le_add_self
      exact ENNReal.eq_sub_of_add_eq hA_ne (hsum_pt x)
    have hAc_meas : AEMeasurable (quotientLIntegral μH ((Aᶜ ∩ W).indicator 1)) ν :=
      (hW_lsc.measurable.aemeasurable.sub ih.1).congr hae_sub.symm
    refine ⟨hAc_meas, ?_⟩
    have hadd_int :
        ∫⁻ x, quotientLIntegral μH ((Aᶜ ∩ W).indicator 1) x ∂ν +
          ∫⁻ x, quotientLIntegral μH ((A ∩ W).indicator 1) x ∂ν = μG W := by
      rw [← lintegral_add_left' hAc_meas]
      simp_rw [hsum_pt]
      exact hW_int
    have hadd_μG : μG (Aᶜ ∩ W) + μG (A ∩ W) = μG W := by
      rw [← measure_union (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        disjoint_compl_left) (hA.inter hW.measurableSet)]
      congr 1
      ext g
      by_cases hgA : g ∈ A <;> simp [hgA]
    have hfin_AW : μG (A ∩ W) ≠ ∞ :=
      (measure_mono Set.inter_subset_right).trans_lt hW_fin |>.ne
    rw [ih.2, ← hadd_μG] at hadd_int
    exact (ENNReal.add_left_inj hfin_AW).mp hadd_int
  · intro f hdisj hf_meas ih
    have hsum_pt : ∀ x : G ⧸ H,
        quotientLIntegral μH (((⋃ i, f i) ∩ W).indicator 1) x =
          ∑' i, quotientLIntegral μH ((f i ∩ W).indicator 1) x := by
      intro x
      have hmeas_i : ∀ i, AEMeasurable (fun h : H ↦
          ((f i ∩ W).indicator (1 : G → ℝ≥0∞)) (Quotient.out x * (h : G))) μH := fun i ↦
        ((measurable_const.indicator ((hf_meas i).inter hW.measurableSet)).comp
          (continuous_const.mul continuous_subtypeVal).measurable).aemeasurable
      rw [← quotientLIntegral_tsum μH hmeas_i]
      congr 1
      ext g
      by_cases hg : g ∈ (⋃ i, f i) ∩ W
      · obtain ⟨⟨i, hi⟩, hgW⟩ := Set.mem_iUnion.mp hg.1, hg.2
        rw [Set.indicator_of_mem hg, Pi.one_apply, tsum_eq_single i]
        · simp [hi, hgW]
        · intro j hj
          have hnot : g ∉ f j := Set.disjoint_left.mp (hdisj hj.symm) hi
          simp [hnot]
      · rw [Set.indicator_of_notMem hg]
        symm
        refine tsum_eq_zero_iff.mpr fun i ↦ ?_
        have hnot : g ∉ f i ∩ W := fun h ↦ hg ⟨Set.mem_iUnion.mpr ⟨i, h.1⟩, h.2⟩
        simp [hnot]
    refine ⟨?_, ?_⟩
    · rw [funext hsum_pt]
      exact AEMeasurable.tsum fun i ↦ (ih i).1
    · rw [lintegral_congr hsum_pt, lintegral_tsum fun i ↦ (ih i).1]
      simp_rw [fun i ↦ (ih i).2]
      rw [Set.iUnion_inter, measure_iUnion]
      · exact fun i j hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
      · exact fun i ↦ (hf_meas i).inter hW.measurableSet

private lemma quotientLIntegral_indicator_measurableSet (hH : IsClosed (H : Set G))
    (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular] [SigmaFinite μG]
    [μH.IsHaarMeasure] [μH.Regular] {A : Set G} (hA : MeasurableSet A) :
    AEMeasurable (quotientLIntegral μH (A.indicator 1)) (weilQuotientMeasure hH μG μH) ∧
      ∫⁻ x : G ⧸ H, quotientLIntegral μH (A.indicator 1) x
          ∂(weilQuotientMeasure hH μG μH) = μG A := by
  have : SigmaCompactSpace G := sigmaCompactSpace_of_isHaarMeasure_sigmaFinite μG
  let K : CompactExhaustion G := CompactExhaustion.choice G
  let W : ℕ → Set G := fun n ↦ interior (K (n + 1))
  have hW_open : ∀ n, IsOpen (W n) := fun _ ↦ isOpen_interior
  have hW_mono : Monotone W := fun _ _ hnm ↦ interior_mono (K.subset (Nat.add_le_add_right hnm 1))
  have hW_fin : ∀ n, μG (W n) < ∞ := fun n ↦
    (measure_mono interior_subset).trans_lt (K.isCompact (n + 1)).measure_lt_top
  have hW_union : ⋃ n, W n = Set.univ := by
    ext g
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    exact ⟨K.find g, K.subset_interior_succ _ (K.mem_find g)⟩
  have hpt : ∀ g : G, A.indicator (1 : G → ℝ≥0∞) g = ⨆ n, ((A ∩ W n).indicator 1) g := by
    intro g
    refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_indicator_of_subset
      Set.inter_subset_left (fun _ ↦ zero_le) g)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hW_union.symm ▸ Set.mem_univ g)
    refine le_iSup_of_le n ?_
    by_cases hg : g ∈ A <;> simp [hg, hn]
  have hq_eq : ∀ x : G ⧸ H, quotientLIntegral μH (A.indicator 1) x =
      ⨆ n, quotientLIntegral μH ((A ∩ W n).indicator 1) x := by
    intro x
    rw [show A.indicator (1 : G → ℝ≥0∞) = fun g ↦ ⨆ n, ((A ∩ W n).indicator 1) g from funext hpt]
    exact quotientLIntegral_iSup μH
      (fun n ↦ ((measurable_const.indicator (hA.inter (hW_open n).measurableSet)).comp
        (continuous_const.mul continuous_subtypeVal).measurable).aemeasurable)
      fun _ _ hnm g ↦ Set.indicator_le_indicator_of_subset
        (Set.inter_subset_inter_right A (hW_mono hnm)) (fun _ ↦ zero_le) g
  have hpiece : ∀ n,
      AEMeasurable (quotientLIntegral μH ((A ∩ W n).indicator 1)) (weilQuotientMeasure hH μG μH) ∧
        ∫⁻ x, quotientLIntegral μH ((A ∩ W n).indicator 1) x ∂(weilQuotientMeasure hH μG μH) =
          μG (A ∩ W n) := fun n ↦
    quotientLIntegral_indicator_inter_open hH μG μH (hW_open n) (hW_fin n) hA
  refine ⟨?_, ?_⟩
  · rw [funext hq_eq]
    exact AEMeasurable.iSup fun n ↦ (hpiece n).1
  · rw [lintegral_congr hq_eq, lintegral_iSup' (fun n ↦ (hpiece n).1)
      (ae_of_all _ fun x _ _ hnm ↦ quotientLIntegral_mono μH (fun g ↦
        Set.indicator_le_indicator_of_subset (Set.inter_subset_inter_right A (hW_mono hnm))
          (fun _ ↦ zero_le) g) x)]
    simp_rw [fun n ↦ (hpiece n).2]
    rw [← Monotone.measure_iUnion (fun _ _ hnm ↦ Set.inter_subset_inter_right A (hW_mono hnm)),
      ← Set.inter_iUnion, hW_union, Set.inter_univ]

private lemma quotientLIntegral_measurable_aux (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular] [SigmaFinite μG]
    [μH.IsHaarMeasure] [μH.Regular] {f : G → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (quotientLIntegral μH f) (weilQuotientMeasure hH μG μH) ∧
      ∫⁻ x : G ⧸ H, quotientLIntegral μH f x ∂(weilQuotientMeasure hH μG μH) =
        ∫⁻ g : G, f g ∂μG := by
  let ν := weilQuotientMeasure hH μG μH
  have hsimple : ∀ s : SimpleFunc G ℝ≥0∞,
      AEMeasurable (quotientLIntegral μH s) ν ∧
        ∫⁻ x, quotientLIntegral μH s x ∂ν = ∫⁻ g, s g ∂μG := by
    intro s
    induction s using SimpleFunc.induction with
    | const c hs =>
      rename_i t
      have hfun : (⇑(SimpleFunc.piecewise t hs (SimpleFunc.const G c) (SimpleFunc.const G 0)) :
          G → ℝ≥0∞) = fun g ↦ c * t.indicator 1 g := by
        ext g
        by_cases hg : g ∈ t <;> simp [hg]
      have hpiece := quotientLIntegral_indicator_measurableSet hH μG μH hs
      have hq : quotientLIntegral μH
          (⇑(SimpleFunc.piecewise t hs (SimpleFunc.const G c) (SimpleFunc.const G 0))) =
          fun x ↦ c * quotientLIntegral μH (t.indicator 1) x := by
        ext x
        rw [hfun]
        exact quotientLIntegral_const_mul μH c
          ((measurable_const.indicator hs).comp
            (continuous_const.mul continuous_subtypeVal).measurable).aemeasurable
      rw [hq, hfun]
      refine ⟨hpiece.1.const_mul c, ?_⟩
      dsimp only
      rw [lintegral_const_mul'' c hpiece.1, hpiece.2,
        lintegral_const_mul c (f := t.indicator 1) (measurable_const.indicator hs),
        lintegral_indicator_one hs]
    | add _ ih₁ ih₂ =>
      rename_i s₁ s₂ _
      have hq : quotientLIntegral μH (⇑(s₁ + s₂)) =
          quotientLIntegral μH (⇑s₁) + quotientLIntegral μH (⇑s₂) := by
        ext x
        exact quotientLIntegral_add μH
          (s₁.measurable.comp (continuous_const.mul continuous_subtypeVal).measurable).aemeasurable
      rw [hq]
      refine ⟨ih₁.1.add ih₂.1, ?_⟩
      rw [Pi.add_def, lintegral_add_left' ih₁.1, ih₁.2, ih₂.2,
        ← lintegral_add_left s₁.measurable]
      rfl
  have hq_eq : ∀ x : G ⧸ H, quotientLIntegral μH f x =
      ⨆ n, quotientLIntegral μH (⇑(SimpleFunc.eapprox f n)) x := by
    intro x
    have hsup : f = fun g ↦ ⨆ n, (SimpleFunc.eapprox f n : G → ℝ≥0∞) g :=
      funext fun g ↦ (SimpleFunc.iSup_eapprox_apply hf g).symm
    conv_lhs => rw [hsup]
    exact quotientLIntegral_iSup μH
      (fun n ↦ ((SimpleFunc.eapprox f n).measurable.comp
        (continuous_const.mul continuous_subtypeVal).measurable).aemeasurable)
      (fun _ _ hnm g ↦ SimpleFunc.monotone_eapprox f hnm g)
  refine ⟨?_, ?_⟩
  · rw [funext hq_eq]
    exact AEMeasurable.iSup fun n ↦ (hsimple (SimpleFunc.eapprox f n)).1
  · rw [lintegral_congr hq_eq,
      lintegral_iSup' (fun n ↦ (hsimple (SimpleFunc.eapprox f n)).1)
        (ae_of_all _ fun x _ _ hnm ↦ quotientLIntegral_mono μH
          (fun g ↦ SimpleFunc.monotone_eapprox f hnm g) x)]
    simp_rw [fun n ↦ (hsimple (SimpleFunc.eapprox f n)).2]
    rw [← lintegral_iSup (fun n ↦ (SimpleFunc.eapprox f n).measurable)
      (fun _ _ hnm g ↦ SimpleFunc.monotone_eapprox f hnm g)]
    exact lintegral_congr (SimpleFunc.iSup_eapprox_apply hf)

/-- Under `[SigmaFinite μG]`, the orbit average `quotientLIntegral μH g` of any `AEMeasurable`
function `g : G → ℝ≥0∞` is `AEMeasurable` with respect to `weilQuotientMeasure`. -/
theorem aemeasurable_quotientLIntegral (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular] [SigmaFinite μG]
    [μH.IsHaarMeasure] [μH.Regular] {g : G → ℝ≥0∞} (hg : AEMeasurable g μG) :
    AEMeasurable (quotientLIntegral μH g) (weilQuotientMeasure hH μG μH) := by
  have hmk := quotientLIntegral_measurable_aux hH μG μH hg.measurable_mk
  have hae : quotientLIntegral μH (hg.mk g) =ᵐ[weilQuotientMeasure hH μG μH]
      quotientLIntegral μH g := by
    filter_upwards [ae_of_ae_weilQuotientMeasure hH μG μH hg.ae_eq_mk] with x hx
    exact lintegral_congr_ae (hx.mono fun _ h ↦ h.symm)
  exact hmk.1.congr hae

/-- **Tonelli's quotient integral formula**: under `[SigmaFinite μG]`, for any `AEMeasurable`
function `g : G → ℝ≥0∞`, integrating `quotientLIntegral μH g` against `weilQuotientMeasure` yields
`∫⁻ a, g a ∂μG`. -/
theorem lintegral_quotientLIntegral_eq (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular] [SigmaFinite μG]
    [μH.IsHaarMeasure] [μH.Regular] {g : G → ℝ≥0∞} (hg : AEMeasurable g μG) :
    ∫⁻ x : G ⧸ H, quotientLIntegral μH g x ∂(weilQuotientMeasure hH μG μH) =
      ∫⁻ a : G, g a ∂μG := by
  have hmk := quotientLIntegral_measurable_aux hH μG μH hg.measurable_mk
  have hae : quotientLIntegral μH g =ᵐ[weilQuotientMeasure hH μG μH]
      quotientLIntegral μH (hg.mk g) := by
    filter_upwards [ae_of_ae_weilQuotientMeasure hH μG μH hg.ae_eq_mk] with x hx
    exact lintegral_congr_ae hx
  rw [lintegral_congr_ae hae, hmk.2, lintegral_congr_ae hg.ae_eq_mk.symm]

/-- Under `[SigmaFinite μG]`, the preimage in `G` of a `weilQuotientMeasure`-null set in `G ⧸ H`
is `μG`-null. -/
theorem measure_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero (hH : IsClosed (H : Set G))
    (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular] [SigmaFinite μG]
    [μH.IsHaarMeasure] [μH.Regular] {T : Set (G ⧸ H)}
    (hT : weilQuotientMeasure hH μG μH T = 0) :
    μG ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' T) = 0 := by
  let ν := weilQuotientMeasure hH μG μH
  let T' : Set (G ⧸ H) := toMeasurable ν T
  have hT'_meas : MeasurableSet T' := measurableSet_toMeasurable ν T
  have hT'_null : ν T' = 0 := by rw [measure_toMeasurable, hT]
  let A : Set G := (QuotientGroup.mk : G → G ⧸ H) ⁻¹' T'
  have hA_meas : MeasurableSet A := hT'_meas.preimage QuotientGroup.continuous_mk.measurable
  have hae_zero : quotientLIntegral μH (A.indicator 1) =ᵐ[ν] 0 := by
    have hnot : ∀ᵐ x ∂ν, x ∉ T' := by
      rw [ae_iff]
      simpa using hT'_null
    filter_upwards [hnot] with x hx
    rw [quotientLIntegral_def]
    have hzero : ∀ h : H, A.indicator (1 : G → ℝ≥0∞) (Quotient.out x * (h : G)) = 0 := by
      intro h
      refine Set.indicator_of_notMem (fun hmem ↦ hx ?_) _
      have hmk : ((Quotient.out x * (h : G) : G) : G ⧸ H) = x := by
        rw [QuotientGroup.mk_mul, QuotientGroup.out_eq',
          (QuotientGroup.eq_one_iff (h : G)).mpr h.property, mul_one]
      simpa [A, hmk] using hmem
    simp [hzero]
  have hA_zero : μG A = 0 := by
    rw [← (quotientLIntegral_indicator_measurableSet hH μG μH hA_meas).2,
      lintegral_congr_ae hae_zero]
    simp
  exact measure_mono_null (Set.preimage_mono (subset_toMeasurable ν T)) hA_zero

/-- Under `[SigmaFinite μG]`, for any `f ∈ L¹(G, E)`, the fiber restriction `h ↦ f (g * h)` is
`μH`-integrable for `μG`-almost every `g : G`. -/
theorem Integrable.ae_integrable_mul_subtype_group {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μG : Measure G} {f : G → E} (hf : Integrable f μG)
    (hH : IsClosed (H : Set G)) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular] [SigmaFinite μG]
    [μH.IsHaarMeasure] [μH.Regular] :
    ∀ᵐ g ∂μG, Integrable (fun h : H ↦ f (g * (h : G))) μH := by
  let T : Set (G ⧸ H) := {x | ¬ Integrable (fun h : H ↦ f (Quotient.out x * (h : G))) μH}
  have hT_null : weilQuotientMeasure hH μG μH T = 0 :=
    ae_iff.mp (hf.ae_integrable_mul_subtype hH μH)
  have hpre_null :=
    measure_preimage_mk_eq_zero_of_weilQuotientMeasure_eq_zero hH μG μH hT_null
  rw [ae_iff]
  refine measure_mono_null (fun g hg ↦ ?_) hpre_null
  change ¬ Integrable (fun h : H ↦ f (Quotient.out (g : G ⧸ H) * (h : G))) μH
  intro hint
  apply hg
  have hrel : (Quotient.out (g : G ⧸ H))⁻¹ * g ∈ H := by
    rw [← QuotientGroup.eq]
    exact QuotientGroup.out_eq' (g : G ⧸ H)
  let h₀ : H := ⟨(Quotient.out (g : G ⧸ H))⁻¹ * g, hrel⟩
  have hmul : (fun h : H ↦ f (g * (h : G))) =
      fun h : H ↦ f (Quotient.out (g : G ⧸ H) * ((h₀ * h : H) : G)) := by
    ext h
    simp [h₀, mul_assoc]
  rw [hmul]
  exact hint.comp_mul_left h₀

section ConverseAndMeasurability

/-- **Converse Tonelli integrability criterion** (`lintegral` form): under `[SigmaFinite μG]`, if
`f : G → E` is `AEStronglyMeasurable` and the iterated Lebesgue integral of `‖f‖ₑ` over `H` and
`G ⧸ H` is finite, then `f` is `μG`-integrable. -/
theorem integrable_of_lintegral_quotientLIntegral_lt_top {E : Type*} [NormedAddCommGroup E]
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular]
    [SigmaFinite μG] [μH.IsHaarMeasure] [μH.Regular] {f : G → E}
    (hf : AEStronglyMeasurable f μG)
    (hfin : ∫⁻ x : G ⧸ H, quotientLIntegral μH (fun a ↦ ‖f a‖ₑ) x
        ∂(weilQuotientMeasure hH μG μH) < ∞) :
    Integrable f μG := by
  refine ⟨hf, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_quotientLIntegral_eq hH μG μH hf.eNorm]
  exact hfin

/-- **Converse Tonelli integrability criterion** (Bochner norm-integral form): under
`[SigmaFinite μG]`, if `f : G → E` is `AEStronglyMeasurable`, `h ↦ ‖f (x * h)‖` is `μH`-integrable
for `weilQuotientMeasure`-a.e. `x`, and `x ↦ ∫ h, ‖f (x * h)‖ ∂μH` is `weilQuotientMeasure`-
integrable, then `f` is `μG`-integrable. -/
theorem integrable_of_integrable_quotientIntegral_norm {E : Type*} [NormedAddCommGroup E]
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular]
    [SigmaFinite μG] [μH.IsHaarMeasure] [μH.Regular] {f : G → E}
    (hf : AEStronglyMeasurable f μG)
    (hf_fiber : ∀ᵐ x ∂(weilQuotientMeasure hH μG μH),
      Integrable (fun h : H ↦ ‖f (Quotient.out x * (h : G))‖) μH)
    (hf_quot : Integrable (fun x : G ⧸ H ↦ ∫ h : H, ‖f (Quotient.out x * (h : G))‖ ∂μH)
      (weilQuotientMeasure hH μG μH)) :
    Integrable f μG := by
  refine integrable_of_lintegral_quotientLIntegral_lt_top hH μG μH hf ?_
  have hae : (fun x : G ⧸ H ↦ quotientLIntegral μH (fun a ↦ ‖f a‖ₑ) x) =ᵐ[
      weilQuotientMeasure hH μG μH]
      fun x : G ⧸ H ↦ ‖∫ h : H, ‖f (Quotient.out x * (h : G))‖ ∂μH‖ₑ := by
    filter_upwards [hf_fiber] with x hx
    rw [quotientLIntegral_def,
      Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ fun _ ↦ norm_nonneg _)]
    simp
  rw [lintegral_congr_ae hae]
  exact hf_quot.hasFiniteIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Under `[SigmaFinite μG]`, for any `AEStronglyMeasurable` function `f : G → E`, its orbit
average `quotientIntegral μH f` is `AEStronglyMeasurable` with respect to `weilQuotientMeasure`. -/
theorem aestronglyMeasurable_quotientIntegral (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular] [SigmaFinite μG]
    [μH.IsHaarMeasure] [μH.Regular] {f : G → E} (hf : AEStronglyMeasurable f μG) :
    AEStronglyMeasurable (quotientIntegral μH f) (weilQuotientMeasure hH μG μH) := by
  let ν := weilQuotientMeasure hH μG μH
  let f' : G → E := hf.mk f
  have hf'_sm : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have hae_q : quotientIntegral μH f' =ᵐ[ν] quotientIntegral μH f := by
    filter_upwards [ae_of_ae_weilQuotientMeasure hH μG μH hf.ae_eq_mk] with x hx
    exact integral_congr_ae (hx.mono fun _ h ↦ h.symm)
  refine AEStronglyMeasurable.congr ?_ hae_q
  have : SigmaCompactSpace G := sigmaCompactSpace_of_isHaarMeasure_sigmaFinite μG
  let K : CompactExhaustion G := CompactExhaustion.choice G
  let W : ℕ → Set G := fun n ↦ interior (K (n + 1))
  have hW_open : ∀ n, IsOpen (W n) := fun _ ↦ isOpen_interior
  have hW_fin : ∀ n, μG (W n) < ∞ := fun n ↦
    (measure_mono interior_subset).trans_lt (K.isCompact (n + 1)).measure_lt_top
  let A : ℕ → Set G := fun n ↦ W n ∩ {g : G | ‖f' g‖ ≤ (n : ℝ)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    (hW_open n).measurableSet.inter (measurableSet_le hf'_sm.norm.measurable measurable_const)
  let fn : ℕ → G → E := fun n ↦ (A n).indicator f'
  have hfn_int : ∀ n, Integrable (fn n) μG := by
    intro n
    have hbound_int : Integrable ((W n).indicator (fun _ : G ↦ (n : ℝ))) μG :=
      (integrableOn_const (hW_fin n).ne).integrable_indicator (hW_open n).measurableSet
    refine hbound_int.mono' (hf'_sm.indicator (hA_meas n)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    by_cases hg : g ∈ A n
    · simp only [fn, Set.indicator_of_mem hg, Set.indicator_of_mem hg.1]
      exact hg.2
    · simp only [fn, Set.indicator_of_notMem hg, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg n) g
  let S : Set (G ⧸ H) := {x : G ⧸ H | quotientLIntegral μH (fun g ↦ ‖f' g‖ₑ) x < ∞}
  have hS_null : NullMeasurableSet S ν :=
    (aemeasurable_quotientLIntegral hH μG μH hf'_sm.eNorm.aemeasurable).nullMeasurable
      measurableSet_Iio
  have hfn_q_meas : ∀ n, AEStronglyMeasurable (S.indicator (quotientIntegral μH (fn n))) ν :=
    fun n ↦ ((hfn_int n).integrable_quotientIntegral hH μH).aestronglyMeasurable.indicator₀ hS_null
  refine aestronglyMeasurable_of_tendsto_ae atTop hfn_q_meas (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx]
    have hfx_sm : StronglyMeasurable (fun h : H ↦ f' (Quotient.out x * (h : G))) :=
      hf'_sm.comp_measurable (continuous_const.mul continuous_subtypeVal).measurable
    have hfx_int : Integrable (fun h : H ↦ f' (Quotient.out x * (h : G))) μH :=
      ⟨hfx_sm.aestronglyMeasurable, hx⟩
    refine tendsto_integral_of_dominated_convergence (fun h : H ↦ ‖f' (Quotient.out x * (h : G))‖)
      (fun n ↦ ((hf'_sm.indicator (hA_meas n)).comp_measurable
        (continuous_const.mul continuous_subtypeVal).measurable).aestronglyMeasurable)
      hfx_int.norm (fun n ↦ ae_of_all _ fun h ↦ ?_) (ae_of_all _ fun h ↦ ?_)
    · by_cases hh : Quotient.out x * (h : G) ∈ A n <;> simp [fn, hh]
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖f' (Quotient.out x * (h : G))‖
      refine tendsto_atTop_of_eventually_const (i₀ := max (K.find (Quotient.out x * (h : G))) N)
        fun n hn ↦ ?_
      have hW_mem : Quotient.out x * (h : G) ∈ W n :=
        interior_mono (K.subset (Nat.add_le_add_right (le_trans (le_max_left _ _) hn) 1))
          (K.subset_interior_succ _ (K.mem_find _))
      have hnorm_le : ‖f' (Quotient.out x * (h : G))‖ ≤ (n : ℝ) :=
        hN.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
      simp [fn, A, hW_mem, hnorm_le]
  · have hnot_int : ¬ Integrable (fun h : H ↦ f' (Quotient.out x * (h : G))) μH := fun hi ↦
      hx hi.hasFiniteIntegral
    simp [Set.indicator_of_notMem hx, quotientIntegral_def, integral_undef hnot_int]

/-- Under `[SigmaFinite μG]`, for any Borel measurable function `f : G → E` into a
second-countable real Banach space `E` (such as `ℝ` or `ℂ`), its orbit average
`quotientIntegral μH f` is `AEStronglyMeasurable` with respect to `weilQuotientMeasure`. -/
theorem aestronglyMeasurable_quotientIntegral_of_measurable [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (hH : IsClosed (H : Set G)) (μG : Measure G)
    (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular] [SigmaFinite μG]
    [μH.IsHaarMeasure] [μH.Regular] {f : G → E} (hf : Measurable f) :
    AEStronglyMeasurable (quotientIntegral μH f) (weilQuotientMeasure hH μG μH) :=
  aestronglyMeasurable_quotientIntegral hH μG μH hf.aestronglyMeasurable

/-- Under `[SigmaFinite μG]`, if `f : G → E` is `AEStronglyMeasurable` and the iterated Lebesgue
integral of `‖f‖ₑ` over `H` and `G ⧸ H` is finite, then Weil's quotient integral formula holds
for `f`. -/
theorem integral_quotientIntegral_eq_of_lintegral_quotientLIntegral_lt_top
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular]
    [SigmaFinite μG] [μH.IsHaarMeasure] [μH.Regular] {f : G → E} (hf : AEStronglyMeasurable f μG)
    (hfin : ∫⁻ x : G ⧸ H, quotientLIntegral μH (fun a ↦ ‖f a‖ₑ) x
        ∂(weilQuotientMeasure hH μG μH) < ∞) :
    ∫ x : G ⧸ H, quotientIntegral μH f x ∂(weilQuotientMeasure hH μG μH) =
      ∫ g : G, f g ∂μG :=
  (integrable_of_lintegral_quotientLIntegral_lt_top hH μG μH hf hfin).integral_quotientIntegral_eq
    hH μH

/-- Under `[SigmaFinite μG]`, if `f : G → E` is `AEStronglyMeasurable` and the iterated Bochner
integral `∫ x, ∫ h, ‖f (x * h)‖ ∂μH ∂ν` converges, then Weil's quotient integral formula holds
for `f`. -/
theorem integral_quotientIntegral_eq_of_integrable_quotientIntegral_norm
    (hH : IsClosed (H : Set G)) (μG : Measure G) (μH : Measure H) [μG.IsHaarMeasure] [μG.Regular]
    [SigmaFinite μG] [μH.IsHaarMeasure] [μH.Regular] {f : G → E} (hf : AEStronglyMeasurable f μG)
    (hf_fiber : ∀ᵐ x ∂(weilQuotientMeasure hH μG μH),
      Integrable (fun h : H ↦ ‖f (Quotient.out x * (h : G))‖) μH)
    (hf_quot : Integrable (fun x : G ⧸ H ↦ ∫ h : H, ‖f (Quotient.out x * (h : G))‖ ∂μH)
      (weilQuotientMeasure hH μG μH)) :
    ∫ x : G ⧸ H, quotientIntegral μH f x ∂(weilQuotientMeasure hH μG μH) =
      ∫ g : G, f g ∂μG :=
  (integrable_of_integrable_quotientIntegral_norm hH μG μH hf hf_fiber
    hf_quot).integral_quotientIntegral_eq hH μH

end ConverseAndMeasurability

end SigmaFiniteWeil

end

end MeasureTheory
