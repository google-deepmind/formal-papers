module

public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.BetaConcentration
import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Smirnov Intermediate Uniform Order-Statistic Central Limit Theorem

This module proves Smirnov's central limit theorem for intermediate uniform order statistics
via the Gamma-ratio representation of the Beta law (`TauCeti.Probability.map_div_add_gammaMeasure`),
the classical i.i.d. CLT on `expMeasure 1`, and Slutsky's theorem (`PolyaSlutsky`).

## Main declarations

* `ProbabilityTheory.tendstoInDistribution_smirnov_thresholdOrderStat`:
  for i.i.d. real random variables `X` with continuous common CDF `F` and intermediate sequence
  `0 < k m < n m`, `k m → ∞`, `k m / n m → 0`,
  `(n m / √(k m)) * ((1 - F (thresholdOrderStat X (n m) (k m))) - k m / n m) ⟹ 𝒩(0, 1)`.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

section SmirnovCLT

private lemma measurableSet_ge_abs_sub (c d : ℝ) : MeasurableSet {x : ℝ | c ≤ |x - d|} :=
  measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const))

private lemma tendsto_prob_gammaMeasure_abs_sub_ge_zero {a : ℕ → ℕ} {c : ℕ → ℝ}
    (ha : ∀ᶠ m in atTop, 0 < a m) (hc : ∀ᶠ m in atTop, 0 < c m)
    (hratio : Tendsto (fun m ↦ (a m : ℝ) / (c m) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m ↦ (gammaMeasure (a m : ℝ) 1).real {x | c m ≤ |x - (a m : ℝ)|})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hratio
  filter_upwards [ha, hc] with m ham hcm
  have ha_pos : (0 : ℝ) < (a m : ℝ) := by exact_mod_cast ham
  let _ : IsProbabilityMeasure (gammaMeasure (a m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure ha_pos one_pos
  have hmem : MemLp (id : ℝ → ℝ) 2 (gammaMeasure (a m : ℝ) 1) :=
    memLp_id_gammaMeasure ha_pos one_pos
  have hcheb := meas_ge_le_variance_div_sq hmem hcm
  have hmean : (gammaMeasure (a m : ℝ) 1)[id] = (a m : ℝ) := by
    change ∫ x, x ∂gammaMeasure (a m : ℝ) 1 = _
    simpa only [div_one] using integral_id_gammaMeasure ha_pos one_pos
  have hvar : Var[id; gammaMeasure (a m : ℝ) 1] = (a m : ℝ) := by
    simpa only [one_pow, div_one] using variance_id_gammaMeasure ha_pos one_pos
  rw [hmean, hvar] at hcheb
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma tendstoInDistribution_std_gammaMeasure_nat
    {μ : ℕ → Measure ℝ} [∀ m, IsProbabilityMeasure (μ m)]
    (hμ : ∀ m, μ m = gammaMeasure ((m + 1 : ℕ) : ℝ) 1) :
    TendstoInDistribution
      (fun (m : ℕ) (x : ℝ) ↦ ((√((m + 1 : ℕ) : ℝ))⁻¹) * (x - ((m + 1 : ℕ) : ℝ)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μInf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let E : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j - 1
  have hE_indep : iIndepFun E μInf :=
    (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).comp
      (fun _ x ↦ x - 1) (fun _ ↦ measurable_id.sub measurable_const)
  have hE_ident (j : ℕ) : IdentDistrib (E j) (E 0) μInf μInf := by
    have h0 : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) (expMeasure 1) μInf :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) 0).hasLaw
    have hj : HasLaw (fun ω : ℕ → ℝ ↦ ω j) (expMeasure 1) μInf :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) j).hasLaw
    have hsub : Measurable (fun x : ℝ ↦ x - 1) := measurable_id.sub measurable_const
    exact ⟨(hsub.comp (measurable_pi_apply j)).aemeasurable,
      (hsub.comp (measurable_pi_apply 0)).aemeasurable, by
        rw [show E j = (fun x ↦ x - 1) ∘ (fun ω : ℕ → ℝ ↦ ω j) from rfl,
          show E 0 = (fun x ↦ x - 1) ∘ (fun ω : ℕ → ℝ ↦ ω 0) from rfl,
          ← Measure.map_map hsub (measurable_pi_apply j),
          ← Measure.map_map hsub (measurable_pi_apply 0), hj.map_eq, h0.map_eq]⟩
  have hE0_law : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) (expMeasure 1) μInf :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) 0).hasLaw
  have hmean0 : μInf[E 0] = 0 := by
    have hsub_int : ∫ ω, (ω 0 - 1) ∂μInf = ∫ x, (x - 1) ∂expMeasure 1 := by
      rw [← hE0_law.map_eq, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
    rw [hsub_int, integral_sub (by simpa only [pow_one] using integrable_pow_expMeasure one_pos 1)
      (integrable_const 1), integral_id_expMeasure one_pos, integral_const]
    simp
  have hsq0 : μInf[E 0 ^ 2] = 1 := by
    have hsq_int : ∫ ω, (ω 0 - 1) ^ 2 ∂μInf = ∫ x, (x - 1) ^ 2 ∂expMeasure 1 := by
      rw [← hE0_law.map_eq, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
    have hvar : Var[id; expMeasure 1] = 1 := by simp [variance_id_expMeasure one_pos]
    have hmean_e : (expMeasure 1)[id] = 1 := by
      change ∫ x, x ∂expMeasure 1 = 1
      simp [integral_id_expMeasure one_pos]
    change ∫ ω, (ω 0 - 1) ^ 2 ∂μInf = 1
    calc
      ∫ ω, (ω 0 - 1) ^ 2 ∂μInf = ∫ x, (id x - (expMeasure 1)[id]) ^ 2 ∂expMeasure 1 := by
        rw [hsq_int, hmean_e]; rfl
      _ = Var[id; expMeasure 1] := (variance_eq_integral measurable_id.aemeasurable).symm
      _ = 1 := hvar
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum (HasLaw.id (μ := gaussianReal 0 1))
    hmean0 hsq0 hE_indep hE_ident
  have hclt_succ : TendstoInDistribution
      (fun (m : ℕ) (ω : ℕ → ℝ) ↦
        (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j ∈ Finset.range (m + 1), E j ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μInf) (gaussianReal 0 1) :=
    ⟨fun m ↦ hclt.forall_aemeasurable (m + 1), hclt.aemeasurable_limit,
      hclt.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  refine ⟨fun m ↦ by fun_prop, aemeasurable_id, ?_⟩
  refine hclt_succ.tendsto.congr fun m ↦ ProbabilityMeasure.toMeasure_injective ?_
  dsimp only [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk]
  have hsum_law : μInf.map (fun ω ↦ ∑ j ∈ Finset.range (m + 1), ω j) =
      gammaMeasure ((m + 1 : ℕ) : ℝ) 1 := by
    have hpi : HasLaw (fun ω (j : Fin (m + 1)) ↦ ω j)
        (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1) μInf :=
      ((iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).precomp
        Fin.val_injective).hasLaw_pi fun j ↦
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) j).hasLaw
    have hsum_eq : (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range (m + 1), ω j) =
        (fun z : Fin (m + 1) → ℝ ↦ ∑ j : Fin (m + 1), z j) ∘
          fun ω (j : Fin (m + 1)) ↦ ω j := by
      funext ω; exact (Fin.sum_univ_eq_sum_range ω (m + 1)).symm
    have hproj_m : Measurable (fun (ω : ℕ → ℝ) (j : Fin (m + 1)) ↦ ω (j : ℕ)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : ℕ)
    have hsum_m : Measurable (fun z : Fin (m + 1) → ℝ ↦ ∑ j : Fin (m + 1), z j) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
    rw [hsum_eq, ← Measure.map_map hsum_m hproj_m, hpi.map_eq]
    exact map_sum_pi_expMeasure_eq_gammaMeasure (Nat.succ_pos m) one_pos
  have hfun_eq : (fun ω : ℕ → ℝ ↦ (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j ∈ Finset.range (m + 1), E j ω) =
      (fun x : ℝ ↦ (√((m + 1 : ℕ) : ℝ))⁻¹ * (x - ((m + 1 : ℕ) : ℝ))) ∘
        fun ω ↦ ∑ j ∈ Finset.range (m + 1), ω j := by
    funext ω
    simp [E, Finset.sum_sub_distrib]
  rw [hfun_eq, ← Measure.map_map (by fun_prop)
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j), hsum_law, hμ m]

private lemma smirnov_num_sub_eq {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (z : ℝ × ℝ) :
    (√(k : ℝ))⁻¹ * (z.1 - (k : ℝ) / (n : ℝ) * (z.1 + z.2)) -
      (√((k + 1 : ℕ) : ℝ))⁻¹ * (z.1 - ((k + 1 : ℕ) : ℝ)) =
    (√(((k : ℝ) + 1) / (k : ℝ)) - 1) *
        ((√((k + 1 : ℕ) : ℝ))⁻¹ * (z.1 - ((k + 1 : ℕ) : ℝ))) +
      ((1 : ℝ) / √(k : ℝ) - √(k : ℝ) / (n : ℝ)) -
      (√(k : ℝ) / (n : ℝ)) * (z.1 + z.2 - ((n + 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set sk : ℝ := √(k : ℝ)
  set sa : ℝ := √((k : ℝ) + 1)
  have hsk_pos : 0 < sk := Real.sqrt_pos.mpr hk_pos
  have hsa_pos : 0 < sa := Real.sqrt_pos.mpr (by positivity)
  have hsk_sq : sk * sk = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one,
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  change sk⁻¹ * (z.1 - (k : ℝ) / (n : ℝ) * (z.1 + z.2)) - sa⁻¹ * (z.1 - ((k : ℝ) + 1)) =
    (sa / sk - 1) * (sa⁻¹ * (z.1 - ((k : ℝ) + 1))) + (1 / sk - sk / (n : ℝ)) -
      (sk / (n : ℝ)) * (z.1 + z.2 - ((n : ℝ) + 1))
  rw [← hsk_sq]
  field_simp [hsk_pos.ne', hsa_pos.ne', hn_pos.ne']
  ring

private noncomputable def smirnovGammaProd (n k : ℕ) : Measure (ℝ × ℝ) :=
  (gammaMeasure ((k + 1 : ℕ) : ℝ) 1).prod (gammaMeasure ((max 1 (n - k) : ℕ) : ℝ) 1)

private lemma isProbabilityMeasure_smirnovGammaProd (n k : ℕ) :
    IsProbabilityMeasure (smirnovGammaProd n k) := by
  have ha : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hb : (0 : ℝ) < ((max 1 (n - k) : ℕ) : ℝ) := by
    have : 1 ≤ max 1 (n - k) := le_max_left _ _; exact_mod_cast this
  let _ := isProbabilityMeasure_gammaMeasure ha one_pos
  let _ := isProbabilityMeasure_gammaMeasure hb one_pos
  dsimp only [smirnovGammaProd]
  infer_instance

private lemma map_add_smirnovGammaProd (n k : ℕ) :
    (smirnovGammaProd n k).map (fun z : ℝ × ℝ ↦ z.1 + z.2) =
      gammaMeasure (((k + 1) + max 1 (n - k) : ℕ) : ℝ) 1 := by
  have ha : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hb : (0 : ℝ) < ((max 1 (n - k) : ℕ) : ℝ) := by
    have : 1 ≤ max 1 (n - k) := le_max_left _ _; exact_mod_cast this
  have hconv : (smirnovGammaProd n k).map (fun z : ℝ × ℝ ↦ z.1 + z.2) =
      gammaMeasure ((k + 1 : ℕ) : ℝ) 1 ∗ gammaMeasure ((max 1 (n - k) : ℕ) : ℝ) 1 := rfl
  rw [hconv, gammaMeasure_conv_gammaMeasure ha hb one_pos]
  congr 1; push_cast; ring

private lemma smirnov_denom_tendsto_one_in_prob {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hn_real_top : Tendsto (fun m ↦ (n m : ℝ)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun m ↦ (smirnovGammaProd (n m) (k m)).real
        {z : ℝ × ℝ | ε ≤ |(z.1 + z.2) / (n m : ℝ) - 1|})
      atTop (𝓝 0) := by
  let s : ℕ → ℕ := fun m ↦ (k m + 1) + max 1 (n m - k m)
  have hs_eq : ∀ᶠ m in atTop, s m = n m + 1 :=
    hkn.mono fun m hm ↦ by dsimp [s]; rw [max_eq_right (by omega)]; omega
  have hratio : Tendsto (fun m ↦ (s m : ℝ) / ((ε / 2) * (n m : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hev : (fun m ↦ (s m : ℝ) / ((ε / 2) * (n m : ℝ)) ^ 2) =ᶠ[atTop]
        fun m ↦ (1 + 1 / (n m : ℝ)) * (1 / ((ε / 2) ^ 2 * (n m : ℝ))) := by
      filter_upwards [hs_eq, hkn] with m hs hm
      have hn0 : (n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hs, Nat.cast_add, Nat.cast_one]
      field_simp [hn0, hε.ne']
    refine Tendsto.congr' hev.symm ?_
    have h1 : Tendsto (fun m ↦ (1 : ℝ) + 1 / (n m : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hn_real_top)
    have h2 : Tendsto (fun m ↦ (1 : ℝ) / ((ε / 2) ^ 2 * (n m : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hn_real_top.const_mul_atTop (by positivity))
    simpa only [mul_zero] using h1.mul h2
  have hcheb := tendsto_prob_gammaMeasure_abs_sub_ge_zero
    (Eventually.of_forall fun m ↦ Nat.add_pos_left (Nat.succ_pos _) _)
    (hkn.mono fun m hm ↦ mul_pos (half_pos hε) (by exact_mod_cast hm.1.trans hm.2))
    hratio
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcheb
  filter_upwards [hkn, hs_eq, hn_real_top.eventually_gt_atTop (2 / ε)] with m hm hs hn_big
  let _ := isProbabilityMeasure_smirnovGammaProd (n m) (k m)
  have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm.1.trans hm.2
  have h1n : (1 : ℝ) / (n m : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]
    have hlt := (div_lt_iff₀ hε).mp hn_big
    linarith
  have hsub : {z : ℝ × ℝ | ε ≤ |(z.1 + z.2) / (n m : ℝ) - 1|} ⊆
      (fun z : ℝ × ℝ ↦ z.1 + z.2) ⁻¹'
        {x : ℝ | (ε / 2) * (n m : ℝ) ≤ |x - (s m : ℝ)|} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
    have hrew : (z.1 + z.2) / (n m : ℝ) - 1 =
        (z.1 + z.2 - (s m : ℝ)) / (n m : ℝ) + 1 / (n m : ℝ) := by
      rw [hs, Nat.cast_add, Nat.cast_one]; field_simp [hn_pos.ne']; ring
    have htri : |(z.1 + z.2) / (n m : ℝ) - 1| ≤
        |z.1 + z.2 - (s m : ℝ)| / (n m : ℝ) + 1 / (n m : ℝ) := by
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hn_pos, abs_of_pos (one_div_pos.mpr hn_pos)]
    have hge : ε / 2 ≤ |z.1 + z.2 - (s m : ℝ)| / (n m : ℝ) := by linarith
    exact (le_div_iff₀ hn_pos).mp hge
  calc
    (smirnovGammaProd (n m) (k m)).real {z | ε ≤ |(z.1 + z.2) / (n m : ℝ) - 1|}
        ≤ (smirnovGammaProd (n m) (k m)).real ((fun z : ℝ × ℝ ↦ z.1 + z.2) ⁻¹'
            {x : ℝ | (ε / 2) * (n m : ℝ) ≤ |x - (s m : ℝ)|}) :=
      measureReal_mono hsub
    _ = (gammaMeasure (s m : ℝ) 1).real
          {x : ℝ | (ε / 2) * (n m : ℝ) ≤ |x - (s m : ℝ)|} := by
      rw [← map_add_smirnovGammaProd (n m) (k m),
        map_measureReal_apply (by fun_prop) (measurableSet_ge_abs_sub _ _)]

private lemma smirnov_num_term1_tendsto_zero {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_real_top : Tendsto (fun m ↦ (k m : ℝ)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun m ↦ (smirnovGammaProd (n m) (k m)).real
        {z : ℝ × ℝ | ε / 3 ≤ |(√(((k m : ℝ) + 1) / (k m : ℝ)) - 1) *
          ((√((k m + 1 : ℕ) : ℝ))⁻¹ * (z.1 - ((k m + 1 : ℕ) : ℝ)))|})
      atTop (𝓝 0) := by
  have hcoef1 : Tendsto (fun m ↦ √(((k m : ℝ) + 1) / (k m : ℝ)) - 1) atTop (𝓝 0) := by
    have hrat : Tendsto (fun m ↦ ((k m : ℝ) + 1) / (k m : ℝ)) atTop (𝓝 1) := by
      have hev : (fun m ↦ ((k m : ℝ) + 1) / (k m : ℝ)) =ᶠ[atTop]
          fun m ↦ 1 + 1 / (k m : ℝ) :=
        hkn.mono fun m hm ↦ by
          have hk0 : (k m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.1.ne'
          field_simp [hk0]
      refine Tendsto.congr' hev.symm ?_
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hk_real_top)
    simpa only [Function.comp_def, Real.sqrt_one, sub_self] using
      ((Real.continuous_sqrt.tendsto 1).comp hrat).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hvar_bd : Tendsto (fun m ↦
      (√(((k m : ℝ) + 1) / (k m : ℝ)) - 1) ^ 2 / (ε / 3) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, zero_div] using (hcoef1.pow 2).div_const ((ε / 3) ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hvar_bd
  refine Eventually.of_forall fun m ↦ ?_
  let am : ℕ := k m + 1
  have ha_pos : (0 : ℝ) < (am : ℝ) := by dsimp [am]; positivity
  let c_m : ℝ := √(((k m : ℝ) + 1) / (k m : ℝ)) - 1
  by_cases hc0 : c_m = 0
  · have hemp : {z : ℝ × ℝ | ε / 3 ≤
        |c_m * ((√(am : ℝ))⁻¹ * (z.1 - (am : ℝ)))|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ by
        simp only [Set.mem_ofPred_eq, hc0, zero_mul, abs_zero] at hz; linarith
    rw [hemp, measureReal_empty]; positivity
  · have hpos_c : 0 < |c_m| := abs_pos.mpr hc0
    have hsub : {z : ℝ × ℝ | ε / 3 ≤ |c_m * ((√(am : ℝ))⁻¹ * (z.1 - (am : ℝ)))|} ⊆
        Prod.fst ⁻¹' {x : ℝ | (ε / 3) / |c_m| * √(am : ℝ) ≤ |x - (am : ℝ)|} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg _)] at hz ⊢
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos_c]
      have hsq : 0 < √(am : ℝ) := Real.sqrt_pos.mpr ha_pos
      have h1 : ε / 3 * √(am : ℝ) ≤ |c_m| * |z.1 - (am : ℝ)| := by
        calc
          ε / 3 * √(am : ℝ) ≤
              |c_m| * ((√(am : ℝ))⁻¹ * |z.1 - (am : ℝ)|) * √(am : ℝ) :=
            mul_le_mul_of_nonneg_right hz hsq.le
          _ = |c_m| * |z.1 - (am : ℝ)| := by field_simp [hsq.ne']
      linarith
    have hb_pos : (0 : ℝ) < ((max 1 (n m - k m) : ℕ) : ℝ) := by
      have : 1 ≤ max 1 (n m - k m) := le_max_left _ _; exact_mod_cast this
    let _ := isProbabilityMeasure_gammaMeasure ha_pos one_pos
    let _ := isProbabilityMeasure_gammaMeasure hb_pos one_pos
    let _ := isProbabilityMeasure_smirnovGammaProd (n m) (k m)
    have hcheb := meas_ge_le_variance_div_sq (memLp_id_gammaMeasure ha_pos one_pos)
      (div_pos (mul_pos (by positivity : 0 < ε / 3) (Real.sqrt_pos.mpr ha_pos)) hpos_c)
    have hmean : (gammaMeasure (am : ℝ) 1)[id] = (am : ℝ) := by
      change ∫ x, x ∂gammaMeasure (am : ℝ) 1 = _
      simpa only [div_one] using integral_id_gammaMeasure ha_pos one_pos
    have hvar : Var[id; gammaMeasure (am : ℝ) 1] = (am : ℝ) := by
      simpa only [one_pow, div_one] using variance_id_gammaMeasure ha_pos one_pos
    rw [hmean, hvar] at hcheb
    calc
      (smirnovGammaProd (n m) (k m)).real {z | ε / 3 ≤ |c_m * ((√(am : ℝ))⁻¹ * (z.1 - (am : ℝ)))|}
          ≤ (smirnovGammaProd (n m) (k m)).real
              (Prod.fst ⁻¹' {x | (ε / 3) / |c_m| * √(am : ℝ) ≤ |x - (am : ℝ)|}) :=
        measureReal_mono hsub
      _ = (gammaMeasure (am : ℝ) 1).real
            {x | (ε / 3) / |c_m| * √(am : ℝ) ≤ |x - (am : ℝ)|} := by
        have hfst : (smirnovGammaProd (n m) (k m)).map Prod.fst = gammaMeasure (am : ℝ) 1 := by
          dsimp only [smirnovGammaProd, am]
          rw [Measure.map_fst_prod, measure_univ, one_smul]
        rw [← hfst, map_measureReal_apply measurable_fst (measurableSet_ge_abs_sub _ _)]
      _ ≤ (am : ℝ) / ((ε / 3) / |c_m| * √(am : ℝ)) ^ 2 := by
        rw [measureReal_def]
        have hcheb' : (gammaMeasure (am : ℝ) 1)
            {x | (ε / 3) / |c_m| * √(am : ℝ) ≤ |x - (am : ℝ)|} ≤
            ENNReal.ofReal ((am : ℝ) / ((ε / 3) / |c_m| * √(am : ℝ)) ^ 2) := by
          convert hcheb using 2
          · ext x; simp [div_mul_eq_mul_div]
          · ring
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb').trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      _ = c_m ^ 2 / (ε / 3) ^ 2 := by
        rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt ha_pos.le]
        field_simp [ha_pos.ne', hc0, hε.ne']

private lemma smirnov_num_term2_tendsto_zero {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hn_real_top : Tendsto (fun m ↦ (n m : ℝ)) atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun m ↦ (smirnovGammaProd (n m) (k m)).real
        {z : ℝ × ℝ | ε / 3 ≤ (√(k m : ℝ) / (n m : ℝ)) *
          |z.1 + z.2 - (((k m + 1) + max 1 (n m - k m) : ℕ) : ℝ)|})
      atTop (𝓝 0) := by
  let s : ℕ → ℕ := fun m ↦ (k m + 1) + max 1 (n m - k m)
  have hs_eq : ∀ᶠ m in atTop, s m = n m + 1 :=
    hkn.mono fun m hm ↦ by dsimp [s]; rw [max_eq_right (by omega)]; omega
  have hratio : Tendsto (fun m ↦
      (s m : ℝ) / ((ε / 3) * (n m : ℝ) / √(k m : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hev : (fun m ↦ (s m : ℝ) / ((ε / 3) * (n m : ℝ) / √(k m : ℝ)) ^ 2) =ᶠ[atTop]
        fun m ↦ (1 / (ε / 3) ^ 2) * ((1 + 1 / (n m : ℝ)) * ((k m : ℝ) / (n m : ℝ))) := by
      filter_upwards [hkn, hs_eq] with m hm hs
      have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
      have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm.1.trans hm.2
      rw [hs, Nat.cast_add, Nat.cast_one, div_pow, Real.sq_sqrt hk_pos.le]
      field_simp [hn_pos.ne', hε.ne']
    refine Tendsto.congr' hev.symm ?_
    have h1 : Tendsto (fun m ↦ (1 : ℝ) + 1 / (n m : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hn_real_top)
    simpa only [mul_zero] using (h1.mul hkn_zero).const_mul (1 / (ε / 3) ^ 2)
  have hcheb := tendsto_prob_gammaMeasure_abs_sub_ge_zero
    (Eventually.of_forall fun m ↦ Nat.add_pos_left (Nat.succ_pos _) _)
    (hkn.mono fun m hm ↦ by
      have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
      have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm.1.trans hm.2
      positivity)
    hratio
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcheb
  filter_upwards [hkn] with m hm
  let _ := isProbabilityMeasure_smirnovGammaProd (n m) (k m)
  have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
  have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm.1.trans hm.2
  have hsub : {z : ℝ × ℝ | ε / 3 ≤
        (√(k m : ℝ) / (n m : ℝ)) * |z.1 + z.2 - (s m : ℝ)|} ⊆
      (fun z : ℝ × ℝ ↦ z.1 + z.2) ⁻¹'
        {x | (ε / 3) * (n m : ℝ) / √(k m : ℝ) ≤ |x - (s m : ℝ)|} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hk_pos)]
    calc
      ε / 3 * (n m : ℝ) ≤ √(k m : ℝ) / (n m : ℝ) *
          |z.1 + z.2 - (s m : ℝ)| * (n m : ℝ) :=
        mul_le_mul_of_nonneg_right hz hn_pos.le
      _ = |z.1 + z.2 - (s m : ℝ)| * √(k m : ℝ) := by field_simp [hn_pos.ne']
  calc
    (smirnovGammaProd (n m) (k m)).real
        {z | ε / 3 ≤ (√(k m : ℝ) / (n m : ℝ)) * |z.1 + z.2 - (s m : ℝ)|}
        ≤ (smirnovGammaProd (n m) (k m)).real ((fun z : ℝ × ℝ ↦ z.1 + z.2) ⁻¹'
            {x | (ε / 3) * (n m : ℝ) / √(k m : ℝ) ≤ |x - (s m : ℝ)|}) :=
      measureReal_mono hsub
    _ = (gammaMeasure (s m : ℝ) 1).real
          {x | (ε / 3) * (n m : ℝ) / √(k m : ℝ) ≤ |x - (s m : ℝ)|} := by
      rw [← map_add_smirnovGammaProd (n m) (k m),
        map_measureReal_apply (by fun_prop) (measurableSet_ge_abs_sub _ _)]

private lemma smirnov_gamma_quotient_law_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    P.map (fun ω ↦ (n : ℝ) / √(k : ℝ) *
        ((1 - cdf (P.map (X 0)) (thresholdOrderStat X n k ω)) - (k : ℝ) / (n : ℝ))) =
      ((gammaMeasure ((k + 1 : ℕ) : ℝ) 1).prod (gammaMeasure ((n - k : ℕ) : ℝ) 1)).map
        (fun z : ℝ × ℝ ↦
          ((√(k : ℝ))⁻¹ * (z.1 - (k : ℝ) / (n : ℝ) * (z.1 + z.2))) /
            ((z.1 + z.2) / (n : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hk0.trans hkn
  have hbeta := hasLaw_one_sub_cdf_thresholdOrderStat hindep hident hmeas hcont hkn
  let Q := (gammaMeasure ((k + 1 : ℕ) : ℝ) 1).prod (gammaMeasure ((n - k : ℕ) : ℝ) 1)
  have hgm : Q.map (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) =
      betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k) := by
    dsimp only [Q]
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn.le]
    exact map_div_add_gammaMeasure (by positivity) (sub_pos.mpr (by exact_mod_cast hkn)) one_pos
  let φ : ℝ → ℝ := fun r ↦ (n : ℝ) / √(k : ℝ) * (r - (k : ℝ) / (n : ℝ))
  have hφ_m : Measurable φ := by fun_prop
  have hR_m : Measurable (fun ω ↦ 1 - cdf (P.map (X 0)) (thresholdOrderStat X n k ω)) :=
    measurable_const.sub
      ((monotone_cdf _).measurable.comp (measurable_thresholdOrderStat hmeas n k))
  have hdiv_m : Measurable (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) := by fun_prop
  have hLHS : P.map (φ ∘ fun ω ↦ 1 - cdf (P.map (X 0)) (thresholdOrderStat X n k ω)) =
      (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)).map φ := by
    rw [← Measure.map_map hφ_m hR_m, hbeta.map_eq]
  have hRHS : Q.map (φ ∘ fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) =
      (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)).map φ := by
    rw [← Measure.map_map hφ_m hdiv_m, hgm]
  have hae : (φ ∘ fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) =ᵐ[Q]
      fun z : ℝ × ℝ ↦
        ((√(k : ℝ))⁻¹ * (z.1 - (k : ℝ) / (n : ℝ) * (z.1 + z.2))) / ((z.1 + z.2) / (n : ℝ)) := by
    filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := ((k + 1 : ℕ) : ℝ)) (r := 1)
      (b := ((n - k : ℕ) : ℝ)) (s := 1)] with z hz
    have hsum_pos : 0 < z.1 + z.2 := add_pos hz.1 hz.2
    have hsk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
    simp only [Function.comp_apply, φ]
    field_simp [hsum_pos.ne', hsk_pos.ne', hn_pos.ne']
  exact hLHS.trans (hRHS.symm.trans (Measure.map_congr hae))

/-- **Smirnov intermediate uniform order-statistic central limit theorem**: for i.i.d. real random
variables `X` with continuous common CDF `F = cdf (P.map (X 0))` and intermediate sequence
`0 < k m < n m` with `k m → ∞` and `k m / n m → 0`,
`(n m / √(k m)) * ((1 - F (thresholdOrderStat X (n m) (k m))) - k m / n m)` converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_smirnov_thresholdOrderStat
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun m ω ↦ (n m : ℝ) / Real.sqrt (k m : ℝ) *
        ((1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) - (k m : ℝ) / (n m : ℝ)))
      atTop Z (fun _ ↦ P) P' := by
  let a : ℕ → ℕ := fun m ↦ k m + 1
  let b : ℕ → ℕ := fun m ↦ max 1 (n m - k m)
  have hb_eq : ∀ᶠ m in atTop, b m = n m - k m := hkn.mono fun m hm ↦ max_eq_right (by omega)
  have ha_pos (m : ℕ) : (0 : ℝ) < (a m : ℝ) := by dsimp [a]; positivity
  have hb_pos (m : ℕ) : (0 : ℝ) < (b m : ℝ) := by
    have : 1 ≤ b m := le_max_left _ _; exact_mod_cast this
  let Q : ℕ → Measure (ℝ × ℝ) := fun m ↦
    (gammaMeasure (a m : ℝ) 1).prod (gammaMeasure (b m : ℝ) 1)
  have hQ_prob (m : ℕ) : IsProbabilityMeasure (Q m) := by
    let _ := isProbabilityMeasure_gammaMeasure (ha_pos m) one_pos
    let _ := isProbabilityMeasure_gammaMeasure (hb_pos m) one_pos
    infer_instance
  let U : ℕ → ℝ × ℝ → ℝ := fun m z ↦ (√(a m : ℝ))⁻¹ * (z.1 - (a m : ℝ))
  let S : ℕ → ℝ × ℝ → ℝ := fun m z ↦ (z.1 + z.2) / (n m : ℝ)
  let A : ℕ → ℝ × ℝ → ℝ := fun m z ↦
    (√(k m : ℝ))⁻¹ * (z.1 - (k m : ℝ) / (n m : ℝ) * (z.1 + z.2))
  let W : ℕ → ℝ × ℝ → ℝ := fun m z ↦ A m z / S m z
  have hk_real_top : Tendsto (fun m ↦ (k m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_top
  have hn_real_top : Tendsto (fun m ↦ (n m : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop
      (hkn.mono fun m hm ↦ by dsimp only; exact_mod_cast hm.2.le) hk_real_top
  have hU_clt : TendstoInDistribution U atTop (id : ℝ → ℝ) Q (gaussianReal 0 1) := by
    let _ (j : ℕ) : IsProbabilityMeasure (gammaMeasure ((j + 1 : ℕ) : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure (by positivity) one_pos
    have hbase := tendstoInDistribution_std_gammaMeasure_nat
      (μ := fun j : ℕ ↦ gammaMeasure ((j + 1 : ℕ) : ℝ) 1) (fun _ ↦ rfl)
    refine ⟨fun m ↦ by fun_prop, aemeasurable_id, ?_⟩
    refine (hbase.tendsto.comp hk_top).congr fun m ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (gammaMeasure ((k m + 1 : ℕ) : ℝ) 1).map
        (fun x ↦ (√((k m + 1 : ℕ) : ℝ))⁻¹ * (x - ((k m + 1 : ℕ) : ℝ))) = (Q m).map (U m)
    let _ := isProbabilityMeasure_gammaMeasure (ha_pos m) one_pos
    let _ := isProbabilityMeasure_gammaMeasure (hb_pos m) one_pos
    dsimp only [Q, U, a]
    rw [show (fun z : ℝ × ℝ ↦ (√((k m + 1 : ℕ) : ℝ))⁻¹ * (z.1 - ((k m + 1 : ℕ) : ℝ))) =
        (fun x : ℝ ↦ (√((k m + 1 : ℕ) : ℝ))⁻¹ * (x - ((k m + 1 : ℕ) : ℝ))) ∘ Prod.fst from rfl,
      ← Measure.map_map (by fun_prop) measurable_fst]
    simp
  have hAU_dist (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun m ↦ (Q m).real {z | ε ≤ dist (A m z) (U m z)}) atTop (𝓝 0) := by
    have hterm1 := smirnov_num_term1_tendsto_zero hkn hk_real_top hε
    have hterm2 := smirnov_num_term2_tendsto_zero hkn hn_real_top hkn_zero hε
    have hconst_zero : Tendsto (fun m ↦ (1 : ℝ) / √(k m : ℝ) + √(k m : ℝ) / (n m : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ (1 : ℝ) / √(k m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hk_real_top)
      have h2 : Tendsto (fun m ↦ √(k m : ℝ) / (n m : ℝ)) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hkn_zero
        filter_upwards [hkn] with m hm
        have hk1 : (1 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hm.1
        have hsq : √(k m : ℝ) ≤ (k m : ℝ) := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
        exact div_le_div_of_nonneg_right hsq (by positivity)
      simpa only [add_zero] using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using hterm1.add hterm2)
    filter_upwards [hkn, hb_eq,
      hconst_zero.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))] with m hm hbm hc_small
    have hab : a m + b m = n m + 1 := by dsimp [a]; omega
    have hsub : {z : ℝ × ℝ | ε ≤ dist (A m z) (U m z)} ⊆
        {z : ℝ × ℝ | ε / 3 ≤ |(√(((k m : ℝ) + 1) / (k m : ℝ)) - 1) * U m z|} ∪
        {z : ℝ × ℝ | ε / 3 ≤ (√(k m : ℝ) / (n m : ℝ)) *
          |z.1 + z.2 - ((a m + b m : ℕ) : ℝ)|} := by
      intro z hz
      simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq] at hz ⊢
      have hdecomp : A m z - U m z =
          (√(((k m : ℝ) + 1) / (k m : ℝ)) - 1) * U m z +
            ((1 : ℝ) / √(k m : ℝ) - √(k m : ℝ) / (n m : ℝ)) -
            (√(k m : ℝ) / (n m : ℝ)) * (z.1 + z.2 - ((a m + b m : ℕ) : ℝ)) := by
        rw [hab]
        exact smirnov_num_sub_eq hm.1 (hm.1.trans hm.2) z
      have hbd : |A m z - U m z| ≤
          |(√(((k m : ℝ) + 1) / (k m : ℝ)) - 1) * U m z| +
            ((1 : ℝ) / √(k m : ℝ) + √(k m : ℝ) / (n m : ℝ)) +
            (√(k m : ℝ) / (n m : ℝ)) * |z.1 + z.2 - ((a m + b m : ℕ) : ℝ)| := by
        rw [hdecomp]
        have h1 : |(1 : ℝ) / √(k m : ℝ) - √(k m : ℝ) / (n m : ℝ)| ≤
            (1 : ℝ) / √(k m : ℝ) + √(k m : ℝ) / (n m : ℝ) :=
          (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
        have h2 := abs_sub ((√(((k m : ℝ) + 1) / (k m : ℝ)) - 1) * U m z +
            ((1 : ℝ) / √(k m : ℝ) - √(k m : ℝ) / (n m : ℝ)))
          ((√(k m : ℝ) / (n m : ℝ)) * (z.1 + z.2 - ((a m + b m : ℕ) : ℝ)))
        have h3 := abs_add_le ((√(((k m : ℝ) + 1) / (k m : ℝ)) - 1) * U m z)
          ((1 : ℝ) / √(k m : ℝ) - √(k m : ℝ) / (n m : ℝ))
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(k m : ℝ) / (n m : ℝ))] at h2
        linarith
      by_contra hnot
      push Not at hnot
      linarith
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hA_clt : TendstoInDistribution A atTop (id : ℝ → ℝ) Q (gaussianReal 0 1) :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hU_clt (fun m ↦ by fun_prop) hAU_dist
  have hW_clt : TendstoInDistribution W atTop (fun x : ℝ ↦ x / 1) Q (gaussianReal 0 1) :=
    hA_clt.div_of_tendsto_measure_abs_sub_ge one_ne_zero (fun m ↦ by fun_prop)
      fun ε hε ↦ smirnov_denom_tendsto_one_in_prob hkn hn_real_top hε
  have hY_meas (m : ℕ) : Measurable (fun ω ↦ (n m : ℝ) / √(k m : ℝ) *
      ((1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) - (k m : ℝ) / (n m : ℝ))) :=
    measurable_const.mul ((measurable_const.sub
      ((monotone_cdf _).measurable.comp (measurable_thresholdOrderStat hmeas (n m) (k m)))).sub
        measurable_const)
  refine ⟨fun m ↦ (hY_meas m).aemeasurable, hZ.aemeasurable, ?_⟩
  have hlim_eq :
      ((gaussianReal 0 1).map (fun x : ℝ ↦ x / 1)).toProbabilityMeasure =
      (P'.map Z).toProbabilityMeasure := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    dsimp only [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk]
    rw [hZ.map_eq, show (fun x : ℝ ↦ x / 1) = id by funext x; exact div_one x, Measure.map_id]
  rw [← hlim_eq]
  refine hW_clt.tendsto.congr' ?_
  filter_upwards [hkn, hb_eq] with m hm hbm
  refine ProbabilityMeasure.toMeasure_injective ?_
  dsimp only [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk, Q, W, A, S, a]
  rw [hbm]
  exact (smirnov_gamma_quotient_law_eq hindep hident hmeas hcont hm.1 hm.2).symm

end SmirnovCLT

end ProbabilityTheory
