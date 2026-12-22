module

public import PaperLib.Probability.HypoellipticDiffusion.ItoProductRule
public import PaperLib.Probability.HypoellipticDiffusion.LinearControllability
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Predictable Time Integrals and $L^2$ Bounds on Multi-Wiener Space

This module provides reusable $L^2$ and predictability infrastructure for drift time integrals,
multi-channel Itô integrals, and matrix-valued processes on `MultiWienerSpace κ`:
- `setIntegral_Ioc_coe_pow_nnvolume`,
  `brownianIntegrable_of_uniform_L2_bound`, `ae_integrableOn_and_continuous_integral_Ioc`
- Cauchy–Schwarz $L^2$ bounds `sq_setIntegral_Ioc_abs_le`,
  `memLp_and_integral_sq_setIntegral_abs_le`, `memLp_and_integral_sq_integral_Ioc_le`
- `isStronglyPredictable_multiItoIntegral`, `ae_continuous_multiItoIntegral`, and
  `memLp_and_integral_sq_multiItoIntegral_le`
- Matrix-entry predictability / `BrownianIntegrable` and Frobenius-$L^2$ helpers.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section PredictableTimeIntegral

variable {κ : Type*} [Fintype κ]

/-- Integration of `(s : ℝ)^n` over `Set.Ioc 0 t` against `nnvolume` equals
`(t : ℝ)^(n + 1) / (n + 1)`. -/
lemma setIntegral_Ioc_coe_pow_nnvolume (t : ℝ≥0) (n : ℕ) :
    ∫ s in Set.Ioc 0 t, (s : ℝ) ^ n ∂nnvolume =
      (t : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hcont : Continuous (fun r : ℝ ↦ r ^ n) := continuous_pow n
  have h1 : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), r ^ n =
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), r ^ n ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  have h2 : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), r ^ n =
      ∫ s in Set.Ioc 0 t, (s : ℝ) ^ n ∂nnvolume := by
    rw [h1, setIntegral_map measurableSet_Ioc hcont.aestronglyMeasurable
      NNReal.continuous_coe.aemeasurable, hpre]
  rw [← h2, ← intervalIntegral.integral_of_le t.coe_nonneg, integral_pow]
  simp

/-- Any strongly predictable process with a uniform $L^2(P)$ bound on each compact horizon `[0, T]`
is `BrownianIntegrable`. -/
lemma brownianIntegrable_of_uniform_L2_bound
    {H : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hpred : IsStronglyPredictable (multiWienerFiltration κ) H)
    (hL2 : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T,
      MemLp (H t) 2 (multiWienerMeasure κ) ∧
        ∫ ω, (H t ω) ^ 2 ∂(multiWienerMeasure κ) ≤ C) :
    BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) H := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨C, hC⟩ := hL2 T
  have hm : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  refine ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral,
    lintegral_prod (fun a ↦ ‖Function.uncurry H a ^ 2‖ₑ) (hm.pow 2).eNorm]
  have hinner : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ ω, ‖(H t ω) ^ 2‖ₑ ∂P ≤ ENNReal.ofReal (max 0 C) := fun t ht ↦ by
    obtain ⟨hmem, hle⟩ := hC t ht.2
    have heq : ∫⁻ ω, ‖(H t ω) ^ 2‖ₑ ∂P =
        ENNReal.ofReal (∫ ω, (H t ω) ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_right _ _))
  have hle_tot :
      ∫⁻ t, ∫⁻ ω, ‖(H t ω) ^ 2‖ₑ ∂P ∂(timeMeasure T) ≤
        ENNReal.ofReal (max 0 C) * (timeMeasure T) Set.univ := by
    rw [← lintegral_const]
    refine lintegral_mono_ae ?_
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hinner t ht
  exact hle_tot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

/-- If `H` is `BrownianIntegrable`, then for a.e. `ω`, `s ↦ H s ω` is integrable on
`Set.Ioc 0 T` for every `T : ℝ≥0`, and `t ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume` is
continuous on `ℝ≥0`. -/
lemma ae_integrableOn_and_continuous_integral_Ioc
    {H : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) H) :
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      (∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 T) nnvolume) ∧
      Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) := by
  let P := multiWienerMeasure κ
  have hnat (n : ℕ) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 (n : ℝ≥0)) nnvolume := by
    have h1 : Integrable (Function.uncurry H) ((timeMeasure (n : ℝ≥0)).prod P) :=
      (hH.memLp_timeMeasure (n : ℝ≥0)).integrable one_le_two
    filter_upwards [h1.prod_left_ae] with ω hω
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
      Function.uncurry_apply_pair] using hω
  filter_upwards [ae_all_iff.mpr hnat] with ω hω
  have hint : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 T) nnvolume := fun T ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge T
    exact (hω n).mono_set (Set.Ioc_subset_Ioc_right hn)
  exact ⟨hint, continuous_integral_Ioc_of_forall_integrable hint⟩

/-- Cauchy–Schwarz bound for an integral over `Set.Ioc 0 t` against `nnvolume`:
$(\int_0^t |f(s)|\,ds)^2 \le t \int_0^t f(s)^2\,ds$. -/
lemma sq_setIntegral_Ioc_abs_le {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : MemLp f 2 (timeMeasure t)) :
    (∫ s in Set.Ioc 0 t, |f s| ∂nnvolume) ^ 2 ≤
      (t : ℝ) * ∫ s in Set.Ioc 0 t, (f s) ^ 2 ∂nnvolume := by
  have h1 : Integrable (fun s ↦ |f s|) (timeMeasure t) := (hf.integrable one_le_two).abs
  have h2 : Integrable (fun s ↦ (f s) ^ 2) (timeMeasure t) := hf.integrable_sq
  have hvol : (timeMeasure t).real Set.univ = (t : ℝ) := by
    rw [Measure.real, timeMeasure_eq_nnvolume_restrict, Measure.restrict_apply_univ,
      nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
    set c : ℝ := (∫ s, |f s| ∂(timeMeasure t)) / (t : ℝ)
    have hnn : 0 ≤ ∫ s, (|f s| - c) ^ 2 ∂(timeMeasure t) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ s, (|f s| - c) ^ 2 ∂(timeMeasure t) =
        (∫ s, (f s) ^ 2 ∂(timeMeasure t)) -
          (∫ s, |f s| ∂(timeMeasure t)) ^ 2 / (t : ℝ) := by
      have hrew : (fun s ↦ (|f s| - c) ^ 2) =
          fun s ↦ ((f s) ^ 2 - (2 * c) * |f s|) + c ^ 2 :=
        funext fun s ↦ by rw [sub_sq, sq_abs]; ring
      rw [hrew,
        integral_add (f := fun s ↦ (f s) ^ 2 - (2 * c) * |f s|) (g := fun _ ↦ c ^ 2)
          (h2.sub (h1.const_mul (2 * c))) (integrable_const _),
        integral_sub (f := fun s ↦ (f s) ^ 2) (g := fun s ↦ (2 * c) * |f s|)
          h2 (h1.const_mul (2 * c)),
        integral_const_mul, integral_const, smul_eq_mul, hvol]
      dsimp only [c]
      field_simp
      ring
    have hdiv : (∫ s, |f s| ∂(timeMeasure t)) ^ 2 / (t : ℝ) ≤
        ∫ s, (f s) ^ 2 ∂(timeMeasure t) := by linarith
    have hmul := (div_le_iff₀ ht_pos).mp hdiv
    simpa only [timeMeasure_eq_nnvolume_restrict, mul_comm (t : ℝ)] using hmul

/-- $L^2$ bound for the total variation bound `∫ s in Ioc 0 T, |H s ω| ∂nnvolume`. -/
lemma memLp_and_integral_sq_setIntegral_abs_le {H : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) H)
    (T : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) 2 (multiWienerMeasure κ) ∧
    ∫ ω, (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 ∂(multiWienerMeasure κ) ≤
      (T : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod (multiWienerMeasure κ)) := by
  let P := multiWienerMeasure κ
  have hsq_prod : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦ (H p.1 p.2) ^ 2)
      ((timeMeasure T).prod P) := (hH.memLp_timeMeasure T).integrable_sq
  have hsq_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hsq_prod.integral_prod_right
  have habs_prod : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦ |H p.1 p.2|)
      ((timeMeasure T).prod P) := ((hH.memLp_timeMeasure T).integrable one_le_two).abs
  have habs_meas :
      AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using
      habs_prod.integral_prod_right.aestronglyMeasurable
  have hae_cs : ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 ≤
        (T : ℝ) * ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume := by
    have hae_sq := hsq_prod.prod_left_ae
    have hae_m := (((hH.memLp_timeMeasure T).integrable one_le_two).prod_left_ae)
    filter_upwards [hae_sq, hae_m] with ω hωsq hωm
    have hmem : MemLp (fun s ↦ H s ω) 2 (timeMeasure T) :=
      (memLp_two_iff_integrable_sq hωm.aestronglyMeasurable).mpr hωsq
    exact sq_setIntegral_Ioc_abs_le hmem
  have hsq_le : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2) P :=
    (hsq_int.const_mul (T : ℝ)).mono' (habs_meas.pow 2) (hae_cs.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  refine ⟨(memLp_two_iff_integrable_sq habs_meas).mpr hsq_le, ?_⟩
  calc ∫ ω, (∫ s in Set.Ioc 0 T, |H s ω| ∂nnvolume) ^ 2 ∂P
      ≤ ∫ ω, (T : ℝ) * (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ∂P :=
        integral_mono_ae hsq_le (hsq_int.const_mul (T : ℝ)) hae_cs
    _ = (T : ℝ) * ∫ ω, (∫ s, (H s ω) ^ 2 ∂(timeMeasure T)) ∂P := by
        rw [integral_const_mul]; simp only [timeMeasure_eq_nnvolume_restrict]
    _ = (T : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
        rw [integral_prod_symm _ hsq_prod]

/-- Pointwise $L^2$ bound for `fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume`. -/
lemma memLp_and_integral_sq_integral_Ioc_le {H : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) H)
    (t : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 (multiWienerMeasure κ) ∧
    ∫ ω, (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2 ∂(multiWienerMeasure κ) ≤
      (t : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod (multiWienerMeasure κ)) := by
  let P := multiWienerMeasure κ
  obtain ⟨habs_lp, habs_le⟩ := memLp_and_integral_sq_setIntegral_abs_le hH t
  have hle_pw (ω : MultiWienerSpace κ) :
      |∫ s in Set.Ioc 0 t, H s ω ∂nnvolume| ≤ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω)
  have hmem : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P :=
    habs_lp.mono
      ((((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted t).mono
        ((multiWienerFiltration κ).le t)).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs,
          Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        exact hle_pw ω)
  refine ⟨hmem, (integral_mono_ae hmem.integrable_sq habs_lp.integrable_sq
    (.of_forall fun ω ↦ by
      dsimp only
      rw [← sq_abs (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle_pw ω) 2)).trans habs_le⟩

/-- Cauchy–Schwarz for finite sums: $(\sum_{k \in s} f(k))^2 \le |s| \sum_{k \in s} f(k)^2$. -/
lemma sq_finset_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ k ∈ s, f k) ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, (f k) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- Strong predictability of `multiItoIntegral H`. -/
lemma isStronglyPredictable_multiItoIntegral {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k)) :
    IsStronglyPredictable (multiWienerFiltration κ) (multiItoIntegral H) := by
  have hsum : Function.uncurry (multiItoIntegral H) =
      ∑ k : κ, Function.uncurry
        ((isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral (H k)) := by
    ext ⟨t, ω⟩; simp [multiItoIntegral_apply]
  change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
  rw [hsum]
  exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).isStronglyPredictable_itoIntegral
      (.of_forall (continuous_multiWienerCoord k)) (hH k)

/-- Almost-sure sample-path continuity of `multiItoIntegral H`. -/
lemma ae_continuous_multiItoIntegral {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k)) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t ↦ multiItoIntegral H t ω) := by
  have hc (k : κ) :=
    (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).ae_continuous_itoIntegral
      (.of_forall (continuous_multiWienerCoord k)) (hH k)
  filter_upwards [ae_all_iff.mpr hc] with ω hω
  have hrew : (fun t ↦ multiItoIntegral H t ω) =
      fun t ↦ ∑ k : κ,
        (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral (H k) t ω :=
    funext fun t ↦ multiItoIntegral_apply _ t ω
  rw [hrew]
  fun_prop

/-- Pointwise $L^2$ bound for `multiItoIntegral H t`. -/
lemma memLp_and_integral_sq_multiItoIntegral_le {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    (t : ℝ≥0) :
    MemLp (multiItoIntegral H t) 2 (multiWienerMeasure κ) ∧
    ∫ ω, (multiItoIntegral H t ω) ^ 2 ∂(multiWienerMeasure κ) ≤
      (Fintype.card κ : ℝ) *
        ∑ k : κ, ∫ p, (H k p.1 p.2) ^ 2 ∂((timeMeasure t).prod (multiWienerMeasure κ)) := by
  let P := multiWienerMeasure κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous fun s ↦ multiWienerCoord k s ω :=
    .of_forall (continuous_multiWienerCoord k)
  have hlp (k : κ) : MemLp ((hW k).itoIntegral (H k) t) 2 P :=
    (hW k).memLp_itoIntegral (hc k) (hH k) t
  have hmem : MemLp (multiItoIntegral H t) 2 P := by
    have : multiItoIntegral H t = fun ω ↦ ∑ k : κ, (hW k).itoIntegral (H k) t ω := by
      ext ω; exact multiItoIntegral_apply _ t ω
    rw [this]; exact memLp_finsetSum Finset.univ fun k _ ↦ hlp k
  refine ⟨hmem, ?_⟩
  have hpw (ω : MultiWienerSpace κ) :
      (multiItoIntegral H t ω) ^ 2 ≤
        (Fintype.card κ : ℝ) * ∑ k : κ, ((hW k).itoIntegral (H k) t ω) ^ 2 := by
    simpa only [multiItoIntegral_apply, Finset.card_univ] using
      sq_finset_sum_le_card_mul_sum_sq Finset.univ
        (fun k : κ ↦ (hW k).itoIntegral (H k) t ω)
  calc ∫ ω, (multiItoIntegral H t ω) ^ 2 ∂P
      ≤ ∫ ω, (Fintype.card κ : ℝ) * ∑ k : κ, ((hW k).itoIntegral (H k) t ω) ^ 2 ∂P :=
        integral_mono_ae hmem.integrable_sq
          ((integrable_finsetSum Finset.univ fun k _ ↦
            (hlp k).integrable_sq).const_mul _)
          (.of_forall hpw)
    _ = (Fintype.card κ : ℝ) * ∑ k : κ, ∫ ω, ((hW k).itoIntegral (H k) t ω) ^ 2 ∂P := by
        rw [integral_const_mul,
          integral_finsetSum Finset.univ fun k _ ↦ (hlp k).integrable_sq]
    _ = (Fintype.card κ : ℝ) *
          ∑ k : κ, ∫ p, (H k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ (hW k).integral_sq_itoIntegral (hc k) (hH k) t

end PredictableTimeIntegral

section MatrixIntegrabilityHelpers

/-- Every entry of `A * Z` is strongly predictable whenever every entry of `Z` is. -/
lemma isStronglyPredictable_mul_matrix
    {ι κ : Type*} [Fintype ι]
    {Z : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hZ : ∀ i j, IsStronglyPredictable (multiWienerFiltration κ) (fun t ω ↦ Z t ω i j))
    (A : Matrix ι ι ℝ) (i j : ι) :
    IsStronglyPredictable (multiWienerFiltration κ) (fun t ω ↦ (A * Z t ω) i j) := by
  have hrew : Function.uncurry (fun t ω ↦ (A * Z t ω) i j) =
      ∑ r : ι, Function.uncurry (fun t ω ↦ A i r * Z t ω r j) := by
    ext ⟨t, ω⟩; simp [Matrix.mul_apply]
  change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
  rw [hrew]
  exact Finset.stronglyMeasurable_sum Finset.univ fun r _ ↦ (hZ r j).const_mul (A i r)

/-- Every entry of `A * Z` is `BrownianIntegrable` when `Z` is strongly predictable and uniformly
$L^2$-bounded on compact horizons. -/
lemma brownianIntegrable_mul_matrix
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Z : ℝ≥0 → MultiWienerSpace κ → Matrix ι ι ℝ}
    (hZ : ∀ i j, IsStronglyPredictable (multiWienerFiltration κ) (fun t ω ↦ Z t ω i j))
    (hZ_L2 : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ i j,
      MemLp (fun ω ↦ Z t ω i j) 2 (multiWienerMeasure κ) ∧
        ∫ ω, (Z t ω i j) ^ 2 ∂(multiWienerMeasure κ) ≤ C)
    (A : Matrix ι ι ℝ) (i j : ι) :
    BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun t ω ↦ (A * Z t ω) i j) := by
  let P := multiWienerMeasure κ
  refine brownianIntegrable_of_uniform_L2_bound (isStronglyPredictable_mul_matrix hZ A i j)
    fun T ↦ ?_
  obtain ⟨C, hC⟩ := hZ_L2 T
  refine ⟨frobNormSq A * ((Fintype.card ι : ℝ) * max 0 C), fun t ht ↦ ?_⟩
  have hsum_lp : MemLp (fun ω ↦ (A * Z t ω) i j) 2 P := by
    have : (fun ω ↦ (A * Z t ω) i j) = fun ω ↦ ∑ r : ι, A i r * Z t ω r j := by
      ext ω; simp [Matrix.mul_apply]
    rw [this]
    exact memLp_finsetSum Finset.univ fun r _ ↦ (hC t ht r j).1.const_mul (A i r)
  refine ⟨hsum_lp, ?_⟩
  have hpw (ω : MultiWienerSpace κ) :
      ((A * Z t ω) i j) ^ 2 ≤ frobNormSq A * ∑ r : ι, (Z t ω r j) ^ 2 := by
    rw [Matrix.mul_apply]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r : ι ↦ A i r)
      (fun r : ι ↦ Z t ω r j)
    have hrow : ∑ r : ι, (A i r) ^ 2 ≤ frobNormSq A := by
      rw [frobNormSq_apply]
      exact Finset.single_le_sum (f := fun i' ↦ ∑ r : ι, (A i' r) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact hcs.trans (mul_le_mul_of_nonneg_right hrow
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hint_rhs : Integrable (fun ω ↦ frobNormSq A * ∑ r : ι, (Z t ω r j) ^ 2) P :=
    (integrable_finsetSum Finset.univ fun r _ ↦ (hC t ht r j).1.integrable_sq).const_mul _
  calc ∫ ω, ((A * Z t ω) i j) ^ 2 ∂P
      ≤ ∫ ω, frobNormSq A * ∑ r : ι, (Z t ω r j) ^ 2 ∂P :=
        integral_mono_ae hsum_lp.integrable_sq hint_rhs (.of_forall hpw)
    _ = frobNormSq A * ∑ r : ι, ∫ ω, (Z t ω r j) ^ 2 ∂P := by
        rw [integral_const_mul,
          integral_finsetSum Finset.univ fun r _ ↦ (hC t ht r j).1.integrable_sq]
    _ ≤ frobNormSq A * ∑ _r : ι, max 0 C := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
          (hC t ht r j).2.trans (le_max_right _ _)) (frobNormSq_nonneg A)
    _ = frobNormSq A * ((Fintype.card ι : ℝ) * max 0 C) := by simp

/-- Real-valued $L^2$ norm formula `(eLpNorm f 2 P).toReal = √(∫ f² dP)`. -/
lemma eLpNorm_two_toReal_eq_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (eLpNorm f 2 P).toReal = Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  have ha : eLpNorm f 2 P = (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
    simpa only [ENNReal.toReal_ofNat] using
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable
  have hb : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, (f ω) ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [ha, hb, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), Real.sqrt_eq_rpow]

/-- Summability of $r^n / \sqrt{n!}$ for every $r \ge 0$. -/
lemma summable_pow_div_sqrt_factorial {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun n : ℕ ↦ r ^ n / Real.sqrt (n.factorial : ℝ)) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * r ^ 2)
  refine summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), pow_succ]
  have hsqrt_ge : 2 * r ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * r)]
    refine Real.sqrt_le_sqrt ?_
    have hle : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast
    nlinarith
  calc r ^ n * r / (Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt (n.factorial : ℝ))
      = (r / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          (r ^ n / Real.sqrt (n.factorial : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) * (r ^ n / Real.sqrt (n.factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith

end MatrixIntegrabilityHelpers

end ProbabilityTheory
