module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
public import PaperLib.Probability.StochasticCalculus.LevyCharacterization.StoppedEstimate
public import TauCeti.Probability.Process.HittingTime

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Continuous-Martingale BDG $L^p$ Inequality and Optional Sampling

This module establishes two core continuous-time martingale tools for Krylov's analytic $L^p$
regularity theory, without requiring filtration completeness or right-continuity:

1. **Burkholder–Davis–Gundy upper $L^p$ inequality (`p > 0`)**: for any everywhere-continuous
   real `ℱ`-martingale `M` starting at `0` with continuous nondecreasing quadratic variation `A`
   (`M² - A` an `ℱ`-martingale), both the running maximum and terminal value satisfy the `L^p`
   bound controlled by `A T ^ (p / 2)` with explicit constant `bdgConst p`, proved via the
   Burkholder–Gundy good-`λ` inequality and the layer-cake formula.
2. **A.s.-continuous optional sampling at bounded stopping times**: for any `P`-a.s. continuous
   process `X` on `[0, T]` satisfying the conditional-expectation martingale identity
   `P[X t | ℱ s] =ᵐ[P] X s` (`s ≤ t ≤ T`) and any `ℱ`-stopping time `τ ≤ T`, the stopped value
   `stoppedValue X τ` is integrable with `∫ ω, stoppedValue X τ ω ∂P = ∫ ω, X 0 ω ∂P`; and if
   `τ ≤ t ≤ T`, then `stoppedValue X τ` agrees `P`-a.e. with an `ℱ t`-strongly measurable
   function.

## Main declarations

* `ProbabilityTheory.bdgConst`
* `ProbabilityTheory.lintegral_enorm_sSup_rpow_le_of_martingale_quadVar`
* `ProbabilityTheory.lintegral_enorm_rpow_le_of_martingale_quadVar`
* `ProbabilityTheory.integral_stoppedValue_eq_of_ae_continuous`
* `ProbabilityTheory.exists_stronglyMeasurable_ae_eq_stoppedValue_of_ae_continuous`
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Continuous-martingale BDG upper $L^p$ inequality via good-`λ` -/

/-- Explicit Burkholder–Davis–Gundy upper constant for exponent `p > 0`. -/
def bdgConst (p : ℝ) : ℝ := (2 : ℝ) ^ (1 + p + p * (p + 1) / 2)

/-- Definitional formula for `bdgConst`. -/
theorem bdgConst_def (p : ℝ) : bdgConst p = (2 : ℝ) ^ (1 + p + p * (p + 1) / 2) := rfl

/-- `bdgConst p` is strictly positive for every `p : ℝ`. -/
@[simp] theorem bdgConst_pos (p : ℝ) : 0 < bdgConst p :=
  Real.rpow_pos_of_pos two_pos _

/-- `bdgConst p` is nonnegative for every `p : ℝ`. -/
theorem bdgConst_nonneg (p : ℝ) : 0 ≤ bdgConst p := (bdgConst_pos p).le

/-- Layer-cake formula for the `p`-th power of a nonnegative measurable real function (`p > 0`). -/
private lemma lintegral_ofReal_rpow_eq_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_m : Measurable f)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂P =
      ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ f ω} * ENNReal.ofReal (p * t ^ (p - 1)) := by
  have hg_int : ∀ t > 0, IntervalIntegrable (fun u : ℝ => p * u ^ (p - 1)) volume 0 t :=
    fun t _ => (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p
  have hg_nn : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ p * u ^ (p - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
      mul_nonneg hp.le (Real.rpow_nonneg hu.le _)
  have hlc := lintegral_comp_eq_lintegral_meas_le_mul P (.of_forall hf_nn) hf_m.aemeasurable
    hg_int hg_nn
  rw [← hlc]
  refine lintegral_congr fun ω => ?_
  congr 1
  rw [intervalIntegral.integral_const_mul,
    _root_.integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel,
    Real.zero_rpow hp.ne', sub_zero, mul_div_cancel₀ _ hp.ne']

/-- Scaling change of variables `u = c * lam` (`c > 0`) for the `p`-weighted tail lintegral on
`Ioc 0 (R / c)`. -/
private lemma lintegral_Ioc_scale_tail (g : ℝ → ℝ≥0∞) (hg : Antitone g) {c p R : ℝ}
    (hc : 0 < c) :
    ∫⁻ lam in Set.Ioc 0 (R / c), g (c * lam) * ENNReal.ofReal (p * lam ^ (p - 1)) =
      ENNReal.ofReal (c ^ (-p)) *
        ∫⁻ u in Set.Ioc 0 R, g u * ENNReal.ofReal (p * u ^ (p - 1)) := by
  let F : ℝ → ℝ≥0∞ := fun u =>
    (Set.Ioc 0 R).indicator (fun v => g v * ENNReal.ofReal (p * v ^ (p - 1))) u
  have hF_m : Measurable F :=
    (hg.measurable.mul (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)).indicator
      measurableSet_Ioc
  have hmap : ∫⁻ u, F u ∂(Measure.map (c * ·) volume) = ∫⁻ lam, F (c * lam) :=
    lintegral_map hF_m (measurable_const_mul c)
  rw [Real.map_volume_mul_left hc.ne', lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hc)] at hmap
  let G : ℝ → ℝ≥0∞ := (Set.Ioc 0 (R / c)).indicator
    (fun x => g (c * x) * ENNReal.ofReal (p * x ^ (p - 1)))
  have hG_m : Measurable G :=
    ((hg.measurable.comp (measurable_const_mul c)).mul
      (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)).indicator measurableSet_Ioc
  have hpre : ∀ lam : ℝ, F (c * lam) = ENNReal.ofReal (c ^ (p - 1)) * G lam := by
    intro lam
    by_cases hlam : lam ∈ Set.Ioc 0 (R / c)
    · have hclam : c * lam ∈ Set.Ioc 0 R :=
        ⟨mul_pos hc hlam.1, (le_div_iff₀' hc).mp hlam.2⟩
      simp only [F, G, Set.indicator_of_mem hlam, Set.indicator_of_mem hclam]
      rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
        Real.mul_rpow hc.le hlam.1.le]
      congr 2; ring
    · have hclam : c * lam ∉ Set.Ioc 0 R := by
        intro h; apply hlam
        exact ⟨pos_of_mul_pos_right h.1 hc.le, (le_div_iff₀' hc).mpr h.2⟩
      simp only [F, G, Set.indicator_of_notMem hlam, Set.indicator_of_notMem hclam, mul_zero]
  simp_rw [hpre] at hmap
  rw [lintegral_const_mul _ hG_m] at hmap
  have hG_int : ∫⁻ lam, G lam =
      ∫⁻ lam in Set.Ioc 0 (R / c), g (c * lam) * ENNReal.ofReal (p * lam ^ (p - 1)) :=
    lintegral_indicator measurableSet_Ioc _
  have hF_int : ∫⁻ u, F u =
      ∫⁻ u in Set.Ioc 0 R, g u * ENNReal.ofReal (p * u ^ (p - 1)) :=
    lintegral_indicator measurableSet_Ioc _
  rw [hG_int, hF_int] at hmap
  have hfac : ENNReal.ofReal (c ^ (p - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc _)).ne'
  calc ∫⁻ lam in Set.Ioc 0 (R / c), g (c * lam) * ENNReal.ofReal (p * lam ^ (p - 1))
      = (ENNReal.ofReal (c ^ (p - 1)))⁻¹ *
          (ENNReal.ofReal (c ^ (p - 1)) *
            ∫⁻ lam in Set.Ioc 0 (R / c), g (c * lam) * ENNReal.ofReal (p * lam ^ (p - 1))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac ENNReal.ofReal_ne_top, one_mul]
    _ = (ENNReal.ofReal (c ^ (p - 1)))⁻¹ * (ENNReal.ofReal c⁻¹ *
          ∫⁻ u in Set.Ioc 0 R, g u * ENNReal.ofReal (p * u ^ (p - 1))) := by rw [← hmap]
    _ = ENNReal.ofReal (c ^ (-p)) *
          ∫⁻ u in Set.Ioc 0 R, g u * ENNReal.ofReal (p * u ^ (p - 1)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hc _),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hc.le _))]
        congr 2
        rw [← Real.rpow_neg hc.le, ← Real.rpow_neg_one c, ← Real.rpow_add hc]
        congr 1; ring

/-- Exhaustion of `Ioi 0` by `Ioc 0 (R n)` for a monotone unbounded sequence `R : ℕ → ℝ`. -/
private lemma lintegral_Ioi_eq_iSup_Ioc {R : ℕ → ℝ} (hRm : Monotone R)
    (hRt : Tendsto R atTop atTop) {h : ℝ → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ x in Set.Ioi (0 : ℝ), h x = ⨆ n : ℕ, ∫⁻ x in Set.Ioc 0 (R n), h x := by
  rw [← lintegral_indicator measurableSet_Ioi]
  have hpt : (Set.Ioi (0 : ℝ)).indicator h =
      fun x => ⨆ n : ℕ, (Set.Ioc 0 (R n)).indicator h x := by
    ext x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
      refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ x)
      obtain ⟨N, hN⟩ := (hRt.eventually_ge_atTop x).exists
      have hmem : x ∈ Set.Ioc 0 (R N) := ⟨hx, hN⟩
      exact le_iSup_of_le N (by rw [Set.indicator_of_mem hmem])
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hx)]
      exact (iSup_eq_bot.mpr fun n =>
        Set.indicator_of_notMem (fun (h' : x ∈ Set.Ioc 0 (R n)) => hx h'.1) _).symm
  rw [hpt, lintegral_iSup (fun n => hm.indicator measurableSet_Ioc)
    (fun i j hij x => Set.indicator_le_indicator_of_subset
      (Set.Ioc_subset_Ioc_right (hRm hij)) (fun _ => bot_le) x)]
  exact iSup_congr fun n => lintegral_indicator measurableSet_Ioc h

/-- Scaling change of variables `u = c * lam` (`c > 0`) on `Ioi 0`. -/
private lemma lintegral_Ioi_scale_tail (g : ℝ → ℝ≥0∞) (hg : Antitone g) {c p : ℝ}
    (hc : 0 < c) :
    ∫⁻ lam in Set.Ioi (0 : ℝ), g (c * lam) * ENNReal.ofReal (p * lam ^ (p - 1)) =
      ENNReal.ofReal (c ^ (-p)) *
        ∫⁻ u in Set.Ioi (0 : ℝ), g u * ENNReal.ofReal (p * u ^ (p - 1)) := by
  have hm1 : Measurable fun lam => g (c * lam) * ENNReal.ofReal (p * lam ^ (p - 1)) :=
    (hg.measurable.comp (measurable_const_mul c)).mul
      (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)
  have hm2 : Measurable fun u => g u * ENNReal.ofReal (p * u ^ (p - 1)) :=
    hg.measurable.mul (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)
  have hmono_nat : Monotone (fun n : ℕ => (n : ℝ) + 1) := fun i j hij => by
    dsimp only; exact_mod_cast Nat.add_le_add_right hij 1
  rw [lintegral_Ioi_eq_iSup_Ioc (fun i j hij => div_le_div_of_nonneg_right (hmono_nat hij) hc.le)
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const hc) hm1,
    lintegral_Ioi_eq_iSup_Ioc hmono_nat
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) hm2,
    ENNReal.mul_iSup]
  exact iSup_congr fun n => lintegral_Ioc_scale_tail g hg hc

/-- Running maximum `sSup ((fun t => |M t ω|) '' Icc 0 T)` exceeds `c` iff the hitting time of
`[c, ∞)` by `|M|` is at most `T`. -/
private lemma le_sSup_abs_Icc_iff_hittingAfter_le {Ω : Type*} {M : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (fun t => M t ω)) (T : ℝ≥0) (c : ℝ) (ω : Ω) :
    c ≤ sSup ((fun t => |M t ω|) '' Set.Icc 0 T) ↔
      Function.hittingAfter (fun u => |M u ω|) (Set.Ici c) 0 ≤ (T : WithTop ℝ≥0) := by
  rw [isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
    (X := fun u ω' => |M u ω'|) (hc ω).abs.isRightContinuous]
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr bot_le)
    (hc ω).abs.continuousOn
  have hsup : sSup ((fun t => |M t ω|) '' Set.Icc 0 T) = |M t₀ ω| := by
    refine le_antisymm ?_ (le_csSup (isCompact_Icc.image (hc ω).abs).bddAbove ⟨t₀, ht₀, rfl⟩)
    refine csSup_le ((Set.nonempty_Icc.mpr bot_le).image _) ?_
    rintro _ ⟨u, hu, rfl⟩; exact hmax hu
  rw [hsup]
  exact ⟨fun h => ⟨t₀, ht₀, h⟩, fun ⟨u, hu, hcu⟩ => hcu.trans (hmax hu)⟩

/-- `ℱ T`-measurability of the running maximum `sSup ((fun t => |M t ω|) '' Icc 0 T)` for an
everywhere-continuous adapted real process. -/
private lemma measurable_sSup_abs_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : StronglyAdapted ℱ M)
    (hc : ∀ ω, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    Measurable[ℱ T] (fun ω => sSup ((fun t => |M t ω|) '' Set.Icc 0 T)) := by
  have hA : Adapted ℱ (fun u ω => |M u ω|) := fun t =>
    continuous_abs.measurable.comp (hM t).measurable
  refine measurable_of_Ici fun c => ?_
  have heq : (fun ω => sSup ((fun t => |M t ω|) '' Set.Icc 0 T)) ⁻¹' Set.Ici c =
      {ω | Function.hittingAfter (fun u => |M u ω|) (Set.Ici c) 0 ≤ (T : WithTop ℝ≥0)} := by
    ext ω; exact le_sSup_abs_Icc_iff_hittingAfter_le hc T c ω
  rw [heq]
  exact hA.isStoppingTime_hittingAfter_of_isClosed (fun ω => (hc ω).abs) isClosed_Ici 0 T

/-- Stopping at `T` reproduces `stoppedValue` whenever `κ ≤ T`. -/
private lemma stoppedProcess_eq_stoppedValue_of_le {Ω E : Type*} (X : ℝ≥0 → Ω → E)
    {κ : Ω → WithTop ℝ≥0} {T : ℝ≥0} (hκ : ∀ ω, κ ω ≤ (T : WithTop ℝ≥0)) (ω : Ω) :
    stoppedProcess X κ T ω = stoppedValue X κ ω := by
  dsimp only [stoppedProcess, stoppedValue]
  rw [min_eq_right (hκ ω)]

/-- Coercion back from `untopA` for a finite `WithTop ℝ≥0`. -/
private lemma coe_untopA_eq_self {x : WithTop ℝ≥0} (hx : x ≠ ⊤) :
    ((x.untopA : ℝ≥0) : WithTop ℝ≥0) = x := by
  cases x with
  | top => exact absurd rfl hx
  | coe c => rfl

/-- Uniform upper bound when stopping an everywhere-continuous process `W` (`W 0 = 0`) at the
minimum of its `|W| ≥ K` hitting time with another random time. -/
private lemma abs_stoppedProcess_min_hittingAfter_le {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (fun t => W t ω)) (h0 : ∀ ω, W 0 ω = 0)
    {K : ℝ} (hK : 0 < K) (ρ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    |stoppedProcess W
      (fun ω' => min (Function.hittingAfter (fun u => |W u ω'|) (Set.Ici K) 0) (ρ ω')) t ω| ≤
      K := by
  let τ : Ω → WithTop ℝ≥0 := fun ω' => Function.hittingAfter (fun u => |W u ω'|) (Set.Ici K) 0
  let r : ℝ≥0 := (min (t : WithTop ℝ≥0) (ρ ω)).untopA
  have hr_coe : (r : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (ρ ω) := by
    cases hρ : ρ ω with
    | top => simp only [r, hρ, le_top, min_eq_left]; rfl
    | coe c => simp only [r, hρ, ← WithTop.coe_min]; rfl
  have hmin : min (t : WithTop ℝ≥0) (min (τ ω) (ρ ω)) = min (r : WithTop ℝ≥0) (τ ω) := by
    rw [hr_coe, min_comm (τ ω) (ρ ω), min_assoc]
  change |W (min (t : WithTop ℝ≥0) (min (τ ω) (ρ ω))).untopA ω| ≤ K
  rw [hmin]
  exact abs_stoppedProcess_hittingAfter_Ici_le hc h0 hK r ω

/-- Orthogonality of a uniformly bounded continuous martingale at two ordered bounded stopping
times `κ₁ ≤ κ₂ ≤ T`: `∫ M_{κ₁} * (M_{κ₂} - M_{κ₁}) ∂P = 0`. -/
private lemma integral_stoppedValue_mul_sub_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hc : ∀ ω, Continuous (fun t => M t ω))
    {κ₁ κ₂ : Ω → WithTop ℝ≥0} (hκ₁ : IsStoppingTime ℱ κ₁) (hκ₂ : IsStoppingTime ℱ κ₂)
    {T : ℝ≥0} (h12 : ∀ ω, κ₁ ω ≤ κ₂ ω) (h2T : ∀ ω, κ₂ ω ≤ (T : WithTop ℝ≥0))
    {B : ℝ} (hB : 0 ≤ B) (hMb : ∀ t ω, |stoppedProcess M κ₂ t ω| ≤ B) :
    ∫ ω, stoppedValue M κ₁ ω * (stoppedValue M κ₂ ω - stoppedValue M κ₁ ω) ∂P = 0 := by
  let X : ℝ≥0 → Ω → ℝ := stoppedProcess M κ₂
  have hX : Martingale X ℱ P := hM.stoppedProcess_of_continuous hc hκ₂
  have hX_cont : ∀ ω, Continuous (fun t => X t ω) := fun ω => by
    change Continuous fun t : ℝ≥0 => M (min (t : WithTop ℝ≥0) (κ₂ ω)).untopA ω
    have hcont_u : Continuous fun t : ℝ≥0 => (min (t : WithTop ℝ≥0) (κ₂ ω)).untopA := by
      cases h : κ₂ ω with
      | top =>
        have heq : (fun t : ℝ≥0 => (min (t : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0)).untopA) = id := by
          ext t; simp only [le_top, min_eq_left]; rfl
        rw [heq]; exact continuous_id
      | coe c =>
        have heq : (fun t : ℝ≥0 => (min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA) =
            fun t : ℝ≥0 => min t c := by
          ext t; simp only [← WithTop.coe_min]; rfl
        rw [heq]; exact continuous_id.min continuous_const
    exact (hc ω).comp hcont_u
  have hXT : ∀ ω, X T ω = stoppedValue M κ₂ ω := fun ω =>
    stoppedProcess_eq_stoppedValue_of_le M h2T ω
  have hXκ₁ : ∀ ω, stoppedValue X κ₁ ω = stoppedValue M κ₁ ω := fun ω => by
    have hfin : κ₁ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ((h12 ω).trans (h2T ω))
    change M (min ((κ₁ ω).untopA : WithTop ℝ≥0) (κ₂ ω)).untopA ω = M (κ₁ ω).untopA ω
    rw [coe_untopA_eq_self hfin, min_eq_left (h12 ω)]
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (dyadicCeilTime n (κ₁ ω)) (T : WithTop ℝ≥0)
  have hτ_st (n : ℕ) : IsStoppingTime ℱ (τ n) :=
    (hκ₁.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hτ_le (n : ℕ) (ω : Ω) : τ n ω ≤ (T : WithTop ℝ≥0) := min_le_right _ _
  have hτ_cnt (n : ℕ) : (Set.range (τ n)).Countable :=
    (countable_range_dyadicCeilTime κ₁ n).range_comp₂
      ((Set.countable_singleton (T : WithTop ℝ≥0)).mono Set.range_const_subset) min
  let F : ℕ → Ω → ℝ := fun n ω => stoppedValue X (τ n) ω * (X T ω - stoppedValue X (τ n) ω)
  have hF_zero (n : ℕ) : ∫ ω, F n ω ∂P = 0 := by
    have hsm : StronglyMeasurable[(hτ_st n).measurableSpace] (stoppedValue X (τ n)) :=
      hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range (hτ_st n) (hτ_cnt n)
    have hce : stoppedValue X (τ n) =ᵐ[P] P[X T | (hτ_st n).measurableSpace] :=
      hX.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτ_st n) (hτ_le n) (hτ_cnt n)
    have hb_τ : ∀ ω, |stoppedValue X (τ n) ω| ≤ B := fun ω => hMb _ ω
    have hmul_int : Integrable (fun ω => stoppedValue X (τ n) ω * X T ω) P :=
      Integrable.of_bound
        ((hsm.mono (hτ_st n).measurableSpace_le).aestronglyMeasurable.mul
          ((hX.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable) (B * B)
        (.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb_τ ω) (hMb T ω) (abs_nonneg _) hB)
    have hsq_int : Integrable (fun ω => stoppedValue X (τ n) ω * stoppedValue X (τ n) ω) P :=
      Integrable.of_bound
        ((hsm.mono (hτ_st n).measurableSpace_le).aestronglyMeasurable.mul
          (hsm.mono (hτ_st n).measurableSpace_le).aestronglyMeasurable) (B * B)
        (.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb_τ ω) (hb_τ ω) (abs_nonneg _) hB)
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := (hτ_st n).measurableSpace)
      hsm hmul_int (hX.integrable T)
    have heq_int : ∫ ω, stoppedValue X (τ n) ω * X T ω ∂P =
        ∫ ω, stoppedValue X (τ n) ω * stoppedValue X (τ n) ω ∂P := by
      calc ∫ ω, stoppedValue X (τ n) ω * X T ω ∂P
          = ∫ ω, P[stoppedValue X (τ n) * X T | (hτ_st n).measurableSpace] ω ∂P :=
            (integral_condExp (hτ_st n).measurableSpace_le).symm
        _ = ∫ ω, stoppedValue X (τ n) ω * P[X T | (hτ_st n).measurableSpace] ω ∂P :=
            integral_congr_ae hpull
        _ = ∫ ω, stoppedValue X (τ n) ω * stoppedValue X (τ n) ω ∂P :=
            integral_congr_ae (hce.mono fun ω hω => by simp only [hω])
    have hsub : (fun ω => F n ω) = fun ω =>
        stoppedValue X (τ n) ω * X T ω - stoppedValue X (τ n) ω * stoppedValue X (τ n) ω := by
      ext ω; simp only [F]; ring
    rw [hsub, integral_sub hmul_int hsq_int, heq_int, sub_self]
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) P := by
    have hsm := (hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
      (hτ_st n) (hτ_cnt n)).mono (hτ_st n).measurableSpace_le
    exact hsm.aestronglyMeasurable.mul
      ((((hX.stronglyAdapted T).mono (ℱ.le T)).sub hsm).aestronglyMeasurable)
  have hF_bdd (n : ℕ) : ∀ᵐ ω ∂P, ‖F n ω‖ ≤ B * (2 * B) := .of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |stoppedValue X (τ n) ω| ≤ B := hMb (τ n ω).untopA ω
    have h2 : |X T ω| ≤ B := hMb T ω
    exact mul_le_mul h1 ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) hB
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop
      (𝓝 (stoppedValue M κ₁ ω * (stoppedValue M κ₂ ω - stoppedValue M κ₁ ω))) := by
    refine .of_forall fun ω => ?_
    have hfin : κ₁ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ((h12 ω).trans (h2T ω))
    have hτ_tend : Tendsto (fun n => τ n ω) atTop (𝓝 (κ₁ ω)) := by
      have hmin := (tendsto_dyadicCeilTime (κ₁ ω)).min (tendsto_const_nhds (x := (T : WithTop ℝ≥0)))
      rwa [min_eq_left ((h12 ω).trans (h2T ω))] at hmin
    have hτ_ge : ∀ᶠ n in atTop, κ₁ ω ≤ τ n ω :=
      .of_forall fun n => le_min (le_dyadicCeilTime n (κ₁ ω)) ((h12 ω).trans (h2T ω))
    have hX_lim : Tendsto (fun n => stoppedValue X (τ n) ω) atTop (𝓝 (stoppedValue M κ₁ ω)) := by
      rw [← hXκ₁ ω]
      exact tendsto_stoppedValue_of_tendsto_of_le X hfin hτ_tend hτ_ge
        (hX_cont ω).continuousAt.continuousWithinAt
    rw [← hXT ω]
    exact hX_lim.mul (tendsto_const_nhds.sub hX_lim)
  have htend := tendsto_integral_of_dominated_convergence (fun _ => B * (2 * B)) hF_meas
    (integrable_const _) hF_bdd hF_lim
  simp_rw [hF_zero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- **Burkholder–Gundy good-`λ` inequality** for an everywhere-continuous real `ℱ`-martingale `M`
with continuous nondecreasing quadratic variation `A`. -/
private lemma good_lambda_martingale_quadVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M A : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hM_cont : ∀ ω, Continuous (fun t => M t ω))
    (hM0 : ∀ ω, M 0 ω = 0) (hA_sa : StronglyAdapted ℱ A)
    (hA_cont : ∀ ω, Continuous (fun t => A t ω)) (hA_mono : ∀ ω, Monotone (fun t => A t ω))
    (hA0 : ∀ ω, A 0 ω = 0) (hQV : Martingale (fun t ω => M t ω ^ 2 - A t ω) ℱ P)
    (T : ℝ≥0) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    P {ω | 2 * lam ≤ sSup ((fun t => |M t ω|) '' Set.Icc 0 T)} ≤
      ENNReal.ofReal (δ ^ 2) * P {ω | lam ≤ sSup ((fun t => |M t ω|) '' Set.Icc 0 T)} +
        P {ω | δ * lam ≤ Real.sqrt (A T ω)} := by
  let Mstar : Ω → ℝ := fun ω => sSup ((fun t => |M t ω|) '' Set.Icc 0 T)
  let τ₁ : Ω → WithTop ℝ≥0 :=
    fun ω => Function.hittingAfter (fun u => |M u ω|) (Set.Ici lam) 0
  let τ₂ : Ω → WithTop ℝ≥0 :=
    fun ω => Function.hittingAfter (fun u => |M u ω|) (Set.Ici (2 * lam)) 0
  let σ : Ω → WithTop ℝ≥0 :=
    fun ω => Function.hittingAfter (fun u => A u ω) (Set.Ici ((δ * lam) ^ 2)) 0
  let κ₁ : Ω → WithTop ℝ≥0 := fun ω => min (τ₁ ω) (min (σ ω) (T : WithTop ℝ≥0))
  let κ₂ : Ω → WithTop ℝ≥0 := fun ω => min (τ₂ ω) (min (σ ω) (T : WithTop ℝ≥0))
  have hM_abs : Adapted ℱ (fun u ω => |M u ω|) := fun t =>
    continuous_abs.measurable.comp (hM.stronglyAdapted t).measurable
  have hτ₁ : IsStoppingTime ℱ τ₁ :=
    hM_abs.isStoppingTime_hittingAfter_of_isClosed (fun ω => (hM_cont ω).abs) isClosed_Ici 0
  have hτ₂ : IsStoppingTime ℱ τ₂ :=
    hM_abs.isStoppingTime_hittingAfter_of_isClosed (fun ω => (hM_cont ω).abs) isClosed_Ici 0
  have hσ : IsStoppingTime ℱ σ :=
    hA_sa.adapted.isStoppingTime_hittingAfter_of_isClosed hA_cont isClosed_Ici 0
  have hκ₁ : IsStoppingTime ℱ κ₁ := hτ₁.min (hσ.min (isStoppingTime_const ℱ T))
  have hκ₂ : IsStoppingTime ℱ κ₂ := hτ₂.min (hσ.min (isStoppingTime_const ℱ T))
  have hτ12 : ∀ ω, τ₁ ω ≤ τ₂ ω := fun ω => by
    by_cases htop : τ₂ ω = ⊤
    · simp [htop]
    · obtain ⟨u, hu, hu0, hum⟩ :=
        isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous
          (X := fun u ω' => |M u ω'|) (hM_cont ω).abs.isRightContinuous htop
      dsimp only [τ₁, τ₂]; rw [hu]
      exact Function.hittingAfter_le_of_mem hu0
        (show lam ≤ |M u ω| by linarith [Set.mem_Ici.mp hum])
  have hκ12 : ∀ ω, κ₁ ω ≤ κ₂ ω := fun ω => min_le_min_right _ (hτ12 ω)
  have hκ2T : ∀ ω, κ₂ ω ≤ (T : WithTop ℝ≥0) := fun ω => (min_le_right _ _).trans (min_le_right _ _)
  have hκ1T : ∀ ω, κ₁ ω ≤ (T : WithTop ℝ≥0) := fun ω => (hκ12 ω).trans (hκ2T ω)
  have hM1_bdd : ∀ t ω, |stoppedProcess M κ₁ t ω| ≤ lam := fun t ω =>
    abs_stoppedProcess_min_hittingAfter_le hM_cont hM0 hlam _ t ω
  have hM2_bdd : ∀ t ω, |stoppedProcess M κ₂ t ω| ≤ 2 * lam := fun t ω =>
    abs_stoppedProcess_min_hittingAfter_le hM_cont hM0 (by positivity) _ t ω
  have hA_nonneg : ∀ t ω, 0 ≤ A t ω := fun t ω => by rw [← hA0 ω]; exact hA_mono ω bot_le
  have hA_bdd : ∀ (ρ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω),
      |stoppedProcess A (fun ω' => min (σ ω') (ρ ω')) t ω| ≤ (δ * lam) ^ 2 := by
    intro ρ t ω
    have hσ_eq :
        σ = fun ω' => Function.hittingAfter (fun u => |A u ω'|) (Set.Ici ((δ * lam) ^ 2)) 0 := by
      funext ω'; dsimp only [σ]; congr 1; funext u; exact (abs_of_nonneg (hA_nonneg u ω')).symm
    rw [hσ_eq]
    exact abs_stoppedProcess_min_hittingAfter_le hA_cont hA0 (by positivity) ρ t ω
  have hQV_int : ∀ (κ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ κ → (∀ ω, κ ω ≤ (T : WithTop ℝ≥0)) →
      ∀ (BM BA : ℝ), (∀ ω, |stoppedValue M κ ω| ≤ BM) → (∀ ω, |stoppedValue A κ ω| ≤ BA) →
        ∫ ω, stoppedValue M κ ω ^ 2 ∂P = ∫ ω, stoppedValue A κ ω ∂P := by
    intro κ hκ hκT BM BA hBM hBA
    have hst := hQV.stoppedProcess_of_continuous
      (fun ω => ((hM_cont ω).pow 2).sub (hA_cont ω)) hκ
    have h0_int : ∫ ω, stoppedProcess (fun t ω => M t ω ^ 2 - A t ω) κ T ω ∂P = 0 := by
      calc ∫ ω, stoppedProcess (fun t ω => M t ω ^ 2 - A t ω) κ T ω ∂P
          = ∫ ω, P[stoppedProcess (fun t ω => M t ω ^ 2 - A t ω) κ T | ℱ 0] ω ∂P :=
            (integral_condExp (ℱ.le 0)).symm
        _ = ∫ ω, stoppedProcess (fun t ω => M t ω ^ 2 - A t ω) κ 0 ω ∂P :=
            integral_congr_ae (hst.condExp_ae_eq bot_le)
        _ = 0 := by
            have hz : ∀ ω, stoppedProcess (fun t ω => M t ω ^ 2 - A t ω) κ 0 ω = 0 := fun ω => by
              dsimp only [stoppedProcess]
              have hm0 : min ((0 : ℝ≥0) : WithTop ℝ≥0) (κ ω) = (0 : ℝ≥0) := min_eq_left bot_le
              rw [hm0]; simp [hM0, hA0]
            simp [hz]
    have hpt : ∀ ω, stoppedProcess (fun t ω => M t ω ^ 2 - A t ω) κ T ω =
        stoppedValue M κ ω ^ 2 - stoppedValue A κ ω := fun ω =>
      stoppedProcess_eq_stoppedValue_of_le (fun t ω => M t ω ^ 2 - A t ω) hκT ω
    simp_rw [hpt] at h0_int
    have hMκ_sm : StronglyMeasurable (stoppedValue M κ) := by
      have := ((hM.stoppedProcess_of_continuous hM_cont hκ).stronglyAdapted T).mono (ℱ.le T)
      have heq : stoppedProcess M κ T = stoppedValue M κ :=
        funext fun ω => stoppedProcess_eq_stoppedValue_of_le M hκT ω
      rwa [heq] at this
    have hAκ_sm : StronglyMeasurable (stoppedValue A κ) := by
      have hAsa := ((((hA_sa.isStronglyPredictable_of_continuous hA_cont).isStronglyProgressive
        ).stoppedProcess hκ).stronglyAdapted T).mono (ℱ.le T)
      have heq : stoppedProcess A κ T = stoppedValue A κ :=
        funext fun ω => stoppedProcess_eq_stoppedValue_of_le A hκT ω
      rwa [heq] at hAsa
    have hMκ_sq_int : Integrable (fun ω => stoppedValue M κ ω ^ 2) P :=
      Integrable.of_bound (hMκ_sm.pow 2).aestronglyMeasurable (BM ^ 2) (.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hBM ω) 2)
    have hAκ_int : Integrable (stoppedValue A κ) P :=
      Integrable.of_bound hAκ_sm.aestronglyMeasurable BA (.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hBA ω)
    rw [integral_sub hMκ_sq_int hAκ_int] at h0_int
    exact sub_eq_zero.mp h0_int
  have hM1_val_bdd : ∀ ω, |stoppedValue M κ₁ ω| ≤ lam := fun ω => by
    rw [← stoppedProcess_eq_stoppedValue_of_le M hκ1T ω]; exact hM1_bdd T ω
  have hM2_val_bdd : ∀ ω, |stoppedValue M κ₂ ω| ≤ 2 * lam := fun ω => by
    rw [← stoppedProcess_eq_stoppedValue_of_le M hκ2T ω]; exact hM2_bdd T ω
  have hA1_val_bdd : ∀ ω, |stoppedValue A κ₁ ω| ≤ (δ * lam) ^ 2 := fun ω => by
    have h := hA_bdd (fun ω' => min (τ₁ ω') (T : WithTop ℝ≥0)) T ω
    have hmin : min (T : WithTop ℝ≥0) (min (σ ω) (min (τ₁ ω) (T : WithTop ℝ≥0))) = κ₁ ω := by
      dsimp only [κ₁]
      refine le_antisymm
        (le_min ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (le_min ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)))
        (le_min ((min_le_right _ _).trans (min_le_right _ _))
          (le_min ((min_le_right _ _).trans (min_le_left _ _))
            (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)))))
    change |A (min (T : WithTop ℝ≥0) (min (σ ω) (min (τ₁ ω) (T : WithTop ℝ≥0)))).untopA ω| ≤ _ at h
    rwa [hmin] at h
  have hA2_val_bdd : ∀ ω, |stoppedValue A κ₂ ω| ≤ (δ * lam) ^ 2 := fun ω => by
    have h := hA_bdd (fun ω' => min (τ₂ ω') (T : WithTop ℝ≥0)) T ω
    have hmin : min (T : WithTop ℝ≥0) (min (σ ω) (min (τ₂ ω) (T : WithTop ℝ≥0))) = κ₂ ω := by
      dsimp only [κ₂]
      refine le_antisymm
        (le_min ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (le_min ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)))
        (le_min ((min_le_right _ _).trans (min_le_right _ _))
          (le_min ((min_le_right _ _).trans (min_le_left _ _))
            (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)))))
    change |A (min (T : WithTop ℝ≥0) (min (σ ω) (min (τ₂ ω) (T : WithTop ℝ≥0)))).untopA ω| ≤ _ at h
    rwa [hmin] at h
  have hM1_sm : StronglyMeasurable (stoppedValue M κ₁) := by
    have := ((hM.stoppedProcess_of_continuous hM_cont hκ₁).stronglyAdapted T).mono (ℱ.le T)
    have heq : stoppedProcess M κ₁ T = stoppedValue M κ₁ :=
      funext fun ω => stoppedProcess_eq_stoppedValue_of_le M hκ1T ω
    rwa [heq] at this
  have hM2_sm : StronglyMeasurable (stoppedValue M κ₂) := by
    have := ((hM.stoppedProcess_of_continuous hM_cont hκ₂).stronglyAdapted T).mono (ℱ.le T)
    have heq : stoppedProcess M κ₂ T = stoppedValue M κ₂ :=
      funext fun ω => stoppedProcess_eq_stoppedValue_of_le M hκ2T ω
    rwa [heq] at this
  have hA1_sm : StronglyMeasurable (stoppedValue A κ₁) := by
    have hAsa := ((((hA_sa.isStronglyPredictable_of_continuous hA_cont).isStronglyProgressive
      ).stoppedProcess hκ₁).stronglyAdapted T).mono (ℱ.le T)
    have heq : stoppedProcess A κ₁ T = stoppedValue A κ₁ :=
      funext fun ω => stoppedProcess_eq_stoppedValue_of_le A hκ1T ω
    rwa [heq] at hAsa
  have hA2_sm : StronglyMeasurable (stoppedValue A κ₂) := by
    have hAsa := ((((hA_sa.isStronglyPredictable_of_continuous hA_cont).isStronglyProgressive
      ).stoppedProcess hκ₂).stronglyAdapted T).mono (ℱ.le T)
    have heq : stoppedProcess A κ₂ T = stoppedValue A κ₂ :=
      funext fun ω => stoppedProcess_eq_stoppedValue_of_le A hκ2T ω
    rwa [heq] at hAsa
  have hM1_sq_int : Integrable (fun ω => stoppedValue M κ₁ ω ^ 2) P :=
    Integrable.of_bound (hM1_sm.pow 2).aestronglyMeasurable (lam ^ 2) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM1_val_bdd ω) 2)
  have hM2_sq_int : Integrable (fun ω => stoppedValue M κ₂ ω ^ 2) P :=
    Integrable.of_bound (hM2_sm.pow 2).aestronglyMeasurable ((2 * lam) ^ 2) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM2_val_bdd ω) 2)
  have hcross_int : Integrable
      (fun ω => stoppedValue M κ₁ ω * (stoppedValue M κ₂ ω - stoppedValue M κ₁ ω)) P :=
    Integrable.of_bound (hM1_sm.mul (hM2_sm.sub hM1_sm)).aestronglyMeasurable (lam * (3 * lam))
      (.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM1_val_bdd ω)
          ((abs_sub _ _).trans (by linarith [hM2_val_bdd ω, hM1_val_bdd ω]))
          (abs_nonneg _) hlam.le)
  have hA1_int : Integrable (stoppedValue A κ₁) P :=
    Integrable.of_bound hA1_sm.aestronglyMeasurable ((δ * lam) ^ 2)
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hA1_val_bdd ω)
  have hA2_int : Integrable (stoppedValue A κ₂) P :=
    Integrable.of_bound hA2_sm.aestronglyMeasurable ((δ * lam) ^ 2)
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hA2_val_bdd ω)
  have hdiff_sq_eq : ∫ ω, (stoppedValue M κ₂ ω - stoppedValue M κ₁ ω) ^ 2 ∂P =
      ∫ ω, (stoppedValue A κ₂ ω - stoppedValue A κ₁ ω) ∂P := by
    have halg : (fun ω => (stoppedValue M κ₂ ω - stoppedValue M κ₁ ω) ^ 2) = fun ω =>
        (stoppedValue M κ₂ ω ^ 2 - stoppedValue M κ₁ ω ^ 2) -
          2 * (stoppedValue M κ₁ ω * (stoppedValue M κ₂ ω - stoppedValue M κ₁ ω)) := by
      ext ω; ring
    have hM21_int : Integrable (fun ω => stoppedValue M κ₂ ω ^ 2 - stoppedValue M κ₁ ω ^ 2) P :=
      hM2_sq_int.sub hM1_sq_int
    rw [halg, integral_sub hM21_int (hcross_int.const_mul 2),
      integral_const_mul, integral_stoppedValue_mul_sub_eq_zero hM hM_cont hκ₁ hκ₂ hκ12 hκ2T
        (by positivity) hM2_bdd,
      mul_zero, sub_zero, integral_sub hM2_sq_int hM1_sq_int,
      hQV_int κ₂ hκ₂ hκ2T (2 * lam) ((δ * lam) ^ 2) hM2_val_bdd hA2_val_bdd,
      hQV_int κ₁ hκ₁ hκ1T lam ((δ * lam) ^ 2) hM1_val_bdd hA1_val_bdd,
      integral_sub hA2_int hA1_int]
  let E : Set Ω := {ω | 2 * lam ≤ Mstar ω ∧ A T ω < (δ * lam) ^ 2}
  let F : Set Ω := {ω | lam ≤ Mstar ω}
  have hMstar_m : Measurable Mstar :=
    (measurable_sSup_abs_Icc hM.stronglyAdapted hM_cont T).mono (ℱ.le T) le_rfl
  have hAT_m : Measurable (A T) := ((hA_sa T).mono (ℱ.le T)).measurable
  have hE_m : MeasurableSet E :=
    (hMstar_m measurableSet_Ici).inter (hAT_m measurableSet_Iio)
  have hF_m : MeasurableSet F := hMstar_m measurableSet_Ici
  have hlow : ∀ ω, E.indicator (fun _ => lam ^ 2) ω ≤
      (stoppedValue M κ₂ ω - stoppedValue M κ₁ ω) ^ 2 := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hτ2_le : τ₂ ω ≤ (T : WithTop ℝ≥0) :=
        (le_sSup_abs_Icc_iff_hittingAfter_le hM_cont T (2 * lam) ω).mp hω.1
      have hT_lt_σ : (T : WithTop ℝ≥0) < σ ω := by
        by_contra hle
        push Not at hle
        obtain ⟨u, hu, huA⟩ :=
          (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous (hA_cont ω).isRightContinuous).mp
            hle
        have : (δ * lam) ^ 2 ≤ A T ω := (Set.mem_Ici.mp huA).trans (hA_mono ω hu.2)
        linarith [hω.2]
      have hκ2_eq : κ₂ ω = τ₂ ω := by
        simp only [κ₂, min_eq_right hT_lt_σ.le, min_eq_left hτ2_le]
      have hκ1_eq : κ₁ ω = τ₁ ω := by
        simp only [κ₁, min_eq_right hT_lt_σ.le, min_eq_left ((hτ12 ω).trans hτ2_le)]
      have hτ2_ne : τ₂ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτ2_le
      obtain ⟨u₂, hu₂, _, hu₂m⟩ :=
        isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous
          (X := fun u ω' => |M u ω'|) (hM_cont ω).abs.isRightContinuous hτ2_ne
      have hM2_ge : 2 * lam ≤ |stoppedValue M κ₂ ω| := by
        rw [stoppedValue, hκ2_eq]; dsimp only [τ₂]; rw [hu₂]; exact Set.mem_Ici.mp hu₂m
      have hdiff_ge : lam ≤ |stoppedValue M κ₂ ω - stoppedValue M κ₁ ω| := by
        have htri := abs_sub_abs_le_abs_sub (stoppedValue M κ₂ ω) (stoppedValue M κ₁ ω)
        linarith [hM1_val_bdd ω]
      have hsq := pow_le_pow_left₀ hlam.le hdiff_ge 2
      rwa [sq_abs] at hsq
    · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
  have hup : ∀ ω, stoppedValue A κ₂ ω - stoppedValue A κ₁ ω ≤
      F.indicator (fun _ => (δ * lam) ^ 2) ω := by
    intro ω
    by_cases hω : ω ∈ F
    · rw [Set.indicator_of_mem hω]
      have hA1_nn : 0 ≤ stoppedValue A κ₁ ω := hA_nonneg _ ω
      have hA2_le : stoppedValue A κ₂ ω ≤ (δ * lam) ^ 2 :=
        (le_abs_self _).trans (hA2_val_bdd ω)
      linarith
    · rw [Set.indicator_of_notMem hω]
      have hT_lt_τ1 : (T : WithTop ℝ≥0) < τ₁ ω := by
        by_contra hle; push Not at hle
        exact hω ((le_sSup_abs_Icc_iff_hittingAfter_le hM_cont T lam ω).mpr hle)
      have hT_lt_τ2 : (T : WithTop ℝ≥0) < τ₂ ω := lt_of_lt_of_le hT_lt_τ1 (hτ12 ω)
      have hκ1_eq : κ₁ ω = min (σ ω) (T : WithTop ℝ≥0) :=
        min_eq_right ((min_le_right _ _).trans hT_lt_τ1.le)
      have hκ2_eq : κ₂ ω = min (σ ω) (T : WithTop ℝ≥0) :=
        min_eq_right ((min_le_right _ _).trans hT_lt_τ2.le)
      rw [stoppedValue, stoppedValue, hκ1_eq, hκ2_eq, sub_self]
  have hdiff_sq_int : Integrable (fun ω => (stoppedValue M κ₂ ω - stoppedValue M κ₁ ω) ^ 2) P :=
    Integrable.of_bound ((hM2_sm.sub hM1_sm).pow 2).aestronglyMeasurable ((3 * lam) ^ 2)
      (.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (by linarith [hM2_val_bdd ω, hM1_val_bdd ω])) 2)
  have hI1 : lam ^ 2 * P.real E ≤ ∫ ω, (stoppedValue M κ₂ ω - stoppedValue M κ₁ ω) ^ 2 ∂P := by
    calc lam ^ 2 * P.real E
        = ∫ ω, E.indicator (fun _ => lam ^ 2) ω ∂P := by
          rw [integral_indicator_const _ hE_m, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, (stoppedValue M κ₂ ω - stoppedValue M κ₁ ω) ^ 2 ∂P :=
          integral_mono ((integrable_const _).indicator hE_m) hdiff_sq_int hlow
  have hI2 : ∫ ω, (stoppedValue A κ₂ ω - stoppedValue A κ₁ ω) ∂P ≤ (δ * lam) ^ 2 * P.real F := by
    calc ∫ ω, (stoppedValue A κ₂ ω - stoppedValue A κ₁ ω) ∂P
        ≤ ∫ ω, F.indicator (fun _ => (δ * lam) ^ 2) ω ∂P :=
          integral_mono (hA2_int.sub hA1_int) ((integrable_const _).indicator hF_m) hup
      _ = (δ * lam) ^ 2 * P.real F := by
          rw [integral_indicator_const _ hF_m, smul_eq_mul, mul_comm]
  have hPE_real : P.real E ≤ δ ^ 2 * P.real F := by
    have hchain : lam ^ 2 * P.real E ≤ (δ * lam) ^ 2 * P.real F := by
      linarith [hI1, hI2, hdiff_sq_eq]
    have hlam2 : 0 < lam ^ 2 := by positivity
    nlinarith [mul_pow δ lam 2]
  have hPE_enn : P E ≤ ENNReal.ofReal (δ ^ 2) * P F := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P E), ← ENNReal.ofReal_toReal (measure_ne_top P F),
      ← ENNReal.ofReal_mul (sq_nonneg δ)]
    exact ENNReal.ofReal_le_ofReal hPE_real
  have hsub : {ω | 2 * lam ≤ Mstar ω} ⊆ E ∪ {ω | δ * lam ≤ Real.sqrt (A T ω)} := by
    intro ω hω
    by_cases hA : A T ω < (δ * lam) ^ 2
    · exact Or.inl ⟨hω, hA⟩
    · push Not at hA
      refine Or.inr ?_
      have := Real.sqrt_le_sqrt hA
      rwa [Real.sqrt_sq (by positivity)] at this
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by gcongr))

/-- **Burkholder–Davis–Gundy upper $L^p$ inequality (`p > 0`) for the running maximum** of an
everywhere-continuous real `ℱ`-martingale `M` starting at `0` with continuous nondecreasing
quadratic variation `A` (`M² - A` an `ℱ`-martingale). -/
theorem lintegral_enorm_sSup_rpow_le_of_martingale_quadVar
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {M A : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM_cont : ∀ ω, Continuous (fun t => M t ω))
    (hM0 : ∀ ω, M 0 ω = 0) (hA_sa : StronglyAdapted ℱ A)
    (hA_cont : ∀ ω, Continuous (fun t => A t ω)) (hA_mono : ∀ ω, Monotone (fun t => A t ω))
    (hA0 : ∀ ω, A 0 ω = 0) (hQV : Martingale (fun t ω => M t ω ^ 2 - A t ω) ℱ P)
    (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖sSup ((fun t => |M t ω|) '' Set.Icc 0 T)‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) * ∫⁻ ω, ENNReal.ofReal (A T ω) ^ (p / 2) ∂P := by
  let Mstar : Ω → ℝ := fun ω => sSup ((fun t => |M t ω|) '' Set.Icc 0 T)
  let SqA : Ω → ℝ := fun ω => Real.sqrt (A T ω)
  have hMstar_nn : ∀ ω, 0 ≤ Mstar ω := fun ω => by
    have h0 : |M 0 ω| ≤ Mstar ω :=
      le_csSup (isCompact_Icc.image (hM_cont ω).abs).bddAbove ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩
    simpa [hM0 ω] using h0
  have hMstar_m : Measurable Mstar :=
    (measurable_sSup_abs_Icc hM.stronglyAdapted hM_cont T).mono (ℱ.le T) le_rfl
  have hSqA_nn : ∀ ω, 0 ≤ SqA ω := fun ω => Real.sqrt_nonneg _
  have hSqA_m : Measurable SqA :=
    Real.continuous_sqrt.measurable.comp ((hA_sa T).mono (ℱ.le T)).measurable
  have hA_nn : ∀ ω, 0 ≤ A T ω := fun ω => by rw [← hA0 ω]; exact hA_mono ω bot_le
  let gM : ℝ → ℝ≥0∞ := fun t => P {ω | t ≤ Mstar ω}
  let gA : ℝ → ℝ≥0∞ := fun t => P {ω | t ≤ SqA ω}
  have hgM_anti : Antitone gM := fun s t hst => measure_mono fun ω h => hst.trans h
  have hgA_anti : Antitone gA := fun s t hst => measure_mono fun ω h => hst.trans h
  let δ : ℝ := (2 : ℝ) ^ (-(p + 1) / 2)
  have hδ : 0 < δ := Real.rpow_pos_of_pos two_pos _
  have hδ2 : δ ^ 2 = (2 : ℝ) ^ (-(p + 1)) := by
    rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul two_pos.le]
    congr 1; push_cast; ring
  have h2neg : (2 : ℝ) ^ (-p) = δ ^ 2 + δ ^ 2 := by
    rw [hδ2, ← two_mul, ← Real.rpow_one_add' two_pos.le (by linarith)]
    congr 1; ring
  let I : ℝ → ℝ≥0∞ := fun R =>
    ∫⁻ u in Set.Ioc 0 R, gM u * ENNReal.ofReal (p * u ^ (p - 1))
  let J : ℝ≥0∞ := ∫⁻ u in Set.Ioi (0 : ℝ), gA u * ENNReal.ofReal (p * u ^ (p - 1))
  have hI_fin : ∀ R ≥ 0, I R < ⊤ := fun R _ => by
    have hle : I R ≤ ∫⁻ u in Set.Ioc 0 R, ENNReal.ofReal (p * u ^ (p - 1)) := by
      refine setLIntegral_mono' measurableSet_Ioc fun u _ => ?_
      calc gM u * ENNReal.ofReal (p * u ^ (p - 1))
          ≤ 1 * ENNReal.ofReal (p * u ^ (p - 1)) := by
            have hp1 : gM u ≤ 1 := prob_le_one
            gcongr
        _ = ENNReal.ofReal (p * u ^ (p - 1)) := one_mul _
    have hint : IntegrableOn (fun u : ℝ => p * u ^ (p - 1)) (Set.Ioc 0 R) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p).1
    have hfin_int : ∫⁻ u in Set.Ioc 0 R, ENNReal.ofReal (p * u ^ (p - 1)) =
        ENNReal.ofReal (∫ u in Set.Ioc 0 R, p * u ^ (p - 1)) :=
      (ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
          mul_nonneg hp.le (Real.rpow_nonneg hu.1.le _))).symm
    exact (hle.trans_eq hfin_int).trans_lt ENNReal.ofReal_lt_top
  have hI_le : ∀ R ≥ 0, I R ≤ ENNReal.ofReal (bdgConst p) * J := fun R hR => by
    have hstep1 : ENNReal.ofReal ((2 : ℝ) ^ (-p)) * I R ≤
        ENNReal.ofReal (δ ^ 2) * I R + ENNReal.ofReal (δ ^ (-p)) * J := by
      rw [← lintegral_Ioc_scale_tail gM hgM_anti two_pos,
        ← lintegral_Ioi_scale_tail gA hgA_anti hδ]
      have hgl : ∫⁻ lam in Set.Ioc 0 (R / 2), gM (2 * lam) * ENNReal.ofReal (p * lam ^ (p - 1)) ≤
          ∫⁻ lam in Set.Ioc 0 (R / 2),
            (ENNReal.ofReal (δ ^ 2) * gM lam * ENNReal.ofReal (p * lam ^ (p - 1)) +
              gA (δ * lam) * ENNReal.ofReal (p * lam ^ (p - 1))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun lam hlam => ?_
        rw [← add_mul]
        have hgood := good_lambda_martingale_quadVar hM hM_cont hM0 hA_sa hA_cont hA_mono hA0 hQV T
          hlam.1 hδ
        gcongr
      have hm_1 : Measurable fun lam : ℝ =>
          ENNReal.ofReal (δ ^ 2) * gM lam * ENNReal.ofReal (p * lam ^ (p - 1)) :=
        (measurable_const.mul hgM_anti.measurable).mul
          (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)
      refine hgl.trans ?_
      rw [lintegral_add_left hm_1]
      refine add_le_add ?_ (lintegral_mono_set Set.Ioc_subset_Ioi_self)
      let fM : ℝ → ℝ≥0∞ := fun lam => gM lam * ENNReal.ofReal (p * lam ^ (p - 1))
      have hfM_m : Measurable fM := hgM_anti.measurable.mul
        (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)
      have hmul : ∀ lam : ℝ, ENNReal.ofReal (δ ^ 2) * gM lam * ENNReal.ofReal (p * lam ^ (p - 1)) =
          ENNReal.ofReal (δ ^ 2) * fM lam := fun lam => mul_assoc _ _ _
      simp_rw [hmul]
      rw [lintegral_const_mul _ hfM_m]
      have hsub : Set.Ioc 0 (R / 2) ⊆ Set.Ioc 0 R := Set.Ioc_subset_Ioc_right (by linarith)
      have hmono := lintegral_mono_set (μ := volume) (f := fM) hsub
      gcongr
    have hsplit : ENNReal.ofReal ((2 : ℝ) ^ (-p)) * I R =
        ENNReal.ofReal (δ ^ 2) * I R + ENNReal.ofReal (δ ^ 2) * I R := by
      rw [h2neg, ENNReal.ofReal_add (sq_nonneg δ) (sq_nonneg δ), add_mul]
    rw [hsplit] at hstep1
    have hhalf : ENNReal.ofReal (δ ^ 2) * I R ≤ ENNReal.ofReal (δ ^ (-p)) * J :=
      (ENNReal.add_le_add_iff_left
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hI_fin R hR).ne)).mp hstep1
    have hδ2_pos : 0 < δ ^ 2 := by positivity
    have hδ2_ne0 : ENNReal.ofReal (δ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hδ2_pos).ne'
    have hmul_inv : (ENNReal.ofReal (δ ^ 2))⁻¹ * (ENNReal.ofReal (δ ^ 2) * I R) ≤
        (ENNReal.ofReal (δ ^ 2))⁻¹ * (ENNReal.ofReal (δ ^ (-p)) * J) := by gcongr
    rw [← mul_assoc, ENNReal.inv_mul_cancel hδ2_ne0 ENNReal.ofReal_ne_top, one_mul,
      ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hδ2_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ2_pos.le)] at hmul_inv
    have hconst : (δ ^ 2)⁻¹ * δ ^ (-p) = bdgConst p := by
      rw [bdgConst_def, hδ2, ← Real.rpow_neg two_pos.le, neg_neg,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 1; ring
    rwa [hconst] at hmul_inv
  have hLHS : ∫⁻ ω, ‖Mstar ω‖ₑ ^ p ∂P =
      ∫⁻ u in Set.Ioi (0 : ℝ), gM u * ENNReal.ofReal (p * u ^ (p - 1)) := by
    rw [← lintegral_ofReal_rpow_eq_tail P hMstar_nn hMstar_m hp]
    refine lintegral_congr fun ω => ?_
    rw [Real.eNorm_eq_ofReal (hMstar_nn ω), ENNReal.ofReal_rpow_of_nonneg (hMstar_nn ω) hp.le]
  have hRHS : ∫⁻ ω, ENNReal.ofReal (A T ω) ^ (p / 2) ∂P = J := by
    dsimp only [J]
    rw [← lintegral_ofReal_rpow_eq_tail P hSqA_nn hSqA_m hp]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hA_nn ω) (half_pos hp).le]
    congr 1
    dsimp only [SqA]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hA_nn ω)]
    congr 1; ring
  rw [hLHS, hRHS]
  have hmM : Measurable fun u => gM u * ENNReal.ofReal (p * u ^ (p - 1)) :=
    hgM_anti.measurable.mul (((measurable_id.pow_const (p - 1)).const_mul p).ennreal_ofReal)
  have hmono_nat : Monotone (fun n : ℕ => (n : ℝ) + 1) := fun i j hij => by
    dsimp only; exact_mod_cast Nat.add_le_add_right hij 1
  rw [lintegral_Ioi_eq_iSup_Ioc hmono_nat
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) hmM]
  exact iSup_le fun n => hI_le ((n : ℝ) + 1) (by positivity)

/-- **Burkholder–Davis–Gundy upper $L^p$ inequality (`p > 0`) at a fixed horizon `T`** for an
everywhere-continuous real `ℱ`-martingale `M` starting at `0` with continuous nondecreasing
quadratic variation `A`. -/
theorem lintegral_enorm_rpow_le_of_martingale_quadVar
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {M A : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM_cont : ∀ ω, Continuous (fun t => M t ω))
    (hM0 : ∀ ω, M 0 ω = 0) (hA_sa : StronglyAdapted ℱ A)
    (hA_cont : ∀ ω, Continuous (fun t => A t ω)) (hA_mono : ∀ ω, Monotone (fun t => A t ω))
    (hA0 : ∀ ω, A 0 ω = 0) (hQV : Martingale (fun t ω => M t ω ^ 2 - A t ω) ℱ P)
    (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) * ∫⁻ ω, ENNReal.ofReal (A T ω) ^ (p / 2) ∂P := by
  refine (lintegral_mono fun ω => ENNReal.rpow_le_rpow ?_ hp.le).trans
    (lintegral_enorm_sSup_rpow_le_of_martingale_quadVar hM hM_cont hM0 hA_sa hA_cont hA_mono
      hA0 hQV T hp)
  have hle : |M T ω| ≤ sSup ((fun t => |M t ω|) '' Set.Icc 0 T) :=
    le_csSup (isCompact_Icc.image (hM_cont ω).abs).bddAbove ⟨T, ⟨bot_le, le_rfl⟩, rfl⟩
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal ((abs_nonneg _).trans hle)]
  exact ENNReal.ofReal_le_ofReal hle

/-! ### Section 2: A.s.-continuous optional sampling at bounded stopping times -/

/-- Conditioning a `[0, T]`-martingale on `ℱ (min t T)` yields a genuine global `ℱ`-martingale
`Y` agreeing `P`-a.e. with `X (min t T)` at every time `t`. -/
private lemma martingale_condExp_min_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX_mg : ∀ ⦃s t⦄, s ≤ t → t ≤ T → P[X t | ℱ s] =ᵐ[P] X s) :
    let Y : ℝ≥0 → Ω → ℝ := fun t => P[X (min t T) | ℱ (min t T)]
    Martingale Y ℱ P ∧ ∀ t, Y t =ᵐ[P] X (min t T) := by
  intro Y
  have hY_ae : ∀ t, Y t =ᵐ[P] X (min t T) := fun t => hX_mg le_rfl (min_le_right t T)
  refine ⟨⟨fun t => stronglyMeasurable_condExp.mono (ℱ.mono (min_le_left t T)),
    fun {s t} hst => ?_⟩, hY_ae⟩
  refine (condExp_congr_ae (hY_ae t)).trans ?_
  by_cases hs : s ≤ T
  · have hms : min s T = s := min_eq_left hs
    refine (hX_mg (le_min hst hs) (min_le_right t T)).trans ?_
    simpa only [hms] using (hY_ae s).symm
  · push Not at hs
    have hms : min s T = T := min_eq_right hs.le
    have hmt : min t T = T := min_eq_right (hs.le.trans hst)
    rw [hmt]
    have hXT_eq : X T =ᵐ[P] Y T := by simpa only [min_self] using (hY_ae T).symm
    refine (condExp_congr_ae hXT_eq).trans ?_
    have hsmT : StronglyMeasurable[ℱ s] (Y T) :=
      stronglyMeasurable_condExp.mono (ℱ.mono ((min_le_right T T).trans hs.le))
    have hce : P[Y T | ℱ s] =ᵐ[P] Y T :=
      (condExp_of_stronglyMeasurable (ℱ.le s) hsmT integrable_condExp).eventuallyEq
    refine hce.trans ?_
    filter_upwards [hY_ae T, hY_ae s] with ω h1 h2
    rw [h1, h2, min_self, hms]

/-- If two processes agree `P`-a.e. at every fixed time, their stopped values agree `P`-a.e. at
every countable-range random time. -/
private lemma stoppedValue_ae_eq_of_countable_range {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → E} (hXY : ∀ t, Y t =ᵐ[P] X t)
    {σ : Ω → WithTop ℝ≥0} (hcnt : (Set.range σ).Countable) :
    stoppedValue Y σ =ᵐ[P] stoppedValue X σ := by
  have hall : ∀ᵐ ω ∂P, ∀ r ∈ Set.range σ, Y r.untopA ω = X r.untopA ω :=
    (ae_ball_iff hcnt).mpr fun r _ => hXY r.untopA
  filter_upwards [hall] with ω hω
  exact hω (σ ω) ⟨ω, rfl⟩

/-- **Optional sampling for a `P`-a.s. continuous `ℱ`-martingale on `[0, T]` at a bounded stopping
time**: the stopped value `stoppedValue X τ` is integrable and satisfies
`∫ ω, stoppedValue X τ ω ∂P = ∫ ω, X 0 ω ∂P`. -/
theorem integral_stoppedValue_eq_of_ae_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX_mg : ∀ ⦃s t⦄, s ≤ t → t ≤ T → P[X t | ℱ s] =ᵐ[P] X s)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Icc 0 T))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτT : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) :
    Integrable (stoppedValue X τ) P ∧ ∫ ω, stoppedValue X τ ω ∂P = ∫ ω, X 0 ω ∂P := by
  let Y : ℝ≥0 → Ω → ℝ := fun t => P[X (min t T) | ℱ (min t T)]
  obtain ⟨hY, hY_ae⟩ := martingale_condExp_min_const hX_mg
  let Xc : ℝ≥0 → Ω → ℝ := fun t ω => X (min t T) ω
  have hXc_cont : ∀ᵐ ω ∂P, Continuous (fun t => Xc t ω) :=
    hc.mono fun ω hω => hω.comp_continuous (continuous_id.min continuous_const)
      fun t => ⟨bot_le, min_le_right t T⟩
  let τd : ℕ → Ω → WithTop ℝ≥0 := fun d ω => min (dyadicCeilTime d (τ ω)) (T : WithTop ℝ≥0)
  have hτd_st (d : ℕ) : IsStoppingTime ℱ (τd d) :=
    (hτ.dyadicCeilTime d).min (isStoppingTime_const ℱ T)
  have hτd_le (d : ℕ) (ω : Ω) : τd d ω ≤ (T : WithTop ℝ≥0) := min_le_right _ _
  have hτd_cnt (d : ℕ) : (Set.range (τd d)).Countable :=
    (countable_range_dyadicCeilTime τ d).range_comp₂
      ((Set.countable_singleton (T : WithTop ℝ≥0)).mono Set.range_const_subset) min
  have hXc_eq_X : ∀ (σ : Ω → WithTop ℝ≥0), (∀ ω, σ ω ≤ (T : WithTop ℝ≥0)) →
      stoppedValue Xc σ = stoppedValue X σ := fun σ hσ => by
    ext ω
    have hfin : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hσ ω)
    have hle : (σ ω).untopA ≤ T :=
      WithTop.coe_le_coe.mp (by rw [coe_untopA_eq_self hfin]; exact hσ ω)
    simp only [stoppedValue, Xc, min_eq_left hle]
  have hce (d : ℕ) : P[Y T | (hτd_st d).measurableSpace] =ᵐ[P] stoppedValue Y (τd d) :=
    (hY.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτd_st d)
      (hτd_le d) (hτd_cnt d)).symm
  have hUI : UniformIntegrable (fun d => stoppedValue Y (τd d)) 1 P :=
    ((hY.integrable T).uniformIntegrable_condExp (fun d => (hτd_st d).measurableSpace_le)).ae_eq hce
  have hYX_d : ∀ᵐ ω ∂P, ∀ d : ℕ, stoppedValue Y (τd d) ω = stoppedValue Xc (τd d) ω :=
    ae_all_iff.mpr fun d => stoppedValue_ae_eq_of_countable_range hY_ae (hτd_cnt d)
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun d => stoppedValue Y (τd d) ω) atTop
      (𝓝 (stoppedValue Xc τ ω)) := by
    filter_upwards [hXc_cont, hYX_d] with ω hω hEq
    have hfin : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτT ω)
    have htend : Tendsto (fun d => τd d ω) atTop (𝓝 (τ ω)) := by
      have hmin := (tendsto_dyadicCeilTime (τ ω)).min (tendsto_const_nhds (x := (T : WithTop ℝ≥0)))
      rwa [min_eq_left (hτT ω)] at hmin
    have hlim := tendsto_stoppedValue_of_tendsto_of_le Xc hfin htend
      (.of_forall fun d => le_min (le_dyadicCeilTime d (τ ω)) (hτT ω))
      hω.continuousAt.continuousWithinAt
    exact hlim.congr fun d => (hEq d).symm
  have hsm_d (d : ℕ) : AEStronglyMeasurable (stoppedValue Y (τd d)) P :=
    ((hY.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
      (hτd_st d) (hτd_cnt d)).mono (hτd_st d).measurableSpace_le).aestronglyMeasurable
  have hmemLp : MemLp (stoppedValue Xc τ) 1 P := hUI.memLp_of_ae_tendsto hlim_ae one_ne_zero
  have hL1 : Tendsto (fun d => eLpNorm (stoppedValue Y (τd d) - stoppedValue Xc τ) 1 P)
      atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hsm_d hmemLp hUI.unifIntegrable
        hlim_ae
  have hint_Xτ : Integrable (stoppedValue Xc τ) P := memLp_one_iff_integrable.mp hmemLp
  have hint_d (d : ℕ) : Integrable (stoppedValue Y (τd d)) P :=
    hY.integrable_stoppedValue_of_countable_range (hτd_st d) (hτd_cnt d) (hτd_le d)
  have hY0_ae : Y 0 =ᵐ[P] X 0 := by
    have hmin0 : min (0 : ℝ≥0) T = 0 := min_eq_left bot_le
    simpa only [Y, hmin0] using hY_ae 0
  have hint_const (d : ℕ) : ∫ ω, stoppedValue Y (τd d) ω ∂P = ∫ ω, X 0 ω ∂P := by
    calc ∫ ω, stoppedValue Y (τd d) ω ∂P
        = ∫ ω, P[Y T | (hτd_st d).measurableSpace] ω ∂P := integral_congr_ae (hce d).symm
      _ = ∫ ω, Y T ω ∂P := integral_condExp (hτd_st d).measurableSpace_le
      _ = ∫ ω, P[Y T | ℱ 0] ω ∂P := (integral_condExp (ℱ.le 0)).symm
      _ = ∫ ω, Y 0 ω ∂P := integral_congr_ae (hY.condExp_ae_eq bot_le)
      _ = ∫ ω, X 0 ω ∂P := integral_congr_ae hY0_ae
  have hint_tend : Tendsto (fun d => ∫ ω, stoppedValue Y (τd d) ω ∂P) atTop
      (𝓝 (∫ ω, stoppedValue Xc τ ω ∂P)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h0 : Tendsto (fun d => (eLpNorm (stoppedValue Y (τd d) - stoppedValue Xc τ) 1 P).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hL1
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) ε hε
    refine ⟨N, fun d hd => ?_⟩
    have hdist : dist (∫ ω, stoppedValue Y (τd d) ω ∂P) (∫ ω, stoppedValue Xc τ ω ∂P) ≤
        (eLpNorm (stoppedValue Y (τd d) - stoppedValue Xc τ) 1 P).toReal := by
      rw [Real.dist_eq, ← integral_sub (hint_d d) hint_Xτ]
      have hnorm : ‖∫ ω, (stoppedValue Y (τd d) ω - stoppedValue Xc τ ω) ∂P‖ ≤
          ∫ ω, ‖(stoppedValue Y (τd d) - stoppedValue Xc τ) ω‖ ∂P :=
        norm_integral_le_integral_norm _
      rw [Real.norm_eq_abs] at hnorm
      refine hnorm.trans_eq ?_
      have hsub_asm : AEStronglyMeasurable (stoppedValue Y (τd d) - stoppedValue Xc τ) P :=
        ((hint_d d).sub hint_Xτ).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => norm_nonneg _) hsub_asm.norm]
      · congr 1
        exact lintegral_congr fun ω => ofReal_norm _
      · exact hsub_asm
    have hbd := hN d hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hbd
    exact hdist.trans_lt hbd
  rw [← hXc_eq_X τ hτT]
  refine ⟨hint_Xτ, ?_⟩
  simp_rw [hint_const] at hint_tend
  exact tendsto_nhds_unique hint_tend tendsto_const_nhds

/-- If `X` is a `P`-a.s. continuous process on `[0, T]` with `P[X u | ℱ u] =ᵐ[P] X u` for all
`u ≤ T`, and `τ` is an `ℱ`-stopping time bounded by `t ≤ T`, then `stoppedValue X τ` agrees
`P`-a.e. with an `ℱ t`-strongly measurable real function. -/
theorem exists_stronglyMeasurable_ae_eq_stoppedValue_of_ae_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} (ht : t ≤ T)
    (hX_ae : ∀ u ≤ T, P[X u | ℱ u] =ᵐ[P] X u)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun u => X u ω) (Set.Icc 0 T))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτt : ∀ ω, τ ω ≤ (t : WithTop ℝ≥0)) :
    ∃ g : Ω → ℝ, StronglyMeasurable[ℱ t] g ∧ g =ᵐ[P] stoppedValue X τ := by
  let Y : ℝ≥0 → Ω → ℝ := fun u => P[X (min u T) | ℱ (min u T)]
  let Xc : ℝ≥0 → Ω → ℝ := fun u ω => X (min u T) ω
  have hY_sa : StronglyAdapted ℱ Y := fun u =>
    stronglyMeasurable_condExp.mono (ℱ.mono (min_le_left u T))
  have hY_ae : ∀ u, Y u =ᵐ[P] Xc u := fun u => hX_ae (min u T) (min_le_right u T)
  let τd : ℕ → Ω → WithTop ℝ≥0 := fun d ω => min (dyadicCeilTime d (τ ω)) (t : WithTop ℝ≥0)
  have hτd_st (d : ℕ) : IsStoppingTime ℱ (τd d) :=
    (hτ.dyadicCeilTime d).min (isStoppingTime_const ℱ t)
  have hτd_le (d : ℕ) (ω : Ω) : τd d ω ≤ (t : WithTop ℝ≥0) := min_le_right _ _
  have hτd_cnt (d : ℕ) : (Set.range (τd d)).Countable :=
    (countable_range_dyadicCeilTime τ d).range_comp₂
      ((Set.countable_singleton (t : WithTop ℝ≥0)).mono Set.range_const_subset) min
  have hms_le (d : ℕ) : (hτd_st d).measurableSpace ≤ ℱ t :=
    (hτd_st d).measurableSpace_le_of_le_const (hτd_le d)
  have hf_sm (d : ℕ) : StronglyMeasurable[ℱ t] (stoppedValue Y (τd d)) :=
    (hY_sa.stronglyMeasurable_stoppedValue_of_countable_range
      (hτd_st d) (hτd_cnt d)).mono (hms_le d)
  let g : Ω → ℝ := fun ω =>
    (Filter.limsup (fun d : ℕ => ((stoppedValue Y (τd d) ω : ℝ) : EReal)) atTop).toReal
  have hg_sm : StronglyMeasurable[ℱ t] g :=
    (measurable_ereal_toReal.comp
      (Measurable.limsup fun d =>
        measurable_coe_real_ereal.comp (hf_sm d).measurable)).stronglyMeasurable
  have hYX_d : ∀ᵐ ω ∂P, ∀ d : ℕ, stoppedValue Y (τd d) ω = stoppedValue Xc (τd d) ω :=
    ae_all_iff.mpr fun d => stoppedValue_ae_eq_of_countable_range hY_ae (hτd_cnt d)
  refine ⟨g, hg_sm, ?_⟩
  filter_upwards [hc, hYX_d] with ω hω hEq
  have hXc_cont : Continuous (fun u => Xc u ω) :=
    hω.comp_continuous (continuous_id.min continuous_const) fun u => ⟨bot_le, min_le_right u T⟩
  have hfin : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτt ω)
  have htend_τ : Tendsto (fun d => τd d ω) atTop (𝓝 (τ ω)) := by
    have hmin := (tendsto_dyadicCeilTime (τ ω)).min (tendsto_const_nhds (x := (t : WithTop ℝ≥0)))
    rwa [min_eq_left (hτt ω)] at hmin
  have hlim_Y : Tendsto (fun d => stoppedValue Y (τd d) ω) atTop (𝓝 (stoppedValue Xc τ ω)) :=
    (tendsto_stoppedValue_of_tendsto_of_le Xc hfin htend_τ
      (.of_forall fun d => le_min (le_dyadicCeilTime d (τ ω)) (hτt ω))
      hXc_cont.continuousAt.continuousWithinAt).congr fun d => (hEq d).symm
  have hlim_er : Tendsto (fun d => ((stoppedValue Y (τd d) ω : ℝ) : EReal)) atTop
      (𝓝 ((stoppedValue Xc τ ω : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hlim_Y
  have hXc_eq : stoppedValue Xc τ ω = stoppedValue X τ ω := by
    have hle : (τ ω).untopA ≤ T := WithTop.coe_le_coe.mp
      (by rw [coe_untopA_eq_self hfin]; exact (hτt ω).trans (WithTop.coe_le_coe.mpr ht))
    simp only [stoppedValue, Xc, min_eq_left hle]
  dsimp only [g]
  rw [hlim_er.limsup_eq, EReal.toReal_coe, hXc_eq]

end ProbabilityTheory
