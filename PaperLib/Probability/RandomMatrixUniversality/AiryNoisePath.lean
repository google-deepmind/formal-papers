module

public import PaperLib.Probability.RandomMatrixUniversality.AirySpectrum
public import PaperLib.Probability.FunctionalLimit.Donsker

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Independence.InfinitePi

/-!
# Canonical Brownian Noise, Almost-Sure Admissibility, and Borel Measurability

Instantiates the stochastic Airy eigenvalues on the canonical standard Brownian motion
`airyWienerPath` under `stdWienerInfinitePi`, establishes almost-sure admissibility via
Bachelier's reflection law and Borel--Cantelli, and proves joint Borel measurability of
`(w, z) ↦ airyPathEigenvalue (airyWienerPath w + z min · 1) r` via a countable rational
piecewise-linear dense family in `AiryFormSpace`.

## Main definitions

* `ProbabilityTheory.airyWienerPath`: canonical Brownian sample path on `ℝ` from
  `gluedWienerProcess`.
* `ProbabilityTheory.airyPathEigenvalue`: `r`-th stochastic Airy eigenvalue of a path `B`
  (extended by `0` off admissible paths).

## Main results

* `ProbabilityTheory.ae_admissible_airyWienerPath`: standard Brownian motion is a.s. admissible.
* `ProbabilityTheory.measurable_airyPathEigenvalue_add_ramp`: joint Borel measurability under
  ramp perturbations.
* `ProbabilityTheory.measurable_airyPathEigenvalue`: Borel measurability of the stochastic Airy
  eigenvalues.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Canonical Brownian sample paths and extended Airy eigenvalues -/

/-- Canonical Brownian sample path `x ↦ gluedWienerProcess x.toNNReal ω` on `ℝ`. -/
def airyWienerPath (ω : ℕ → C(unitInterval, ℝ)) (x : ℝ) : ℝ :=
  gluedWienerProcess x.toNNReal ω

/-- Definitional unfolding of `ProbabilityTheory.airyWienerPath`. -/
theorem airyWienerPath_def (ω : ℕ → C(unitInterval, ℝ)) (x : ℝ) :
    airyWienerPath ω x = gluedWienerProcess x.toNNReal ω := by rfl

/-- `airyWienerPath ω` vanishes on `(-∞, 0]`. -/
@[simp]
theorem airyWienerPath_of_nonpos (ω : ℕ → C(unitInterval, ℝ)) {x : ℝ} (hx : x ≤ 0) :
    airyWienerPath ω x = 0 := by
  rw [airyWienerPath_def, Real.toNNReal_of_nonpos hx, gluedWienerProcess_zero]

/-- `airyWienerPath ω 0 = 0`. -/
theorem airyWienerPath_zero (ω : ℕ → C(unitInterval, ℝ)) : airyWienerPath ω 0 = 0 :=
  airyWienerPath_of_nonpos ω le_rfl

/-- Every path `airyWienerPath ω` is continuous on `ℝ`. -/
theorem continuous_airyWienerPath (ω : ℕ → C(unitInterval, ℝ)) :
    Continuous (airyWienerPath ω) :=
  (continuous_gluedWienerProcess ω).comp continuous_real_toNNReal

/-- Every path `airyWienerPath ω` is continuous on `[0, ∞)`. -/
theorem continuousOn_airyWienerPath (ω : ℕ → C(unitInterval, ℝ)) :
    ContinuousOn (airyWienerPath ω) (Ici 0) :=
  (continuous_airyWienerPath ω).continuousOn

/-- The `r`-th (`0`-indexed) stochastic Airy eigenvalue of an arbitrary path `B : ℝ → ℝ`,
equal to `airyEigenvalue B hB r` whenever `B` is admissible and `0` otherwise. -/
def airyPathEigenvalue (B : ℝ → ℝ) (r : ℕ) : ℝ :=
  @dite ℝ (∃ C : ℝ, IsAdmissibleNoise B C) (Classical.propDecidable _)
    (fun h ↦ airyEigenvalue B h.choose_spec r) (fun _ ↦ 0)

/-- Definitional unfolding of `ProbabilityTheory.airyPathEigenvalue`. -/
theorem airyPathEigenvalue_def (B : ℝ → ℝ) (r : ℕ) :
    airyPathEigenvalue B r =
      @dite ℝ (∃ C : ℝ, IsAdmissibleNoise B C) (Classical.propDecidable _)
        (fun h ↦ airyEigenvalue B h.choose_spec r) (fun _ ↦ 0) := by rfl

/-- On any admissible noise path `B`, `airyPathEigenvalue B r` equals `airyEigenvalue B hB r`. -/
theorem airyPathEigenvalue_of_admissible {B : ℝ → ℝ} {C : ℝ} (hB : IsAdmissibleNoise B C)
    (r : ℕ) : airyPathEigenvalue B r = airyEigenvalue B hB r := by
  have hex : ∃ C' : ℝ, IsAdmissibleNoise B C' := ⟨C, hB⟩
  rw [airyPathEigenvalue_def, dite_eq_left hex]
  exact airyEigenvalue_congr_C B hex.choose_spec hB r

/-- Monotonicity of `airyPathEigenvalue B` for any admissible path `B`. -/
theorem airyPathEigenvalue_mono {B : ℝ → ℝ} {C : ℝ} (hB : IsAdmissibleNoise B C) :
    Monotone (airyPathEigenvalue B) := by
  intro i j hij
  rw [airyPathEigenvalue_of_admissible hB i, airyPathEigenvalue_of_admissible hB j]
  exact airyEigenvalue_mono B hB hij

/-- Any signed ramp `x ↦ z * min x 1` is admissible with constant `|z|`. -/
theorem isAdmissibleNoise_signed_ramp (z : ℝ) :
    IsAdmissibleNoise (fun x : ℝ ↦ z * min x 1) |z| := by
  refine ⟨(continuous_const.mul (continuous_id.min continuous_const)).continuousOn,
    abs_nonneg z, fun x hx y hy ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + x) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hmin : |min y 1 - min x 1| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_right 1 hy.1))]
    have hlo : 0 ≤ min x 1 := le_min hx zero_le_one
    have hhi : min y 1 ≤ 1 := min_le_right y 1
    linarith
  rw [← mul_sub, abs_mul]
  calc |z| * |min y 1 - min x 1| ≤ |z| * 1 := mul_le_mul_of_nonneg_left hmin (abs_nonneg z)
    _ ≤ |z| * (1 + x) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left h1 (abs_nonneg z)

/-! ### Almost-sure admissibility of standard Brownian motion -/

/-- Maximum displacement from `0` of a path `γ ∈ C(unitInterval, ℝ)`. -/
private def wienerUnitOsc (γ : C(unitInterval, ℝ)) : ℝ :=
  sSup (Set.range fun t : unitInterval ↦ |γ t - γ 0|)

private lemma wienerUnitOsc_nonneg (γ : C(unitInterval, ℝ)) : 0 ≤ wienerUnitOsc γ := by
  have hbdd : BddAbove (Set.range fun t : unitInterval ↦ |γ t - γ 0|) := by
    have hcont : Continuous (fun t : unitInterval ↦ |γ t - γ 0|) :=
      (γ.continuous.sub continuous_const).abs
    simpa [Set.image_univ] using (isCompact_univ.image hcont).bddAbove
  have h0 : |γ 0 - γ 0| ≤ wienerUnitOsc γ := le_csSup hbdd ⟨0, rfl⟩
  simpa using h0

private lemma abs_sub_zero_le_wienerUnitOsc (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    |γ t - γ 0| ≤ wienerUnitOsc γ := by
  have hbdd : BddAbove (Set.range fun s : unitInterval ↦ |γ s - γ 0|) := by
    have hcont : Continuous (fun s : unitInterval ↦ |γ s - γ 0|) :=
      (γ.continuous.sub continuous_const).abs
    simpa [Set.image_univ] using (isCompact_univ.image hcont).bddAbove
  exact le_csSup hbdd ⟨t, rfl⟩

private lemma exists_attains_wienerUnitOsc (γ : C(unitInterval, ℝ)) :
    ∃ t : unitInterval, |γ t - γ 0| = wienerUnitOsc γ := by
  have hcont : Continuous (fun s : unitInterval ↦ |γ s - γ 0|) :=
    (γ.continuous.sub continuous_const).abs
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨t, le_antisymm (abs_sub_zero_le_wienerUnitOsc γ t) ?_⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨s, rfl⟩; exact ht (Set.mem_univ s))

private lemma gaussianReal_abs_ge_le' {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real {x : ℝ | u ≤ |x|} ≤ 2 * Real.exp (-u ^ 2 / 2) := by
  have hpos : (gaussianReal 0 1).real {x : ℝ | u ≤ x} ≤ Real.exp (-u ^ 2 / 2) := by
    have h := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1) u hu
      (integrable_exp_mul_gaussianReal u)
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) u
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at hm
    rw [hm, ← Real.exp_add] at h
    simpa only [id_eq, show -u * u + u ^ 2 / 2 = -u ^ 2 / 2 by ring] using h
  have hlaw_neg : HasLaw (-id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := by
    simpa only [neg_zero] using
      gaussianReal_neg (μ := 0) (v := 1) (HasLaw.id (μ := gaussianReal 0 1))
  have hneg : (gaussianReal 0 1).real {x : ℝ | u ≤ -x} =
      (gaussianReal 0 1).real {x : ℝ | u ≤ x} :=
    hlaw_neg.measureReal_eq (p := fun y : ℝ ↦ u ≤ y) measurableSet_Ici
  have hsub : {x : ℝ | u ≤ |x|} ⊆ {x : ℝ | u ≤ x} ∪ {x : ℝ | u ≤ -x} := fun x hx ↦
    (le_total 0 x).imp (fun h ↦ by simpa [abs_of_nonneg h] using hx)
      (fun h ↦ by simpa [abs_of_nonpos h] using hx)
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by rw [hneg]; linarith)

private lemma stdWienerInfinitePi_wienerUnitOsc_ge_le (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    stdWienerInfinitePi.real {ω | a ≤ wienerUnitOsc (ω k)} ≤ 4 * Real.exp (-a ^ 2 / 2) := by
  have hcont_osc : Continuous wienerUnitOsc := by
    rw [Metric.continuous_iff]
    intro γ ε hε
    refine ⟨ε / 3, by positivity, fun γ' hγ' ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hle_diff (α β : C(unitInterval, ℝ)) (h : dist α β < ε / 3) :
        wienerUnitOsc α ≤ wienerUnitOsc β + 2 * (ε / 3) := by
      obtain ⟨t, ht⟩ := exists_attains_wienerUnitOsc α
      rw [← ht]
      have h1 : |α t - β t| < ε / 3 := by
        simpa [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist t).trans_lt h
      have h2 : |α 0 - β 0| < ε / 3 := by
        simpa [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (0 : unitInterval)).trans_lt h
      have htri : |α t - α 0| ≤ |α t - β t| + |β t - β 0| + |β 0 - α 0| := by
        have : α t - α 0 = (α t - β t) + (β t - β 0) + (β 0 - α 0) := by ring
        rw [this]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [abs_sub_comm (β 0) (α 0)] at htri
      linarith [abs_sub_zero_le_wienerUnitOsc β t]
    constructor
    · linarith [hle_diff γ γ' (by rwa [dist_comm])]
    · linarith [hle_diff γ' γ hγ']
  have hident : IdentDistrib (fun ω : ℕ → C(unitInterval, ℝ) ↦ ω k)
      (fun ω : ℕ → C(unitInterval, ℝ) ↦ ω 0) stdWienerInfinitePi stdWienerInfinitePi := by
    rw [stdWienerInfinitePi_def]
    exact (stdWienerMeasure : Measure C(unitInterval, ℝ)).identDistrib_eval_infinitePi k 0
  have heq0 : stdWienerInfinitePi.real {ω | a ≤ wienerUnitOsc (ω k)} =
      stdWienerInfinitePi.real {ω | a ≤ wienerUnitOsc (ω 0)} := by
    simp only [measureReal_def]
    exact congrArg ENNReal.toReal
      ((hident.comp hcont_osc.measurable).measure_mem_eq measurableSet_Ici)
  rw [heq0]
  have hsub : {ω : ℕ → C(unitInterval, ℝ) | a ≤ wienerUnitOsc (ω 0)} ⊆
      {ω | a ≤ processRunningMax gluedWienerProcess 1 ω} ∪
      {ω | a ≤ processRunningMax (-gluedWienerProcess) 1 ω} := by
    intro ω hω
    obtain ⟨t, ht⟩ := exists_attains_wienerUnitOsc (ω 0)
    let t' : ℝ≥0 := t.val.toNNReal
    have ht'_val : (t' : ℝ) = t.val := Real.coe_toNNReal t.val t.property.1
    have hle1 : t' ≤ 1 := Real.toNNReal_le_one.mpr t.property.2
    have ht_eq : ω 0 t - ω 0 0 = gluedWienerProcess t' ω := by
      have hmem : t' ∈ Icc ((0 : ℕ) : ℝ≥0) (((0 : ℕ) : ℝ≥0) + 1) :=
        ⟨by simp, by simpa using hle1⟩
      have hgl := gluedWienerProcess_eq_on_Icc 0 hmem ω
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, sub_zero] at hgl
      have hsub_eq : (⟨(t' : ℝ), ⟨t'.val_nonneg, by exact_mod_cast hle1⟩⟩ : unitInterval) = t :=
        Subtype.ext ht'_val
      simpa [hsub_eq] using hgl.symm
    have hrun1 : gluedWienerProcess t' ω ≤
        processRunningMax gluedWienerProcess 1 ω :=
      le_processRunningMax_of_mem_Icc (continuous_gluedWienerProcess ω) ⟨zero_le, hle1⟩
    have hrun2 : (-gluedWienerProcess t' ω) ≤
        processRunningMax (-gluedWienerProcess) 1 ω :=
      le_processRunningMax_of_mem_Icc (X := -gluedWienerProcess)
        (continuous_gluedWienerProcess ω).neg ⟨zero_le, hle1⟩
    have habs : a ≤ |gluedWienerProcess t' ω| := by rw [← ht_eq, ht]; exact hω
    rcases le_total 0 (gluedWienerProcess t' ω) with hnn | hnp
    · left; rw [abs_of_nonneg hnn] at habs; exact habs.trans hrun1
    · right; rw [abs_of_nonpos hnp] at habs; exact habs.trans hrun2
  have href (W : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ)
      (hW : IsPreBrownianReal W stdWienerInfinitePi)
      (hsm : ∀ t, StronglyMeasurable (W t)) (hcont : ∀ ω, Continuous (W · ω))
      (h0 : ∀ ω, W 0 ω = 0) :
      stdWienerInfinitePi.real {ω | a ≤ processRunningMax W 1 ω} =
        (gaussianReal 0 1).real {y : ℝ | a ≤ |y|} := by
    rw [measureReal_def,
      (hW.isFilteredPreBrownianReal_natural hsm).measure_le_processRunningMax_eq_abs hcont h0
        (zero_lt_one : (0 : ℝ≥0) < 1) ha,
      ← measureReal_def,
      (hW.hasLaw_eval 1).measureReal_eq (p := fun y : ℝ ↦ a ≤ |y|)
        (measurableSet_le measurable_const continuous_abs.measurable)]
  have h1 := href gluedWienerProcess isPreBrownianReal_gluedWienerProcess
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
    continuous_gluedWienerProcess gluedWienerProcess_zero
  have h2 := href (-gluedWienerProcess) isPreBrownianReal_gluedWienerProcess.neg
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable.neg)
    (fun ω ↦ (continuous_gluedWienerProcess ω).neg) (fun ω ↦ by simp)
  calc stdWienerInfinitePi.real {ω | a ≤ wienerUnitOsc (ω 0)}
      ≤ stdWienerInfinitePi.real {ω | a ≤ processRunningMax gluedWienerProcess 1 ω} +
        stdWienerInfinitePi.real {ω | a ≤ processRunningMax (-gluedWienerProcess) 1 ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ = 2 * (gaussianReal 0 1).real {y : ℝ | a ≤ |y|} := by rw [h1, h2]; ring
    _ ≤ 4 * Real.exp (-a ^ 2 / 2) := by linarith [gaussianReal_abs_ge_le' ha]

/-- **Almost-sure admissibility of standard Brownian motion**: under `stdWienerInfinitePi`,
`airyWienerPath ω` satisfies `IsAdmissibleNoise` almost surely. -/
theorem ae_admissible_airyWienerPath :
    ∀ᵐ ω ∂stdWienerInfinitePi, ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath ω) C := by
  let E (k : ℕ) : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | ((k : ℝ) + 1) ^ ((1 : ℝ) / 4) ≤ wienerUnitOsc (ω k)}
  have hsum : ∑' k : ℕ, stdWienerInfinitePi (E k) ≠ ∞ := by
    have hbound (k : ℕ) : stdWienerInfinitePi.real (E k) ≤ 1536 / ((k : ℝ) + 1) ^ 2 := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have ha_nn : 0 ≤ ((k : ℝ) + 1) ^ ((1 : ℝ) / 4) := by positivity
      have hstep1 := stdWienerInfinitePi_wienerUnitOsc_ge_le k ha_nn
      have hsq : (((k : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((k : ℝ) + 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hk1.le]
        norm_num
      rw [hsq] at hstep1
      -- Use `u^4 / 24 ≤ exp u` at `u = √(k + 1) / 2 ≥ 0`.
      let u : ℝ := Real.sqrt ((k : ℝ) + 1) / 2
      have hu : 0 ≤ u := by positivity
      have hexp_ge : u ^ 4 / 24 ≤ Real.exp u := by
        have hsum5 := Real.sum_le_exp_of_nonneg hu 5
        have h4 : u ^ 4 / (Nat.factorial 4 : ℝ) ≤
            ∑ i ∈ Finset.range 5, u ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (Nat.factorial i : ℝ))
            (fun i _ ↦ by positivity) (by simp)
        have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
        linarith
      have hu4 : u ^ 4 = ((k : ℝ) + 1) ^ 2 / 16 := by
        dsimp only [u]
        rw [div_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hk1.le]
        ring
      have hexp_pos : 0 < Real.exp u := Real.exp_pos u
      have hinv : Real.exp (-Real.sqrt ((k : ℝ) + 1) / 2) ≤ 384 / ((k : ℝ) + 1) ^ 2 := by
        rw [show -Real.sqrt ((k : ℝ) + 1) / 2 = -u by dsimp only [u]; ring, Real.exp_neg]
        rw [inv_le_comm₀ hexp_pos (by positivity)]
        rw [inv_div]
        linarith [hexp_ge, hu4]
      have hmul : 4 * (384 / ((k : ℝ) + 1) ^ 2) = 1536 / ((k : ℝ) + 1) ^ 2 := by ring
      dsimp only [E]; linarith
    have hsumm : Summable (fun k : ℕ ↦ (1536 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff 1).mpr h2
      simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hshift.mul_left 1536
    have hmeas_le (k : ℕ) :
        stdWienerInfinitePi (E k) ≤ ENNReal.ofReal (1536 / ((k : ℝ) + 1) ^ 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top stdWienerInfinitePi (E k)), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (hbound k)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hmeas_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  have hae_lim := measure_limsup_atTop_eq_zero hsum
  have hae_ev : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ᶠ k in atTop, ω ∉ E k := by
    have hcompl : (limsup E atTop)ᶜ ∈ ae stdWienerInfinitePi := by
      rw [mem_ae_iff, compl_compl]; exact hae_lim
    filter_upwards [hcompl] with ω hω
    simpa [Filter.limsup_eq_iInf_iSup_of_nat] using hω
  filter_upwards [hae_ev] with ω hω
  rw [Filter.eventually_atTop] at hω
  obtain ⟨N, hN⟩ := hω
  let M : ℝ := max 1 (∑ n ∈ Finset.range N, wienerUnitOsc (ω n))
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hosc_all (n : ℕ) : wienerUnitOsc (ω n) ≤ M * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    by_cases hn : N ≤ n
    · have hlt : wienerUnitOsc (ω n) < ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := not_le.mp (hN n hn)
      have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
      calc wienerUnitOsc (ω n) ≤ 1 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := by linarith
        _ ≤ M * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hM1 (by positivity)
    · have hn_lt : n < N := not_le.mp hn
      have hle_sum : wienerUnitOsc (ω n) ≤ ∑ j ∈ Finset.range N, wienerUnitOsc (ω j) :=
        Finset.single_le_sum (fun j _ ↦ wienerUnitOsc_nonneg (ω j)) (Finset.mem_range.mpr hn_lt)
      calc wienerUnitOsc (ω n) ≤ M := hle_sum.trans (le_max_right _ _)
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hge1 hM_nn
  refine ⟨4 * M, continuousOn_airyWienerPath ω, by linarith, fun x hx y hy ↦ ?_⟩
  let k : ℕ := ⌊x⌋₊
  have hkx : (k : ℝ) ≤ x := Nat.floor_le hx
  have hxk1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hxy : x ≤ y := hy.1
  have hyx1 : y ≤ x + 1 := hy.2
  have hyn : 0 ≤ y := hx.trans hxy
  have hdiff_le : |airyWienerPath ω y - airyWienerPath ω x| ≤
      2 * wienerUnitOsc (ω k) + wienerUnitOsc (ω (k + 1)) := by
    have hx_mem : x.toNNReal ∈ Icc (k : ℝ≥0) ((k : ℝ≥0) + 1) := by
      constructor
      · exact_mod_cast show (k : ℝ) ≤ x.toNNReal by rw [Real.coe_toNNReal x hx]; exact hkx
      · exact_mod_cast show (x.toNNReal : ℝ) ≤ (k : ℝ) + 1 by
          rw [Real.coe_toNNReal x hx]; exact hxk1.le
    have hgx := gluedWienerProcess_eq_on_Icc k hx_mem ω
    rw [airyWienerPath_def, airyWienerPath_def, hgx]
    by_cases hy1 : y ≤ (k : ℝ) + 1
    · have hy_mem : y.toNNReal ∈ Icc (k : ℝ≥0) ((k : ℝ≥0) + 1) := by
        constructor
        · exact_mod_cast show (k : ℝ) ≤ y.toNNReal by
            rw [Real.coe_toNNReal y hyn]; exact hkx.trans hxy
        · exact_mod_cast show (y.toNNReal : ℝ) ≤ (k : ℝ) + 1 by
            rw [Real.coe_toNNReal y hyn]; exact hy1
      rw [gluedWienerProcess_eq_on_Icc k hy_mem ω, add_sub_add_left_eq_sub]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (abs_sub_zero_le_wienerUnitOsc (ω k) _)
        (abs_sub_zero_le_wienerUnitOsc (ω k) _)).trans ?_
      linarith [wienerUnitOsc_nonneg (ω (k + 1))]
    · have hy_lo : (k : ℝ) + 1 ≤ y := (not_le.mp hy1).le
      have hy_hi : y ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      have hy_mem : y.toNNReal ∈ Icc ((k + 1 : ℕ) : ℝ≥0) (((k + 1 : ℕ) : ℝ≥0) + 1) := by
        constructor
        · exact_mod_cast show ((k + 1 : ℕ) : ℝ) ≤ y.toNNReal by
            rw [Real.coe_toNNReal y hyn]; push_cast; exact hy_lo
        · exact_mod_cast show (y.toNNReal : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 by
            rw [Real.coe_toNNReal y hyn]; exact hy_hi
      rw [gluedWienerProcess_eq_on_Icc (k + 1) hy_mem ω, Finset.sum_range_succ, add_assoc,
        add_sub_add_left_eq_sub]
      have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |c| + |b| := fun a b c ↦ by
        rw [show a + b - c = (a - c) + b by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      refine (htri _ _ _).trans ?_
      refine (add_le_add (add_le_add (abs_sub_zero_le_wienerUnitOsc (ω k) 1)
        (abs_sub_zero_le_wienerUnitOsc (ω k) _))
        (abs_sub_zero_le_wienerUnitOsc (ω (k + 1)) _)).trans ?_
      linarith
  have hk1_le : ((k : ℝ) + 1) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hk2_le : (((k + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / 4) ≤ 2 * (1 + x) ^ ((1 : ℝ) / 4) := by
    have h2 : (((k + 1 : ℕ) : ℝ) + 1) ≤ 2 * (1 + x) := by push_cast; linarith
    have hpow2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
      have : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using this
    calc (((k + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / 4)
        ≤ (2 * (1 + x)) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (1 + x) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * (1 + x) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hpow2 (by positivity)
  calc |airyWienerPath ω y - airyWienerPath ω x|
      ≤ 2 * wienerUnitOsc (ω k) + wienerUnitOsc (ω (k + 1)) := hdiff_le
    _ ≤ 2 * (M * ((k : ℝ) + 1) ^ ((1 : ℝ) / 4)) +
        M * (((k + 1 : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
        linarith [hosc_all k, hosc_all (k + 1)]
    _ ≤ 2 * (M * (1 + x) ^ ((1 : ℝ) / 4)) + M * (2 * (1 + x) ^ ((1 : ℝ) / 4)) := by
        nlinarith [hk1_le, hk2_le, hM_nn]
    _ = 4 * M * (1 + x) ^ ((1 : ℝ) / 4) := by ring

/-! ### Countable rational piecewise-linear dense family and Borel measurability -/

/-- Countable index for mean-zero rational piecewise-linear functions on `(0, L + 1]` with mesh
`1 / (K + 1)`. -/
abbrev RatAiryIdx : Type :=
  Σ (L : ℕ), Σ (K : ℕ), (Fin ((L + 1) * (K + 1)) → ℚ)

private def ratStepFn (L K : ℕ) (c : Fin ((L + 1) * (K + 1)) → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin ((L + 1) * (K + 1)), c j *
    Set.indicator (Ioc ((j.val : ℝ) / (K + 1 : ℕ)) (((j.val + 1 : ℕ) : ℝ) / (K + 1 : ℕ)))
      (fun _ ↦ 1) x

private lemma memLp_ratStepFn (L K : ℕ) (c : Fin ((L + 1) * (K + 1)) → ℝ) :
    MemLp (ratStepFn L K c) 2 airyMeasure := by
  refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
  have h1 : MemLp (Set.indicator (Ioc ((j.val : ℝ) / (K + 1 : ℕ))
      (((j.val + 1 : ℕ) : ℝ) / (K + 1 : ℕ))) (fun _ : ℝ ↦ (1 : ℝ))) 2 airyMeasure :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
      (Or.inr (airyMeasure_Ioc_lt_top _ _).ne)
  exact h1.const_mul (c j)

private lemma integral_Ioc_ratStepFn_zero (L K : ℕ) (c : Fin ((L + 1) * (K + 1)) → ℝ)
    (hsum : ∑ j : Fin ((L + 1) * (K + 1)), c j = 0) {x : ℝ} (hx : ((L + 1 : ℕ) : ℝ) ≤ x) :
    ∫ t in (0 : ℝ)..x, ((memLp_ratStepFn L K c).toLp (ratStepFn L K c) : ℝ → ℝ) t = 0 := by
  have hKpos : (0 : ℝ) < (K + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  have hx_nn : 0 ≤ x := le_trans (by positivity) hx
  rw [intervalIntegral.integral_of_le hx_nn]
  have hae := ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc (0 : ℝ) x) ↦ ht.1)
    (MemLp.coeFn_toLp (memLp_ratStepFn L K c))
  rw [integral_congr_ae hae]
  dsimp only [ratStepFn]
  have hint_j (j : Fin ((L + 1) * (K + 1))) :
      IntegrableOn (fun t ↦ c j * Set.indicator
        (Ioc ((j.val : ℝ) / (K + 1 : ℕ)) (((j.val + 1 : ℕ) : ℝ) / (K + 1 : ℕ)))
        (fun _ ↦ (1 : ℝ)) t) (Ioc (0 : ℝ) x) volume :=
    ((integrableOn_const (hs := by simp [Real.volume_Ioc])).indicator
      measurableSet_Ioc).const_mul (c j)
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  have hterm (j : Fin ((L + 1) * (K + 1))) :
      ∫ t in Ioc (0 : ℝ) x, c j * Set.indicator
        (Ioc ((j.val : ℝ) / (K + 1 : ℕ)) (((j.val + 1 : ℕ) : ℝ) / (K + 1 : ℕ)))
        (fun _ ↦ (1 : ℝ)) t = c j * ((K + 1 : ℕ) : ℝ)⁻¹ := by
    have hsub : Ioc ((j.val : ℝ) / (K + 1 : ℕ)) (((j.val + 1 : ℕ) : ℝ) / (K + 1 : ℕ)) ⊆
        Ioc (0 : ℝ) x := by
      intro t ht
      refine ⟨lt_of_le_of_lt (by positivity) ht.1, ht.2.trans (le_trans ?_ hx)⟩
      rw [div_le_iff₀ hKpos]
      exact_mod_cast j.isLt
    rw [integral_const_mul, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc]
    have hlen : (((j.val + 1 : ℕ) : ℝ) / (K + 1 : ℕ)) - (j.val : ℝ) / (K + 1 : ℕ) =
        ((K + 1 : ℕ) : ℝ)⁻¹ := by push_cast; field_simp; ring
    rw [hlen, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hterm, ← Finset.sum_mul, hsum, zero_mul]

private def mkCompactStepAiry (L K : ℕ) (c : Fin ((L + 1) * (K + 1)) → ℝ)
    (hsum : ∑ j : Fin ((L + 1) * (K + 1)), c j = 0) : AiryFormSpace := by
  let g : AiryL2 := (memLp_ratStepFn L K c).toLp (ratStepFn L K c)
  have hLpos : (0 : ℝ) < (L + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos L)
  have hw : MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t)
      2 airyMeasure := by
    have hcont : ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t) (Ici 0) := by
      refine Metric.continuousOn_iff.mpr fun x hx r hr ↦ ?_
      by_cases h0 : ‖g‖ = 0
      · exact ⟨1, zero_lt_one, fun y hy _ ↦ by
          rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_of_airyL2 g le_rfl hy) (intervalIntegrable_of_airyL2 g le_rfl hx)]
          have hbd := abs_intervalIntegral_airyL2_le g hx hy
          rw [h0, mul_zero] at hbd; exact hbd.trans_lt hr⟩
      · have hpos : 0 < ‖g‖ := (norm_nonneg _).lt_of_ne' h0
        refine ⟨(r / ‖g‖) ^ 2, by positivity, fun y hy hxy ↦ ?_⟩
        rw [Real.dist_eq] at hxy ⊢
        rw [intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_of_airyL2 g le_rfl hy) (intervalIntegrable_of_airyL2 g le_rfl hx)]
        have hsqrt : Real.sqrt |y - x| < r / ‖g‖ := by
          rw [← Real.sqrt_sq (div_nonneg hr.le hpos.le)]
          exact Real.sqrt_lt_sqrt (abs_nonneg _) hxy
        exact (abs_intervalIntegral_airyL2_le g hx hy).trans_lt
          ((mul_lt_mul_of_pos_right hsqrt hpos).trans_eq (div_mul_cancel₀ r hpos.ne'))
    have hdom : MemLp (Set.indicator (Ioc (0 : ℝ) (L + 1 : ℕ))
        (fun _ : ℝ ↦ Real.sqrt (1 + (L + 1 : ℕ)) * (Real.sqrt (L + 1 : ℕ) * ‖g‖)))
        2 airyMeasure :=
      memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _
        (Or.inr (airyMeasure_Ioc_lt_top _ _).ne)
    refine hdom.mono' (aestronglyMeasurable_airyMeasure_of_continuousOn
      ((Continuous.continuousOn (by fun_prop)).mul (hcont.mono Ioi_subset_Ici_self))) ?_
    filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hxL : x ≤ (L + 1 : ℕ)
    · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) (L + 1 : ℕ) from ⟨hx, hxL⟩)]
      have hbd := abs_integral_Ioc_airyL2_le g le_rfl hx.le
      rw [sub_zero] at hbd
      exact mul_le_mul (Real.sqrt_le_sqrt (by linarith))
        (hbd.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxL) (norm_nonneg _)))
        (abs_nonneg _) (Real.sqrt_nonneg _)
    · rw [Set.indicator_of_notMem (fun (h : x ∈ Ioc (0 : ℝ) (L + 1 : ℕ)) ↦ hxL h.2),
        integral_Ioc_ratStepFn_zero L K c hsum (not_le.mp hxL).le, abs_zero, mul_zero]
  exact mkAiryFormSpace g hw

private lemma airyDeriv_mkCompactStepAiry (L K : ℕ) (c : Fin ((L + 1) * (K + 1)) → ℝ)
    (hsum : ∑ j, c j = 0) :
    airyDeriv (mkCompactStepAiry L K c hsum) = (memLp_ratStepFn L K c).toLp (ratStepFn L K c) := by
  dsimp only [mkCompactStepAiry]; exact airyDeriv_mkAiryFormSpace _ _

private lemma airyEval_mkCompactStepAiry_eq_zero (L K : ℕ) (c : Fin ((L + 1) * (K + 1)) → ℝ)
    (hsum : ∑ j, c j = 0) {x : ℝ} (hx : ((L + 1 : ℕ) : ℝ) ≤ x) :
    airyEval (mkCompactStepAiry L K c hsum) x = 0 := by
  rw [airyEval_def, airyDeriv_mkCompactStepAiry]
  exact integral_Ioc_ratStepFn_zero L K c hsum hx

private lemma airyDeriv_mkCompactStepAiry_ae_zero_tail (L K : ℕ)
    (c : Fin ((L + 1) * (K + 1)) → ℝ) (hsum : ∑ j, c j = 0) {R : ℝ}
    (hR : ((L + 1 : ℕ) : ℝ) ≤ R) :
    (airyDeriv (mkCompactStepAiry L K c hsum) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi R)] 0 := by
  have hKpos : (0 : ℝ) < (K + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  have hsub : Ioi R ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (le_trans (by positivity) hR)
  have h1 : (airyDeriv (mkCompactStepAiry L K c hsum) : ℝ → ℝ) =ᵐ[airyMeasure]
      ratStepFn L K c := by
    rw [airyDeriv_mkCompactStepAiry]; exact MemLp.coeFn_toLp (memLp_ratStepFn L K c)
  have hae := ae_restrict_of_airyMeasure hsub h1
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with x hx (hxR : R < x)
  rw [hx]; dsimp only [ratStepFn, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Ioc ((j.val : ℝ) / (K + 1 : ℕ)) (((j.val + 1 : ℕ) : ℝ) / (K + 1 : ℕ)) := by
    intro hmem
    have hle : (((j.val + 1 : ℕ) : ℝ) / (K + 1 : ℕ)) ≤ (L + 1 : ℕ) := by
      rw [div_le_iff₀ hKpos]; exact_mod_cast j.isLt
    linarith [hmem.2]
  rw [Set.indicator_of_notMem hnot, mul_zero]

private lemma airyEval_sub' (u v : AiryFormSpace) {x : ℝ} (hx : 0 ≤ x) :
    airyEval (u - v) x = airyEval u x - airyEval v x := by
  rw [airyEval_def, airyEval_def, airyEval_def, intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx,
    ← integral_sub (integrableOn_Ioc_of_airyL2 (airyDeriv u) le_rfl)
      (integrableOn_Ioc_of_airyL2 (airyDeriv v) le_rfl)]
  exact integral_congr_ae (ae_restrict_of_airyMeasure
    (fun t (ht : t ∈ Ioc (0 : ℝ) x) ↦ ht.1)
    (airyDeriv_sub u v ▸ Lp.coeFn_sub (airyDeriv u) (airyDeriv v)))

private lemma airyEval_smul' (c : ℝ) (u : AiryFormSpace) {x : ℝ} (hx : 0 ≤ x) :
    airyEval (c • u) x = c * airyEval u x := by
  rw [airyEval_def, airyEval_def, intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le hx, ← integral_const_mul]
  exact integral_congr_ae (ae_restrict_of_airyMeasure
    (fun t (ht : t ∈ Ioc (0 : ℝ) x) ↦ ht.1)
    (airyDeriv_smul c u ▸ Lp.coeFn_smul c (airyDeriv u)))

private lemma airyDeriv_sum' {ι : Type*} (s : Finset ι) (f : ι → AiryFormSpace) :
    airyDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, airyDeriv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, airyDeriv_add, ih]

private lemma airyEval_sum' {ι : Type*} (s : Finset ι) (f : ι → AiryFormSpace) {x : ℝ}
    (hx : 0 ≤ x) : airyEval (∑ i ∈ s, f i) x = ∑ i ∈ s, airyEval (f i) x := by
  rw [airyEval_def, intervalIntegral.integral_of_le hx]
  simp_rw [airyEval_def, intervalIntegral.integral_of_le hx]
  rw [← integral_finsetSum s fun i _ ↦ integrableOn_Ioc_of_airyL2 (airyDeriv (f i)) le_rfl]
  exact integral_congr_ae (ae_restrict_of_airyMeasure
    (fun t (ht : t ∈ Ioc (0 : ℝ) x) ↦ ht.1)
    (airyDeriv_sum' s f ▸ Lp.coeFn_fun_finsetSum s (fun i ↦ airyDeriv (f i))))

private lemma ratAiryElem_hsum (idx : RatAiryIdx) :
    ∑ j : Fin ((idx.1 + 1) * (idx.2.1 + 1)),
      ((idx.2.2 j : ℝ) - (∑ i : Fin ((idx.1 + 1) * (idx.2.1 + 1)), (idx.2.2 i : ℝ)) /
        (((idx.1 + 1) * (idx.2.1 + 1) : ℕ) : ℝ)) = 0 := by
  have hcard : (0 : ℝ) < (((idx.1 + 1) * (idx.2.1 + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hcard.ne']; ring

/-- Mean-zero rational piecewise-linear element of `AiryFormSpace` indexed by `idx : RatAiryIdx`. -/
def ratAiryElem (idx : RatAiryIdx) : AiryFormSpace :=
  let L := idx.1
  let K := idx.2.1
  let q := idx.2.2
  let avg : ℝ := (∑ i : Fin ((L + 1) * (K + 1)), (q i : ℝ)) / (((L + 1) * (K + 1) : ℕ) : ℝ)
  mkCompactStepAiry L K (fun j ↦ (q j : ℝ) - avg) (ratAiryElem_hsum idx)

theorem ratAiryElem_eval_zero_of_ge (idx : RatAiryIdx) {x : ℝ}
    (hx : ((idx.1 + 1 : ℕ) : ℝ) ≤ x) : airyEval (ratAiryElem idx) x = 0 :=
  airyEval_mkCompactStepAiry_eq_zero idx.1 idx.2.1 _ (ratAiryElem_hsum idx) hx

theorem ratAiryElem_deriv_ae (idx : RatAiryIdx) :
    ∃ c : Fin ((idx.1 + 1) * (idx.2.1 + 1)) → ℝ,
      (airyDeriv (ratAiryElem idx) : ℝ → ℝ) =ᵐ[airyMeasure] fun x ↦
        ∑ m : Fin ((idx.1 + 1) * (idx.2.1 + 1)), c m *
          Set.indicator (Ioc ((m.val : ℝ) / (idx.2.1 + 1 : ℕ))
            (((m.val + 1 : ℕ) : ℝ) / (idx.2.1 + 1 : ℕ))) (fun _ ↦ 1) x := by
  let avg : ℝ := (∑ i : Fin ((idx.1 + 1) * (idx.2.1 + 1)), (idx.2.2 i : ℝ)) /
    (((idx.1 + 1) * (idx.2.1 + 1) : ℕ) : ℝ)
  refine ⟨fun j ↦ (idx.2.2 j : ℝ) - avg, ?_⟩
  dsimp only [ratAiryElem]
  rw [airyDeriv_mkCompactStepAiry]
  exact MemLp.coeFn_toLp _

theorem ratAiryElem_deriv_ae_zero_tail (idx : RatAiryIdx) {R : ℝ}
    (hR : ((idx.1 + 1 : ℕ) : ℝ) ≤ R) :
    (airyDeriv (ratAiryElem idx) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi R)] 0 :=
  airyDeriv_mkCompactStepAiry_ae_zero_tail idx.1 idx.2.1 _ (ratAiryElem_hsum idx) hR

theorem exists_ratAiryElem_approx (u : AiryFormSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ idx : RatAiryIdx, ‖ratAiryElem idx - u‖ < ε := by
  obtain ⟨L, K, hL, hK, v, c, hv_zero, hv_deriv, hvu⟩ :=
    exists_piecewiseLinear_approx_airyFormSpace u (half_pos hε)
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  have hLpos : (0 : ℝ) < (L' + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos L')
  have hKpos : (0 : ℝ) < (K' + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos K')
  -- `∑ j, c j = 0` since `airyEval v (L' + 1) = 0`.
  have hsum_c : ∑ j : Fin ((L' + 1) * (K' + 1)), c j = 0 := by
    have h0 := hv_zero (L' + 1 : ℕ) le_rfl
    rw [airyEval_def, intervalIntegral.integral_of_le hLpos.le] at h0
    have hae := ae_restrict_of_airyMeasure
      (fun t (ht : t ∈ Ioc (0 : ℝ) (L' + 1 : ℕ)) ↦ ht.1) hv_deriv
    rw [integral_congr_ae hae] at h0
    have hint_j (j : Fin ((L' + 1) * (K' + 1))) :
        IntegrableOn (fun t ↦ c j * Set.indicator
          (Ioc ((j.val : ℝ) / (K' + 1 : ℕ)) (((j.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ)))
          (fun _ ↦ (1 : ℝ)) t) (Ioc (0 : ℝ) (L' + 1 : ℕ)) volume :=
      ((integrableOn_const (hs := by simp [Real.volume_Ioc])).indicator
        measurableSet_Ioc).const_mul (c j)
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j] at h0
    have hterm (j : Fin ((L' + 1) * (K' + 1))) :
        ∫ t in Ioc (0 : ℝ) (L' + 1 : ℕ), c j * Set.indicator
          (Ioc ((j.val : ℝ) / (K' + 1 : ℕ)) (((j.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ)))
          (fun _ ↦ (1 : ℝ)) t = c j * ((K' + 1 : ℕ) : ℝ)⁻¹ := by
      have hsub : Ioc ((j.val : ℝ) / (K' + 1 : ℕ)) (((j.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ)) ⊆
          Ioc (0 : ℝ) (L' + 1 : ℕ) := fun t ht ↦
        ⟨lt_of_le_of_lt (by positivity) ht.1, ht.2.trans ((div_le_iff₀ hKpos).mpr
          (by exact_mod_cast j.isLt))⟩
      rw [integral_const_mul, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub,
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc]
      have hlen : (((j.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ)) - (j.val : ℝ) / (K' + 1 : ℕ) =
          ((K' + 1 : ℕ) : ℝ)⁻¹ := by push_cast; field_simp; ring
      rw [hlen, ENNReal.toReal_ofReal (by positivity)]
    simp_rw [hterm, ← Finset.sum_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hKpos.ne')
  let δ : ℝ := ε / (4 * (1 + (L' + 1 : ℕ) * Real.sqrt (1 + (L' + 1 : ℕ))) *
    Real.sqrt (L' + 1 : ℕ))
  have hδ : 0 < δ := by positivity
  have hex_q (j : Fin ((L' + 1) * (K' + 1))) : ∃ q : ℚ, |(q : ℝ) - c j| < δ / 2 := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c j - δ / 2 < c j + δ / 2 by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let q : Fin ((L' + 1) * (K' + 1)) → ℚ := fun j ↦ (hex_q j).choose
  have hq_bd (j : Fin ((L' + 1) * (K' + 1))) : |(q j : ℝ) - c j| < δ / 2 := (hex_q j).choose_spec
  let idx : RatAiryIdx := ⟨L', K', q⟩
  let avg : ℝ := (∑ i : Fin ((L' + 1) * (K' + 1)), (q i : ℝ)) / (((L' + 1) * (K' + 1) : ℕ) : ℝ)
  have havg_le : |avg| ≤ δ / 2 := by
    have hcard_pos : (0 : ℝ) < (((L' + 1) * (K' + 1) : ℕ) : ℝ) := by positivity
    rw [show avg = (∑ i : Fin ((L' + 1) * (K' + 1)), ((q i : ℝ) - c i)) /
        (((L' + 1) * (K' + 1) : ℕ) : ℝ) by
      dsimp only [avg]; rw [Finset.sum_sub_distrib, hsum_c, sub_zero]]
    rw [abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
    calc |∑ i : Fin ((L' + 1) * (K' + 1)), ((q i : ℝ) - c i)|
        ≤ ∑ i : Fin ((L' + 1) * (K' + 1)), |(q i : ℝ) - c i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin ((L' + 1) * (K' + 1)), (δ / 2) :=
          Finset.sum_le_sum fun i _ ↦ (hq_bd i).le
      _ = δ / 2 * (((L' + 1) * (K' + 1) : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hcoeff_bd (j : Fin ((L' + 1) * (K' + 1))) : |((q j : ℝ) - avg) - c j| ≤ δ := by
    rw [show ((q j : ℝ) - avg) - c j = ((q j : ℝ) - c j) - avg by ring]
    exact (abs_sub _ _).trans (by linarith [hq_bd j, havg_le])
  -- Bound `‖airyDeriv (ratAiryElem idx - v)‖ ≤ √(L'+1) * δ`.
  have hd_le : ‖airyDeriv (ratAiryElem idx - v)‖ ≤ Real.sqrt (L' + 1 : ℕ) * δ := by
    have hsq : ‖airyDeriv (ratAiryElem idx - v)‖ ^ 2 ≤ (Real.sqrt (L' + 1 : ℕ) * δ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae_d : (airyDeriv (ratAiryElem idx - v) : ℝ → ℝ) =ᵐ[airyMeasure] fun x ↦
          ∑ j : Fin ((L' + 1) * (K' + 1)), (((q j : ℝ) - avg) - c j) *
            Set.indicator (Ioc ((j.val : ℝ) / (K' + 1 : ℕ))
              (((j.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ))) (fun _ ↦ 1) x := by
        have h1 : (airyDeriv (ratAiryElem idx) : ℝ → ℝ) =ᵐ[airyMeasure]
            ratStepFn L' K' (fun j ↦ (q j : ℝ) - avg) := by
          dsimp only [ratAiryElem, idx, mkCompactStepAiry]
          rw [airyDeriv_mkAiryFormSpace]
          exact MemLp.coeFn_toLp _
        filter_upwards [airyDeriv_sub (ratAiryElem idx) v ▸ Lp.coeFn_sub
          (airyDeriv (ratAiryElem idx)) (airyDeriv v), h1, hv_deriv] with x hsub' h2 h3
        rw [hsub', Pi.sub_apply, h2, h3]
        dsimp only [ratStepFn]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hdom : Integrable (Set.indicator (Ioc (0 : ℝ) (L' + 1 : ℕ))
          (fun _ : ℝ ↦ δ ^ 2)) airyMeasure :=
        (integrable_indicator_iff measurableSet_Ioc).mpr
          (integrableOn_const (hs := (airyMeasure_Ioc_lt_top _ _).ne))
      have hle_ae : ∀ᵐ x ∂airyMeasure,
          ⟪airyDeriv (ratAiryElem idx - v) x, airyDeriv (ratAiryElem idx - v) x⟫_ℝ ≤
            Set.indicator (Ioc (0 : ℝ) (L' + 1 : ℕ)) (fun _ : ℝ ↦ δ ^ 2) x := by
        filter_upwards [hae_d, ae_pos_airyMeasure] with x hx (hx0 : 0 < x)
        rw [RCLike.inner_apply, conj_trivial, hx, ← sq]
        by_cases hxL : x ≤ (L' + 1 : ℕ)
        · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) (L' + 1 : ℕ) from ⟨hx0, hxL⟩)]
          -- `x` belongs to at most one interval `Ioc (j/(K'+1)) ((j+1)/(K'+1))`.
          let m : ℕ := ⌈x * (K' + 1 : ℕ)⌉₊ - 1
          have hxm : (0 : ℝ) < x * (K' + 1 : ℕ) := by positivity
          have hceil_pos : 1 ≤ ⌈x * (K' + 1 : ℕ)⌉₊ := Nat.ceil_pos.mpr hxm
          have hceil_le : ⌈x * (K' + 1 : ℕ)⌉₊ ≤ (L' + 1) * (K' + 1) := by
            rw [Nat.ceil_le]; exact_mod_cast (mul_le_mul_of_nonneg_right hxL hKpos.le)
          let j₀ : Fin ((L' + 1) * (K' + 1)) := ⟨m, by omega⟩
          have hsum_single : ∑ j : Fin ((L' + 1) * (K' + 1)), (((q j : ℝ) - avg) - c j) *
              Set.indicator (Ioc ((j.val : ℝ) / (K' + 1 : ℕ))
                (((j.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ))) (fun _ ↦ 1) x =
              (((q j₀ : ℝ) - avg) - c j₀) *
                Set.indicator (Ioc ((j₀.val : ℝ) / (K' + 1 : ℕ))
                  (((j₀.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ))) (fun _ ↦ 1) x := by
            refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
            have hnot : x ∉ Ioc ((j.val : ℝ) / (K' + 1 : ℕ))
                (((j.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ)) := by
              intro hmem
              have h1' : (j.val : ℝ) < x * (K' + 1 : ℕ) := (div_lt_iff₀ hKpos).mp hmem.1
              have h2' : x * (K' + 1 : ℕ) ≤ (j.val + 1 : ℕ) := (le_div_iff₀ hKpos).mp hmem.2
              have hc1 : j.val < ⌈x * (K' + 1 : ℕ)⌉₊ := Nat.lt_ceil.mpr h1'
              have hc2 : ⌈x * (K' + 1 : ℕ)⌉₊ ≤ j.val + 1 := Nat.ceil_le.mpr h2'
              exact hj (Fin.ext (by dsimp only [j₀, m]; omega))
            rw [Set.indicator_of_notMem hnot, mul_zero]
          rw [hsum_single]
          have habs : |(((q j₀ : ℝ) - avg) - c j₀) *
              Set.indicator (Ioc ((j₀.val : ℝ) / (K' + 1 : ℕ))
                (((j₀.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ))) (fun _ ↦ 1) x| ≤ δ := by
            by_cases hmem : x ∈ Ioc ((j₀.val : ℝ) / (K' + 1 : ℕ))
                (((j₀.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ))
            · rw [Set.indicator_of_mem hmem, mul_one]; exact hcoeff_bd j₀
            · rw [Set.indicator_of_notMem hmem, mul_zero, abs_zero]; exact hδ.le
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        · rw [Set.indicator_of_notMem (fun (h : x ∈ Ioc (0 : ℝ) (L' + 1 : ℕ)) ↦ hxL h.2)]
          have h0 : ∑ j : Fin ((L' + 1) * (K' + 1)), (((q j : ℝ) - avg) - c j) *
              Set.indicator (Ioc ((j.val : ℝ) / (K' + 1 : ℕ))
                (((j.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ))) (fun _ ↦ 1) x = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hnot : x ∉ Ioc ((j.val : ℝ) / (K' + 1 : ℕ))
                (((j.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ)) := by
              intro hmem
              have hle : (((j.val + 1 : ℕ) : ℝ) / (K' + 1 : ℕ)) ≤ (L' + 1 : ℕ) := by
                rw [div_le_iff₀ hKpos]; exact_mod_cast j.isLt
              linarith [hmem.2]
            rw [Set.indicator_of_notMem hnot, mul_zero]
          rw [h0]; norm_num
      calc ∫ x, ⟪airyDeriv (ratAiryElem idx - v) x, airyDeriv (ratAiryElem idx - v) x⟫_ℝ
            ∂airyMeasure
          ≤ ∫ x, Set.indicator (Ioc (0 : ℝ) (L' + 1 : ℕ)) (fun _ : ℝ ↦ δ ^ 2) x ∂airyMeasure :=
            integral_mono_ae (L2.integrable_inner _ _) hdom hle_ae
        _ = (Real.sqrt (L' + 1 : ℕ) * δ) ^ 2 := by
            rw [integral_indicator measurableSet_Ioc, airyMeasure_def,
              Measure.restrict_restrict measurableSet_Ioc,
              inter_eq_left.mpr (fun x (hx : x ∈ Ioc (0 : ℝ) (L' + 1 : ℕ)) ↦ hx.1),
              setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hLpos.le, mul_pow, Real.sq_sqrt hLpos.le]
    nlinarith [norm_nonneg (airyDeriv (ratAiryElem idx - v)),
      mul_nonneg (Real.sqrt_nonneg (L' + 1 : ℕ)) hδ.le]
  -- Bound `‖airyWeight (ratAiryElem idx - v)‖` using vanishing outside `(0, L' + 1]`.
  have hw_le : ‖airyWeight (ratAiryElem idx - v)‖ ≤
      (L' + 1 : ℕ) * Real.sqrt (1 + (L' + 1 : ℕ)) * (Real.sqrt (L' + 1 : ℕ) * δ) := by
    let D : ℝ := Real.sqrt (L' + 1 : ℕ) * δ
    have hsq : ‖airyWeight (ratAiryElem idx - v)‖ ^ 2 ≤
        ((L' + 1 : ℕ) * Real.sqrt (1 + (L' + 1 : ℕ)) * D) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hdom : Integrable (Set.indicator (Ioc (0 : ℝ) (L' + 1 : ℕ))
          (fun _ : ℝ ↦ (1 + ((L' + 1 : ℕ) : ℝ)) * (L' + 1 : ℕ) * D ^ 2)) airyMeasure :=
        (integrable_indicator_iff measurableSet_Ioc).mpr
          (integrableOn_const (hs := (airyMeasure_Ioc_lt_top _ _).ne))
      have hle_ae : ∀ᵐ x ∂airyMeasure,
          ⟪airyWeight (ratAiryElem idx - v) x, airyWeight (ratAiryElem idx - v) x⟫_ℝ ≤
            Set.indicator (Ioc (0 : ℝ) (L' + 1 : ℕ))
              (fun _ : ℝ ↦ (1 + ((L' + 1 : ℕ) : ℝ)) * (L' + 1 : ℕ) * D ^ 2) x := by
        filter_upwards [airyWeight_ae_eq (ratAiryElem idx - v), ae_pos_airyMeasure]
          with x hx (hx0 : 0 < x)
        rw [RCLike.inner_apply, conj_trivial, hx, ← sq]
        by_cases hxL : x ≤ (L' + 1 : ℕ)
        · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) (L' + 1 : ℕ) from ⟨hx0, hxL⟩),
            mul_pow, Real.sq_sqrt (by linarith)]
          have hbd := abs_airyEval_sub_le (ratAiryElem idx - v) le_rfl hx0.le
          rw [airyEval_zero_arg, sub_zero, sub_zero, abs_of_nonneg hx0.le] at hbd
          have h1' : |airyEval (ratAiryElem idx - v) x| ≤ Real.sqrt (L' + 1 : ℕ) * D :=
            hbd.trans (mul_le_mul (Real.sqrt_le_sqrt hxL) hd_le (norm_nonneg _)
              (Real.sqrt_nonneg _))
          have hsq_e : airyEval (ratAiryElem idx - v) x ^ 2 ≤ (L' + 1 : ℕ) * D ^ 2 := by
            rw [← sq_abs]
            calc |airyEval (ratAiryElem idx - v) x| ^ 2
                ≤ (Real.sqrt (L' + 1 : ℕ) * D) ^ 2 :=
                  sq_le_sq' (by linarith [abs_nonneg (airyEval (ratAiryElem idx - v) x)]) h1'
              _ = (L' + 1 : ℕ) * D ^ 2 := by rw [mul_pow, Real.sq_sqrt hLpos.le]
          calc (1 + x) * airyEval (ratAiryElem idx - v) x ^ 2
              ≤ (1 + ((L' + 1 : ℕ) : ℝ)) * ((L' + 1 : ℕ) * D ^ 2) :=
                mul_le_mul (by linarith) hsq_e (sq_nonneg _) (by positivity)
            _ = (1 + ((L' + 1 : ℕ) : ℝ)) * (L' + 1 : ℕ) * D ^ 2 := by ring
        · rw [Set.indicator_of_notMem (fun (h : x ∈ Ioc (0 : ℝ) (L' + 1 : ℕ)) ↦ hxL h.2)]
          have hev : airyEval (ratAiryElem idx - v) x = 0 := by
            rw [airyEval_sub' _ _ hx0.le, ratAiryElem,
              airyEval_mkCompactStepAiry_eq_zero _ _ _ _ (not_le.mp hxL).le,
              hv_zero x (not_le.mp hxL).le, sub_self]
          rw [hev, mul_zero]; norm_num
      calc ∫ x, ⟪airyWeight (ratAiryElem idx - v) x, airyWeight (ratAiryElem idx - v) x⟫_ℝ
            ∂airyMeasure
          ≤ ∫ x, Set.indicator (Ioc (0 : ℝ) (L' + 1 : ℕ))
              (fun _ : ℝ ↦ (1 + ((L' + 1 : ℕ) : ℝ)) * (L' + 1 : ℕ) * D ^ 2) x ∂airyMeasure :=
            integral_mono_ae (L2.integrable_inner _ _) hdom hle_ae
        _ = ((L' + 1 : ℕ) * Real.sqrt (1 + (L' + 1 : ℕ)) * D) ^ 2 := by
            rw [integral_indicator measurableSet_Ioc, airyMeasure_def,
              Measure.restrict_restrict measurableSet_Ioc,
              inter_eq_left.mpr (fun x (hx : x ∈ Ioc (0 : ℝ) (L' + 1 : ℕ)) ↦ hx.1),
              setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hLpos.le,
              mul_pow (((L' + 1 : ℕ) : ℝ) * Real.sqrt (1 + ((L' + 1 : ℕ) : ℝ))) D 2,
              mul_pow ((L' + 1 : ℕ) : ℝ) (Real.sqrt (1 + ((L' + 1 : ℕ) : ℝ))) 2,
              Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ((L' + 1 : ℕ) : ℝ))]; ring
    have hrhs : 0 ≤ ((L' + 1 : ℕ) : ℝ) * Real.sqrt (1 + (L' + 1 : ℕ)) * D := by positivity
    nlinarith [norm_nonneg (airyWeight (ratAiryElem idx - v))]
  refine ⟨idx, ?_⟩
  have hrv : ‖ratAiryElem idx - v‖ < ε / 2 := by
    have hsq := airyFormSpace_norm_sq_eq (ratAiryElem idx - v)
    have hsum_n : ‖ratAiryElem idx - v‖ ≤
        ‖airyDeriv (ratAiryElem idx - v)‖ + ‖airyWeight (ratAiryElem idx - v)‖ := by
      nlinarith [norm_nonneg (ratAiryElem idx - v), norm_nonneg (airyDeriv (ratAiryElem idx - v)),
        norm_nonneg (airyWeight (ratAiryElem idx - v))]
    have hval : (1 + ((L' + 1 : ℕ) : ℝ) * Real.sqrt (1 + (L' + 1 : ℕ))) *
        (Real.sqrt (L' + 1 : ℕ) * δ) = ε / 4 := by
      dsimp only [δ]; field_simp
    linarith
  calc ‖ratAiryElem idx - u‖ = ‖(ratAiryElem idx - v) + (v - u)‖ := by congr 1; abel
    _ ≤ ‖ratAiryElem idx - v‖ + ‖v - u‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hrv hvu
    _ = ε := add_halves ε

/-- Compactly supported quadratic form expression on `(0, L]`, independent of admissibility. -/
def airyFormCompact (L : ℝ) (B : ℝ → ℝ) (u : AiryFormSpace) : ℝ :=
  ∫ x in Ioc (0 : ℝ) L,
    (airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
      2 * B x * (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x))

theorem airyFormCompact_def (L : ℝ) (B : ℝ → ℝ) (u : AiryFormSpace) :
    airyFormCompact L B u = ∫ x in Ioc (0 : ℝ) L,
      (airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * B x * (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x)) := by rfl

theorem continuous_airyFormCompact_add_ramp (L : ℕ) (u : AiryFormSpace) :
    Continuous (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
      airyFormCompact (L : ℝ) (fun x ↦ airyWienerPath p.1 x + p.2 * min x 1) u) := by
  have hu_int : IntegrableOn (airyDeriv u : ℝ → ℝ) (Ioc (0 : ℝ) (L : ℝ)) volume :=
    integrableOn_Ioc_of_airyL2 (airyDeriv u) le_rfl
  have hev_cont : ContinuousOn (airyEval u) (Icc (0 : ℝ) (L : ℝ)) :=
    (continuousOn_airyEval u).mono fun x hx ↦ hx.1
  obtain ⟨Mev, hMev⟩ := isCompact_Icc.exists_bound_of_continuousOn hev_cont
  have hprod_int : IntegrableOn (fun x ↦ airyDeriv u x * airyEval u x)
      (Ioc (0 : ℝ) (L : ℝ)) volume :=
    hu_int.mul_bdd ((hev_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hMev x (Ioc_subset_Icc_self hx))
  have hbase_int (B : ℝ → ℝ) (hBc : ContinuousOn B (Icc (0 : ℝ) (L : ℝ))) :
      IntegrableOn (fun x ↦ airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * B x * (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x))
        (Ioc (0 : ℝ) (L : ℝ)) volume := by
    have h1 : IntegrableOn (fun x ↦ airyDeriv u x * airyDeriv u x) (Ioc (0 : ℝ) (L : ℝ)) volume :=
      ((Lp.memLp (airyDeriv u)).integrable_sq.mono_measure
        (restrict_le_airyMeasure fun x (hx : x ∈ Ioc (0 : ℝ) (L : ℝ)) ↦ hx.1)).congr
        (Eventually.of_forall fun _ ↦ by simp [sq])
    have h2 : IntegrableOn (fun x ↦ x * airyEval u x * airyEval u x)
        (Ioc (0 : ℝ) (L : ℝ)) volume :=
      (((continuous_id.continuousOn.mul hev_cont).mul hev_cont)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
    have h3 : IntegrableOn (fun x ↦ 2 * B x * (airyDeriv u x * airyEval u x +
        airyEval u x * airyDeriv u x)) (Ioc (0 : ℝ) (L : ℝ)) volume := by
      have h4B : AEStronglyMeasurable (fun x ↦ 4 * B x) (volume.restrict (Ioc (0 : ℝ) (L : ℝ))) :=
        (((continuousOn_const.mul hBc).aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      refine (hprod_int.bdd_mul h4B (c := 4 * MB)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            have h := hMB x (Ioc_subset_Icc_self hx)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
            exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ h) (by norm_num))).congr
        (Eventually.of_forall fun x ↦ by ring)
    exact (h1.add h2).sub h3
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let C_int : ℝ := ∫ x in Ioc (0 : ℝ) (L : ℝ), |airyDeriv u x * airyEval u x|
  have hC_nn : 0 ≤ C_int := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
  let δ : ℝ := ε / (4 * (C_int + 1) * (2 * (L + 1 : ℕ) + 1))
  have hδ : 0 < δ := by positivity
  have hU_mem : {p : (ℕ → C(unitInterval, ℝ)) × ℝ |
      (∀ k ∈ Finset.range (L + 1), dist (p.1 k) (p₀.1 k) < δ) ∧ dist p.2 p₀.2 < δ} ∈ 𝓝 p₀ := by
    have h1 : {w : ℕ → C(unitInterval, ℝ) |
        ∀ k ∈ Finset.range (L + 1), dist (w k) (p₀.1 k) < δ} ∈ 𝓝 p₀.1 := by
      have heq : {w : ℕ → C(unitInterval, ℝ) |
          ∀ k ∈ Finset.range (L + 1), dist (w k) (p₀.1 k) < δ} =
          ⋂ k ∈ Finset.range (L + 1), (fun w : ℕ → C(unitInterval, ℝ) ↦ w k) ⁻¹'
            Metric.ball (p₀.1 k) δ := by
        ext w; simp [Metric.mem_ball]
      rw [heq]
      exact (Filter.biInter_finset_mem (Finset.range (L + 1))).mpr fun k _ ↦
        (continuous_apply k).continuousAt (Metric.ball_mem_nhds _ hδ)
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod h1 (Metric.ball_mem_nhds p₀.2 hδ)
  filter_upwards [hU_mem] with p ⟨hp1, hp2⟩
  let B (x : ℝ) : ℝ := airyWienerPath p.1 x + p.2 * min x 1
  let B₀ (x : ℝ) : ℝ := airyWienerPath p₀.1 x + p₀.2 * min x 1
  have hB_diff (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) (L : ℝ)) :
      |B x - B₀ x| ≤ (2 * (L + 1 : ℕ) + 1) * δ := by
    have hramp : |p.2 * min x 1 - p₀.2 * min x 1| ≤ δ := by
      rw [← sub_mul, abs_mul]
      have hmin_le : |min x 1| ≤ 1 := by
        rw [abs_of_nonneg (le_min hx.1.le zero_le_one)]; exact min_le_right x 1
      calc |p.2 - p₀.2| * |min x 1| ≤ |p.2 - p₀.2| * 1 :=
            mul_le_mul_of_nonneg_left hmin_le (abs_nonneg _)
        _ ≤ δ := by rw [mul_one, ← Real.dist_eq]; exact hp2.le
    have hwiener : |airyWienerPath p.1 x - airyWienerPath p₀.1 x| ≤ 2 * (L + 1 : ℕ) * δ := by
      rw [airyWienerPath_def, airyWienerPath_def, gluedWienerProcess_def, gluedWienerProcess_def]
      set n : ℕ := ⌊(x.toNNReal : ℝ)⌋₊
      have hn_le : n ≤ L := by
        dsimp only [n]; rw [Real.coe_toNNReal x hx.1.le]; exact Nat.floor_le_of_le hx.2
      have h1_le : |∑ k ∈ Finset.range n, (p.1 k 1 - p.1 k 0) -
          ∑ k ∈ Finset.range n, (p₀.1 k 1 - p₀.1 k 0)| ≤ 2 * n * δ := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ k ∈ Finset.range n, ((p.1 k 1 - p.1 k 0) - (p₀.1 k 1 - p₀.1 k 0))|
            ≤ ∑ k ∈ Finset.range n, |(p.1 k 1 - p.1 k 0) - (p₀.1 k 1 - p₀.1 k 0)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range n, (2 * δ) := Finset.sum_le_sum fun k hk ↦ by
              have hk' : k ∈ Finset.range (L + 1) :=
                Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (by omega))
              have hdk := hp1 k hk'
              have hd1 : |p.1 k 1 - p₀.1 k 1| < δ := by
                simpa [Real.dist_eq] using
                  (ContinuousMap.dist_apply_le_dist (1 : unitInterval)).trans_lt hdk
              have hd0 : |p.1 k 0 - p₀.1 k 0| < δ := by
                simpa [Real.dist_eq] using
                  (ContinuousMap.dist_apply_le_dist (0 : unitInterval)).trans_lt hdk
              rw [show (p.1 k 1 - p.1 k 0) - (p₀.1 k 1 - p₀.1 k 0) =
                (p.1 k 1 - p₀.1 k 1) - (p.1 k 0 - p₀.1 k 0) by ring]
              exact (abs_sub _ _).trans (by linarith)
          _ = 2 * n * δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have h2_le (t : unitInterval) :
          |(p.1 n t - p.1 n 0) - (p₀.1 n t - p₀.1 n 0)| ≤ 2 * δ := by
        have hdn := hp1 n (Finset.mem_range.mpr (by omega))
        have hdt : |p.1 n t - p₀.1 n t| < δ := by
          simpa [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist t).trans_lt hdn
        have hd0 : |p.1 n 0 - p₀.1 n 0| < δ := by
          simpa [Real.dist_eq] using
            (ContinuousMap.dist_apply_le_dist (0 : unitInterval)).trans_lt hdn
        rw [show (p.1 n t - p.1 n 0) - (p₀.1 n t - p₀.1 n 0) =
          (p.1 n t - p₀.1 n t) - (p.1 n 0 - p₀.1 n 0) by ring]
        exact (abs_sub _ _).trans (by linarith)
      have htri : ∀ a b c d : ℝ, |(a + b) - (c + d)| ≤ |a - c| + |b - d| := fun a b c d ↦ by
        rw [show (a + b) - (c + d) = (a - c) + (b - d) by ring]; exact abs_add_le _ _
      have hnL : (n : ℝ) + 1 ≤ (L + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ hn_le
      exact (htri _ _ _ _).trans ((add_le_add h1_le (h2_le _)).trans (by nlinarith))
    rw [show B x - B₀ x = (airyWienerPath p.1 x - airyWienerPath p₀.1 x) +
      (p.2 * min x 1 - p₀.2 * min x 1) by dsimp only [B, B₀]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hBc : ContinuousOn B (Icc (0 : ℝ) (L : ℝ)) :=
    ((continuous_airyWienerPath p.1).add (continuous_const.mul
      (continuous_id.min continuous_const))).continuousOn
  have hB₀c : ContinuousOn B₀ (Icc (0 : ℝ) (L : ℝ)) :=
    ((continuous_airyWienerPath p₀.1).add (continuous_const.mul
      (continuous_id.min continuous_const))).continuousOn
  rw [Real.dist_eq, airyFormCompact, airyFormCompact,
    ← integral_sub (hbase_int B hBc) (hbase_int B₀ hB₀c)]
  have hsub_eq : ∫ x in Ioc (0 : ℝ) (L : ℝ),
      ((airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * B x * (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x)) -
       (airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * B₀ x * (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x))) =
      ∫ x in Ioc (0 : ℝ) (L : ℝ), -4 * (B x - B₀ x) * (airyDeriv u x * airyEval u x) :=
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  rw [hsub_eq]
  have hint_diff : IntegrableOn (fun x ↦ |-4 * (B x - B₀ x) * (airyDeriv u x * airyEval u x)|)
      (Ioc (0 : ℝ) (L : ℝ)) volume := by
    obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_const.mul (hBc.sub hB₀c))
    exact (hprod_int.bdd_mul (((continuousOn_const.mul (hBc.sub hB₀c)).aestronglyMeasurable
      measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hMd x (Ioc_subset_Icc_self hx))).norm
  calc |∫ x in Ioc (0 : ℝ) (L : ℝ), -4 * (B x - B₀ x) * (airyDeriv u x * airyEval u x)|
      ≤ ∫ x in Ioc (0 : ℝ) (L : ℝ), |-4 * (B x - B₀ x) * (airyDeriv u x * airyEval u x)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioc (0 : ℝ) (L : ℝ),
          (4 * ((2 * (L + 1 : ℕ) + 1) * δ)) * |airyDeriv u x * airyEval u x| := by
        refine setIntegral_mono_on hint_diff (hprod_int.norm.const_mul _) measurableSet_Ioc ?_
        intro x hx
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB_diff x hx) (by norm_num)) (abs_nonneg _)
    _ = 4 * ((2 * (L + 1 : ℕ) + 1) * δ) * C_int := by rw [integral_const_mul]
    _ < 4 * ((2 * (L + 1 : ℕ) + 1) * δ) * (C_int + 1) := by
        have hpos_f : 0 < 4 * ((2 * (L + 1 : ℕ) + 1) * δ) := by positivity
        linarith
    _ = ε := by dsimp only [δ]; field_simp

/-- For every `M : ℕ`, the event `IsAdmissibleNoise (airyWienerPath w) M` is Borel measurable. -/
theorem measurableSet_isAdmissibleNoise_nat (M : ℕ) :
    MeasurableSet {w : ℕ → C(unitInterval, ℝ) | IsAdmissibleNoise (airyWienerPath w) (M : ℝ)} := by
  have heq : {w : ℕ → C(unitInterval, ℝ) | IsAdmissibleNoise (airyWienerPath w) (M : ℝ)} =
      ⋂ (q₁ : ℚ), ⋂ (q₂ : ℚ), if (0 ≤ q₁ ∧ q₁ ≤ q₂ ∧ q₂ ≤ q₁ + 1) then
          {w | |airyWienerPath w q₂ - airyWienerPath w q₁| ≤
            (M : ℝ) * (1 + (q₁ : ℝ)) ^ ((1 : ℝ) / 4)} else Set.univ := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hC q₁ q₂
      split_ifs with hq
      · exact hC.osc_le q₁ (by exact_mod_cast hq.1) q₂
          ⟨by exact_mod_cast hq.2.1, by exact_mod_cast hq.2.2⟩
      · trivial
    · intro hM
      refine ⟨continuousOn_airyWienerPath w, Nat.cast_nonneg M, fun x hx y hy ↦ ?_⟩
      have hcont := continuous_airyWienerPath w
      rcases hy.1.eq_or_lt with rfl | hlt
      · simp only [sub_self, abs_zero]; positivity
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hcx : ContinuousAt (fun t ↦ |airyWienerPath w y - airyWienerPath w t| -
            (M : ℝ) * (1 + t) ^ ((1 : ℝ) / 4)) x :=
          ((continuous_const.sub hcont).abs.continuousAt).sub
            (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
              (Or.inl (by dsimp; linarith))))
        obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.continuousAt_iff.mp hcx (ε / 2) (half_pos hε)
        obtain ⟨δ₂, hδ₂, hball2⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := y))
          (ε / 2) (half_pos hε)
        obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn
          (show x < min y (x + δ₁) by simp [hlt, hδ₁])
        obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn
          (show max (q₁ : ℝ) (y - δ₂) < y by simp [hq₁_hi.trans_le (min_le_left _ _), hδ₂])
        have hq1_nn : (0 : ℚ) ≤ q₁ := by exact_mod_cast (hx.trans hq₁_lo.le)
        have hq12 : q₁ ≤ q₂ := by exact_mod_cast ((le_max_left _ _).trans hq₂_lo.le)
        have hq21 : q₂ ≤ q₁ + 1 := by
          exact_mod_cast show (q₂ : ℝ) ≤ (q₁ : ℝ) + 1 by linarith [hq₂_hi, hy.2, hq₁_lo]
        have hspec := hM q₁ q₂
        rw [ite_eq_left ⟨hq1_nn, hq12, hq21⟩] at hspec
        have hd1 : dist (q₁ : ℝ) x < δ₁ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq₁_lo.le)]
          linarith [hq₁_hi.trans_le (min_le_right _ _)]
        have hd2 : dist (q₂ : ℝ) y < δ₂ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hq₂_hi.le)]
          linarith [le_max_right (q₁ : ℝ) (y - δ₂), hq₂_lo]
        have h1' := hball1 hd1; have h2' := hball2 hd2; rw [Real.dist_eq] at h1' h2'
        have htri : |airyWienerPath w y - airyWienerPath w q₁| ≤
            |airyWienerPath w q₂ - airyWienerPath w y| +
              |airyWienerPath w q₂ - airyWienerPath w q₁| := by
          rw [abs_sub_comm (airyWienerPath w q₂) (airyWienerPath w y)]
          exact abs_sub_le _ _ _
        rw [Set.mem_ofPred_eq] at hspec; linarith [(abs_lt.mp h1').1, h2', htri, hspec]
  rw [heq]
  refine MeasurableSet.iInter fun q₁ ↦ MeasurableSet.iInter fun q₂ ↦ ?_
  split_ifs
  · have hmeas_ev (q : ℚ) : Measurable (fun w : ℕ → C(unitInterval, ℝ) ↦ airyWienerPath w q) :=
      measurable_gluedWienerProcess (q : ℝ).toNNReal
    exact measurableSet_le
      (continuous_abs.measurable.comp ((hmeas_ev q₂).sub (hmeas_ev q₁))) measurable_const
  · exact MeasurableSet.univ

/-- The set of Brownian sample paths `w` for which `airyWienerPath w` is admissible is
Borel measurable. -/
theorem measurableSet_admissible_airyWienerPath :
    MeasurableSet
      {w : ℕ → C(unitInterval, ℝ) | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath w) C} := by
  have heq : {w : ℕ → C(unitInterval, ℝ) | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath w) C} =
      ⋃ (M : ℕ), {w | IsAdmissibleNoise (airyWienerPath w) (M : ℝ)} := by
    ext w; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨C, hC⟩ ↦ let ⟨M, hM⟩ := exists_nat_ge C
      ⟨M, ⟨hC.continuousOn, Nat.cast_nonneg M, fun x hx y hy ↦ (hC.osc_le x hx y hy).trans
        (mul_le_mul_of_nonneg_right hM (by positivity))⟩⟩, fun ⟨M, hM⟩ ↦ ⟨M, hM⟩⟩
  rw [heq]; exact MeasurableSet.iUnion measurableSet_isAdmissibleNoise_nat

/-- **Joint Borel measurability** of
`(w, z) ↦ airyPathEigenvalue (airyWienerPath w + z min · 1) r`. -/
theorem measurable_airyPathEigenvalue_add_ramp (r : ℕ) :
    Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
      airyPathEigenvalue (fun x ↦ airyWienerPath p.1 x + p.2 * min x 1) r) := by
  let S_adm : Set ((ℕ → C(unitInterval, ℝ)) × ℝ) :=
    {w | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath w) C} ×ˢ Set.univ
  have hS_adm : MeasurableSet S_adm :=
    measurableSet_admissible_airyWienerPath.prod MeasurableSet.univ
  have hadm_iff (p : (ℕ → C(unitInterval, ℝ)) × ℝ) :
      (∃ C : ℝ, IsAdmissibleNoise (fun x ↦ airyWienerPath p.1 x + p.2 * min x 1) C) ↔
        p ∈ S_adm := by
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨⟨C + |p.2|, ?_⟩, trivial⟩
      have hneg := isAdmissibleNoise_signed_ramp (-p.2)
      rw [abs_neg] at hneg
      have hsum := hC.add hneg
      simpa [add_assoc] using hsum
    · rintro ⟨⟨C, hC⟩, _⟩
      exact ⟨C + |p.2|, hC.add (isAdmissibleNoise_signed_ramp p.2)⟩
  -- Index countable `r + 1`-tuples of `RatAiryIdx` whose `AiryL2` images are linearly independent.
  let GoodTuple := {idx : Fin (r + 1) → RatAiryIdx //
    LinearIndependent ℝ (fun i ↦ ratAiryElem (idx i))}
  have _ : Countable GoodTuple := Subtype.countable
  let maxL (idx : Fin (r + 1) → RatAiryIdx) : ℕ :=
    Finset.univ.sup fun i ↦ (idx i).1 + 1
  -- Compact support property of any rational linear combination of `ratAiryElem (idx i)`.
  have hcompact_comb (idx : Fin (r + 1) → RatAiryIdx) (a : Fin (r + 1) → ℚ)
      (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
      airyForm B hB (∑ i, (a i : ℝ) • ratAiryElem (idx i))
          (∑ i, (a i : ℝ) • ratAiryElem (idx i)) =
        airyFormCompact (maxL idx : ℝ) B (∑ i, (a i : ℝ) • ratAiryElem (idx i)) := by
    have hL_ge (i : Fin (r + 1)) : (((idx i).1 + 1 : ℕ) : ℝ) ≤ (maxL idx : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun j ↦ (idx j).1 + 1) (Finset.mem_univ i)
    have hzero : ∀ x ≥ (maxL idx : ℝ),
        airyEval (∑ i, (a i : ℝ) • ratAiryElem (idx i)) x = 0 := by
      intro x hx
      rw [airyEval_sum' _ _ (le_trans (Nat.cast_nonneg _) hx)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [airyEval_smul' _ _ (le_trans (Nat.cast_nonneg _) hx), ratAiryElem,
        airyEval_mkCompactStepAiry_eq_zero _ _ _ _
        ((hL_ge i).trans hx), mul_zero]
    have hderiv0 : (airyDeriv (∑ i, (a i : ℝ) • ratAiryElem (idx i)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioi (maxL idx : ℝ))] 0 := by
      have hterm (i : Fin (r + 1)) :
          (airyDeriv ((a i : ℝ) • ratAiryElem (idx i)) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioi (maxL idx : ℝ))] 0 := by
        have htail : (airyDeriv (ratAiryElem (idx i)) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioi (maxL idx : ℝ))] 0 := by
          dsimp only [ratAiryElem]
          exact airyDeriv_mkCompactStepAiry_ae_zero_tail _ _ _ _ (hL_ge i)
        rw [airyDeriv_smul]
        filter_upwards [ae_restrict_of_airyMeasure
            (Ioi_subset_Ioi (Nat.cast_nonneg _)) (Lp.coeFn_smul (a i : ℝ)
              (airyDeriv (ratAiryElem (idx i)))), htail] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, show (airyDeriv (ratAiryElem (idx i)) : ℝ → ℝ) x = 0
          from h2, mul_zero]; rfl
      rw [airyDeriv_sum']
      have hsum_ae : (↑(∑ i : Fin (r + 1), airyDeriv ((a i : ℝ) • ratAiryElem (idx i))) :
          ℝ → ℝ) =ᵐ[volume.restrict (Ioi (maxL idx : ℝ))]
          fun x ↦ ∑ i : Fin (r + 1), (airyDeriv ((a i : ℝ) • ratAiryElem (idx i)) : ℝ → ℝ) x :=
        ae_restrict_of_airyMeasure (Ioi_subset_Ioi (Nat.cast_nonneg _))
          (Lp.coeFn_fun_finsetSum _ _)
      have hall : ∀ᵐ x ∂volume.restrict (Ioi (maxL idx : ℝ)),
          ∀ i : Fin (r + 1), (airyDeriv ((a i : ℝ) • ratAiryElem (idx i)) : ℝ → ℝ) x = 0 :=
        ae_all_iff.mpr hterm
      filter_upwards [hsum_ae, hall] with x h1 h2
      rw [h1]; exact Finset.sum_eq_zero fun i _ ↦ h2 i
    exact airyForm_compactSupport_eq B hB (Nat.cast_nonneg _) _ _ hzero hzero hderiv0 hderiv0
  -- Countable Courant--Fischer characterization of `{p ∈ S_adm | λ_r(p) ≤ c}`!
  have hchar (c : ℝ) (p : (ℕ → C(unitInterval, ℝ)) × ℝ) (hp : p ∈ S_adm) :
      airyPathEigenvalue (fun x ↦ airyWienerPath p.1 x + p.2 * min x 1) r ≤ c ↔
        ∀ m : ℕ, ∃ g : GoodTuple, ∀ a : Fin (r + 1) → ℚ,
          airyFormCompact (maxL g.val : ℝ) (fun x ↦ airyWienerPath p.1 x + p.2 * min x 1)
            (∑ i, (a i : ℝ) • ratAiryElem (g.val i)) ≤
          (c + 1 / ((m : ℝ) + 1)) *
            ‖airyFormInclusion (∑ i, (a i : ℝ) • ratAiryElem (g.val i))‖ ^ 2 := by
    let B : ℝ → ℝ := fun x ↦ airyWienerPath p.1 x + p.2 * min x 1
    obtain ⟨C, hB⟩ := (hadm_iff p).mpr hp
    rw [airyPathEigenvalue_of_admissible hB r]
    constructor
    · intro hle m
      let ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let S := Classical.choice (exists_airyEigenbasis B hB)
      have hSev : S.ev r ≤ c := by rwa [← airyEigenvalue_eq_of_basis S r]
      -- Pick `δ > 0` small enough so approximating `S.ef i` by `v_i = ratAiryElem (idx i)`
      -- keeps linear independence and `Q_B(∑ a_i v_i) ≤ (c + ε) ‖J(∑ a_i v_i)‖²`!
      let M_Q : ℝ := ‖airyForm B hB‖
      let M_e : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (r + 1) ↦ ‖S.ef i.val‖)
      have hMe_nn : 0 ≤ M_e := le_trans (norm_nonneg _)
        (Finset.le_sup' (fun i : Fin (r + 1) ↦ ‖S.ef i.val‖) (Finset.mem_univ 0))
      have hMQ_nn : 0 ≤ M_Q := norm_nonneg _
      let D : ℝ := 2 * M_Q * (r + 1 : ℕ) * (M_e + 1) + 4 * (|c| + ε + 1) * (r + 1 : ℕ) + 1
      have hD_pos : 0 < D := by positivity
      let δ : ℝ := min (1 / (2 * Real.sqrt (r + 1 : ℕ) + 1)) (ε / (4 * D))
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by
        rw [div_le_one (by positivity)]; linarith [Real.sqrt_nonneg (r + 1 : ℕ)])
      have happrox (i : Fin (r + 1)) : ∃ idx : RatAiryIdx, ‖ratAiryElem idx - S.ef i.val‖ < δ :=
        exists_ratAiryElem_approx (S.ef i.val) hδ
      let idx : Fin (r + 1) → RatAiryIdx := fun i ↦ (happrox i).choose
      have hidx_bd (i : Fin (r + 1)) : ‖ratAiryElem (idx i) - S.ef i.val‖ < δ :=
        (happrox i).choose_spec
      let v : Fin (r + 1) → AiryFormSpace := fun i ↦ ratAiryElem (idx i)
      -- For `a : Fin (r + 1) → ℝ`, bound `‖∑ a_i v_i - ∑ a_i e_i‖` via Cauchy--Schwarz.
      have hdiff_norm (a : Fin (r + 1) → ℝ) :
          ‖(∑ i, a i • v i) - (∑ i, a i • S.ef i.val)‖ ≤
            Real.sqrt (r + 1 : ℕ) * δ * Real.sqrt (∑ i, (a i) ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : ‖∑ i : Fin (r + 1), (a i • v i - a i • S.ef i.val)‖ ≤
            ∑ i : Fin (r + 1), |a i| * δ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [← smul_sub, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hidx_bd i).le (abs_nonneg _)
        have hcs : ∑ i : Fin (r + 1), |a i| ≤
            Real.sqrt (r + 1 : ℕ) * Real.sqrt (∑ i : Fin (r + 1), (a i) ^ 2) := by
          have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin (r + 1) ↦ (1 : ℝ))
            (fun i ↦ |a i|)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, sq_abs] at h
          exact h
        rw [← Finset.sum_mul] at h1
        calc ‖∑ i : Fin (r + 1), (a i • v i - a i • S.ef i.val)‖
            ≤ (∑ i : Fin (r + 1), |a i|) * δ := h1
          _ ≤ (Real.sqrt (r + 1 : ℕ) * Real.sqrt (∑ i, (a i) ^ 2)) * δ :=
              mul_le_mul_of_nonneg_right hcs hδ.le
          _ = Real.sqrt (r + 1 : ℕ) * δ * Real.sqrt (∑ i, (a i) ^ 2) := by ring
      have hJe_norm (a : Fin (r + 1) → ℝ) :
          ‖airyFormInclusion (∑ i, a i • S.ef i.val)‖ = Real.sqrt (∑ i, (a i) ^ 2) := by
        have hsq : ‖airyFormInclusion (∑ i, a i • S.ef i.val)‖ ^ 2 = ∑ i, (a i) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, map_sum, inner_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sum_inner, Finset.sum_eq_single i]
          · rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial,
              real_inner_self_eq_norm_sq, S.orthonormal.1 i.val, one_pow, mul_one, sq]
          · intro j _ hji
            rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
              S.orthonormal.2 (Fin.val_ne_of_ne hji), mul_zero, mul_zero]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hli : LinearIndependent ℝ v := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have hJe_le : Real.sqrt (∑ i, (a i) ^ 2) ≤
            (1 / 2) * Real.sqrt (∑ i, (a i) ^ 2) := by
          have h1 := norm_airyFormInclusion_le ((∑ i, a i • v i) - (∑ i, a i • S.ef i.val))
          rw [ha, zero_sub, map_neg, norm_neg, norm_neg, hJe_norm a] at h1
          have h2 := hdiff_norm a
          rw [ha, zero_sub, norm_neg] at h2
          have hδ_half : Real.sqrt (r + 1 : ℕ) * δ ≤ 1 / 2 := by
            have hle' : δ ≤ 1 / (2 * Real.sqrt (r + 1 : ℕ) + 1) := min_le_left _ _
            have hpos' : 0 < 2 * Real.sqrt (r + 1 : ℕ) + 1 := by positivity
            calc Real.sqrt (r + 1 : ℕ) * δ
                ≤ Real.sqrt (r + 1 : ℕ) * (1 / (2 * Real.sqrt (r + 1 : ℕ) + 1)) :=
                  mul_le_mul_of_nonneg_left hle' (Real.sqrt_nonneg _)
              _ ≤ 1 / 2 := by
                  rw [mul_one_div, div_le_div_iff₀ hpos' zero_lt_two]
                  linarith [Real.sqrt_nonneg (r + 1 : ℕ)]
          calc Real.sqrt (∑ i, (a i) ^ 2) ≤ ‖∑ i, a i • S.ef i.val‖ := h1
            _ ≤ Real.sqrt (r + 1 : ℕ) * δ * Real.sqrt (∑ i, (a i) ^ 2) := h2
            _ ≤ (1 / 2) * Real.sqrt (∑ i, (a i) ^ 2) :=
                mul_le_mul_of_nonneg_right hδ_half (Real.sqrt_nonneg _)
        have hsum0 : ∑ i, (a i) ^ 2 = 0 := by
          have hsqrt0 : Real.sqrt (∑ i, (a i) ^ 2) = 0 := by
            linarith [Real.sqrt_nonneg (∑ i, (a i) ^ 2)]
          exact (Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))).mp hsqrt0
        intro i
        have hsq0 : (a i) ^ 2 = 0 :=
          le_antisymm ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j))
            (Finset.mem_univ i)).trans_eq hsum0) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      refine ⟨⟨idx, hli⟩, fun a ↦ ?_⟩
      rw [← hcompact_comb idx a B hB]
      let ar : Fin (r + 1) → ℝ := fun i ↦ (a i : ℝ)
      let wv : AiryFormSpace := ∑ i, ar i • v i
      let we : AiryFormSpace := ∑ i, ar i • S.ef i.val
      let sa : ℝ := Real.sqrt (∑ i, (ar i) ^ 2)
      have hsa_nn : 0 ≤ sa := Real.sqrt_nonneg _
      have hsa_sq : sa ^ 2 = ∑ i, (ar i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hQe : airyForm B hB we we ≤ c * sa ^ 2 := by
        have hQ_eq : airyForm B hB we we = ∑ i : Fin (r + 1), S.ev i.val * (ar i) ^ 2 := by
          dsimp only [we]
          rw [map_sum (airyForm B hB), sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_apply, smul_eq_mul, S.eigen_eq i.val, map_sum, inner_sum,
            Finset.sum_eq_single i]
          · rw [map_smul, inner_smul_right, real_inner_self_eq_norm_sq, S.orthonormal.1 i.val,
              one_pow, mul_one]; ring
          · intro j _ hji
            rw [map_smul, inner_smul_right, S.orthonormal.2 (Fin.val_ne_of_ne (Ne.symm hji)),
              mul_zero]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hQ_eq, hsa_sq, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right ((S.mono (Nat.lt_succ_iff.mp i.isLt)).trans hSev)
            (sq_nonneg _)
      -- Estimate `|Q_B(wv, wv) - Q_B(we, we)|` and `|‖J wv‖² - sa²|`.
      have hwe_norm : ‖we‖ ≤ Real.sqrt (r + 1 : ℕ) * M_e * sa := by
        have h1 : ‖we‖ ≤ ∑ i : Fin (r + 1), |ar i| * M_e := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j : Fin (r + 1) ↦ ‖S.ef j.val‖) (Finset.mem_univ i))
            (abs_nonneg _)
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun _ : Fin (r + 1) ↦ (1 : ℝ)) (fun i ↦ |ar i|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sq_abs] at hcs
        rw [← Finset.sum_mul] at h1
        calc ‖we‖ ≤ (∑ i : Fin (r + 1), |ar i|) * M_e := h1
          _ ≤ (Real.sqrt (r + 1 : ℕ) * sa) * M_e := mul_le_mul_of_nonneg_right hcs hMe_nn
          _ = Real.sqrt (r + 1 : ℕ) * M_e * sa := by ring
      have hdiff_v : ‖wv - we‖ ≤ Real.sqrt (r + 1 : ℕ) * δ * sa := hdiff_norm ar
      have hwv_norm : ‖wv‖ ≤ Real.sqrt (r + 1 : ℕ) * (M_e + 1) * sa := by
        calc ‖wv‖ = ‖we + (wv - we)‖ := by congr 1; abel
          _ ≤ ‖we‖ + ‖wv - we‖ := norm_add_le _ _
          _ ≤ Real.sqrt (r + 1 : ℕ) * M_e * sa + Real.sqrt (r + 1 : ℕ) * δ * sa :=
              add_le_add hwe_norm hdiff_v
          _ ≤ Real.sqrt (r + 1 : ℕ) * M_e * sa + Real.sqrt (r + 1 : ℕ) * 1 * sa := by
              nlinarith [hδ1, mul_nonneg (Real.sqrt_nonneg (r + 1 : ℕ)) hsa_nn]
          _ = Real.sqrt (r + 1 : ℕ) * (M_e + 1) * sa := by ring
      have hQ_diff : |airyForm B hB wv wv - airyForm B hB we we| ≤
          2 * M_Q * (r + 1 : ℕ) * (M_e + 1) * δ * sa ^ 2 := by
        have hdecomp : airyForm B hB wv wv - airyForm B hB we we =
            airyForm B hB (wv - we) wv + airyForm B hB we (wv - we) := by
          rw [map_sub (airyForm B hB), sub_apply, map_sub]; ring
        rw [hdecomp]
        have h1 : |airyForm B hB (wv - we) wv| ≤ M_Q * ‖wv - we‖ * ‖wv‖ := by
          rw [← Real.norm_eq_abs]
          exact ((airyForm B hB (wv - we)).le_opNorm wv).trans
            (mul_le_mul_of_nonneg_right ((airyForm B hB).le_opNorm (wv - we)) (norm_nonneg wv))
        have h2 : |airyForm B hB we (wv - we)| ≤ M_Q * ‖we‖ * ‖wv - we‖ := by
          rw [← Real.norm_eq_abs]
          exact ((airyForm B hB we).le_opNorm (wv - we)).trans
            (mul_le_mul_of_nonneg_right ((airyForm B hB).le_opNorm we) (norm_nonneg _))
        have hsum_n : ‖wv‖ + ‖we‖ ≤ 2 * Real.sqrt (r + 1 : ℕ) * (M_e + 1) * sa := by
          have : ‖we‖ ≤ Real.sqrt (r + 1 : ℕ) * (M_e + 1) * sa := by
            nlinarith [hwe_norm, Real.sqrt_nonneg (r + 1 : ℕ),
              Real.sqrt_nonneg (∑ i, (ar i) ^ 2)]
          linarith [hwv_norm]
        have hsq_r : Real.sqrt (r + 1 : ℕ) * Real.sqrt (r + 1 : ℕ) = (r + 1 : ℕ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        calc |airyForm B hB (wv - we) wv + airyForm B hB we (wv - we)|
            ≤ |airyForm B hB (wv - we) wv| + |airyForm B hB we (wv - we)| := abs_add_le _ _
          _ ≤ M_Q * ‖wv - we‖ * (‖wv‖ + ‖we‖) := by linarith
          _ ≤ M_Q * (Real.sqrt (r + 1 : ℕ) * δ * sa) *
                (2 * Real.sqrt (r + 1 : ℕ) * (M_e + 1) * sa) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hdiff_v hMQ_nn) hsum_n
                (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
          _ = 2 * M_Q * (Real.sqrt (r + 1 : ℕ) * Real.sqrt (r + 1 : ℕ)) *
                (M_e + 1) * δ * sa ^ 2 := by ring
          _ = 2 * M_Q * (r + 1 : ℕ) * (M_e + 1) * δ * sa ^ 2 := by rw [hsq_r]
      have hJ_diff : |‖airyFormInclusion wv‖ ^ 2 - sa ^ 2| ≤
          4 * (r + 1 : ℕ) * δ * sa ^ 2 := by
        have hJ_d : ‖airyFormInclusion wv - airyFormInclusion we‖ ≤
            Real.sqrt (r + 1 : ℕ) * δ * sa := by
          rw [← map_sub]; exact (norm_airyFormInclusion_le _).trans hdiff_v
        have hJ_w : ‖airyFormInclusion wv‖ ≤ (1 + Real.sqrt (r + 1 : ℕ)) * sa := by
          calc ‖airyFormInclusion wv‖
              ≤ ‖airyFormInclusion we‖ + ‖airyFormInclusion wv - airyFormInclusion we‖ := by
                have := norm_add_le (airyFormInclusion we)
                  (airyFormInclusion wv - airyFormInclusion we)
                simpa using this
            _ ≤ sa + Real.sqrt (r + 1 : ℕ) * δ * sa := by rw [hJe_norm ar]; linarith
            _ ≤ sa + Real.sqrt (r + 1 : ℕ) * 1 * sa := by
                nlinarith [hδ1, mul_nonneg (Real.sqrt_nonneg (r + 1 : ℕ)) hsa_nn]
            _ = (1 + Real.sqrt (r + 1 : ℕ)) * sa := by ring
        have hsub_n : |‖airyFormInclusion wv‖ - sa| ≤ Real.sqrt (r + 1 : ℕ) * δ * sa := by
          calc |‖airyFormInclusion wv‖ - sa|
              = |‖airyFormInclusion wv‖ - ‖airyFormInclusion we‖| := by rw [hJe_norm ar]
            _ ≤ ‖airyFormInclusion wv - airyFormInclusion we‖ := abs_norm_sub_norm_le _ _
            _ ≤ Real.sqrt (r + 1 : ℕ) * δ * sa := hJ_d
        have hsum_J : ‖airyFormInclusion wv‖ + sa ≤ 4 * Real.sqrt (r + 1 : ℕ) * sa := by
          have h1_le : (1 : ℝ) ≤ Real.sqrt (r + 1 : ℕ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos r)
          nlinarith [hJ_w, Real.sqrt_nonneg (∑ i, (ar i) ^ 2)]
        have hsq_r : Real.sqrt (r + 1 : ℕ) * Real.sqrt (r + 1 : ℕ) = (r + 1 : ℕ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        rw [show ‖airyFormInclusion wv‖ ^ 2 - sa ^ 2 =
            (‖airyFormInclusion wv‖ - sa) * (‖airyFormInclusion wv‖ + sa) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
        calc |‖airyFormInclusion wv‖ - sa| * (‖airyFormInclusion wv‖ + sa)
            ≤ (Real.sqrt (r + 1 : ℕ) * δ * sa) * (4 * Real.sqrt (r + 1 : ℕ) * sa) :=
              mul_le_mul hsub_n hsum_J (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
                (by positivity)
          _ = 4 * (Real.sqrt (r + 1 : ℕ) * Real.sqrt (r + 1 : ℕ)) * δ * sa ^ 2 := by ring
          _ = 4 * (r + 1 : ℕ) * δ * sa ^ 2 := by rw [hsq_r]
      have hD_bd : (2 * M_Q * (r + 1 : ℕ) * (M_e + 1) + 4 * |c + ε| * (r + 1 : ℕ)) * δ ≤ ε := by
        have h1 : 2 * M_Q * (r + 1 : ℕ) * (M_e + 1) + 4 * |c + ε| * (r + 1 : ℕ) ≤ D := by
          have habs_ce : |c + ε| ≤ |c| + ε + 1 := by
            linarith [abs_add_le c ε, abs_of_pos hε]
          dsimp only [D]
          nlinarith [show (0 : ℝ) ≤ (r + 1 : ℕ) from Nat.cast_nonneg _]
        have h2 : δ ≤ ε / (4 * D) := min_le_right _ _
        calc (2 * M_Q * (r + 1 : ℕ) * (M_e + 1) + 4 * |c + ε| * (r + 1 : ℕ)) * δ
            ≤ D * (ε / (4 * D)) := mul_le_mul h1 h2 hδ.le hD_pos.le
          _ = ε / 4 := by field_simp [hD_pos.ne']
          _ ≤ ε := by linarith
      have hterm_J : (c + ε) * sa ^ 2 - (c + ε) * ‖airyFormInclusion wv‖ ^ 2 ≤
          4 * |c + ε| * (r + 1 : ℕ) * δ * sa ^ 2 := by
        rw [← mul_sub]
        calc (c + ε) * (sa ^ 2 - ‖airyFormInclusion wv‖ ^ 2)
            ≤ |(c + ε) * (sa ^ 2 - ‖airyFormInclusion wv‖ ^ 2)| := le_abs_self _
          _ = |c + ε| * |‖airyFormInclusion wv‖ ^ 2 - sa ^ 2| := by
              rw [abs_mul, abs_sub_comm]
          _ ≤ |c + ε| * (4 * (r + 1 : ℕ) * δ * sa ^ 2) :=
              mul_le_mul_of_nonneg_left hJ_diff (abs_nonneg _)
          _ = 4 * |c + ε| * (r + 1 : ℕ) * δ * sa ^ 2 := by ring
      have hQ_ub : airyForm B hB wv wv ≤ airyForm B hB we we +
          2 * M_Q * (r + 1 : ℕ) * (M_e + 1) * δ * sa ^ 2 := by linarith [(abs_le.mp hQ_diff).2]
      have hfinal : (2 * M_Q * (r + 1 : ℕ) * (M_e + 1) + 4 * |c + ε| * (r + 1 : ℕ)) * δ * sa ^ 2 ≤
          ε * sa ^ 2 := mul_le_mul_of_nonneg_right hD_bd (sq_nonneg sa)
      dsimp only [wv, ar] at hQ_ub hterm_J ⊢
      linarith
    · intro hall
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨g, hg⟩ := hall m
      have hreal : ∀ a : Fin (r + 1) → ℝ,
          airyForm B hB (∑ i, a i • ratAiryElem (g.val i)) (∑ i, a i • ratAiryElem (g.val i)) ≤
            (c + 1 / ((m : ℝ) + 1)) *
              ‖airyFormInclusion (∑ i, a i • ratAiryElem (g.val i))‖ ^ 2 := by
        intro a
        let lhs : (Fin (r + 1) → ℝ) → ℝ := fun b ↦
          airyForm B hB (∑ i, b i • ratAiryElem (g.val i)) (∑ i, b i • ratAiryElem (g.val i))
        let rhs : (Fin (r + 1) → ℝ) → ℝ := fun b ↦
          (c + 1 / ((m : ℝ) + 1)) *
            ‖airyFormInclusion (∑ i, b i • ratAiryElem (g.val i))‖ ^ 2
        have hlin_cont : Continuous (fun b : Fin (r + 1) → ℝ ↦
            ∑ i, b i • ratAiryElem (g.val i)) :=
          continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const
        have hlhs_cont : Continuous lhs := by
          have hpair : Continuous (fun u : AiryFormSpace ↦ airyForm B hB u u) := by
            have hbilin : Continuous (fun pq : AiryFormSpace × AiryFormSpace ↦
                airyForm B hB pq.1 pq.2) := (airyForm B hB).isBoundedBilinearMap.continuous
            exact hbilin.comp (continuous_id.prodMk continuous_id)
          exact hpair.comp hlin_cont
        have hrhs_cont : Continuous rhs :=
          continuous_const.mul ((airyFormInclusion.continuous.comp hlin_cont).norm.pow 2)
        have hrat_seq (k : ℕ) : ∃ q : Fin (r + 1) → ℚ,
            ∀ i, |(q i : ℝ) - a i| < 1 / ((k : ℝ) + 1) := by
          have h1 (i : Fin (r + 1)) : ∃ qi : ℚ, |(qi : ℝ) - a i| < 1 / ((k : ℝ) + 1) := by
            obtain ⟨qi, h1, h2⟩ := exists_rat_btwn
              (show a i - 1 / ((k : ℝ) + 1) < a i + 1 / ((k : ℝ) + 1) by
                have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                linarith)
            exact ⟨qi, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          exact ⟨fun i ↦ (h1 i).choose, fun i ↦ (h1 i).choose_spec⟩
        let qseq (k : ℕ) : Fin (r + 1) → ℚ := (hrat_seq k).choose
        let bseq (k : ℕ) : Fin (r + 1) → ℝ := fun i ↦ (qseq k i : ℝ)
        have hb_tend : Tendsto bseq atTop (𝓝 a) := by
          rw [tendsto_pi_nhds]
          intro i
          rw [Metric.tendsto_nhds]
          intro δ hδ
          obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
          refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
          rw [Real.dist_eq]
          have hbd := (hrat_seq k).choose_spec i
          have hmono : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
          exact hbd.trans_le (hmono.trans hK.le)
        refine le_of_tendsto_of_tendsto' (hlhs_cont.continuousAt.tendsto.comp hb_tend)
          (hrhs_cont.continuousAt.tendsto.comp hb_tend) fun k ↦ ?_
        dsimp only [Function.comp_apply, lhs, rhs, bseq]
        rw [hcompact_comb g.val (qseq k) B hB]
        exact hg (qseq k)
      have hle_m := airyEigenvalue_le_of_span B hB (fun i ↦ ratAiryElem (g.val i)) g.property hreal
      linarith
  -- Deduce Borel measurability via `measurable_of_Iic`!
  refine measurable_of_Iic fun c ↦ ?_
  let A : Set ((ℕ → C(unitInterval, ℝ)) × ℝ) :=
    S_adm ∩ ⋂ (m : ℕ), ⋃ (g : GoodTuple), ⋂ (a : Fin (r + 1) → ℚ),
      {p | airyFormCompact (maxL g.val : ℝ) (fun x ↦ airyWienerPath p.1 x + p.2 * min x 1)
          (∑ i, (a i : ℝ) • ratAiryElem (g.val i)) ≤
        (c + 1 / ((m : ℝ) + 1)) *
          ‖airyFormInclusion (∑ i, (a i : ℝ) • ratAiryElem (g.val i))‖ ^ 2}
  have hA_meas : MeasurableSet A := by
    refine hS_adm.inter (MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun g ↦
      MeasurableSet.iInter fun a ↦ ?_)
    exact (isClosed_le (continuous_airyFormCompact_add_ramp (maxL g.val)
      (∑ i, (a i : ℝ) • ratAiryElem (g.val i))) continuous_const).measurableSet
  have hpre_eq : (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
      airyPathEigenvalue (fun x ↦ airyWienerPath p.1 x + p.2 * min x 1) r) ⁻¹' Iic c =
      A ∪ (if 0 ≤ c then S_admᶜ else ∅) := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_union, A, mem_inter_iff, mem_iInter, mem_iUnion]
    by_cases hp : p ∈ S_adm
    · have hnot_r : ¬ (p ∈ if 0 ≤ c then S_admᶜ else ∅) := by split_ifs <;> simp [hp]
      simp only [hp, true_and, hnot_r, or_false]
      exact hchar c p hp
    · have hnot : ¬ ∃ C : ℝ, IsAdmissibleNoise (fun x ↦ airyWienerPath p.1 x + p.2 * min x 1) C :=
        fun h ↦ hp ((hadm_iff p).mp h)
      rw [airyPathEigenvalue_def, dite_eq_right hnot]
      by_cases hc : 0 ≤ c
      · simp [hp, hc]
      · simp [hp, hc]
  rw [hpre_eq]
  split_ifs
  · exact hA_meas.union hS_adm.compl
  · exact hA_meas.union MeasurableSet.empty

/-- Borel measurability of `ω ↦ airyPathEigenvalue (airyWienerPath ω) r`. -/
theorem measurable_airyPathEigenvalue (r : ℕ) :
    Measurable (fun ω : ℕ → C(unitInterval, ℝ) ↦ airyPathEigenvalue (airyWienerPath ω) r) := by
  have heq : (fun ω : ℕ → C(unitInterval, ℝ) ↦ airyPathEigenvalue (airyWienerPath ω) r) =
      (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
        airyPathEigenvalue (fun x ↦ airyWienerPath p.1 x + p.2 * min x 1) r) ∘
        fun ω ↦ (ω, (0 : ℝ)) := by
    ext ω; simp
  rw [heq]
  exact (measurable_airyPathEigenvalue_add_ramp r).comp (measurable_id.prodMk measurable_const)


end ProbabilityTheory
