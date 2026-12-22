module

public import PaperLib.Probability.MonteCarlo.RheeGlynn.CoupledChain
public import Mathlib.Probability.Kernel.Invariance

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Two-Level Coupled Increment Bounds and Markov Chain Witnesses for Glynn–Rhee Estimators

Develops the Heng–Jasra–Law–Tarakanov two-level coupled increment cancellation and quantitative
Hölder–Minkowski $L^2$ bounds for `ProbabilityTheory.glynnRheeIncrementEstimator` and
`ProbabilityTheory.glynnRheeTimeAvgIncrementEstimator`, together with `[Nontrivial]` Markov chain
witnesses and faithfulness-sharpness counterexamples on `ℝ`.

## Main declarations

* `ProbabilityTheory.indicator_sub_indicator_eq_max_coupledMeetingTime`,
  `ProbabilityTheory.ae_indicator_sub_indicator_eq_max_coupledMeetingTime`,
  `ProbabilityTheory.ae_hasSum_glynnRheeIncrementEstimator`: two-level indicator cancellation
  and joint-survival series representation.
* `ProbabilityTheory.glynnRheeIncrementL2Const`,
  `ProbabilityTheory.glynnRheeTimeAvgIncrementL2Const`,
  `ProbabilityTheory.memLp_glynnRheeIncrementEstimator`,
  `ProbabilityTheory.integral_sq_glynnRheeIncrementEstimator_le`,
  `ProbabilityTheory.memLp_glynnRheeTimeAvgIncrementEstimator`,
  `ProbabilityTheory.integral_sq_glynnRheeTimeAvgIncrementEstimator_le`: quantitative
  Hölder–Minkowski $L^2$ bounds uniform in the discretization scale `δ`.
* `ProbabilityTheory.exists_glynnRheeEstimator_unbiased_l2_real_witness`,
  `ProbabilityTheory.exists_not_unbiased_glynnRheeEstimator_without_faithful_real`: `[Nontrivial]`
  positive Markov chain witness via `laggedCoupledInit` / `markovChainLaw` and
  faithfulness-sharpness counterexample on `ℝ`.

## References

* Hamza Ruzayqat, Neil K. Chada, Ajay Jasra, *Unbiased Estimation Using Underdamped Langevin
  Dynamics*, arXiv:2206.07202 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Two-Level Increment Cancellation and Quantitative Hölder–Minkowski $L^2$ Bounds -/

section TwoLevelIncrementL2

variable {Ω U : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- **Exact two-level indicator cancellation identity**: if both `(XF, YF)` and `(XC, YC)` are
faithful at `ω`, then the difference of the $n$-th telescoping summands equals the indicator of
`{ω | (n : ℕ∞) < max (coupledMeetingTime XF YF ω) (coupledMeetingTime XC YC ω)}` times
`(φ (XF n ω) - φ (XC n ω)) - (φ (YF n ω) - φ (YC n ω))`. -/
theorem indicator_sub_indicator_eq_max_coupledMeetingTime {φ : U → ℝ}
    {XF YF XC YC : ℕ → Ω → U} {ω : Ω} {n : ℕ}
    (hfaithF : ∀ m : ℕ, coupledMeetingTime XF YF ω ≤ (m : ℕ∞) → XF m ω = YF m ω)
    (hfaithC : ∀ m : ℕ, coupledMeetingTime XC YC ω ≤ (m : ℕ∞) → XC m ω = YC m ω) :
    {ω' | (n : ℕ∞) < coupledMeetingTime XF YF ω'}.indicator
        (fun ω' ↦ φ (XF n ω') - φ (YF n ω')) ω -
      {ω' | (n : ℕ∞) < coupledMeetingTime XC YC ω'}.indicator
        (fun ω' ↦ φ (XC n ω') - φ (YC n ω')) ω =
      {ω' | (n : ℕ∞) < max (coupledMeetingTime XF YF ω') (coupledMeetingTime XC YC ω')}.indicator
        (fun ω' ↦ (φ (XF n ω') - φ (XC n ω')) - (φ (YF n ω') - φ (YC n ω'))) ω := by
  by_cases hF : (n : ℕ∞) < coupledMeetingTime XF YF ω <;>
    by_cases hC : (n : ℕ∞) < coupledMeetingTime XC YC ω
  · have hM : (n : ℕ∞) < max (coupledMeetingTime XF YF ω) (coupledMeetingTime XC YC ω) :=
      lt_max_of_lt_left hF
    rw [indicator_of_mem hF, indicator_of_mem hC, indicator_of_mem hM]
    ring
  · have hM : (n : ℕ∞) < max (coupledMeetingTime XF YF ω) (coupledMeetingTime XC YC ω) :=
      lt_max_of_lt_left hF
    have hleC : coupledMeetingTime XC YC ω ≤ (n : ℕ∞) := le_of_not_gt hC
    rw [indicator_of_mem hF, indicator_of_notMem hC, indicator_of_mem hM,
      hfaithC n hleC, sub_zero]
    ring
  · have hM : (n : ℕ∞) < max (coupledMeetingTime XF YF ω) (coupledMeetingTime XC YC ω) :=
      lt_max_of_lt_right hC
    have hleF : coupledMeetingTime XF YF ω ≤ (n : ℕ∞) := le_of_not_gt hF
    rw [indicator_of_notMem hF, indicator_of_mem hC, indicator_of_mem hM,
      hfaithF n hleF, zero_sub]
    ring
  · have hM : ¬ (n : ℕ∞) < max (coupledMeetingTime XF YF ω) (coupledMeetingTime XC YC ω) :=
      not_lt.mpr (max_le (le_of_not_gt hF) (le_of_not_gt hC))
    rw [indicator_of_notMem hF, indicator_of_notMem hC, indicator_of_notMem hM, sub_zero]

/-- **Almost-everywhere two-level indicator cancellation identity** using the joint survival event
`{ω | (n : ℕ∞) < max (coupledMeetingTime XF YF ω) (coupledMeetingTime XC YC ω)}`. -/
theorem ae_indicator_sub_indicator_eq_max_coupledMeetingTime {μ : Measure Ω} {φ : U → ℝ}
    {XF YF XC YC : ℕ → Ω → U} (hfaithF : IsFaithfulPair XF YF μ)
    (hfaithC : IsFaithfulPair XC YC μ) (n : ℕ) :
    (fun ω ↦ {ω' | (n : ℕ∞) < coupledMeetingTime XF YF ω'}.indicator
        (fun ω' ↦ φ (XF n ω') - φ (YF n ω')) ω -
      {ω' | (n : ℕ∞) < coupledMeetingTime XC YC ω'}.indicator
        (fun ω' ↦ φ (XC n ω') - φ (YC n ω')) ω) =ᵐ[μ]
      {ω' | (n : ℕ∞) < max (coupledMeetingTime XF YF ω') (coupledMeetingTime XC YC ω')}.indicator
        (fun ω' ↦ (φ (XF n ω') - φ (XC n ω')) - (φ (YF n ω') - φ (YC n ω'))) := by
  filter_upwards [hfaithF, hfaithC] with ω hωF hωC
  exact indicator_sub_indicator_eq_max_coupledMeetingTime hωF hωC

/-- Exact a.e. series representation of `glynnRheeIncrementEstimator φ k XF YF XC YC` using the
joint survival indicator `{ω | (n : ℕ∞) < max τ_F τ_C}`. -/
theorem ae_hasSum_glynnRheeIncrementEstimator {μ : Measure Ω} {φ : U → ℝ} (k : ℕ)
    {XF YF XC YC : ℕ → Ω → U}
    (hfaithF : IsFaithfulPair XF YF μ) (hfaithC : IsFaithfulPair XC YC μ)
    (hfinF : ∀ᵐ ω ∂μ, coupledMeetingTime XF YF ω < ⊤)
    (hfinC : ∀ᵐ ω ∂μ, coupledMeetingTime XC YC ω < ⊤) :
    ∀ᵐ ω ∂μ, HasSum
      (fun m ↦ {ω' | ((k + 1 + m : ℕ) : ℕ∞) <
          max (coupledMeetingTime XF YF ω') (coupledMeetingTime XC YC ω')}.indicator
        (fun ω' ↦ (φ (XF (k + 1 + m) ω') - φ (XC (k + 1 + m) ω')) -
          (φ (YF (k + 1 + m) ω') - φ (YC (k + 1 + m) ω'))) ω)
      (glynnRheeIncrementEstimator φ k XF YF XC YC ω - (φ (XF k ω) - φ (XC k ω))) := by
  filter_upwards [ae_hasSum_glynnRheeEstimator k hfaithF hfinF,
    ae_hasSum_glynnRheeEstimator k hfaithC hfinC, hfaithF, hfaithC] with ω hF hC hωF hωC
  have hsub := hF.sub hC
  have htarget : (glynnRheeEstimator φ k XF YF ω - φ (XF k ω)) -
      (glynnRheeEstimator φ k XC YC ω - φ (XC k ω)) =
      glynnRheeIncrementEstimator φ k XF YF XC YC ω - (φ (XF k ω) - φ (XC k ω)) := by
    rw [glynnRheeIncrementEstimator_def]
    ring
  rw [htarget] at hsub
  exact hsub.congr_fun fun m ↦ (indicator_sub_indicator_eq_max_coupledMeetingTime hωF hωC).symm

/-- Explicit uniform $L^2$ constant `K > 0` (independent of `δ`) for the single-time two-level
coupled increment estimator under `(2 + ε)`-moment bounds and geometric tails `C_τ * ρ ^ n`. -/
noncomputable def glynnRheeIncrementL2Const (k : ℕ) (ε C_τ ρ C_d : ℝ) : ℝ :=
  let r : ℝ := ρ ^ (ε / (2 * (2 + ε)))
  let A : ℝ := 2 * C_d ^ ((2 + ε)⁻¹ : ℝ) * (2 * C_τ) ^ (ε / (2 * (2 + ε)))
  (C_d ^ ((2 + ε)⁻¹ : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) +
    A * (∑' m : ℕ, ((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m))) ^ 2 + 1

lemma glynnRheeIncrementL2Const_def (k : ℕ) (ε C_τ ρ C_d : ℝ) :
    glynnRheeIncrementL2Const k ε C_τ ρ C_d =
      let r : ℝ := ρ ^ (ε / (2 * (2 + ε)))
      let A : ℝ := 2 * C_d ^ ((2 + ε)⁻¹ : ℝ) * (2 * C_τ) ^ (ε / (2 * (2 + ε)))
      (C_d ^ ((2 + ε)⁻¹ : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) +
        A * (∑' m : ℕ, ((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m))) ^ 2 + 1 :=
  rfl

theorem glynnRheeIncrementL2Const_pos (k : ℕ) (ε C_τ ρ C_d : ℝ) :
    0 < glynnRheeIncrementL2Const k ε C_τ ρ C_d := by
  rw [glynnRheeIncrementL2Const_def]
  positivity

/-- Explicit uniform $L^2$ constant `K > 0` (independent of `δ`) for the time-averaged two-level
coupled increment estimator over window `[k, m]`. -/
noncomputable def glynnRheeTimeAvgIncrementL2Const (k m : ℕ) (ε C_τ ρ C_d : ℝ) : ℝ :=
  let r : ℝ := ρ ^ (ε / (2 * (2 + ε)))
  let A : ℝ := 2 * C_d ^ ((2 + ε)⁻¹ : ℝ) * (2 * C_τ) ^ (ε / (2 * (2 + ε)))
  (C_d ^ ((2 + ε)⁻¹ : ℝ) * ((m + 1 : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) +
    A * (∑' s : ℕ, ((k + 2 + s : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + s))) ^ 2 + 1

lemma glynnRheeTimeAvgIncrementL2Const_def (k m : ℕ) (ε C_τ ρ C_d : ℝ) :
    glynnRheeTimeAvgIncrementL2Const k m ε C_τ ρ C_d =
      let r : ℝ := ρ ^ (ε / (2 * (2 + ε)))
      let A : ℝ := 2 * C_d ^ ((2 + ε)⁻¹ : ℝ) * (2 * C_τ) ^ (ε / (2 * (2 + ε)))
      (C_d ^ ((2 + ε)⁻¹ : ℝ) * ((m + 1 : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) +
        A * (∑' s : ℕ, ((k + 2 + s : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + s))) ^ 2 + 1 :=
  rfl

theorem glynnRheeTimeAvgIncrementL2Const_pos (k m : ℕ) (ε C_τ ρ C_d : ℝ) :
    0 < glynnRheeTimeAvgIncrementL2Const k m ε C_τ ρ C_d := by
  rw [glynnRheeTimeAvgIncrementL2Const_def]
  positivity

private lemma measurableSet_natCast_lt_max_coupledMeetingTime {X₁ Y₁ X₂ Y₂ : ℕ → Ω → U}
    (hτ₁ : Measurable (coupledMeetingTime X₁ Y₁))
    (hτ₂ : Measurable (coupledMeetingTime X₂ Y₂)) (n : ℕ) :
    MeasurableSet
      {ω | (n : ℕ∞) < max (coupledMeetingTime X₁ Y₁ ω) (coupledMeetingTime X₂ Y₂ ω)} := by
  have heq : {ω | (n : ℕ∞) < max (coupledMeetingTime X₁ Y₁ ω) (coupledMeetingTime X₂ Y₂ ω)} =
      {ω | (n : ℕ∞) < coupledMeetingTime X₁ Y₁ ω} ∪
        {ω | (n : ℕ∞) < coupledMeetingTime X₂ Y₂ ω} := by
    ext ω
    simp [lt_max_iff]
  rw [heq]
  exact (measurableSet_natCast_lt_coupledMeetingTime hτ₁ n).union
    (measurableSet_natCast_lt_coupledMeetingTime hτ₂ n)

private lemma eLpNorm_tsum_le {μ : Measure Ω} {f : ℕ → Ω → ℝ} {q : ℝ≥0} (hq : 1 ≤ q)
    (hf : ∑' j : ℕ, eLpNorm (f j) q μ ≠ ⊤) :
    eLpNorm (fun ω ↦ ∑' j : ℕ, f j ω) q μ ≤ ∑' j : ℕ, eLpNorm (f j) q μ := by
  have : Fact ((1 : ℝ≥0∞) ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  have hmem : ∀ j, MemLp (f j) q μ := fun j ↦
    (memLp_iff_eLpNorm_of_pos (ENNReal.coe_pos.mpr (zero_lt_one.trans_le hq))).mpr <|
      (le_tsum (fun i ↦ eLpNorm (f i) q μ) j).trans_lt hf.lt_top
  let g : ℕ → Lp ℝ q μ := fun j ↦ (hmem j).toLp (f j)
  have hg : ∀ j, ‖g j‖ₑ = eLpNorm (f j) q μ := fun j ↦
    (Lp.eNorm_def _).trans (eLpNorm_congr_ae (hmem j).coeFn_toLp)
  have hcoe : (⇑(∑' j : ℕ, g j) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑' j : ℕ, f j ω := by
    filter_upwards [Lp.coeFn_tsum (f := g) (by simpa only [hg] using hf),
      ae_all_iff.mpr fun j ↦ (hmem j).coeFn_toLp] with ω h1 h2
    rw [h1]
    exact tsum_congr h2
  rw [eLpNorm_congr_ae hcoe.symm, ← Lp.eNorm_def]
  exact eNorm_tsum_le_tsum_eNorm.trans_eq (by simp only [hg])

private lemma integral_sq_eq_lpNorm_sq {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, f ω ^ 2 ∂μ = (lpNorm f 2 μ) ^ 2 := by
  have hnorm := lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at hnorm
  have hint_nn : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have habs_sq : (fun ω ↦ |f ω| ^ (2 : ℝ)) = fun ω ↦ f ω ^ 2 := by
    ext ω
    norm_cast
    exact sq_abs (f ω)
  rw [habs_sq] at hnorm
  rw [hnorm, ← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul hint_nn,
    inv_mul_cancel₀ two_ne_zero, Real.rpow_one]

private lemma summable_nat_add_rpow_mul_rpow {k : ℕ} {a r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ ((k + 2 + m : ℕ) : ℝ) ^ a * r ^ (k + 1 + m) := by
  have h1 : Summable fun m : ℕ ↦ ((k + 2 + m : ℕ) : ℝ) * r ^ m := by
    have hconst : Summable fun m : ℕ ↦ ((k + 2 : ℕ) : ℝ) * r ^ m :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have hlin : Summable fun m : ℕ ↦ (m : ℝ) * r ^ m := by
      have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
        (by rwa [Real.norm_of_nonneg hr0])
      simpa only [pow_one] using h
    refine (hconst.add hlin).congr fun m ↦ ?_
    push_cast
    ring
  have hbase : Summable fun m : ℕ ↦ ((k + 2 + m : ℕ) : ℝ) * r ^ (k + 1 + m) := by
    have heq : (fun m : ℕ ↦ ((k + 2 + m : ℕ) : ℝ) * r ^ (k + 1 + m)) =
        fun m ↦ r ^ (k + 1) * (((k + 2 + m : ℕ) : ℝ) * r ^ m) := by
      ext m; rw [pow_add]; ring
    rw [heq]
    exact h1.mul_left _
  by_cases ha : a ≤ 1
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hbase
    have hge1 : (1 : ℝ) ≤ ((k + 2 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2 + m)
    have hrp : ((k + 2 + m : ℕ) : ℝ) ^ a ≤ ((k + 2 + m : ℕ) : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hge1 ha
    exact mul_le_mul_of_nonneg_right hrp (pow_nonneg hr0 _)
  · have hceil : a ≤ ((Nat.ceil a : ℕ) : ℝ) := Nat.le_ceil a
    have hk_sum : Summable fun m : ℕ ↦ (m : ℝ) ^ (Nat.ceil a) * r ^ m :=
      summable_pow_mul_geometric_of_norm_lt_one (Nat.ceil a) (r := r)
        (by rwa [Real.norm_of_nonneg hr0])
    by_cases hr_zero : r = 0
    · simp [hr_zero]
    · have hgeom : Summable fun m : ℕ ↦
          ((k + 2 + m : ℕ) : ℝ) ^ (Nat.ceil a) * r ^ (k + 2 + m) :=
        ((summable_nat_add_iff (k + 2)).mpr hk_sum).congr fun m ↦ by
          simp only [Nat.cast_add, add_comm m (k + 2)]
      have heq : (fun m : ℕ ↦ ((k + 2 + m : ℕ) : ℝ) ^ (Nat.ceil a) * r ^ (k + 1 + m)) =
          fun m ↦ r⁻¹ * (((k + 2 + m : ℕ) : ℝ) ^ (Nat.ceil a) * r ^ (k + 2 + m)) := by
        ext m
        rw [show k + 2 + m = (k + 1 + m) + 1 by omega, pow_succ]
        rw [mul_left_comm (r⁻¹), mul_comm (r⁻¹), mul_assoc _ r (r⁻¹), mul_inv_cancel₀ hr_zero,
          mul_one]
      have hshift : Summable fun m : ℕ ↦
          ((k + 2 + m : ℕ) : ℝ) ^ (Nat.ceil a) * r ^ (k + 1 + m) := by
        rw [heq]; exact hgeom.mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hshift
      have hge1 : (1 : ℝ) ≤ ((k + 2 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2 + m)
      have hrp : ((k + 2 + m : ℕ) : ℝ) ^ a ≤ ((k + 2 + m : ℕ) : ℝ) ^ (Nat.ceil a) := by
        simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hge1 hceil
      exact mul_le_mul_of_nonneg_right hrp (pow_nonneg hr0 _)

private lemma eLpNorm_two_add_eps_le {μ : Measure Ω} {g : Ω → ℝ} {ε M : ℝ}
    (hε : 0 < ε) (_hM : 0 ≤ M)
    (hg_meas : AEStronglyMeasurable g μ)
    (hg_int : Integrable (fun ω ↦ |g ω| ^ (2 + ε)) μ)
    (hg_mom : ∫ ω, |g ω| ^ (2 + ε) ∂μ ≤ M) :
    eLpNorm g (ENNReal.ofReal (2 + ε)) μ ≤ ENNReal.ofReal (M ^ ((2 + ε)⁻¹ : ℝ)) := by
  have h2ε : 0 < 2 + ε := by linarith
  have hmem : MemLp g (ENNReal.ofReal (2 + ε)) μ :=
    (integrable_norm_rpow_iff hg_meas (ENNReal.ofReal_pos.mpr h2ε).ne'
      ENNReal.ofReal_ne_top).mp (by
        simpa [ENNReal.toReal_ofReal h2ε.le, Real.norm_eq_abs] using hg_int)
  have hnorm_eq : lpNorm g (ENNReal.ofReal (2 + ε)) μ =
      (∫ ω, |g ω| ^ (2 + ε) ∂μ) ^ ((2 + ε)⁻¹ : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr h2ε).ne'
      ENNReal.ofReal_ne_top hg_meas, ENNReal.toReal_ofReal h2ε.le]
    simp_rw [Real.norm_eq_abs]
  have hle_real : lpNorm g (ENNReal.ofReal (2 + ε)) μ ≤ M ^ ((2 + ε)⁻¹ : ℝ) := by
    rw [hnorm_eq]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hg_mom (inv_nonneg.mpr h2ε.le)
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hle_real

private lemma rpow_two_add_eps_holder_term {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} {S : Set Ω} (hS : MeasurableSet S)
    {ε C_d δ p_tail n_fac M_mom : ℝ} (hε : 0 < ε) (hC_d : 0 ≤ C_d) (hδ : 0 ≤ δ)
    (hp_tail : 0 ≤ p_tail) (hn_fac : 0 ≤ n_fac)
    (hg_meas : AEStronglyMeasurable g μ)
    (hg_int : Integrable (fun ω ↦ |g ω| ^ (2 + ε)) μ)
    (hg_mom : ∫ ω, |g ω| ^ (2 + ε) ∂μ ≤ M_mom)
    (hS_bd : μ.real S ≤ p_tail)
    (hM_eq : M_mom = C_d * n_fac * δ ^ (2 + ε)) :
    eLpNorm (S.indicator g) 2 μ ≤
      ENNReal.ofReal (C_d ^ ((2 + ε)⁻¹ : ℝ) * n_fac ^ ((2 + ε)⁻¹ : ℝ) *
        p_tail ^ (ε / (2 * (2 + ε))) * δ) := by
  have h2ε : 0 < 2 + ε := by linarith
  have hq_pos : 0 < 2 * (2 + ε) / ε := by positivity
  let q : ℝ := 2 * (2 + ε) / ε
  have : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal (2 + ε)) 2 := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos h2ε,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hq_pos.le) (inv_nonneg.mpr h2ε.le),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
    congr 1
    field_simp [q, hε.ne', h2ε.ne']
    ring
  have hind_eq : S.indicator g = (S.indicator (fun _ : Ω ↦ (1 : ℝ))) • g := by
    ext ω
    by_cases hω : ω ∈ S <;> simp [hω]
  have hhold : eLpNorm (S.indicator g) 2 μ ≤
      eLpNorm (S.indicator (fun _ : Ω ↦ (1 : ℝ))) (ENNReal.ofReal q) μ *
        eLpNorm g (ENNReal.ofReal (2 + ε)) μ := by
    rw [hind_eq]
    exact eLpNorm_smul_le_mul_eLpNorm (aestronglyMeasurable_const.indicator hS) hg_meas
  have hind_norm : eLpNorm (S.indicator (fun _ : Ω ↦ (1 : ℝ))) (ENNReal.ofReal q) μ =
      ENNReal.ofReal ((μ.real S) ^ (ε / (2 * (2 + ε)))) := by
    rw [eLpNorm_indicator_const hS.nullMeasurableSet (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le, eNorm_one, one_mul,
      ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ S)]
    congr 1
    rw [one_div]
    have hq_inv : q⁻¹ = ε / (2 * (2 + ε)) := by
      dsimp only [q]
      field_simp [hε.ne', h2ε.ne']
    rw [hq_inv]
  have hS_rpow : (μ.real S) ^ (ε / (2 * (2 + ε))) ≤ p_tail ^ (ε / (2 * (2 + ε))) :=
    Real.rpow_le_rpow measureReal_nonneg hS_bd (by positivity)
  have hM_nn : 0 ≤ M_mom := by rw [hM_eq]; positivity
  have hg_norm := eLpNorm_two_add_eps_le hε hM_nn hg_meas hg_int hg_mom
  have hM_pow : M_mom ^ ((2 + ε)⁻¹ : ℝ) =
      C_d ^ ((2 + ε)⁻¹ : ℝ) * n_fac ^ ((2 + ε)⁻¹ : ℝ) * δ := by
    rw [hM_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ _),
      Real.mul_rpow hC_d hn_fac, ← Real.rpow_mul hδ, mul_inv_cancel₀ h2ε.ne', Real.rpow_one]
  refine hhold.trans ?_
  calc eLpNorm (S.indicator (fun _ : Ω ↦ (1 : ℝ))) (ENNReal.ofReal q) μ *
        eLpNorm g (ENNReal.ofReal (2 + ε)) μ
      ≤ ENNReal.ofReal (p_tail ^ (ε / (2 * (2 + ε)))) *
          ENNReal.ofReal (M_mom ^ ((2 + ε)⁻¹ : ℝ)) := by
          rw [hind_norm]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal hS_rpow) hg_norm
    _ = ENNReal.ofReal (p_tail ^ (ε / (2 * (2 + ε))) * M_mom ^ ((2 + ε)⁻¹ : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (C_d ^ ((2 + ε)⁻¹ : ℝ) * n_fac ^ ((2 + ε)⁻¹ : ℝ) *
          p_tail ^ (ε / (2 * (2 + ε))) * δ) := by
          rw [hM_pow]; ring_nf

/-- **Quantitative Hölder–Minkowski $L^2$ bound for `glynnRheeIncrementEstimator`**:
under faithfulness, geometric meeting tails `C_τ * ρ ^ n`, and cross-level `(2 + ε)`-moment
bounds `∫ |φ(XF n) - φ(XC n)| ^ (2 + ε) ≤ C_d * (n + 1) * δ ^ (2 + ε)` (and likewise for
`(YF, YC)`), `glynnRheeIncrementEstimator φ k XF YF XC YC` lies in `L²(μ)` with second moment at
most `glynnRheeIncrementL2Const k ε C_τ ρ C_d * δ ^ 2`, uniformly for all `0 ≤ δ`. -/
theorem memLp_and_integral_sq_glynnRheeIncrementEstimator_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : U → ℝ} (k : ℕ)
    {XF YF XC YC : ℕ → Ω → U}
    (hφXF : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (XF n ω)) μ)
    (hφYF : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (YF n ω)) μ)
    (hφXC : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (XC n ω)) μ)
    (hφYC : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (YC n ω)) μ)
    (hτF : Measurable (coupledMeetingTime XF YF))
    (hτC : Measurable (coupledMeetingTime XC YC))
    (hfaithF : IsFaithfulPair XF YF μ) (hfaithC : IsFaithfulPair XC YC μ)
    {ε C_τ ρ C_d δ : ℝ} (hε : 0 < ε) (hC_τ : 0 ≤ C_τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC_d : 0 ≤ C_d) (hδ : 0 ≤ δ)
    (htailF : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime XF YF ω} ≤ C_τ * ρ ^ n)
    (htailC : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime XC YC ω} ≤ C_τ * ρ ^ n)
    (hint_X : ∀ n, Integrable (fun ω ↦ |φ (XF n ω) - φ (XC n ω)| ^ (2 + ε)) μ)
    (hint_Y : ∀ n, Integrable (fun ω ↦ |φ (YF n ω) - φ (YC n ω)| ^ (2 + ε)) μ)
    (hmom_X : ∀ n : ℕ, ∫ ω, |φ (XF n ω) - φ (XC n ω)| ^ (2 + ε) ∂μ ≤
      C_d * (n + 1 : ℝ) * δ ^ (2 + ε))
    (hmom_Y : ∀ n : ℕ, ∫ ω, |φ (YF n ω) - φ (YC n ω)| ^ (2 + ε) ∂μ ≤
      C_d * (n + 1 : ℝ) * δ ^ (2 + ε)) :
    MemLp (glynnRheeIncrementEstimator φ k XF YF XC YC) 2 μ ∧
      ∫ ω, (glynnRheeIncrementEstimator φ k XF YF XC YC ω) ^ 2 ∂μ ≤
        glynnRheeIncrementL2Const k ε C_τ ρ C_d * δ ^ 2 := by
  have hfinF := ae_coupledMeetingTime_lt_top_of_geom_tail hτF hρ0 hρ1 htailF
  have hfinC := ae_coupledMeetingTime_lt_top_of_geom_tail hτC hρ0 hρ1 htailC
  have hS_meas : ∀ n : ℕ, MeasurableSet
      {ω | (n : ℕ∞) < max (coupledMeetingTime XF YF ω) (coupledMeetingTime XC YC ω)} :=
    measurableSet_natCast_lt_max_coupledMeetingTime hτF hτC
  have hS_bd : ∀ n : ℕ, 1 ≤ n → μ.real
      {ω | (n : ℕ∞) < max (coupledMeetingTime XF YF ω) (coupledMeetingTime XC YC ω)} ≤
      2 * C_τ * ρ ^ n := by
    intro n hn
    have heq : {ω | (n : ℕ∞) < max (coupledMeetingTime XF YF ω) (coupledMeetingTime XC YC ω)} =
        {ω | (n : ℕ∞) < coupledMeetingTime XF YF ω} ∪
          {ω | (n : ℕ∞) < coupledMeetingTime XC YC ω} := by
      ext ω
      simp [lt_max_iff]
    rw [heq]
    calc μ.real ({ω | (n : ℕ∞) < coupledMeetingTime XF YF ω} ∪
            {ω | (n : ℕ∞) < coupledMeetingTime XC YC ω})
        ≤ μ.real {ω | (n : ℕ∞) < coupledMeetingTime XF YF ω} +
            μ.real {ω | (n : ℕ∞) < coupledMeetingTime XC YC ω} := measureReal_union_le _ _
      _ ≤ C_τ * ρ ^ n + C_τ * ρ ^ n := add_le_add (htailF n hn) (htailC n hn)
      _ = 2 * C_τ * ρ ^ n := by ring
  let r : ℝ := ρ ^ (ε / (2 * (2 + ε)))
  let A : ℝ := 2 * C_d ^ ((2 + ε)⁻¹ : ℝ) * (2 * C_τ) ^ (ε / (2 * (2 + ε)))
  have h2ε : 0 < 2 + ε := by linarith
  have hexp_pos : 0 < ε / (2 * (2 + ε)) := by positivity
  have hr0 : 0 ≤ r := Real.rpow_nonneg hρ0 _
  have hr1 : r < 1 := Real.rpow_lt_one hρ0 hρ1 hexp_pos
  have hr_pow : ∀ n : ℕ, (2 * C_τ * ρ ^ n) ^ (ε / (2 * (2 + ε))) =
      (2 * C_τ) ^ (ε / (2 * (2 + ε))) * r ^ n := fun n ↦ by
    rw [Real.mul_rpow (by positivity) (pow_nonneg hρ0 n)]
    congr 1
    dsimp only [r]
    rw [← Real.rpow_natCast ρ n, ← Real.rpow_natCast (ρ ^ (ε / (2 * (2 + ε)))) n,
      ← Real.rpow_mul hρ0, ← Real.rpow_mul hρ0, mul_comm]
  let f : ℕ → Ω → ℝ := fun m ω ↦
    {ω' | ((k + 1 + m : ℕ) : ℕ∞) <
        max (coupledMeetingTime XF YF ω') (coupledMeetingTime XC YC ω')}.indicator
      (fun ω' ↦ (φ (XF (k + 1 + m) ω') - φ (XC (k + 1 + m) ω')) -
        (φ (YF (k + 1 + m) ω') - φ (YC (k + 1 + m) ω'))) ω
  have hterm : ∀ m : ℕ, eLpNorm (f m) 2 μ ≤
      ENNReal.ofReal (A * (((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m)) * δ) := by
    intro m
    let n : ℕ := k + 1 + m
    let S : Set Ω := {ω' : Ω | (n : ℕ∞) <
      max (coupledMeetingTime XF YF ω') (coupledMeetingTime XC YC ω')}
    have hS : MeasurableSet S := hS_meas n
    let gX : Ω → ℝ := fun ω' ↦ φ (XF n ω') - φ (XC n ω')
    let gY : Ω → ℝ := fun ω' ↦ φ (YF n ω') - φ (YC n ω')
    have hf_eq : f m = S.indicator gX - S.indicator gY := by
      ext ω'
      dsimp only [f, Pi.sub_apply]
      by_cases hω' : ω' ∈ S
      · have h1 : ω' ∈ {ω' | ((k + 1 + m : ℕ) : ℕ∞) <
            max (coupledMeetingTime XF YF ω') (coupledMeetingTime XC YC ω')} := hω'
        rw [indicator_of_mem h1, indicator_of_mem hω', indicator_of_mem hω']
      · have h1 : ω' ∉ {ω' | ((k + 1 + m : ℕ) : ℕ∞) <
            max (coupledMeetingTime XF YF ω') (coupledMeetingTime XC YC ω')} := hω'
        rw [indicator_of_notMem h1, indicator_of_notMem hω', indicator_of_notMem hω', sub_zero]
    have hX_bd := rpow_two_add_eps_holder_term hS hε hC_d hδ (by positivity : 0 ≤ 2 * C_τ * ρ ^ n)
      (by positivity : 0 ≤ (n + 1 : ℝ)) ((hφXF n).sub (hφXC n)) (hint_X n) (hmom_X n)
      (hS_bd n (by omega)) rfl
    have hY_bd := rpow_two_add_eps_holder_term hS hε hC_d hδ (by positivity : 0 ≤ 2 * C_τ * ρ ^ n)
      (by positivity : 0 ≤ (n + 1 : ℝ)) ((hφYF n).sub (hφYC n)) (hint_Y n) (hmom_Y n)
      (hS_bd n (by omega)) rfl
    have htri : eLpNorm (f m) 2 μ ≤
        eLpNorm (S.indicator gX) 2 μ + eLpNorm (S.indicator gY) 2 μ := by
      rw [hf_eq]
      exact eLpNorm_sub_le one_le_two
    refine htri.trans ?_
    refine (add_le_add hX_bd hY_bd).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hr_pow n]
    have hcast : (n : ℝ) + 1 = ((k + 2 + m : ℕ) : ℝ) := by
      simp only [n]; push_cast; ring
    rw [hcast]
    have hrhs : C_d ^ (2 + ε)⁻¹ * ((k + 2 + m : ℕ) : ℝ) ^ (2 + ε)⁻¹ *
          ((2 * C_τ) ^ (ε / (2 * (2 + ε))) * r ^ n) * δ +
        C_d ^ (2 + ε)⁻¹ * ((k + 2 + m : ℕ) : ℝ) ^ (2 + ε)⁻¹ *
          ((2 * C_τ) ^ (ε / (2 * (2 + ε))) * r ^ n) * δ =
        A * (((k + 2 + m : ℕ) : ℝ) ^ (2 + ε)⁻¹ * r ^ (k + 1 + m)) * δ := by
      dsimp only [A, n]
      ring
    exact hrhs.le
  have hsum_real :
      Summable fun m : ℕ ↦ ((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m) :=
    summable_nat_add_rpow_mul_rpow hr0 hr1
  have htsum_eLp : (∑' m : ℕ, eLpNorm (f m) 2 μ) ≤
      ENNReal.ofReal
        (A * (∑' m : ℕ, ((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m)) * δ) := by
    have hsum_le : (∑' m : ℕ, eLpNorm (f m) 2 μ) ≤
        ∑' m : ℕ,
          ENNReal.ofReal (A * (((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m)) * δ) :=
      tsum_le_tsum hterm
    refine hsum_le.trans_eq ?_
    have hsumm : Summable fun m : ℕ ↦
        A * (((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m)) * δ := by
      have heq : (fun m : ℕ ↦ A * (((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m)) * δ) =
          fun m ↦ (A * δ) * (((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m)) := by
        ext m; ring
      rw [heq]
      exact hsum_real.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
    congr 1
    calc ∑' m : ℕ, A * (((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m)) * δ
        = ∑' m : ℕ, (A * δ) * (((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m)) := by
            congr 1; ext m; ring
      _ = (A * δ) * ∑' m : ℕ, ((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m) :=
            tsum_mul_left
      _ = A * (∑' m : ℕ, ((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m)) * δ := by ring
  have htsum_ne_top : (∑' m : ℕ, eLpNorm (f m) 2 μ) ≠ ⊤ :=
    (htsum_eLp.trans_lt ENNReal.ofReal_lt_top).ne
  have hmink : eLpNorm (fun ω ↦ ∑' m : ℕ, f m ω) 2 μ ≤
      ENNReal.ofReal
        (A * (∑' m : ℕ, ((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m)) * δ) :=
    (eLpNorm_tsum_le (by norm_num : (1 : ℝ≥0) ≤ 2) htsum_ne_top).trans htsum_eLp
  have hhead : eLpNorm (fun ω ↦ φ (XF k ω) - φ (XC k ω)) 2 μ ≤
      ENNReal.ofReal (C_d ^ ((2 + ε)⁻¹ : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * δ) := by
    have huniv := rpow_two_add_eps_holder_term MeasurableSet.univ hε hC_d hδ
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (k : ℝ) + 1)
      ((hφXF k).sub (hφXC k)) (hint_X k) (hmom_X k) (by simp) rfl
    have heq_f : Set.indicator Set.univ (fun ω ↦ φ (XF k ω) - φ (XC k ω)) =
        fun ω ↦ φ (XF k ω) - φ (XC k ω) := Set.indicator_univ _
    change eLpNorm (Set.indicator Set.univ (fun ω ↦ φ (XF k ω) - φ (XC k ω))) 2 μ ≤ _ at huniv
    simpa only [heq_f, Real.one_rpow, mul_one, ← Nat.cast_add_one] using huniv
  have hae_eq : glynnRheeIncrementEstimator φ k XF YF XC YC =ᵐ[μ]
      fun ω ↦ (φ (XF k ω) - φ (XC k ω)) + ∑' m : ℕ, f m ω := by
    filter_upwards [ae_hasSum_glynnRheeIncrementEstimator k hfaithF hfaithC hfinF hfinC] with ω hω
    linarith [hω.tsum_eq]
  set L_bd : ℝ := C_d ^ ((2 + ε)⁻¹ : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) +
    A * (∑' m : ℕ, ((k + 2 + m : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + m))
  have hL_nn : 0 ≤ L_bd :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
  have heLp_est : eLpNorm (glynnRheeIncrementEstimator φ k XF YF XC YC) 2 μ ≤
      ENNReal.ofReal (L_bd * δ) := by
    rw [eLpNorm_congr_ae hae_eq]
    refine (eLpNorm_add_le one_le_two).trans ?_
    refine (add_le_add hhead hmink).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg (by positivity)
      (tsum_nonneg fun _ ↦ by positivity)) hδ)]
    apply ENNReal.ofReal_le_ofReal
    have hrhs : C_d ^ (2 + ε)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (2 + ε)⁻¹ * δ +
        A * (∑' m : ℕ, ((k + 2 + m : ℕ) : ℝ) ^ (2 + ε)⁻¹ * r ^ (k + 1 + m)) * δ = L_bd * δ := by
      dsimp only [L_bd]
      ring
    exact hrhs.le
  have hmem : MemLp (glynnRheeIncrementEstimator φ k XF YF XC YC) 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (heLp_est.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hmem, ?_⟩
  rw [integral_sq_eq_lpNorm_sq hmem]
  have hlp_le : lpNorm (glynnRheeIncrementEstimator φ k XF YF XC YC) 2 μ ≤ L_bd * δ := by
    rw [lpNorm, ← ENNReal.toReal_ofReal (mul_nonneg hL_nn hδ)]
    exact (ENNReal.toReal_le_toReal hmem.eLpNorm_ne_top ENNReal.ofReal_ne_top).mpr heLp_est
  calc (lpNorm (glynnRheeIncrementEstimator φ k XF YF XC YC) 2 μ) ^ 2
      ≤ (L_bd * δ) ^ 2 := pow_le_pow_left₀ lpNorm_nonneg hlp_le 2
    _ = L_bd ^ 2 * δ ^ 2 := by ring
    _ ≤ (L_bd ^ 2 + 1) * δ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg δ)
    _ = glynnRheeIncrementL2Const k ε C_τ ρ C_d * δ ^ 2 := by
        rw [glynnRheeIncrementL2Const_def]

/-- $L^2$ membership of `ProbabilityTheory.glynnRheeIncrementEstimator`. -/
theorem memLp_glynnRheeIncrementEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} (k : ℕ) {XF YF XC YC : ℕ → Ω → U}
    (hφXF : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (XF n ω)) μ)
    (hφYF : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (YF n ω)) μ)
    (hφXC : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (XC n ω)) μ)
    (hφYC : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (YC n ω)) μ)
    (hτF : Measurable (coupledMeetingTime XF YF))
    (hτC : Measurable (coupledMeetingTime XC YC))
    (hfaithF : IsFaithfulPair XF YF μ) (hfaithC : IsFaithfulPair XC YC μ)
    {ε C_τ ρ C_d δ : ℝ} (hε : 0 < ε) (hC_τ : 0 ≤ C_τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC_d : 0 ≤ C_d) (hδ : 0 ≤ δ)
    (htailF : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime XF YF ω} ≤ C_τ * ρ ^ n)
    (htailC : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime XC YC ω} ≤ C_τ * ρ ^ n)
    (hint_X : ∀ n, Integrable (fun ω ↦ |φ (XF n ω) - φ (XC n ω)| ^ (2 + ε)) μ)
    (hint_Y : ∀ n, Integrable (fun ω ↦ |φ (YF n ω) - φ (YC n ω)| ^ (2 + ε)) μ)
    (hmom_X : ∀ n : ℕ, ∫ ω, |φ (XF n ω) - φ (XC n ω)| ^ (2 + ε) ∂μ ≤
      C_d * (n + 1 : ℝ) * δ ^ (2 + ε))
    (hmom_Y : ∀ n : ℕ, ∫ ω, |φ (YF n ω) - φ (YC n ω)| ^ (2 + ε) ∂μ ≤
      C_d * (n + 1 : ℝ) * δ ^ (2 + ε)) :
    MemLp (glynnRheeIncrementEstimator φ k XF YF XC YC) 2 μ :=
  (memLp_and_integral_sq_glynnRheeIncrementEstimator_le k hφXF hφYF hφXC hφYC hτF hτC hfaithF
    hfaithC hε hC_τ hρ0 hρ1 hC_d hδ htailF htailC hint_X hint_Y hmom_X hmom_Y).1

/-- Quantitative second-moment upper bound `≤ glynnRheeIncrementL2Const k ε C_τ ρ C_d * δ ^ 2` for
`ProbabilityTheory.glynnRheeIncrementEstimator`. -/
theorem integral_sq_glynnRheeIncrementEstimator_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} (k : ℕ) {XF YF XC YC : ℕ → Ω → U}
    (hφXF : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (XF n ω)) μ)
    (hφYF : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (YF n ω)) μ)
    (hφXC : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (XC n ω)) μ)
    (hφYC : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (YC n ω)) μ)
    (hτF : Measurable (coupledMeetingTime XF YF))
    (hτC : Measurable (coupledMeetingTime XC YC))
    (hfaithF : IsFaithfulPair XF YF μ) (hfaithC : IsFaithfulPair XC YC μ)
    {ε C_τ ρ C_d δ : ℝ} (hε : 0 < ε) (hC_τ : 0 ≤ C_τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC_d : 0 ≤ C_d) (hδ : 0 ≤ δ)
    (htailF : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime XF YF ω} ≤ C_τ * ρ ^ n)
    (htailC : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime XC YC ω} ≤ C_τ * ρ ^ n)
    (hint_X : ∀ n, Integrable (fun ω ↦ |φ (XF n ω) - φ (XC n ω)| ^ (2 + ε)) μ)
    (hint_Y : ∀ n, Integrable (fun ω ↦ |φ (YF n ω) - φ (YC n ω)| ^ (2 + ε)) μ)
    (hmom_X : ∀ n : ℕ, ∫ ω, |φ (XF n ω) - φ (XC n ω)| ^ (2 + ε) ∂μ ≤
      C_d * (n + 1 : ℝ) * δ ^ (2 + ε))
    (hmom_Y : ∀ n : ℕ, ∫ ω, |φ (YF n ω) - φ (YC n ω)| ^ (2 + ε) ∂μ ≤
      C_d * (n + 1 : ℝ) * δ ^ (2 + ε)) :
    ∫ ω, (glynnRheeIncrementEstimator φ k XF YF XC YC ω) ^ 2 ∂μ ≤
      glynnRheeIncrementL2Const k ε C_τ ρ C_d * δ ^ 2 :=
  (memLp_and_integral_sq_glynnRheeIncrementEstimator_le k hφXF hφYF hφXC hφYC hτF hτC hfaithF
    hfaithC hε hC_τ hρ0 hρ1 hC_d hδ htailF htailC hint_X hint_Y hmom_X hmom_Y).2

/-- $L^2$ membership of `ProbabilityTheory.glynnRheeTimeAvgIncrementEstimator` for `k ≤ m`. -/
theorem memLp_glynnRheeTimeAvgIncrementEstimator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} {k m : ℕ} (hk : k ≤ m) {XF YF XC YC : ℕ → Ω → U}
    (hφXF : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (XF n ω)) μ)
    (hφYF : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (YF n ω)) μ)
    (hφXC : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (XC n ω)) μ)
    (hφYC : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (YC n ω)) μ)
    (hτF : Measurable (coupledMeetingTime XF YF))
    (hτC : Measurable (coupledMeetingTime XC YC))
    (hfaithF : IsFaithfulPair XF YF μ) (hfaithC : IsFaithfulPair XC YC μ)
    {ε C_τ ρ C_d δ : ℝ} (hε : 0 < ε) (hC_τ : 0 ≤ C_τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC_d : 0 ≤ C_d) (hδ : 0 ≤ δ)
    (htailF : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime XF YF ω} ≤ C_τ * ρ ^ n)
    (htailC : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime XC YC ω} ≤ C_τ * ρ ^ n)
    (hint_X : ∀ n, Integrable (fun ω ↦ |φ (XF n ω) - φ (XC n ω)| ^ (2 + ε)) μ)
    (hint_Y : ∀ n, Integrable (fun ω ↦ |φ (YF n ω) - φ (YC n ω)| ^ (2 + ε)) μ)
    (hmom_X : ∀ n : ℕ, ∫ ω, |φ (XF n ω) - φ (XC n ω)| ^ (2 + ε) ∂μ ≤
      C_d * (n + 1 : ℝ) * δ ^ (2 + ε))
    (hmom_Y : ∀ n : ℕ, ∫ ω, |φ (YF n ω) - φ (YC n ω)| ^ (2 + ε) ∂μ ≤
      C_d * (n + 1 : ℝ) * δ ^ (2 + ε)) :
    MemLp (glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC) 2 μ := by
  have heq : glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC = fun ω ↦
      ((m - k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.Icc k m, glynnRheeIncrementEstimator φ j XF YF XC YC ω :=
    funext (glynnRheeTimeAvgIncrementEstimator_eq_cesaro hk XF YF XC YC)
  rw [heq]
  have hsum : MemLp (fun ω ↦ ∑ j ∈ Finset.Icc k m,
      glynnRheeIncrementEstimator φ j XF YF XC YC ω) 2 μ :=
    memLp_finsetSum (Finset.Icc k m) fun j _ ↦
      memLp_glynnRheeIncrementEstimator j hφXF hφYF hφXC hφYC hτF hτC hfaithF hfaithC
        hε hC_τ hρ0 hρ1 hC_d hδ htailF htailC hint_X hint_Y hmom_X hmom_Y
  exact hsum.const_mul (((m - k + 1 : ℕ) : ℝ)⁻¹)

/-- **Quantitative $L^2$ bound for `ProbabilityTheory.glynnRheeTimeAvgIncrementEstimator`**: for
`k ≤ m`, `∫ ω, (glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC ω) ^ 2 ∂μ ≤
  glynnRheeTimeAvgIncrementL2Const k m ε C_τ ρ C_d * δ ^ 2`, uniformly in `0 ≤ δ`. -/
theorem integral_sq_glynnRheeTimeAvgIncrementEstimator_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : U → ℝ} {k m : ℕ} (hk : k ≤ m) {XF YF XC YC : ℕ → Ω → U}
    (hφXF : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (XF n ω)) μ)
    (hφYF : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (YF n ω)) μ)
    (hφXC : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (XC n ω)) μ)
    (hφYC : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (YC n ω)) μ)
    (hτF : Measurable (coupledMeetingTime XF YF))
    (hτC : Measurable (coupledMeetingTime XC YC))
    (hfaithF : IsFaithfulPair XF YF μ) (hfaithC : IsFaithfulPair XC YC μ)
    {ε C_τ ρ C_d δ : ℝ} (hε : 0 < ε) (hC_τ : 0 ≤ C_τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC_d : 0 ≤ C_d) (hδ : 0 ≤ δ)
    (htailF : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime XF YF ω} ≤ C_τ * ρ ^ n)
    (htailC : ∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime XC YC ω} ≤ C_τ * ρ ^ n)
    (hint_X : ∀ n, Integrable (fun ω ↦ |φ (XF n ω) - φ (XC n ω)| ^ (2 + ε)) μ)
    (hint_Y : ∀ n, Integrable (fun ω ↦ |φ (YF n ω) - φ (YC n ω)| ^ (2 + ε)) μ)
    (hmom_X : ∀ n : ℕ, ∫ ω, |φ (XF n ω) - φ (XC n ω)| ^ (2 + ε) ∂μ ≤
      C_d * (n + 1 : ℝ) * δ ^ (2 + ε))
    (hmom_Y : ∀ n : ℕ, ∫ ω, |φ (YF n ω) - φ (YC n ω)| ^ (2 + ε) ∂μ ≤
      C_d * (n + 1 : ℝ) * δ ^ (2 + ε)) :
    ∫ ω, (glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC ω) ^ 2 ∂μ ≤
      glynnRheeTimeAvgIncrementL2Const k m ε C_τ ρ C_d * δ ^ 2 := by
  have hmem_ta := memLp_glynnRheeTimeAvgIncrementEstimator hk hφXF hφYF hφXC hφYC hτF hτC hfaithF
    hfaithC hε hC_τ hρ0 hρ1 hC_d hδ htailF htailC hint_X hint_Y hmom_X hmom_Y
  have heq : glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC = fun ω ↦
      ((m - k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.Icc k m, glynnRheeIncrementEstimator φ j XF YF XC YC ω :=
    funext (glynnRheeTimeAvgIncrementEstimator_eq_cesaro hk XF YF XC YC)
  have h2ε : 0 < 2 + ε := by linarith
  have hexp_pos : 0 < ε / (2 * (2 + ε)) := by positivity
  set r : ℝ := ρ ^ (ε / (2 * (2 + ε)))
  set A : ℝ := 2 * C_d ^ ((2 + ε)⁻¹ : ℝ) * (2 * C_τ) ^ (ε / (2 * (2 + ε)))
  have hr0 : 0 ≤ r := Real.rpow_nonneg hρ0 _
  have hr1 : r < 1 := Real.rpow_lt_one hρ0 hρ1 hexp_pos
  have hsum_k : Summable fun s : ℕ ↦ ((k + 2 + s : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + s) :=
    summable_nat_add_rpow_mul_rpow hr0 hr1
  set L_ta : ℝ := C_d ^ ((2 + ε)⁻¹ : ℝ) * ((m + 1 : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) +
    A * (∑' s : ℕ, ((k + 2 + s : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + s))
  set K_ta : ℝ := glynnRheeTimeAvgIncrementL2Const k m ε C_τ ρ C_d
  have hK_ta_nn : 0 ≤ K_ta := (glynnRheeTimeAvgIncrementL2Const_pos k m ε C_τ ρ C_d).le
  have hterm_lp : ∀ j ∈ Finset.Icc k m,
      lpNorm (glynnRheeIncrementEstimator φ j XF YF XC YC) 2 μ ≤ Real.sqrt K_ta * δ := by
    intro j hj
    have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hmem_j := memLp_glynnRheeIncrementEstimator j hφXF hφYF hφXC hφYC hτF hτC hfaithF
      hfaithC hε hC_τ hρ0 hρ1 hC_d hδ htailF htailC hint_X hint_Y hmom_X hmom_Y
    have hsq_j := integral_sq_glynnRheeIncrementEstimator_le j hφXF hφYF hφXC hφYC hτF hτC hfaithF
      hfaithC hε hC_τ hρ0 hρ1 hC_d hδ htailF htailC hint_X hint_Y hmom_X hmom_Y
    set L_j : ℝ := C_d ^ ((2 + ε)⁻¹ : ℝ) * ((j + 1 : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) +
      A * (∑' s : ℕ, ((j + 2 + s : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (j + 1 + s))
    have hL_j_nn : 0 ≤ L_j :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
    have hhead_le : ((j + 1 : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.add_le_add_right hjm 1)
        (by positivity)
    have htail_le : (∑' s : ℕ, ((j + 2 + s : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (j + 1 + s)) ≤
        ∑' s : ℕ, ((k + 2 + s : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + s) := by
      let g : ℕ → ℝ := fun s ↦ ((k + 2 + s : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (k + 1 + s)
      have hshift : (fun s : ℕ ↦ ((j + 2 + s : ℕ) : ℝ) ^ ((2 + ε)⁻¹ : ℝ) * r ^ (j + 1 + s)) =
          fun s ↦ g ((j - k) + s) := by
        ext s
        simp only [g, show k + 2 + (j - k + s) = j + 2 + s by omega,
          show k + 1 + (j - k + s) = j + 1 + s by omega]
      rw [hshift]
      have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ by positivity
      have hsplit := hsum_k.sum_add_tsum_nat_add (j - k)
      have hnonneg : 0 ≤ ∑ i ∈ Finset.range (j - k), g i := Finset.sum_nonneg fun s _ ↦ hg_nn s
      have hle_sum : ∑' i : ℕ, g (i + (j - k)) ≤ ∑' i : ℕ, g i := by linarith
      simpa only [add_comm (j - k)] using hle_sum
    have hLj_le : L_j ≤ L_ta := add_le_add
      (mul_le_mul_of_nonneg_left hhead_le (by positivity))
      (mul_le_mul_of_nonneg_left htail_le (by positivity))
    have hK_le : glynnRheeIncrementL2Const j ε C_τ ρ C_d ≤ K_ta := by
      change glynnRheeIncrementL2Const j ε C_τ ρ C_d ≤
        glynnRheeTimeAvgIncrementL2Const k m ε C_τ ρ C_d
      rw [glynnRheeIncrementL2Const_def, glynnRheeTimeAvgIncrementL2Const_def]
      exact add_le_add (pow_le_pow_left₀ hL_j_nn hLj_le 2) le_rfl
    have hsq_le : (lpNorm (glynnRheeIncrementEstimator φ j XF YF XC YC) 2 μ) ^ 2 ≤
        (Real.sqrt K_ta * δ) ^ 2 := by
      rw [integral_sq_eq_lpNorm_sq hmem_j] at hsq_j
      calc (lpNorm (glynnRheeIncrementEstimator φ j XF YF XC YC) 2 μ) ^ 2
          ≤ glynnRheeIncrementL2Const j ε C_τ ρ C_d * δ ^ 2 := hsq_j
        _ ≤ K_ta * δ ^ 2 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg δ)
        _ = (Real.sqrt K_ta * δ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK_ta_nn]
    have habs : |lpNorm (glynnRheeIncrementEstimator φ j XF YF XC YC) 2 μ| ≤
        |Real.sqrt K_ta * δ| := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg lpNorm_nonneg, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hδ)] at habs
  have hlp_ta : lpNorm (glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC) 2 μ ≤
      Real.sqrt K_ta * δ := by
    rw [heq]
    have hsmul : lpNorm (fun ω ↦ ((m - k + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.Icc k m, glynnRheeIncrementEstimator φ j XF YF XC YC ω) 2 μ =
        ‖((m - k + 1 : ℕ) : ℝ)⁻¹‖₊ *
          lpNorm (fun ω ↦ ∑ j ∈ Finset.Icc k m,
            glynnRheeIncrementEstimator φ j XF YF XC YC ω) 2 μ := by
      simpa [Pi.smul_def, smul_eq_mul] using lpNorm_const_smul (((m - k + 1 : ℕ) : ℝ)⁻¹)
        (fun ω ↦ ∑ j ∈ Finset.Icc k m, glynnRheeIncrementEstimator φ j XF YF XC YC ω) (p := 2) μ
    rw [hsmul]
    have hnnnorm : (‖((m - k + 1 : ℕ) : ℝ)⁻¹‖₊ : ℝ) = ((m - k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rw [hnnnorm]
    have hsum_le : lpNorm (fun ω ↦ ∑ j ∈ Finset.Icc k m,
          glynnRheeIncrementEstimator φ j XF YF XC YC ω) 2 μ ≤
        ∑ j ∈ Finset.Icc k m, lpNorm (glynnRheeIncrementEstimator φ j XF YF XC YC) 2 μ := by
      have hsum_fun : (fun ω ↦ ∑ j ∈ Finset.Icc k m,
            glynnRheeIncrementEstimator φ j XF YF XC YC ω) =
          ∑ j ∈ Finset.Icc k m, glynnRheeIncrementEstimator φ j XF YF XC YC := by
        ext ω; simp
      rw [hsum_fun]
      exact lpNorm_sum_le (fun j _ ↦
        memLp_glynnRheeIncrementEstimator j hφXF hφYF hφXC hφYC hτF hτC hfaithF hfaithC
          hε hC_τ hρ0 hρ1 hC_d hδ htailF htailC hint_X hint_Y hmom_X hmom_Y) one_le_two
    have havg_le : ((m - k + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.Icc k m, lpNorm (glynnRheeIncrementEstimator φ j XF YF XC YC) 2 μ ≤
        Real.sqrt K_ta * δ := by
      have hcard : ((Finset.Icc k m).card : ℝ) = ((m - k + 1 : ℕ) : ℝ) := by
        rw [Nat.card_Icc]; congr 1; omega
      have hsum_bd : ∑ j ∈ Finset.Icc k m,
            lpNorm (glynnRheeIncrementEstimator φ j XF YF XC YC) 2 μ ≤
          ((m - k + 1 : ℕ) : ℝ) * (Real.sqrt K_ta * δ) := by
        calc ∑ j ∈ Finset.Icc k m, lpNorm (glynnRheeIncrementEstimator φ j XF YF XC YC) 2 μ
            ≤ ∑ _ ∈ Finset.Icc k m, (Real.sqrt K_ta * δ) := Finset.sum_le_sum hterm_lp
          _ = ((Finset.Icc k m).card : ℝ) * (Real.sqrt K_ta * δ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((m - k + 1 : ℕ) : ℝ) * (Real.sqrt K_ta * δ) := by rw [hcard]
      have hL_pos : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) := by positivity
      calc ((m - k + 1 : ℕ) : ℝ)⁻¹ *
            ∑ j ∈ Finset.Icc k m, lpNorm (glynnRheeIncrementEstimator φ j XF YF XC YC) 2 μ
          ≤ ((m - k + 1 : ℕ) : ℝ)⁻¹ * (((m - k + 1 : ℕ) : ℝ) * (Real.sqrt K_ta * δ)) :=
            mul_le_mul_of_nonneg_left hsum_bd (by positivity)
        _ = Real.sqrt K_ta * δ := by rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans havg_le
  rw [integral_sq_eq_lpNorm_sq hmem_ta]
  calc (lpNorm (glynnRheeTimeAvgIncrementEstimator φ k m XF YF XC YC) 2 μ) ^ 2
      ≤ (Real.sqrt K_ta * δ) ^ 2 := pow_le_pow_left₀ lpNorm_nonneg hlp_ta 2
    _ = K_ta * δ ^ 2 := by rw [mul_pow, Real.sq_sqrt hK_ta_nn]

end TwoLevelIncrementL2

/-! ### 2. `[Nontrivial]` Markov Chain Witnesses and Faithfulness Sharpness -/

section Witnesses

/-- **Positive Markov chain witness on `ℝ`**: there exists an explicit `[Nontrivial]` coupled
Markov chain `markovChainLaw (laggedCoupledInit νCheck K) KCheck` on `ℝ` (a lazy 2-state chain
absorbed at `0` with geometric decay `1 / 2`) satisfying `IsFaithfulPair`, geometric meeting tails
with `ρ = 1 / 2 < 1`, invariance, and unbiasedness and finite $L^2$ moment for a non-constant
bounded observable `φ : ℝ → ℝ`. -/
theorem exists_glynnRheeEstimator_unbiased_l2_real_witness :
    ∃ (K : Kernel ℝ ℝ) (KCheck : Kernel (ℝ × ℝ) (ℝ × ℝ)) (νCheck : Measure (ℝ × ℝ))
      (ν π : Measure ℝ) (φ : ℝ → ℝ) (_ : IsMarkovKernel K) (_ : IsMarkovKernel KCheck),
      IsProbabilityMeasure νCheck ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure π ∧
      K.Invariant π ∧ IsCoupling νCheck ν ν ∧ (∀ p, IsCoupling (KCheck p) (K p.1) (K p.2)) ∧
      (let P := markovChainLaw (laggedCoupledInit νCheck K) KCheck
       let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1
       let Y : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).2
       IsFaithfulPair X Y P ∧
       (∀ n : ℕ, 1 ≤ n → P.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤
         (1 : ℝ) * (1 / 2 : ℝ) ^ n) ∧
       (∫ ω, glynnRheeEstimator φ 0 X Y ω ∂P = ∫ x, φ x ∂π) ∧
       MemLp (glynnRheeEstimator φ 0 X Y) 2 P) := by
  let p0 : Measure ℝ := Measure.dirac 0
  let p1 : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  have hp1 : IsProbabilityMeasure p1 := ⟨by
    simp only [p1, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let K : Kernel ℝ ℝ := Kernel.piecewise (MeasurableSet.singleton (1 : ℝ))
    (Kernel.const ℝ p1) (Kernel.const ℝ p0)
  have hK_markov : IsMarkovKernel K := inferInstance
  have hK_ne_one : ∀ x : ℝ, x ≠ 1 → K x = p0 := fun x hx ↦ by
    simp [K, Kernel.piecewise_apply, hx, Kernel.const_apply]
  have hK_one : K 1 = p1 := by
    simp [K, Kernel.piecewise_apply, Kernel.const_apply]
  have hdiag_set : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  let Kdiag : Kernel (ℝ × ℝ) (ℝ × ℝ) := (Kernel.copy ℝ ∘ₖ K).comap Prod.fst measurable_fst
  have : IsMarkovKernel (Kernel.copy ℝ ∘ₖ K) := inferInstance
  have hKdiag_markov : IsMarkovKernel Kdiag :=
    Kernel.IsMarkovKernel.comap (Kernel.copy ℝ ∘ₖ K) measurable_fst
  let KCheck : Kernel (ℝ × ℝ) (ℝ × ℝ) := Kernel.piecewise hdiag_set Kdiag (K ∥ₖ K)
  have hKCheck_markov : IsMarkovKernel KCheck := by
    refine ⟨fun p ↦ ⟨?_⟩⟩
    rw [Kernel.piecewise_apply']
    split_ifs
    · exact (hKdiag_markov.isProbabilityMeasure p).measure_univ
    · exact measure_univ
  have hKdiag_eq : ∀ p : ℝ × ℝ, Kdiag p = (K p.1).diagonalCoupling := by
    intro p
    rw [Kernel.comap_apply, Kernel.comp_apply, Kernel.copy, Measure.deterministic_comp_eq_map]
    exact (K p.1).measurePreserving_diagonal.map_eq
  let ν : Measure ℝ := Measure.dirac 1
  let νCheck : Measure (ℝ × ℝ) := ν.diagonalCoupling
  let π : Measure ℝ := Measure.dirac 0
  let φ : ℝ → ℝ := fun x ↦ if x = 1 then 1 else 0
  have hKCheck_coup : ∀ p : ℝ × ℝ, IsCoupling (KCheck p) (K p.1) (K p.2) := by
    intro p
    dsimp only [KCheck]
    rw [Kernel.piecewise_apply]
    split_ifs with hp
    · have hp12 : p.1 = p.2 := hp
      rw [hKdiag_eq p, ← hp12]
      exact (K p.1).isCoupling_diagonalCoupling
    · rw [Kernel.parallelComp_apply]
      exact isCoupling_prod (K p.1) (K p.2)
  refine ⟨K, KCheck, νCheck, ν, π, φ, hK_markov, hKCheck_markov, inferInstance, inferInstance,
    inferInstance, ?_, ν.isCoupling_diagonalCoupling, hKCheck_coup, ?_⟩
  · rw [Kernel.Invariant]
    dsimp only [π]
    rw [Measure.dirac_bind (Kernel.measurable K) 0, hK_ne_one 0 (by norm_num)]
  · dsimp only
    set P := markovChainLaw (laggedCoupledInit νCheck K) KCheck
    let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1
    let Y : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).2
    have hfaith : IsFaithfulPair X Y P := by
      refine isFaithfulPair_markovChainLaw_of_diagonalCoupling (K := K) _ fun u ↦ ?_
      simp [KCheck, Kernel.piecewise_apply, hKdiag_eq (u, u)]
    have hφ_meas : Measurable φ := measurable_const.ite (MeasurableSet.singleton 1) measurable_const
    have hX_meas : ∀ n, Measurable (X n) := fun n ↦ measurable_fst.comp (measurable_pi_apply n)
    have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ measurable_snd.comp (measurable_pi_apply n)
    have hτ_meas : Measurable (coupledMeetingTime X Y) :=
      measurable_coupledMeetingTime hX_meas hY_meas
    let S : Set (ℝ × ℝ) := {(0, 1)} ∪ {p : ℝ × ℝ | p.1 = p.2}
    have hS : MeasurableSet S := (MeasurableSet.singleton _).union hdiag_set
    have hνCheck_dirac : νCheck = Measure.dirac (1, 1) := by
      have hmap : ν.diagonalCoupling = (Measure.dirac (1 : ℝ)).map (fun x ↦ (x, x)) :=
        ν.measurePreserving_diagonal.map_eq.symm
      rw [show νCheck = ν.diagonalCoupling from rfl, hmap]
      exact Measure.map_dirac' (measurable_id'.prodMk measurable_id') (1 : ℝ)
    have hinit_eq : laggedCoupledInit νCheck K = p1.prod (Measure.dirac 1) := by
      rw [laggedCoupledInit_def, hνCheck_dirac]
      exact (Measure.dirac_bind (Kernel.measurable (K ∥ₖ Kernel.id)) (1, 1)).trans (by
        rw [Kernel.parallelComp_apply, Kernel.id_apply, hK_one])
    have hKCheck_01 : KCheck (0, 1) = p0.prod p1 := by
      have hne : (0, 1) ∉ {p : ℝ × ℝ | p.1 = p.2} := by simp
      simp only [KCheck, Kernel.piecewise_apply, hne, ↓reduceIte, Kernel.parallelComp_apply,
        hK_ne_one 0 (by norm_num), hK_one]
    have hp0_prod_p1_01 : (p0.prod p1) {(0, 1)} = 2⁻¹ := by
      have hset : ({(0, 1)} : Set (ℝ × ℝ)) = {(0 : ℝ)} ×ˢ {(1 : ℝ)} := by
        ext p; simp [Prod.ext_iff]
      rw [hset, Measure.prod_prod]
      simp [p0, p1]
    have hp0_prod_p1_Sc : (p0.prod p1) Sᶜ = 0 := by
      have hsub : Sᶜ ⊆ ({(0, 0), (0, 1)} : Set (ℝ × ℝ))ᶜ := by
        intro p hp hmem
        apply hp
        rcases hmem with h00 | h01
        · right
          have hp00 : p = (0, 0) := by simpa using h00
          simp [hp00]
        · left; exact h01
      refine measure_mono_null hsub ?_
      rw [measure_compl (by measurability) (measure_ne_top _ _), measure_univ]
      have h00_01 : ({(0, 0), (0, 1)} : Set (ℝ × ℝ)) = {(0 : ℝ)} ×ˢ {(0 : ℝ), (1 : ℝ)} := by
        ext p; simp [Prod.ext_iff]; tauto
      rw [h00_01, Measure.prod_prod]
      have hp1_pair : p1 {0, 1} = 1 := by
        have hdisj : Disjoint ({0} : Set ℝ) {1} := by simp
        rw [show ({0, 1} : Set ℝ) = {0} ∪ {1} by rfl, measure_union hdisj (by measurability)]
        simp [p1, ENNReal.inv_two_add_inv_two]
      simp [p0, hp1_pair]
    have hKCheck_S_null : ∀ p ∈ S, KCheck p Sᶜ = 0 := by
      intro p hp
      rcases hp with h01 | hdiag
      · rw [Set.mem_singleton_iff] at h01
        rw [h01, hKCheck_01]
        exact hp0_prod_p1_Sc
      · have hmem : p ∈ {q : ℝ × ℝ | q.1 = q.2} := hdiag
        simp only [KCheck, Kernel.piecewise_apply, hmem, ↓reduceIte, hKdiag_eq]
        rw [Measure.diagonalCoupling_apply _ hS.compl]
        refine measure_mono_null (fun x hx ↦ ?_) (measure_empty : (K p.1) ∅ = 0)
        exfalso
        exact hx (Or.inr rfl)
    have hS_null : ∀ n : ℕ, P {ω | ω n ∉ S} = 0 := by
      intro n
      induction n with
      | zero =>
        have hpre : {ω : ℕ → ℝ × ℝ | ω 0 ∉ S} = (fun ω ↦ ω 0) ⁻¹' Sᶜ := rfl
        rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hS.compl,
          markovChainLaw_map_eval_zero, hinit_eq]
        have hsub : Sᶜ ⊆ ({(0, 1), (1, 1)} : Set (ℝ × ℝ))ᶜ := by
          intro p hp hmem
          apply hp
          rcases hmem with h01 | h11
          · left; exact h01
          · right
            have hmem11 : p = (1, 1) := by simpa using h11
            simp [hmem11]
        refine measure_mono_null hsub ?_
        rw [measure_compl (by measurability) (measure_ne_top _ _), measure_univ]
        have hset : ({(0, 1), (1, 1)} : Set (ℝ × ℝ)) = {(0 : ℝ), (1 : ℝ)} ×ˢ {(1 : ℝ)} := by
          ext p; simp [Prod.ext_iff]; tauto
        rw [hset, Measure.prod_prod]
        have hp1_pair : p1 {0, 1} = 1 := by
          have hdisj : Disjoint ({0} : Set ℝ) {1} := by simp
          rw [show ({0, 1} : Set ℝ) = {0} ∪ {1} by rfl, measure_union hdisj (by measurability)]
          simp [p1, ENNReal.inv_two_add_inv_two]
        simp [hp1_pair]
      | succ n ih =>
        let B : Set (ℕ → ℝ × ℝ) := {ω | ω n ∈ S}
        have hBn : MeasurableSet[Filtration.piLE n] B := hS.preimage (Filtration.adapted_piLE n)
        have hB : MeasurableSet B := Filtration.le _ n _ hBn
        have hBc_null : P Bᶜ = 0 := ih
        have hsplit : {ω : ℕ → ℝ × ℝ | ω (n + 1) ∉ S} ⊆
            (B ∩ (fun ω ↦ ω (n + 1)) ⁻¹' Sᶜ) ∪ Bᶜ := by
          intro ω hω
          by_cases hBω : ω ∈ B
          · exact Or.inl ⟨hBω, hω⟩
          · exact Or.inr hBω
        refine measure_mono_null hsplit (measure_union_null ?_ hBc_null)
        rw [Measure.markovChainLaw_inter_preimage_eval_add _ KCheck n 1 hBn hS.compl, pow_one]
        have hzero : EqOn (fun ω : ℕ → ℝ × ℝ ↦ KCheck (ω n) Sᶜ) (fun _ ↦ 0) B :=
          fun ω hω ↦ hKCheck_S_null (ω n) hω
        rw [setLIntegral_congr_fun hB hzero, lintegral_zero]
    have h01_le : ∀ n : ℕ, P {ω | ω n = (0, 1)} ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
        have hpre : {ω : ℕ → ℝ × ℝ | ω 0 = (0, 1)} = (fun ω ↦ ω 0) ⁻¹' {(0, 1)} := rfl
        rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton _),
          markovChainLaw_map_eval_zero, hinit_eq]
        have hset : ({(0, 1)} : Set (ℝ × ℝ)) = {(0 : ℝ)} ×ˢ {(1 : ℝ)} := by
          ext p; simp [Prod.ext_iff]
        rw [hset, Measure.prod_prod]
        simp [p1]
      | succ n ih =>
        let B : Set (ℕ → ℝ × ℝ) := {ω | ω n = (0, 1)}
        let D : Set (ℕ → ℝ × ℝ) := {ω | (ω n).1 = (ω n).2}
        have hBn : MeasurableSet[Filtration.piLE n] B :=
          (MeasurableSet.singleton _).preimage (Filtration.adapted_piLE n)
        have hDn : MeasurableSet[Filtration.piLE n] D :=
          hdiag_set.preimage (Filtration.adapted_piLE n)
        have hD : MeasurableSet D := Filtration.le _ n _ hDn
        have hD_null : P (D ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {(0, 1)}) = 0 := by
          rw [Measure.markovChainLaw_inter_preimage_eval_add _ KCheck n 1 hDn
            (MeasurableSet.singleton _), pow_one]
          have hzero : EqOn (fun ω : ℕ → ℝ × ℝ ↦ KCheck (ω n) {(0, 1)}) (fun _ ↦ 0) D := by
            intro ω hω
            have hmem : ω n ∈ {q : ℝ × ℝ | q.1 = q.2} := hω
            simp only [KCheck, Kernel.piecewise_apply, hmem, ↓reduceIte, hKdiag_eq]
            rw [Measure.diagonalCoupling_apply _ (MeasurableSet.singleton _)]
            have hemp : {x : ℝ | (x, x) ∈ ({(0, 1)} : Set (ℝ × ℝ))} = ∅ := by
              ext x
              simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq, mem_empty_iff_false,
                iff_false, not_and]
              intro hx0 hx1
              norm_num [hx0] at hx1
            rw [hemp, measure_empty]
          rw [setLIntegral_congr_fun hD hzero, lintegral_zero]
        have hcov : {ω : ℕ → ℝ × ℝ | ω (n + 1) = (0, 1)} ⊆
            (B ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {(0, 1)}) ∪
              (D ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {(0, 1)}) ∪ {ω | ω n ∉ S} := by
          intro ω hω
          by_cases hSω : ω n ∈ S
          · rcases hSω with h01 | hdiag
            · left; left; exact ⟨h01, hω⟩
            · left; right; exact ⟨hdiag, hω⟩
          · right; exact hSω
        calc P {ω | ω (n + 1) = (0, 1)}
            ≤ P ((B ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {(0, 1)}) ∪
                  (D ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {(0, 1)}) ∪ {ω | ω n ∉ S}) := measure_mono hcov
          _ ≤ P ((B ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {(0, 1)}) ∪
                  (D ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {(0, 1)})) + P {ω | ω n ∉ S} :=
              measure_union_le _ _
          _ ≤ (P (B ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {(0, 1)}) +
                P (D ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {(0, 1)})) + P {ω | ω n ∉ S} :=
              add_le_add (measure_union_le _ _) le_rfl
          _ = P (B ∩ (fun ω ↦ ω (n + 1)) ⁻¹' {(0, 1)}) := by
              rw [hD_null, hS_null n, add_zero, add_zero]
          _ = ∫⁻ ω in B, KCheck (ω n) {(0, 1)} ∂P := by
              simpa only [pow_one] using
                Measure.markovChainLaw_inter_preimage_eval_add _ KCheck n 1 hBn
                  (MeasurableSet.singleton _)
          _ = ∫⁻ _ in B, (2⁻¹ : ℝ≥0∞) ∂P := by
              refine setLIntegral_congr_fun (Filtration.le _ n _ hBn) fun ω hω ↦ ?_
              rw [show ω n = (0, 1) from hω, hKCheck_01, hp0_prod_p1_01]
          _ = 2⁻¹ * P B := by rw [setLIntegral_const, mul_comm]
          _ ≤ 2⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1 + 1) := by rw [← pow_succ']
    have htail : ∀ n : ℕ, 1 ≤ n → P.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤
        (1 : ℝ) * (1 / 2 : ℝ) ^ n := by
      intro n hn
      have hsub_null :
          P ({ω | (n : ℕ∞) < coupledMeetingTime X Y ω} \ {ω | ω n = (0, 1)}) = 0 := by
        refine measure_mono_null ?_ (hS_null n)
        intro ω ⟨hlt, hne⟩
        have hneq : (ω n).1 ≠ (ω n).2 := fun heq ↦
          not_le.mpr hlt (coupledMeetingTime_le_of_eq hn heq)
        intro hmem
        rcases hmem with h01 | hdiag
        · exact hne h01
        · exact hneq hdiag
      have hP_le : P {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ P {ω | ω n = (0, 1)} := by
        calc P {ω | (n : ℕ∞) < coupledMeetingTime X Y ω}
            ≤ P ({ω | ω n = (0, 1)} ∪
                ({ω | (n : ℕ∞) < coupledMeetingTime X Y ω} \ {ω | ω n = (0, 1)})) :=
              measure_mono fun ω hω ↦ by by_cases h : ω n = (0, 1) <;> simp [h, hω]
          _ ≤ P {ω | ω n = (0, 1)} +
                P ({ω | (n : ℕ∞) < coupledMeetingTime X Y ω} \ {ω | ω n = (0, 1)}) :=
              measure_union_le _ _
          _ = P {ω | ω n = (0, 1)} := by rw [hsub_null, add_zero]
      have hle_enn : P {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
        hP_le.trans (h01_le n)
      have hle_real : P.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        have hto := ENNReal.toReal_mono (by finiteness) hle_enn
        simpa [Measure.real, ENNReal.toReal_pow] using hto
      calc P.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω}
          ≤ (1 / 2 : ℝ) ^ (n + 1) := hle_real
        _ ≤ (1 : ℝ) * (1 / 2 : ℝ) ^ n := by
            rw [one_mul, pow_succ]
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have hφ_bd : ∀ u, |φ u| ≤ (1 : ℝ) := fun u ↦ by dsimp [φ]; split_ifs <;> norm_num
    have hlag : ∀ n : ℕ, 1 ≤ n → ∫ ω, φ (Y n ω) ∂P = ∫ ω, φ (X (n - 1) ω) ∂P := fun n hn ↦
      integral_markovChainLaw_laggedCoupledInit_snd_eq ν.isCoupling_diagonalCoupling hKCheck_coup
        hφ_meas hn
    have hX_prob : ∀ n : ℕ, (K ^ (n + 1) : Kernel ℝ ℝ) ∘ₘ ν =
        (1 - (2⁻¹ : ℝ≥0∞) ^ (n + 1)) • Measure.dirac 0 +
          (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac 1 := by
      intro n
      induction n with
      | zero =>
        rw [pow_one, pow_one, show ν = Measure.dirac (1 : ℝ) from rfl,
          Measure.dirac_bind (Kernel.measurable K) 1, hK_one]
        simp [p1, ENNReal.one_sub_inv_two]
      | succ n ih =>
        rw [add_comm (n + 1) 1, Kernel.pow_add, pow_one, ← Measure.comp_assoc, ih,
          Measure.comp_add, Measure.comp_smul, Measure.comp_smul,
          Measure.dirac_bind (Kernel.measurable K) 0, hK_ne_one 0 (by norm_num),
          Measure.dirac_bind (Kernel.measurable K) 1, hK_one]
        ext s _
        simp only [p0, p1, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_add]
        have hsub : (1 - (2⁻¹ : ℝ≥0∞) ^ (n + 1)) + (2⁻¹ : ℝ≥0∞) ^ (n + 1) * 2⁻¹ =
            1 - (2⁻¹ : ℝ≥0∞) ^ (1 + (n + 1)) := by
          have hpow1 : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          have hpow2 : (2⁻¹ : ℝ≥0∞) ^ (1 + (n + 1)) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          rw [← ENNReal.toReal_eq_toReal_iff'
            (ENNReal.add_ne_top.mpr ⟨ENNReal.sub_ne_top ENNReal.one_ne_top,
              ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (by norm_num)⟩)
            (ENNReal.sub_ne_top ENNReal.one_ne_top),
            ENNReal.toReal_add (ENNReal.sub_ne_top ENNReal.one_ne_top)
              (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (by norm_num)),
            ENNReal.toReal_sub_of_le hpow1 ENNReal.one_ne_top,
            ENNReal.toReal_sub_of_le hpow2 ENNReal.one_ne_top,
            ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_one, ENNReal.toReal_inv,
            ENNReal.toReal_ofNat]
          rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
            pow_add (2⁻¹ : ℝ) 1 (n + 1), pow_add (2⁻¹ : ℝ) n 1, pow_one]
          ring
        have hmul_pow : (2⁻¹ : ℝ≥0∞) ^ (n + 1) * 2⁻¹ = (2⁻¹ : ℝ≥0∞) ^ (1 + (n + 1)) := by
          rw [pow_add (2⁻¹ : ℝ≥0∞) 1 (n + 1), pow_one, mul_comm]
        have hdirac_add :
            (1 - (2⁻¹ : ℝ≥0∞) ^ (n + 1)) * Measure.dirac (0 : ℝ) s +
              ((2⁻¹ : ℝ≥0∞) ^ (n + 1) * (2⁻¹ * Measure.dirac (0 : ℝ) s) +
                (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (2⁻¹ * Measure.dirac (1 : ℝ) s)) =
              ((1 - (2⁻¹ : ℝ≥0∞) ^ (n + 1)) + (2⁻¹ : ℝ≥0∞) ^ (n + 1) * 2⁻¹) *
                Measure.dirac (0 : ℝ) s +
                ((2⁻¹ : ℝ≥0∞) ^ (n + 1) * 2⁻¹) * Measure.dirac (1 : ℝ) s := by
          ring
        rw [hdirac_add, hsub, hmul_pow]
    have hlim : Tendsto (fun n ↦ ∫ ω, φ (X n ω) ∂P) atTop (𝓝 (∫ x, φ x ∂π)) := by
      have hmap : ∀ n : ℕ, P.map (X n) = (K ^ (n + 1) : Kernel ℝ ℝ) ∘ₘ ν := fun n ↦
        markovChainLaw_laggedCoupledInit_map_fst ν.isCoupling_diagonalCoupling hKCheck_coup n
      have hint_eq : ∀ n : ℕ, ∫ ω, φ (X n ω) ∂P = ((1 / 2 : ℝ) ^ (n + 1)) := by
        intro n
        rw [← integral_map (hX_meas n).aemeasurable hφ_meas.aestronglyMeasurable, hmap n,
          hX_prob n]
        have h0_int : Integrable φ ((1 - (2⁻¹ : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (0 : ℝ)) :=
          (integrable_dirac (by simp [φ] : ‖φ 0‖ₑ < ∞)).smul_measure
            (ENNReal.sub_ne_top ENNReal.one_ne_top)
        have h1_int : Integrable φ ((2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac (1 : ℝ)) :=
          (integrable_dirac (by simp [φ] : ‖φ 1‖ₑ < ∞)).smul_measure
            (ENNReal.pow_ne_top (by norm_num))
        rw [integral_add_measure h0_int h1_int, integral_smul_measure, integral_smul_measure,
          integral_dirac, integral_dirac]
        have h0 : φ 0 = 0 := by simp [φ]
        have h1 : φ 1 = 1 := by simp [φ]
        simp [h0, h1, ENNReal.toReal_pow]
      have hπ_int : ∫ x, φ x ∂π = 0 := by simp [π, φ]
      rw [hπ_int]
      simp_rw [hint_eq]
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
      refine ht.congr fun n ↦ ?_
      simp [Nat.add_comm n 1]
    refine ⟨hfaith, htail,
      integral_glynnRheeEstimator_eq 0 (fun n ↦ (hφ_meas.comp (hX_meas n)).aestronglyMeasurable)
        (fun n ↦ (hφ_meas.comp (hY_meas n)).aestronglyMeasurable) hτ_meas hfaith hφ_bd
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) htail hlag hlim,
      memLp_glynnRheeEstimator 0 (fun n ↦ (hφ_meas.comp (hX_meas n)).aestronglyMeasurable)
        (fun n ↦ (hφ_meas.comp (hY_meas n)).aestronglyMeasurable) hτ_meas hfaith hφ_bd
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) htail⟩

/-- **Sharpness of faithfulness on `ℝ`**: without `IsFaithfulPair`, even with
`coupledMeetingTime = 1` almost surely, geometric meeting tails, and the lagged expectation
identity, `glynnRheeEstimator` can fail to be unbiased. -/
theorem exists_not_unbiased_glynnRheeEstimator_without_faithful_real :
    ∃ (μ : Measure Unit) (X Y : ℕ → Unit → ℝ) (φ : ℝ → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ n : ℕ, 1 ≤ n → μ.real {ω | (n : ℕ∞) < coupledMeetingTime X Y ω} ≤ (1 / 2 : ℝ) ^ n) ∧
      (∀ n : ℕ, 1 ≤ n → ∫ ω, φ (Y n ω) ∂μ = ∫ ω, φ (X (n - 1) ω) ∂μ) ∧
      (Tendsto (fun n ↦ ∫ ω, φ (X n ω) ∂μ) atTop (𝓝 (1 : ℝ))) ∧
      (∫ ω, glynnRheeEstimator φ 0 X Y ω ∂μ ≠ (1 : ℝ)) := by
  refine ⟨Measure.dirac (), fun n _ ↦ if n ≤ 1 then 0 else 1, fun n _ ↦ if n ≤ 2 then 0 else 1,
    id, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hle : coupledMeetingTime (fun n _ ↦ if n ≤ 1 then (0 : ℝ) else 1)
        (fun n _ ↦ if n ≤ 2 then (0 : ℝ) else 1) () ≤ 1 :=
      coupledMeetingTime_le_of_eq (n := 1) le_rfl (by simp)
    have hemp : {ω : Unit | (n : ℕ∞) < coupledMeetingTime
        (fun n _ ↦ if n ≤ 1 then (0 : ℝ) else 1)
        (fun n _ ↦ if n ≤ 2 then (0 : ℝ) else 1) ω} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hle.trans (by exact_mod_cast hn)
    rw [hemp]
    simp only [measureReal_empty]
    positivity
  · intro n hn
    simp only [integral_dirac, id_eq]
    by_cases h1 : n ≤ 2
    · have h2 : n - 1 ≤ 1 := by omega
      simp [h1, h2]
    · have h2 : ¬ n - 1 ≤ 1 := by omega
      simp [h1, h2]
  · refine tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ ?_
    simp only [integral_dirac, id_eq]
    have hnot : ¬ n ≤ 1 := by omega
    simp [hnot]
  · have hτ : coupledMeetingTime (fun n _ ↦ if n ≤ 1 then (0 : ℝ) else 1)
        (fun n _ ↦ if n ≤ 2 then (0 : ℝ) else 1) () = 1 :=
      le_antisymm (coupledMeetingTime_le_of_eq (n := 1) le_rfl (by simp))
        (one_le_coupledMeetingTime _ _ ())
    have hest : glynnRheeEstimator id 0 (fun n _ ↦ if n ≤ 1 then (0 : ℝ) else 1)
        (fun n _ ↦ if n ≤ 2 then (0 : ℝ) else 1) () = 0 := by
      rw [glynnRheeEstimator_of_coupledMeetingTime_le (hτ.le.trans (by norm_num))]
      simp
    simp [hest]

end Witnesses

end ProbabilityTheory
