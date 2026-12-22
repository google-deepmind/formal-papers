module

public import PaperLib.Probability.Martingale.ContinuousDoobLp
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Process.AttainedMinimum
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Grid
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Continuous-Time Burkholder–Davis–Gundy Maximal Inequalities (`p ≥ 2`)

This module establishes the continuous-time Burkholder–Davis–Gundy `L^p` upper bound (`2 ≤ p`) for
Brownian Itô stochastic integrals on raw filtrations (without right-continuity or null-completion
hypotheses), building on the continuous-time Doob `L^p` maximal inequality in
`PaperLib.Probability.Martingale.ContinuousDoobLp`:
1. **Explicit closed-form BDG constant** (`ProbabilityTheory.brownianBdgConst p =
   (p / (p - 1)) ^ (p ^ 2 / 2) * (p * (p - 1) / 2) ^ (p / 2)`, specializing to `4` at `p = 2`).
2. **Continuous-time BDG `L^p` upper bound** (`2 ≤ p`) for `IsFilteredPreBrownianReal.itoIntegral`
   (`TauCeti.Probability.IsFilteredPreBrownianReal.memLp_sSup_abs_itoIntegral_ofReal`,
   `TauCeti.Probability.IsFilteredPreBrownianReal.integral_rpow_sSup_abs_itoIntegral_le`) and its
   time-integral Hölder corollary
   (`TauCeti.Probability.IsFilteredPreBrownianReal`
     `.integral_rpow_sSup_abs_itoIntegral_le_integral_time`).
3. **Domain-authentic Wiener witness**
   (`ProbabilityTheory.exists_isBrownianItoIntegral_rpow_sSup_le`) verifying the `L^p` BDG bound on
   a nontrivial Wiener probability space.

## Main declarations

* `ProbabilityTheory.brownianBdgConst`, `ProbabilityTheory.brownianBdgConst_def`,
  `ProbabilityTheory.brownianBdgConst_pos`, `ProbabilityTheory.brownianBdgConst_two`
* `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_sSup_abs_itoIntegral_ofReal`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_rpow_sSup_abs_itoIntegral_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal`
    `.integral_rpow_sSup_abs_itoIntegral_le_integral_time`
* `ProbabilityTheory.exists_isBrownianItoIntegral_rpow_sSup_le`

## References

* Michael B. Giles, *Strong convergence of path sensitivities*, arXiv:2411.15930 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Dyadic grid and `L^p` norm helpers -/

section DyadicHelpers

private noncomputable def dyadicTimeLp (T : ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  ((min j (2 ^ k) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ k

private lemma dyadicTimeLp_le (T : ℝ≥0) (k j : ℕ) : dyadicTimeLp T k j ≤ T := by
  dsimp [dyadicTimeLp]; rw [div_le_iff₀ (by positivity)]
  simpa [mul_comm] using mul_le_mul_right
    (by exact_mod_cast min_le_right j (2 ^ k) : ((min j (2 ^ k) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ k) T

private lemma sSup_image_Icc_eq_iSup_dyadic {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    sSup (f '' Set.Icc 0 T) =
      ⨆ k : ℕ, partialSups (fun j ↦ f (dyadicTimeLp T k j)) (2 ^ k) := by
  have hbdd : BddAbove (f '' Icc 0 T) := (isCompact_Icc.image hf).bddAbove
  have hle (k j : ℕ) : f (dyadicTimeLp T k j) ≤ sSup (f '' Icc 0 T) :=
    le_csSup hbdd ⟨dyadicTimeLp T k j, ⟨zero_le, dyadicTimeLp_le T k j⟩, rfl⟩
  have hbdd_k : BddAbove
      (range fun k : ℕ ↦ partialSups (fun j ↦ f (dyadicTimeLp T k j)) (2 ^ k)) :=
    ⟨sSup (f '' Icc 0 T), by
      rintro _ ⟨k, rfl⟩; dsimp only; rw [partialSups_apply]; exact sup'_le _ _ fun j _ ↦ hle k j⟩
  apply le_antisymm
  · refine csSup_le ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let toNN : Set.Icc (0 : ℝ) T → ℝ≥0 := fun x ↦ ⟨x.val, x.property.1⟩
    have htoNN_cont : Continuous toNN := Continuous.nnRealMk continuous_subtypeVal _
    let t_real : Set.Icc (0 : ℝ) T := ⟨(t : ℝ), ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩⟩
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
      ((hf.comp htoNN_cont).continuousAt (x := t_real)) ε hε
    obtain ⟨x, hdist, hx_mem⟩ :=
      Metric.dense_iff.mp (dense_iUnion_range_dyadicPoint T.coe_nonneg) t_real δ hδ
    obtain ⟨k, j, rfl⟩ := Set.mem_iUnion.mp hx_mem
    have hx_eq : toNN (dyadicPoint T.coe_nonneg k j) = dyadicTimeLp T k j := by
      ext; dsimp [toNN, dyadicTimeLp]; rw [min_eq_left (Nat.le_of_lt_succ j.isLt)]; push_cast
      simp [coe_dyadicPoint, dyadicNode_def, mul_div_assoc]; rfl
    have hlt : |f (dyadicTimeLp T k j) - f t| < ε := by
      have h1 := hclose (Metric.mem_ball.mp hdist)
      rw [Real.dist_eq, Function.comp_apply, Function.comp_apply, hx_eq] at h1
      convert h1 using 3; rfl
    have hfj : f (dyadicTimeLp T k j) ≤
        ⨆ m : ℕ, partialSups (fun i ↦ f (dyadicTimeLp T m i)) (2 ^ m) :=
      le_trans (by
        rw [partialSups_apply]
        exact Finset.le_sup' (f := fun i ↦ f (dyadicTimeLp T k i))
          (Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.isLt))) (le_ciSup hbdd_k k)
    linarith [(abs_lt.mp hlt).1]
  · exact ciSup_le fun k ↦ by rw [partialSups_apply]; exact sup'_le _ _ fun j _ ↦ hle k j

private lemma partialSups_meas_of_meas {Ω : Type*} [MeasurableSpace Ω]
    {g : ℕ → Ω → ℝ} (hg_meas : ∀ j, StronglyMeasurable (g j)) (m : ℕ) :
    StronglyMeasurable (partialSups g m) := by
  rw [partialSups_apply]
  exact sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦ hg_meas j

private lemma memLp_mk_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_meas : AEStronglyMeasurable f μ)
    (hf_lt : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ < ⊤) : MemLp f (ENNReal.ofReal p) μ := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf_meas, ENNReal.toReal_ofReal hp.le]
  exact hf_lt

private lemma eLpNorm_ofReal_rpow_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫ ω, f ω ^ p ∂μ = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint : Integrable (fun ω ↦ f ω ^ p) μ :=
    (hf.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (hf_nn.mono fun ω hω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg hω])
  have h2 : ∫⁻ ω, ‖f ω‖ₑ ^ (ENNReal.ofReal p).toReal ∂μ = ENNReal.ofReal (∫ ω, f ω ^ p ∂μ) := by
    rw [ENNReal.toReal_ofReal hp.le,
      ofReal_integral_eq_lintegral_ofReal hint (hf_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)]
    refine lintegral_congr_ae (hf_nn.mono fun ω hω ↦ ?_)
    dsimp only; rw [Real.eNorm_eq_ofReal hω, ENNReal.ofReal_rpow_of_nonneg hω hp.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    h2, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (hf_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)),
    ENNReal.toReal_ofReal hp.le, ← Real.rpow_mul (integral_nonneg_of_ae
      (hf_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)), one_div_mul_cancel hp.ne', Real.rpow_one]

end DyadicHelpers

/-! ### 2. Continuous-time Burkholder–Davis–Gundy upper bound (`p ≥ 2`) -/

section BrownianBdg

namespace ProbabilityTheory

/-- Explicit closed-form Burkholder–Davis–Gundy `L^p` upper constant (`p ≥ 2`) for continuous-time
Brownian Itô stochastic integrals:
$$C_p = \left(\frac{p}{p - 1}\right)^{p^2 / 2} \left(\frac{p(p - 1)}{2}\right)^{p / 2},$$
which reduces to Doob's sharp `L²` constant `4` at `p = 2`. -/
def brownianBdgConst (p : ℝ) : ℝ :=
  (p / (p - 1)) ^ (p ^ 2 / 2) * (p * (p - 1) / 2) ^ (p / 2)

/-- Definitional unfolding lemma for `ProbabilityTheory.brownianBdgConst`. -/
lemma brownianBdgConst_def (p : ℝ) :
    brownianBdgConst p = (p / (p - 1)) ^ (p ^ 2 / 2) * (p * (p - 1) / 2) ^ (p / 2) := rfl

/-- Positivity of `ProbabilityTheory.brownianBdgConst p` for `1 < p`. -/
theorem brownianBdgConst_pos {p : ℝ} (hp : 1 < p) : 0 < brownianBdgConst p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  unfold brownianBdgConst
  positivity

/-- At `p = 2`, `brownianBdgConst 2 = 4`. -/
@[simp] theorem brownianBdgConst_two : brownianBdgConst 2 = 4 := by
  unfold brownianBdgConst
  norm_num

end ProbabilityTheory

section SmoothTruncatedPower

private noncomputable def bdgCutoffKernel (p ε R x : ℝ) : ℝ :=
  (p * (p - 1) * x ^ 2 + p * ε) * (x ^ 2 + ε) ^ (p / 2 - 2) *
    max 0 (min 1 (R + 1 - |x|))

private noncomputable def bdgTruncDeriv (p ε R x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, bdgCutoffKernel p ε R y

private noncomputable def bdgTruncFunc (p ε R x : ℝ) : ℝ :=
  ε ^ (p / 2) + ∫ y in (0 : ℝ)..x, bdgTruncDeriv p ε R y

private lemma continuous_bdgCutoffKernel {p ε R : ℝ} (hε : 0 < ε) :
    Continuous (bdgCutoffKernel p ε R) := by
  unfold bdgCutoffKernel
  have hpos : ∀ x : ℝ, x ^ 2 + ε ≠ 0 := fun x ↦ by positivity
  refine (((continuous_const.mul (continuous_pow 2)).add continuous_const).mul
    (((continuous_pow 2).add continuous_const).rpow_const fun x ↦ Or.inl (hpos x))).mul ?_
  exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

private lemma bdgCutoffKernel_nonneg {p ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (x : ℝ) :
    0 ≤ bdgCutoffKernel p ε R x := by
  unfold bdgCutoffKernel
  have hp0 : 0 ≤ p := (zero_le_two : (0 : ℝ) ≤ 2).trans hp
  have hp1 : 0 ≤ p - 1 := by linarith
  have h1 : 0 ≤ p * (p - 1) * x ^ 2 + p * ε := by positivity
  have h2 : 0 ≤ (x ^ 2 + ε) ^ (p / 2 - 2) := Real.rpow_nonneg (by positivity) _
  exact mul_nonneg (mul_nonneg h1 h2) (le_max_left 0 _)

private lemma bdgCutoffKernel_le {p ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (x : ℝ) :
    bdgCutoffKernel p ε R x ≤ p * (p - 1) * (x ^ 2 + ε) ^ (p / 2 - 1) := by
  unfold bdgCutoffKernel
  have hp0 : 0 ≤ p := (zero_le_two : (0 : ℝ) ≤ 2).trans hp
  have hp1 : 0 ≤ p - 1 := by linarith
  have hbase_pos : 0 < x ^ 2 + ε := by positivity
  have hcut_le : max 0 (min 1 (R + 1 - |x|)) ≤ 1 :=
    max_le zero_le_one (min_le_left 1 _)
  have h1 : (p * (p - 1) * x ^ 2 + p * ε) * (x ^ 2 + ε) ^ (p / 2 - 2) *
      max 0 (min 1 (R + 1 - |x|)) ≤
      (p * (p - 1) * x ^ 2 + p * ε) * (x ^ 2 + ε) ^ (p / 2 - 2) :=
    mul_le_of_le_one_right
      (mul_nonneg (by positivity) (Real.rpow_nonneg hbase_pos.le _)) hcut_le
  have h2 : p * (p - 1) * x ^ 2 + p * ε ≤ p * (p - 1) * (x ^ 2 + ε) := by
    have hp_le : p ≤ p * (p - 1) := by nlinarith
    nlinarith
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hbase_pos.le _)).trans_eq ?_)
  calc p * (p - 1) * (x ^ 2 + ε) * (x ^ 2 + ε) ^ (p / 2 - 2)
      = p * (p - 1) * ((x ^ 2 + ε) ^ (1 : ℝ) * (x ^ 2 + ε) ^ (p / 2 - 2)) := by
          rw [Real.rpow_one]; ring
    _ = p * (p - 1) * (x ^ 2 + ε) ^ (p / 2 - 1) := by
          rw [← Real.rpow_add hbase_pos, show (1 : ℝ) + (p / 2 - 2) = p / 2 - 1 by ring]

private lemma bdgCutoffKernel_eq_of_abs_le {p ε R x : ℝ} (hx : |x| ≤ R) :
    bdgCutoffKernel p ε R x = (p * (p - 1) * x ^ 2 + p * ε) * (x ^ 2 + ε) ^ (p / 2 - 2) := by
  unfold bdgCutoffKernel
  have hmin : min 1 (R + 1 - |x|) = 1 := min_eq_left (by linarith)
  rw [hmin, max_eq_right zero_le_one, mul_one]

private lemma bdgCutoffKernel_eq_zero_of_le_abs {p ε R x : ℝ} (hx : R + 1 ≤ |x|) :
    bdgCutoffKernel p ε R x = 0 := by
  unfold bdgCutoffKernel
  have hmin : min 1 (R + 1 - |x|) ≤ 0 := (min_le_right 1 _).trans (by linarith)
  rw [max_eq_left hmin, mul_zero]

private lemma hasDerivAt_bdgTruncDeriv {p ε R : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (bdgTruncDeriv p ε R) (bdgCutoffKernel p ε R x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_bdgCutoffKernel hε).intervalIntegrable 0 x)
    ((continuous_bdgCutoffKernel hε).stronglyMeasurableAtFilter _ _)
    (continuous_bdgCutoffKernel hε).continuousAt

private lemma hasDerivAt_bdgTruncFunc {p ε R : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (bdgTruncFunc p ε R) (bdgTruncDeriv p ε R x) x := by
  have hcont : Continuous (bdgTruncDeriv p ε R) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_bdgTruncDeriv hε z).continuousAt
  unfold bdgTruncFunc
  exact (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add (ε ^ (p / 2))

private lemma deriv_bdgTruncFunc_eq {p ε R : ℝ} (hε : 0 < ε) :
    deriv (bdgTruncFunc p ε R) = bdgTruncDeriv p ε R :=
  funext fun x ↦ (hasDerivAt_bdgTruncFunc hε x).deriv

private lemma contDiff_bdgTruncFunc {p ε R : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (bdgTruncFunc p ε R) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_bdgTruncFunc hε x).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
  rw [deriv_bdgTruncFunc_eq hε]
  exact contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_bdgTruncDeriv hε x).differentiableAt, by
    have hderiv_eq : deriv (bdgTruncDeriv p ε R) = bdgCutoffKernel p ε R :=
      funext fun x ↦ (hasDerivAt_bdgTruncDeriv hε x).deriv
    rw [hderiv_eq]
    exact continuous_bdgCutoffKernel hε⟩

private lemma deriv_deriv_bdgTruncFunc_eq {p ε R : ℝ} (hε : 0 < ε) :
    deriv (deriv (bdgTruncFunc p ε R)) = bdgCutoffKernel p ε R := by
  rw [deriv_bdgTruncFunc_eq hε]
  exact funext fun x ↦ (hasDerivAt_bdgTruncDeriv hε x).deriv

private lemma hasDerivAt_power_first {p ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y ^ 2 + ε) ^ (p / 2))
      (p * x * (x ^ 2 + ε) ^ (p / 2 - 1)) x := by
  have hbase : HasDerivAt (fun y : ℝ ↦ y ^ 2 + ε) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const ε)
  have hpow : HasDerivAt (fun y : ℝ ↦ (y ^ 2 + ε) ^ (p / 2))
      ((2 * x) * (p / 2) * (x ^ 2 + ε) ^ (p / 2 - 1)) x :=
    hbase.rpow_const (Or.inl (by positivity : x ^ 2 + ε ≠ 0))
  refine hpow.congr_deriv ?_
  ring

private lemma hasDerivAt_power_second {p ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ p * y * (y ^ 2 + ε) ^ (p / 2 - 1))
      ((p * (p - 1) * x ^ 2 + p * ε) * (x ^ 2 + ε) ^ (p / 2 - 2)) x := by
  have hbase_pos : 0 < x ^ 2 + ε := by positivity
  have hbase : HasDerivAt (fun y : ℝ ↦ y ^ 2 + ε) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const ε)
  have hpow : HasDerivAt (fun y : ℝ ↦ (y ^ 2 + ε) ^ (p / 2 - 1))
      ((2 * x) * (p / 2 - 1) * (x ^ 2 + ε) ^ (p / 2 - 1 - 1)) x :=
    hbase.rpow_const (Or.inl hbase_pos.ne')
  have hmul := ((hasDerivAt_id x).const_mul p).mul hpow
  refine hmul.congr_deriv ?_
  simp only [id_eq, mul_one]
  have hrpow_split : (x ^ 2 + ε) ^ (p / 2 - 1) = (x ^ 2 + ε) * (x ^ 2 + ε) ^ (p / 2 - 2) := by
    conv_lhs =>
      rw [show p / 2 - 1 = 1 + (p / 2 - 2) by ring, Real.rpow_add hbase_pos, Real.rpow_one]
  calc p * (x ^ 2 + ε) ^ (p / 2 - 1) +
        p * x * ((2 * x) * (p / 2 - 1) * (x ^ 2 + ε) ^ (p / 2 - 1 - 1))
      = p * ((x ^ 2 + ε) * (x ^ 2 + ε) ^ (p / 2 - 2)) +
          p * (p - 2) * x ^ 2 * (x ^ 2 + ε) ^ (p / 2 - 2) := by
        rw [hrpow_split, show p / 2 - 1 - 1 = p / 2 - 2 by ring]; ring
    _ = (p * (p - 1) * x ^ 2 + p * ε) * (x ^ 2 + ε) ^ (p / 2 - 2) := by ring

private lemma bdgTruncFunc_eq_power_of_abs_le {p ε R x : ℝ} (hε : 0 < ε) (hx : |x| ≤ R) :
    bdgTruncFunc p ε R x = (x ^ 2 + ε) ^ (p / 2) := by
  have hd_eq : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      bdgTruncDeriv p ε R y = p * y * (y ^ 2 + ε) ^ (p / 2 - 1) := by
    intro y hy
    have hy_abs : |y| ≤ R := by
      have hx_bounds := abs_le.mp hx
      rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    unfold bdgTruncDeriv
    have hcongr : Set.EqOn (bdgCutoffKernel p ε R)
        (fun z ↦ (p * (p - 1) * z ^ 2 + p * ε) * (z ^ 2 + ε) ^ (p / 2 - 2)) (Set.uIcc 0 y) := by
      intro z hz
      have hz_abs : |z| ≤ R := by
        have hy_bounds := abs_le.mp hy_abs
        rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact bdgCutoffKernel_eq_of_abs_le hz_abs
    have hcont2 : Continuous (fun z : ℝ ↦
        (p * (p - 1) * z ^ 2 + p * ε) * (z ^ 2 + ε) ^ (p / 2 - 2)) :=
      ((continuous_const.mul (continuous_pow 2)).add continuous_const).mul
        (((continuous_pow 2).add continuous_const).rpow_const fun z ↦
          Or.inl (by positivity : z ^ 2 + ε ≠ 0))
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ ↦ hasDerivAt_power_second hε z) (hcont2.intervalIntegrable 0 y)]
    simp
  have hcont1 : Continuous (fun y : ℝ ↦ p * y * (y ^ 2 + ε) ^ (p / 2 - 1)) :=
    (continuous_const.mul continuous_id).mul
      (((continuous_pow 2).add continuous_const).rpow_const fun y ↦
        Or.inl (by positivity : y ^ 2 + ε ≠ 0))
  unfold bdgTruncFunc
  rw [intervalIntegral.integral_congr hd_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hasDerivAt_power_first hε y) (hcont1.intervalIntegrable 0 x)]
  simp

private lemma abs_bdgTruncDeriv_le {p ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (_hR : 0 ≤ R) (x : ℝ) :
    |bdgTruncDeriv p ε R x| ≤ ∫ y in (0 : ℝ)..(R + 1), bdgCutoffKernel p ε R y := by
  unfold bdgTruncDeriv
  have hcont := continuous_bdgCutoffKernel (p := p) (R := R) hε
  have hnn := bdgCutoffKernel_nonneg (R := R) hp hε
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hx fun y _ ↦ hnn y)]
    rcases le_total x (R + 1) with hle | hgt
    · exact intervalIntegral.integral_mono_interval le_rfl hx hle (.of_forall hnn)
        (hcont.intervalIntegrable 0 (R + 1))
    · have hzero : ∫ y in (R + 1)..x, bdgCutoffKernel p ε R y = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun y hy ↦ by
          rw [Set.uIcc_of_le (show R + 1 ≤ x by linarith)] at hy
          exact bdgCutoffKernel_eq_zero_of_le_abs (R := R) (hy.1.trans (le_abs_self y)),
          intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (R + 1)) (hcont.intervalIntegrable (R + 1) x),
        hzero, add_zero]
  · have hneg_even : ∀ y : ℝ, bdgCutoffKernel p ε R (-y) = bdgCutoffKernel p ε R y := fun y ↦ by
      simp [bdgCutoffKernel]
    have heq_pos : ∫ y in x..0, bdgCutoffKernel p ε R y =
        ∫ y in (0 : ℝ)..(-x), bdgCutoffKernel p ε R y := by
      have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := -x)
        (f := bdgCutoffKernel p ε R)
      simp only [neg_neg, neg_zero, hneg_even] at hcomp
      exact hcomp.symm
    rw [intervalIntegral.integral_symm, abs_neg, heq_pos,
      abs_of_nonneg (intervalIntegral.integral_nonneg (neg_nonneg.mpr hx) fun y _ ↦ hnn y)]
    rcases le_total (-x) (R + 1) with hle | hgt
    · exact intervalIntegral.integral_mono_interval le_rfl (neg_nonneg.mpr hx) hle (.of_forall hnn)
        (hcont.intervalIntegrable 0 (R + 1))
    · have hzero : ∫ y in (R + 1)..(-x), bdgCutoffKernel p ε R y = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun y hy ↦ by
          rw [Set.uIcc_of_le (show R + 1 ≤ -x by linarith)] at hy
          exact bdgCutoffKernel_eq_zero_of_le_abs (R := R) (hy.1.trans (le_abs_self y)),
          intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (R + 1)) (hcont.intervalIntegrable (R + 1) (-x)),
        hzero, add_zero]

private lemma bdgTruncFunc_le_linear {p ε R : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hR : 0 ≤ R) (x : ℝ) :
    bdgTruncFunc p ε R x ≤
      ε ^ (p / 2) + (∫ y in (0 : ℝ)..(R + 1), bdgCutoffKernel p ε R y) * |x| := by
  unfold bdgTruncFunc
  let C : ℝ := ∫ y in (0 : ℝ)..(R + 1), bdgCutoffKernel p ε R y
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg (by linarith) fun y _ ↦
    bdgCutoffKernel_nonneg hp hε y
  have hbound : ∀ y ∈ Set.uIoc (0 : ℝ) x, ‖bdgTruncDeriv p ε R y‖ ≤ C := fun y _ ↦ by
    rw [Real.norm_eq_abs]; exact abs_bdgTruncDeriv_le hp hε hR y
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, Real.norm_eq_abs] at hint
  gcongr
  exact (le_abs_self _).trans hint

private lemma bdgTruncFunc_nonneg_and_mono {p ε R₁ R₂ : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hR : R₁ ≤ R₂) (x : ℝ) :
    0 ≤ bdgTruncFunc p ε R₁ x ∧ bdgTruncFunc p ε R₁ x ≤ bdgTruncFunc p ε R₂ x := by
  have hker_mono : ∀ y : ℝ, bdgCutoffKernel p ε R₁ y ≤ bdgCutoffKernel p ε R₂ y := fun y ↦ by
    unfold bdgCutoffKernel
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by
      have hp0 : 0 ≤ p := (zero_le_two : (0 : ℝ) ≤ 2).trans hp
      have hp1 : 0 ≤ p - 1 := by linarith
      positivity) (Real.rpow_nonneg (by positivity) _))
    exact max_le_max_left 0 (min_le_min_left 1 (by linarith))
  have hd_nn_and_mono : ∀ z : ℝ, 0 ≤ z →
      0 ≤ bdgTruncDeriv p ε R₁ z ∧ bdgTruncDeriv p ε R₁ z ≤ bdgTruncDeriv p ε R₂ z := by
    intro z hz
    unfold bdgTruncDeriv
    refine ⟨intervalIntegral.integral_nonneg hz fun y _ ↦ bdgCutoffKernel_nonneg hp hε y, ?_⟩
    exact intervalIntegral.integral_mono_on hz
      ((continuous_bdgCutoffKernel hε).intervalIntegrable 0 z)
      ((continuous_bdgCutoffKernel hε).intervalIntegrable 0 z) fun y _ ↦ hker_mono y
  have hfunc_even : ∀ R z : ℝ, bdgTruncFunc p ε R (-z) = bdgTruncFunc p ε R z := by
    intro R z
    unfold bdgTruncFunc
    have hd_ev : ∀ y : ℝ, bdgTruncDeriv p ε R (-y) = -bdgTruncDeriv p ε R y := fun y ↦ by
      unfold bdgTruncDeriv
      have hker_even : ∀ u : ℝ, bdgCutoffKernel p ε R (-u) = bdgCutoffKernel p ε R u := fun u ↦ by
        simp [bdgCutoffKernel]
      have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := y)
        (f := bdgCutoffKernel p ε R)
      simp only [neg_zero, hker_even] at hcomp
      rw [intervalIntegral.integral_symm, ← hcomp]
    have hcomp2 := intervalIntegral.integral_comp_neg (a := 0) (b := z)
      (f := bdgTruncDeriv p ε R)
    simp only [neg_zero, hd_ev, intervalIntegral.integral_neg] at hcomp2
    rw [intervalIntegral.integral_symm, ← hcomp2, neg_neg]
  suffices hpos : ∀ z : ℝ, 0 ≤ z →
      0 ≤ bdgTruncFunc p ε R₁ z ∧ bdgTruncFunc p ε R₁ z ≤ bdgTruncFunc p ε R₂ z by
    rcases le_total 0 x with hx | hx
    · exact hpos x hx
    · rw [← hfunc_even R₁ x, ← hfunc_even R₂ x]
      exact hpos (-x) (neg_nonneg.mpr hx)
  intro z hz
  unfold bdgTruncFunc
  have hd_cont1 : Continuous (bdgTruncDeriv p ε R₁) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_bdgTruncDeriv hε y).continuousAt
  have hd_cont2 : Continuous (bdgTruncDeriv p ε R₂) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_bdgTruncDeriv hε y).continuousAt
  refine ⟨add_nonneg (Real.rpow_nonneg hε.le _)
    (intervalIntegral.integral_nonneg hz fun y hy ↦ (hd_nn_and_mono y hy.1).1), ?_⟩
  gcongr
  exact intervalIntegral.integral_mono_on hz
    (hd_cont1.intervalIntegrable 0 z) (hd_cont2.intervalIntegrable 0 z)
    fun y hy ↦ (hd_nn_and_mono y hy.1).2

private lemma tendsto_bdgTruncFunc_atTop {p ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ bdgTruncFunc p ε (n : ℝ) x) atTop (𝓝 ((x ^ 2 + ε) ^ (p / 2))) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (bdgTruncFunc_eq_power_of_abs_le hε (hN.trans (Nat.cast_le.mpr hn))).symm

end SmoothTruncatedPower

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section BdgProof

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ}

private lemma isItoProcess_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    IsItoProcess ℱ W P (hW.itoIntegral H) 0 H := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW, hc, hW.isStronglyPredictable_itoIntegral hc hH,
    hW.ae_continuous_itoIntegral hc hH, stronglyMeasurable_const,
    .of_forall fun _ _ ↦ integrableOn_zero, hH.locallyBrownianIntegrable, ?_⟩
  filter_upwards [hW.itoIntegral_zero_ae_eq hc hH,
    hW.localItoIntegral_eq_itoIntegral_indist hc hH] with ω h0 hloc t
  simp [h0, hloc t]

private lemma brownianIntegrable_of_bdd_mul {g : ℝ → ℝ} (hg_cont : Continuous g)
    {C : ℝ} (hC : 0 ≤ C) (hg_bdd : ∀ x, |g x| ≤ C)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X)
    (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun t ω ↦ g (X t ω) * H t ω) := by
  have hp : IsStronglyPredictable ℱ (fun t ω ↦ g (X t ω) * H t ω) :=
    (hg_cont.comp_stronglyMeasurable hX).mul hH.isStronglyPredictable
  refine ⟨hp, fun T ↦ ((hH.memLp T).const_mul C).mono
    (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  dsimp only [Function.uncurry, Pi.smul_apply, smul_eq_mul]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hg_bdd _) (abs_nonneg _)

private lemma integral_itoIntegral_eq_zero' (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    ∫ ω, hW.itoIntegral H T ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmart := hW.martingale_itoIntegral hc hH
  have h0 := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [setIntegral_univ] at h0
  rw [← h0, integral_congr_ae (hW.itoIntegral_zero_ae_eq hc hH)]
  simp

private lemma aestronglyMeasurable_itoQuadraticVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) P :=
  ((hH.memLp_timeMeasure T).integrable_sq.integral_prod_right.aestronglyMeasurable).congr
    (.of_forall fun ω ↦ by dsimp only [Function.uncurry]; rw [timeMeasure_def, nnvolume_def])

private lemma ae_nonneg_sSup_abs_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    0 ≤ᵐ[P] fun ω ↦ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T) :=
  (hW.ae_continuous_itoIntegral hc hH).mono fun ω hω ↦
    (abs_nonneg (hW.itoIntegral H 0 ω)).trans
      (le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)

private lemma integral_rpow_add_eps_le_of_memLp
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    (hQ_int : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2)) P)
    (hM_lp : MemLp (fun ω ↦ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal p) P)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ω ↦ (hW.itoIntegral H T ω ^ 2 + ε) ^ (p / 2)) P ∧
      ∫ ω, (hW.itoIntegral H T ω ^ 2 + ε) ^ (p / 2) ∂P ≤
        ε ^ (p / 2) + (1 / 2) * p * (p - 1) *
          ∫ ω, (sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T) ^ 2 + ε) ^ (p / 2 - 1) *
            (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp1 : 0 < p - 1 := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let I := hW.itoIntegral H
  let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |I t ω|) '' Set.Icc 0 T)
  let Q : Ω → ℝ := fun ω ↦ ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume
  have hQ_nn (ω : Ω) : 0 ≤ Q ω := integral_nonneg fun _ ↦ sq_nonneg _
  have hQ_aem : AEStronglyMeasurable Q P := aestronglyMeasurable_itoQuadraticVar hH T
  have hM_nn : 0 ≤ᵐ[P] M := ae_nonneg_sSup_abs_itoIntegral hW hc hH T
  have hI_le_M : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, |I s ω| ≤ M ω :=
    (hW.ae_continuous_itoIntegral hc hH).mono fun ω hω s hs ↦
      le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨s, ⟨zero_le, hs.2⟩, rfl⟩
  have hMp_int : Integrable (fun ω ↦ M ω ^ p) P := by
    refine (hM_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
      (hM_nn.mono fun ω hω ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg hω]
  let RHS_integrand (ω : Ω) : ℝ := (M ω ^ 2 + ε) ^ (p / 2 - 1) * Q ω
  have hRHS_int : Integrable RHS_integrand P := by
    have hp_sub_nn : 0 ≤ p / 2 - 1 := by linarith
    rcases eq_or_lt_of_le hp with rfl | hp_gt
    · simpa [RHS_integrand] using hQ_int
    · have hp2_pos : 0 < p - 2 := sub_pos.mpr hp_gt
      have hq_pos : 0 < p / (p - 2) := div_pos hp0 hp2_pos
      have hr_pos : 0 < p / 2 := half_pos hp0
      have hconj : Real.HolderConjugate (p / (p - 2)) (p / 2) :=
        Real.holderConjugate_iff.mpr ⟨(one_lt_div hp2_pos).mpr (by linarith), by
          field_simp [hp0.ne', hp2_pos.ne']; ring⟩
      have hMp2_pow_int : Integrable (fun ω ↦ ((M ω ^ 2 + ε) ^ (p / 2 - 1)) ^ (p / (p - 2))) P := by
        have hpow_le : ∀ᵐ ω ∂P, ((M ω ^ 2 + ε) ^ (p / 2 - 1)) ^ (p / (p - 2)) ≤
            (2 : ℝ) ^ (p / 2) * (M ω ^ p + ε ^ (p / 2)) := by
          filter_upwards [hM_nn] with ω hω
          rw [← Real.rpow_mul (by positivity),
            show (p / 2 - 1) * (p / (p - 2)) = p / 2 by field_simp [hp0.ne', hp2_pos.ne']]
          have hsum_le : M ω ^ 2 + ε ≤ 2 * max (M ω ^ 2) ε := by
            linarith [le_max_left (M ω ^ 2) ε, le_max_right (M ω ^ 2) ε]
          have hmax_le : max (M ω ^ 2) ε ^ (p / 2) ≤ M ω ^ p + ε ^ (p / 2) := by
            rcases le_total (M ω ^ 2) ε with hle | hge
            · rw [max_eq_right hle]; linarith [Real.rpow_nonneg hω p]
            · rw [max_eq_left hge, ← Real.rpow_natCast (M ω) 2, Nat.cast_ofNat,
                ← Real.rpow_mul hω, show (2 : ℝ) * (p / 2) = p by ring]
              linarith [Real.rpow_nonneg hε.le (p / 2)]
          calc (M ω ^ 2 + ε) ^ (p / 2)
              ≤ (2 * max (M ω ^ 2) ε) ^ (p / 2) :=
                Real.rpow_le_rpow (by positivity) hsum_le (half_pos hp0).le
            _ = (2 : ℝ) ^ (p / 2) * max (M ω ^ 2) ε ^ (p / 2) :=
                Real.mul_rpow zero_le_two (le_max_of_le_right hε.le)
            _ ≤ (2 : ℝ) ^ (p / 2) * (M ω ^ p + ε ^ (p / 2)) :=
                mul_le_mul_of_nonneg_left hmax_le (Real.rpow_nonneg zero_le_two _)
        refine ((hMp_int.add (integrable_const _)).const_mul ((2 : ℝ) ^ (p / 2))).mono'
          ((((hM_lp.aestronglyMeasurable.aemeasurable.pow_const 2).add_const ε).pow_const
            (p / 2 - 1)).pow_const (p / (p - 2))).aestronglyMeasurable
          (hpow_le.mono fun ω hω ↦ by
            rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _)])
      refine ((hMp2_pow_int.div_const (p / (p - 2))).add (hQ_int.div_const (p / 2))).mono'
        ((((hM_lp.aestronglyMeasurable.aemeasurable.pow_const 2).add_const ε).pow_const
          (p / 2 - 1)).aestronglyMeasurable.mul hQ_aem)
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hQ_nn ω))]
      exact Real.young_inequality_of_nonneg (Real.rpow_nonneg (by positivity) _) (hQ_nn ω) hconj
  have htrunc_bound (n : ℕ) :
      ∫ ω, bdgTruncFunc p ε (n : ℝ) (I T ω) ∂P ≤
        ε ^ (p / 2) + (1 / 2) * p * (p - 1) * ∫ ω, RHS_integrand ω ∂P := by
    let R : ℝ := n
    have hR : 0 ≤ R := Nat.cast_nonneg n
    have hito := (isItoProcess_itoIntegral hW hc hH).comp_contDiff (contDiff_bdgTruncFunc (p := p)
      (R := R) hε)
    let C_R : ℝ := ∫ y in (0 : ℝ)..(R + 1), bdgCutoffKernel p ε R y
    have hC_R : 0 ≤ C_R := intervalIntegral.integral_nonneg (by linarith) fun y _ ↦
      bdgCutoffKernel_nonneg hp hε y
    have hd_cont : Continuous (bdgTruncDeriv p ε R) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_bdgTruncDeriv hε x).continuousAt
    have hdiff_bi : BrownianIntegrable ℱ P
        (fun t ω ↦ deriv (bdgTruncFunc p ε R) (I t ω) * H t ω) := by
      rw [deriv_bdgTruncFunc_eq hε]
      exact brownianIntegrable_of_bdd_mul hd_cont hC_R (abs_bdgTruncDeriv_le hp hε hR)
        (hW.isStronglyPredictable_itoIntegral hc hH) hH
    let D_R (ω : Ω) : ℝ := ∫ s in Set.Ioc 0 T,
      (deriv (bdgTruncFunc p ε R) (I s ω) * 0 +
        (1 / 2) * deriv (deriv (bdgTruncFunc p ε R)) (I s ω) * (H s ω) ^ 2) ∂nnvolume
    let J_R := hW.itoIntegral (fun s ω' ↦ deriv (bdgTruncFunc p ε R) (I s ω') * H s ω')
    have hae_eq : (fun ω ↦ bdgTruncFunc p ε R (I T ω)) =ᵐ[P]
        fun ω ↦ ε ^ (p / 2) + D_R ω + J_R T ω := by
      filter_upwards [hito.eq_indist.ae_eq_eval T, hW.itoIntegral_zero_ae_eq hc hH,
        (hW.localItoIntegral_eq_itoIntegral_indist hc hdiff_bi).ae_eq_eval T]
        with ω h1 h0 hloc
      have h1' := h1
      simp only [Pi.zero_apply, h0, bdgTruncFunc, intervalIntegral.integral_same, add_zero]
        at h1'
      simp only [D_R, J_R, I, bdgTruncFunc] at hloc ⊢
      rw [h1', hloc]
    have hPhi_int : Integrable (fun ω ↦ bdgTruncFunc p ε R (I T ω)) P := by
      have hIT_int : Integrable (I T) P := (hW.memLp_itoIntegral hc hH T).integrable one_le_two
      refine ((integrable_const (ε ^ (p / 2))).add (hIT_int.norm.const_mul C_R)).mono'
        ((contDiff_bdgTruncFunc (p := p) (R := R) hε).continuous.comp_stronglyMeasurable
          ((hW.isStronglyPredictable_itoIntegral hc hH).stronglyAdapted T |>.mono
            (ℱ.le T))).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (bdgTruncFunc_nonneg_and_mono hp hε (le_rfl : R ≤ R) _).1]
      exact bdgTruncFunc_le_linear hp hε hR (I T ω)
    have hJR_int : Integrable (J_R T) P :=
      (hW.memLp_itoIntegral hc hdiff_bi T).integrable one_le_two
    have hDR_int : Integrable D_R P := by
      refine (hPhi_int.sub (integrable_const (ε ^ (p / 2))) |>.sub hJR_int).congr
        (hae_eq.mono fun ω hω ↦ ?_)
      dsimp only [Pi.sub_apply]
      linarith
    have hDR_le : ∀ᵐ ω ∂P, D_R ω ≤ (1 / 2) * p * (p - 1) * RHS_integrand ω := by
      filter_upwards [hI_le_M, hM_nn,
        (hH.memLp_timeMeasure T).integrable_sq.prod_left_ae] with ω hIM hMn hHsq
      have hHsq' : IntegrableOn (fun s ↦ (H s ω) ^ 2) (Set.Ioc 0 T) nnvolume := by
        simpa only [IntegrableOn, Function.uncurry_apply_pair, timeMeasure_def, nnvolume_def]
          using hHsq
      dsimp only [D_R, RHS_integrand]
      rw [deriv_deriv_bdgTruncFunc_eq hε]
      have hpt : ∀ s ∈ Set.Ioc 0 T,
          deriv (bdgTruncFunc p ε R) (I s ω) * 0 +
            (1 / 2) * bdgCutoffKernel p ε R (I s ω) * (H s ω) ^ 2 ≤
          ((1 / 2) * p * (p - 1) * (M ω ^ 2 + ε) ^ (p / 2 - 1)) * (H s ω) ^ 2 := by
        intro s hs
        simp only [mul_zero, zero_add]
        have hker := bdgCutoffKernel_le (R := R) hp hε (I s ω)
        have hsq : I s ω ^ 2 + ε ≤ M ω ^ 2 + ε := by
          have habs := hIM s hs
          nlinarith [abs_nonneg (I s ω), sq_abs (I s ω)]
        have hrpow := Real.rpow_le_rpow (by positivity) hsq (by linarith : 0 ≤ p / 2 - 1)
        calc (1 / 2) * bdgCutoffKernel p ε R (I s ω) * H s ω ^ 2
            ≤ (1 / 2) * (p * (p - 1) * (M ω ^ 2 + ε) ^ (p / 2 - 1)) * H s ω ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (hker.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))) (by norm_num))
                (sq_nonneg _)
          _ = (1 / 2) * p * (p - 1) * (M ω ^ 2 + ε) ^ (p / 2 - 1) * H s ω ^ 2 := by ring
      have hint_l : IntegrableOn (fun s ↦ deriv (bdgTruncFunc p ε R) (I s ω) * 0 +
          (1 / 2) * bdgCutoffKernel p ε R (I s ω) * (H s ω) ^ 2) (Set.Ioc 0 T) nnvolume := by
        have hI_meas : Measurable (fun s ↦ I s ω) :=
          ((hW.isStronglyPredictable_itoIntegral hc hH).mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)
        have hH_meas : Measurable (fun s ↦ H s ω) :=
          (hH.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)
        have hmeas_prod : Measurable (fun s ↦ deriv (bdgTruncFunc p ε R) (I s ω) * 0 +
            (1 / 2) * bdgCutoffKernel p ε R (I s ω) * (H s ω) ^ 2) := by
          simp only [mul_zero, zero_add]
          exact (((continuous_bdgCutoffKernel (p := p) (R := R) hε).measurable.comp
            hI_meas).const_mul (1 / 2)).mul (hH_meas.pow_const 2)
        refine (hHsq'.const_mul ((1 / 2) * p * (p - 1) * (M ω ^ 2 + ε) ^ (p / 2 - 1))).mono'
          hmeas_prod.aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
        rw [Real.norm_of_nonneg (by
          simp only [mul_zero, zero_add]
          exact mul_nonneg (mul_nonneg (by norm_num) (bdgCutoffKernel_nonneg hp hε _))
            (sq_nonneg _))]
        exact hpt s hs
      have hmono_int := setIntegral_mono_on hint_l
        (hHsq'.const_mul ((1 / 2) * p * (p - 1) * (M ω ^ 2 + ε) ^ (p / 2 - 1)))
        measurableSet_Ioc hpt
      rw [integral_const_mul] at hmono_int
      exact hmono_int.trans_eq (by dsimp [Q]; ring)
    have hDR_int_le := integral_mono_ae hDR_int (hRHS_int.const_mul ((1 / 2) * p * (p - 1))) hDR_le
    rw [integral_const_mul] at hDR_int_le
    rw [integral_congr_ae hae_eq,
      integral_add (f := fun ω ↦ ε ^ (p / 2) + D_R ω) ((integrable_const _).add hDR_int) hJR_int,
      integral_add (f := fun _ ↦ ε ^ (p / 2)) (integrable_const _) hDR_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_itoIntegral_eq_zero' hW hc hdiff_bi T, add_zero]
    linarith
  let B : ℝ := ε ^ (p / 2) + (1 / 2) * p * (p - 1) * ∫ ω, RHS_integrand ω ∂P
  have hB_nn : 0 ≤ B := add_nonneg (Real.rpow_nonneg hε.le _)
    (mul_nonneg (by positivity) (integral_nonneg fun ω ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (hQ_nn ω)))
  have hlint_le : ∫⁻ ω, ENNReal.ofReal ((I T ω ^ 2 + ε) ^ (p / 2)) ∂P ≤ ENNReal.ofReal B := by
    have hae_sup : (fun ω ↦ ENNReal.ofReal ((I T ω ^ 2 + ε) ^ (p / 2))) =ᵐ[P]
        fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (bdgTruncFunc p ε (n : ℝ) (I T ω)) :=
      .of_forall fun ω ↦ tendsto_nhds_unique
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_bdgTruncFunc_atTop hε (I T ω)))
        (tendsto_atTop_iSup fun i j hij ↦ ENNReal.ofReal_le_ofReal
          ((bdgTruncFunc_nonneg_and_mono hp hε (Nat.cast_le.mpr hij) _).2))
    have hmeas_n (n : ℕ) : Measurable (fun ω ↦ bdgTruncFunc p ε (n : ℝ) (I T ω)) :=
      (contDiff_bdgTruncFunc (p := p) (R := (n : ℝ)) hε).continuous.measurable.comp
        (((hW.isStronglyPredictable_itoIntegral hc hH).stronglyAdapted T).mono (ℱ.le T)).measurable
    rw [lintegral_congr_ae hae_sup, lintegral_iSup
      (fun n ↦ (hmeas_n n).ennreal_ofReal)
      (fun i j hij ω ↦ ENNReal.ofReal_le_ofReal
        ((bdgTruncFunc_nonneg_and_mono hp hε (Nat.cast_le.mpr hij) _).2))]
    refine iSup_le fun n ↦ ?_
    have hPhi_int_n : Integrable (fun ω ↦ bdgTruncFunc p ε (n : ℝ) (I T ω)) P := by
      have hIT_int : Integrable (I T) P := (hW.memLp_itoIntegral hc hH T).integrable one_le_two
      let C_n : ℝ := ∫ y in (0 : ℝ)..((n : ℝ) + 1), bdgCutoffKernel p ε (n : ℝ) y
      have hC_n : 0 ≤ C_n :=
        intervalIntegral.integral_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
          fun y _ ↦ bdgCutoffKernel_nonneg hp hε y
      refine ((integrable_const (ε ^ (p / 2))).add (hIT_int.norm.const_mul C_n)).mono'
        (hmeas_n n).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (bdgTruncFunc_nonneg_and_mono hp hε (le_rfl : (n : ℝ) ≤ n) _).1]
      exact bdgTruncFunc_le_linear hp hε (Nat.cast_nonneg n) (I T ω)
    rw [← ofReal_integral_eq_lintegral_ofReal hPhi_int_n
      (.of_forall fun ω ↦ (bdgTruncFunc_nonneg_and_mono hp hε (le_rfl : (n : ℝ) ≤ n) _).1)]
    exact ENNReal.ofReal_le_ofReal (htrunc_bound n)
  have hpow_meas : AEStronglyMeasurable (fun ω ↦ (I T ω ^ 2 + ε) ^ (p / 2)) P :=
    ((((hW.memLp_itoIntegral hc hH T).aestronglyMeasurable.aemeasurable.pow_const 2).add_const
      ε).pow_const (p / 2)).aestronglyMeasurable
  have hint_lim : Integrable (fun ω ↦ (I T ω ^ 2 + ε) ^ (p / 2)) P :=
    ⟨hpow_meas, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦
      Real.rpow_nonneg (by positivity) _)).mpr (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint_lim, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff hB_nn,
    ofReal_integral_eq_lintegral_ofReal hint_lim
      (.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _)]

private lemma bdg_of_memLp
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    (hQ_int : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2)) P)
    (hM_lp : MemLp (fun ω ↦ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal p) P) :
    ∫ ω, (sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
      brownianBdgConst p *
        ∫ ω, (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · rw [brownianBdgConst_two]
    have hdoob := (hW.martingale_itoIntegral hc hH).integral_rpow_sSup_abs_Icc_le
      (hW.ae_continuous_itoIntegral hc hH) T one_lt_two
      (show MemLp (hW.itoIntegral H T) (ENNReal.ofReal 2) P by
        simpa using hW.memLp_itoIntegral hc hH T)
    have h2_eq : ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 := by norm_num
    rw [h2_eq] at hdoob
    simp_rw [Real.rpow_two, sq_abs, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at hdoob ⊢
    rw [hW.integral_sq_itoIntegral hc hH T,
      integral_prod_symm (fun z : ℝ≥0 × Ω ↦ (H z.1 z.2) ^ 2)
        ((hH.memLp_timeMeasure T).integrable_sq)] at hdoob
    simpa only [timeMeasure_def, nnvolume_def] using hdoob
  · have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans hp_gt
    have hp1 : 0 < p - 1 := by linarith
    have hp2_pos : 0 < p - 2 := sub_pos.mpr hp_gt
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    let I := hW.itoIntegral H
    let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |I t ω|) '' Set.Icc 0 T)
    let Q : Ω → ℝ := fun ω ↦ ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume
    have hQ_nn (ω : Ω) : 0 ≤ Q ω := integral_nonneg fun _ ↦ sq_nonneg _
    have hQ_aem : AEStronglyMeasurable Q P :=
      ((hH.memLp_timeMeasure T).integrable_sq.integral_prod_right.aestronglyMeasurable).congr
        (.of_forall fun ω ↦ by dsimp only [Function.uncurry, Q]; rw [timeMeasure_def, nnvolume_def])
    have hM_nn : 0 ≤ᵐ[P] M := (hW.ae_continuous_itoIntegral hc hH).mono fun ω hω ↦
      (abs_nonneg (I 0 ω)).trans
        (le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    let eps (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹
    have heps_pos (m : ℕ) : 0 < eps m := inv_pos.mpr (by positivity)
    have heps_le_one (m : ℕ) : eps m ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have heps_tendsto : Tendsto eps atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hstep1 := hW.integral_rpow_add_eps_le_of_memLp hc hH T hp hQ_int hM_lp one_pos
    have hIT_rpow_int : Integrable (fun ω ↦ |I T ω| ^ p) P := by
      refine hstep1.1.mono'
        (((hW.memLp_itoIntegral hc hH T).aestronglyMeasurable.norm.aemeasurable.pow_const
          p).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      have hpow_eq : |I T ω| ^ p = (|I T ω| ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _),
          show (2 : ℝ) * (p / 2) = p by ring]
      rw [hpow_eq]
      have hle_sq : |I T ω| ^ 2 ≤ I T ω ^ 2 + 1 := by rw [sq_abs]; linarith
      exact Real.rpow_le_rpow (sq_nonneg _) hle_sq (half_pos hp0).le
    have hIT_mem : MemLp (I T) (ENNReal.ofReal p) P := by
      refine memLp_mk_of_lintegral hp0 (hW.memLp_itoIntegral hc hH T).aestronglyMeasurable ?_
      have hcongr : (fun ω ↦ ‖I T ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal (|I T ω| ^ p) := by
        ext ω; rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      rw [hcongr]
      exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) p)).mp hIT_rpow_int.2
    have hLHS_lim : Tendsto (fun m : ℕ ↦ ∫ ω, (I T ω ^ 2 + eps m) ^ (p / 2) ∂P)
        atTop (𝓝 (∫ ω, |I T ω| ^ p ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ (I T ω ^ 2 + 1) ^ (p / 2))
        (fun m ↦ (hW.integral_rpow_add_eps_le_of_memLp hc hH T hp hQ_int hM_lp
          (heps_pos m)).1.aestronglyMeasurable)
        hstep1.1
        (fun m ↦ .of_forall fun ω ↦ ?_)
        (.of_forall fun ω ↦ ?_)
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact Real.rpow_le_rpow (by positivity) (by linarith [heps_le_one m]) (half_pos hp0).le
      · have hlim1 : Tendsto (fun m : ℕ ↦ (I T ω ^ 2 + eps m) ^ (p / 2)) atTop
            (𝓝 ((I T ω ^ 2 + 0) ^ (p / 2))) :=
          ((Real.continuous_rpow_const (half_pos hp0).le).continuousAt.tendsto).comp
            (tendsto_const_nhds.add heps_tendsto)
        rw [add_zero, ← sq_abs, ← Real.rpow_natCast |I T ω| 2, Nat.cast_ofNat,
          ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring] at hlim1
        simpa using hlim1
    have hMp_int : Integrable (fun ω ↦ M ω ^ p) P := by
      refine (hM_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
        (hM_nn.mono fun ω hω ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg hω]
    have hMp2Q_int : Integrable (fun ω ↦ M ω ^ (p - 2) * Q ω) P := by
      have hq_pos : 0 < p / (p - 2) := div_pos hp0 hp2_pos
      have hr_pos : 0 < p / 2 := half_pos hp0
      have hconj : Real.HolderConjugate (p / (p - 2)) (p / 2) :=
        Real.holderConjugate_iff.mpr ⟨(one_lt_div hp2_pos).mpr (by linarith), by
          field_simp [hp0.ne', hp2_pos.ne']; ring⟩
      have hMp2_pow_int : Integrable (fun ω ↦ (M ω ^ (p - 2)) ^ (p / (p - 2))) P := by
        refine hMp_int.congr (hM_nn.mono fun ω hω ↦ ?_)
        dsimp only; rw [← Real.rpow_mul hω, mul_div_cancel₀ _ hp2_pos.ne']
      refine ((hMp2_pow_int.div_const (p / (p - 2))).add (hQ_int.div_const (p / 2))).mono'
        (((hM_lp.aestronglyMeasurable.aemeasurable.pow_const (p - 2)).aestronglyMeasurable).mul
          hQ_aem)
        (hM_nn.mono fun ω hω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hω _) (hQ_nn ω))]
      exact Real.young_inequality_of_nonneg (Real.rpow_nonneg hω _) (hQ_nn ω) hconj
    have hRHS_dom : Integrable (fun ω ↦ (M ω ^ 2 + 1) ^ (p / 2 - 1) * Q ω) P := by
      have hpow_le : ∀ᵐ ω ∂P, (M ω ^ 2 + 1) ^ (p / 2 - 1) * Q ω ≤
          (2 : ℝ) ^ (p / 2 - 1) * (M ω ^ (p - 2) * Q ω + Q ω) := by
        filter_upwards [hM_nn] with ω hω
        have hsum_le : M ω ^ 2 + 1 ≤ 2 * max (M ω ^ 2) 1 := by
          linarith [le_max_left (M ω ^ 2) 1, le_max_right (M ω ^ 2) 1]
        have hmax_le : max (M ω ^ 2) 1 ^ (p / 2 - 1) ≤ M ω ^ (p - 2) + 1 := by
          rcases le_total (M ω ^ 2) 1 with hle | hge
          · rw [max_eq_right hle, Real.one_rpow]
            linarith [Real.rpow_nonneg hω (p - 2)]
          · rw [max_eq_left hge, ← Real.rpow_natCast (M ω) 2, Nat.cast_ofNat, ← Real.rpow_mul hω,
              show (2 : ℝ) * (p / 2 - 1) = p - 2 by ring]
            linarith
        have h1 : (M ω ^ 2 + 1) ^ (p / 2 - 1) ≤ (2 : ℝ) ^ (p / 2 - 1) * (M ω ^ (p - 2) + 1) := by
          calc (M ω ^ 2 + 1) ^ (p / 2 - 1)
              ≤ (2 * max (M ω ^ 2) 1) ^ (p / 2 - 1) :=
                Real.rpow_le_rpow (by positivity) hsum_le (by linarith)
            _ = (2 : ℝ) ^ (p / 2 - 1) * max (M ω ^ 2) 1 ^ (p / 2 - 1) :=
                Real.mul_rpow zero_le_two (le_max_of_le_right zero_le_one)
            _ ≤ (2 : ℝ) ^ (p / 2 - 1) * (M ω ^ (p - 2) + 1) :=
                mul_le_mul_of_nonneg_left hmax_le (Real.rpow_nonneg zero_le_two _)
        nlinarith [hQ_nn ω]
      have hQ1_int : Integrable Q P := by
        refine ((integrable_const (1 : ℝ)).add hQ_int).mono' hQ_aem (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (hQ_nn ω)]
        simp only [Pi.add_apply]
        rcases le_total (Q ω) 1 with hle | hge
        · linarith [Real.rpow_nonneg (hQ_nn ω) (p / 2)]
        · have : Q ω ≤ Q ω ^ (p / 2) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hge (by linarith : (1 : ℝ) ≤ p / 2)
          linarith
      refine ((hMp2Q_int.add hQ1_int).const_mul ((2 : ℝ) ^ (p / 2 - 1))).mono'
        ((((hM_lp.aestronglyMeasurable.aemeasurable.pow_const 2).add_const 1).pow_const
          (p / 2 - 1)).mul hQ_aem.aemeasurable).aestronglyMeasurable
        (hpow_le.mono fun ω hω ↦ by
          rwa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hQ_nn ω))])
    have hRHS_lim : Tendsto
        (fun m : ℕ ↦ eps m ^ (p / 2) + (1 / 2) * p * (p - 1) *
          ∫ ω, (M ω ^ 2 + eps m) ^ (p / 2 - 1) * Q ω ∂P)
        atTop (𝓝 (0 + (1 / 2) * p * (p - 1) * ∫ ω, M ω ^ (p - 2) * Q ω ∂P)) := by
      refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)
      · have hlim0 : Tendsto (fun m : ℕ ↦ eps m ^ (p / 2)) atTop (𝓝 ((0 : ℝ) ^ (p / 2))) :=
          ((Real.continuous_rpow_const (half_pos hp0).le).continuousAt.tendsto).comp heps_tendsto
        rwa [Real.zero_rpow (half_pos hp0).ne'] at hlim0
      · refine tendsto_integral_of_dominated_convergence
          (fun ω ↦ (M ω ^ 2 + 1) ^ (p / 2 - 1) * Q ω)
          (fun m ↦ ((((hM_lp.aestronglyMeasurable.aemeasurable.pow_const 2).add_const
            (eps m)).pow_const (p / 2 - 1)).mul hQ_aem.aemeasurable).aestronglyMeasurable)
          hRHS_dom
          (fun m ↦ .of_forall fun ω ↦ ?_)
          (hM_nn.mono fun ω hω ↦ ?_)
        · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hQ_nn ω))]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) (by linarith [heps_le_one m]) (by linarith))
            (hQ_nn ω)
        · have hlim2 : Tendsto (fun m : ℕ ↦ (M ω ^ 2 + eps m) ^ (p / 2 - 1) * Q ω) atTop
              (𝓝 ((M ω ^ 2 + 0) ^ (p / 2 - 1) * Q ω)) :=
            (((Real.continuous_rpow_const (by linarith : 0 ≤ p / 2 - 1)).continuousAt.tendsto).comp
              (tendsto_const_nhds.add heps_tendsto)).mul tendsto_const_nhds
          rw [add_zero, ← Real.rpow_natCast (M ω) 2, Nat.cast_ofNat, ← Real.rpow_mul hω,
            show (2 : ℝ) * (p / 2 - 1) = p - 2 by ring] at hlim2
          simpa using hlim2
    have hA_le : ∫ ω, |I T ω| ^ p ∂P ≤
        (1 / 2) * p * (p - 1) * ∫ ω, M ω ^ (p - 2) * Q ω ∂P := by
      have hlim := le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim fun m ↦
        (hW.integral_rpow_add_eps_le_of_memLp hc hH T hp hQ_int hM_lp (heps_pos m)).2
      linarith
    have hM_doob := (hW.martingale_itoIntegral hc hH).integral_rpow_sSup_abs_Icc_le
      (hW.ae_continuous_itoIntegral hc hH) T (one_lt_two.trans hp_gt) hIT_mem
    have hconj : Real.HolderConjugate (p / (p - 2)) (p / 2) :=
      Real.holderConjugate_iff.mpr ⟨(one_lt_div hp2_pos).mpr (by linarith), by
        field_simp [hp0.ne', hp2_pos.ne']; ring⟩
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (hM_nn.mono fun _ hω ↦ Real.rpow_nonneg hω _) (.of_forall hQ_nn)
      (by
        have hq_pos : 0 < p / (p - 2) := div_pos hp0 hp2_pos
        refine memLp_mk_of_lintegral hq_pos
          (hM_lp.aestronglyMeasurable.aemeasurable.pow_const (p - 2)).aestronglyMeasurable ?_
        have hcongr : (fun ω ↦ ‖M ω ^ (p - 2)‖ₑ ^ (p / (p - 2))) =ᵐ[P]
            fun ω ↦ ENNReal.ofReal (M ω ^ p) :=
          hM_nn.mono fun ω hω ↦ by
            dsimp only
            have hnn := Real.rpow_nonneg hω (p - 2)
            rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hq_pos.le,
              ← Real.rpow_mul hω, mul_div_cancel₀ _ hp2_pos.ne']
        rw [lintegral_congr_ae hcongr]
        exact (hasFiniteIntegral_iff_ofReal (hM_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)).mp
          hMp_int.2)
      (by
        have hr_pos : 0 < p / 2 := half_pos hp0
        refine memLp_mk_of_lintegral hr_pos hQ_aem ?_
        have hcongr : (fun ω ↦ ‖Q ω‖ₑ ^ (p / 2)) = fun ω ↦ ENNReal.ofReal (Q ω ^ (p / 2)) := by
          ext ω
          rw [Real.eNorm_eq_ofReal (hQ_nn ω), ENNReal.ofReal_rpow_of_nonneg (hQ_nn ω) hr_pos.le]
        rw [hcongr]
        exact (hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ Real.rpow_nonneg (hQ_nn ω) _)).mp
          hQ_int.2)
    have hM_term : (∫ ω, (M ω ^ (p - 2)) ^ (p / (p - 2)) ∂P) ^ (1 / (p / (p - 2))) =
        (∫ ω, M ω ^ p ∂P) ^ ((p - 2) / p) := by
      have hcongr : (fun ω ↦ (M ω ^ (p - 2)) ^ (p / (p - 2))) =ᵐ[P] fun ω ↦ M ω ^ p :=
        hM_nn.mono fun ω hω ↦ by dsimp only; rw [← Real.rpow_mul hω, mul_div_cancel₀ _ hp2_pos.ne']
      rw [integral_congr_ae hcongr, one_div_div]
    have hQ_term : (∫ ω, Q ω ^ (p / 2) ∂P) ^ (1 / (p / 2)) =
        (∫ ω, Q ω ^ (p / 2) ∂P) ^ (2 / p) := by rw [one_div_div]
    rw [hM_term, hQ_term] at hholder
    set A : ℝ := ∫ ω, |I T ω| ^ p ∂P
    set S_int : ℝ := ∫ ω, M ω ^ p ∂P
    set Q_int : ℝ := ∫ ω, Q ω ^ (p / 2) ∂P
    have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hS_nn : 0 ≤ S_int := integral_nonneg_of_ae (hM_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)
    have hQ_int_nn : 0 ≤ Q_int := integral_nonneg fun ω ↦ Real.rpow_nonneg (hQ_nn ω) _
    have hM_pow_le : S_int ^ ((p - 2) / p) ≤
        ((p / (p - 1)) ^ p) ^ ((p - 2) / p) * A ^ ((p - 2) / p) := by
      calc S_int ^ ((p - 2) / p)
          ≤ ((p / (p - 1)) ^ p * A) ^ ((p - 2) / p) :=
            Real.rpow_le_rpow hS_nn hM_doob (div_nonneg hp2_pos.le hp0.le)
        _ = ((p / (p - 1)) ^ p) ^ ((p - 2) / p) * A ^ ((p - 2) / p) :=
            Real.mul_rpow (Real.rpow_nonneg (div_nonneg hp0.le hp1.le) p) hA_nn
    have hA_combined : A ≤
        ((1 / 2) * p * (p - 1) * ((p / (p - 1)) ^ p) ^ ((p - 2) / p) * Q_int ^ (2 / p)) *
          A ^ ((p - 2) / p) := by
      have h1 := hA_le.trans (mul_le_mul_of_nonneg_left hholder (by positivity))
      have h2 : (1 / 2) * p * (p - 1) * (S_int ^ ((p - 2) / p) * Q_int ^ (2 / p)) ≤
          (1 / 2) * p * (p - 1) *
            ((((p / (p - 1)) ^ p) ^ ((p - 2) / p) * A ^ ((p - 2) / p)) * Q_int ^ (2 / p)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM_pow_le (Real.rpow_nonneg hQ_int_nn _)) (by positivity)
      exact (h1.trans h2).trans_eq (by ring)
    rcases hA_nn.eq_or_lt with hA0 | hA_pos
    · rw [← hA0, mul_zero] at hM_doob
      exact hM_doob.trans (mul_nonneg (brownianBdgConst_pos (one_lt_two.trans hp_gt)).le hQ_int_nn)
    · have hAp2_pos : 0 < A ^ ((p - 2) / p) := Real.rpow_pos_of_pos hA_pos _
      have hA_div : A ^ (2 / p) ≤
          (1 / 2) * p * (p - 1) * ((p / (p - 1)) ^ p) ^ ((p - 2) / p) * Q_int ^ (2 / p) := by
        have hsplit : A = A ^ (2 / p) * A ^ ((p - 2) / p) := by
          rw [← Real.rpow_add hA_pos,
            show 2 / p + (p - 2) / p = 1 by field_simp [hp0.ne']; linarith,
            Real.rpow_one]
        conv_lhs at hA_combined => rw [hsplit]
        exact le_of_mul_le_mul_right hA_combined hAp2_pos
      have hA_full : A ≤
          ((1 / 2) * p * (p - 1) * ((p / (p - 1)) ^ p) ^ ((p - 2) / p)) ^ (p / 2) * Q_int := by
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hA_nn _) hA_div (half_pos hp0).le
        rw [← Real.rpow_mul hA_nn, show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'],
          Real.rpow_one, Real.mul_rpow (by positivity) (Real.rpow_nonneg hQ_int_nn _),
          ← Real.rpow_mul hQ_int_nn, show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'],
          Real.rpow_one] at hrpow
        exact hrpow
      have hconst_eq : (p / (p - 1)) ^ p *
          ((1 / 2) * p * (p - 1) * ((p / (p - 1)) ^ p) ^ ((p - 2) / p)) ^ (p / 2) =
          brownianBdgConst p := by
        unfold brownianBdgConst
        have hbase_nn : 0 ≤ p / (p - 1) := div_nonneg hp0.le hp1.le
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (Real.rpow_nonneg hbase_nn p) _),
          ← Real.rpow_mul hbase_nn, ← Real.rpow_mul hbase_nn, ← mul_assoc,
          mul_comm ((p / (p - 1)) ^ p), mul_assoc, ← Real.rpow_add (div_pos hp0 hp1),
          mul_comm (((1 / 2) * p * (p - 1)) ^ (p / 2))]
        congr 1
        · congr 1; field_simp [hp0.ne']; ring
        · congr 1; ring
      calc S_int ≤ (p / (p - 1)) ^ p * A := hM_doob
        _ ≤ (p / (p - 1)) ^ p *
              (((1 / 2) * p * (p - 1) * ((p / (p - 1)) ^ p) ^ ((p - 2) / p)) ^ (p / 2) * Q_int) :=
            mul_le_mul_of_nonneg_left hA_full (Real.rpow_nonneg (div_nonneg hp0.le hp1.le) p)
        _ = brownianBdgConst p * Q_int := by rw [← mul_assoc, hconst_eq]

private lemma exists_stopped_bdg_localizer
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (K : ℕ) :
    ∃ ρ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ ρ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, |MeasureTheory.stoppedProcess (hW.itoIntegral H) ρ t ω| ≤
        ((K + 1 : ℕ) : ℝ)) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T) ≤ (K : ℝ) →
        ∀ t ∈ Set.Icc 0 T, MeasureTheory.stoppedProcess (hW.itoIntegral H) ρ t ω =
          hW.itoIntegral H t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let I := hW.itoIntegral H
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ |I t ω|
  have hX_adap : StronglyAdapted ℱ X :=
    fun t ↦ ((hW.isStronglyPredictable_itoIntegral hc hH).stronglyAdapted t).norm
  have hX_meas (t : ℝ≥0) : Measurable (X t) := ((hX_adap t).mono (ℱ.le t)).measurable
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
    (hW.ae_continuous_itoIntegral hc hH).mono fun _ hω ↦ hω.abs
  have hX_zero : ∀ᵐ ω ∂P, X 0 ω = 0 :=
    (hW.itoIntegral_zero_ae_eq hc hH).mono fun _ h0 ↦ by simp [X, I, h0]
  let R : ℝ := ((K + 1 : ℕ) : ℝ)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let a (j : ℕ) : ℝ := R - (2 : ℝ)⁻¹ ^ (j + 1)
  have ha_lt (j : ℕ) : a j < R := by
    dsimp [a]; linarith [pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) (j + 1)]
  have ha_ge (j : ℕ) : (K : ℝ) + 1 / 2 ≤ a j := by
    dsimp [a, R]
    have hp : ((2 : ℝ)⁻¹ : ℝ) ^ (j + 1) ≤ ((2 : ℝ)⁻¹ : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    push_cast; linarith
  let b (j : ℕ) : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (X · ω) (Set.Ici (a j)) 0
  let c : Ω → WithTop ℝ≥0 := fun ω ↦ ⨆ n : ℕ, ⨅ m : ℕ, TauCeti.gridLevelHit X (a n) m ω
  have hc_meas : Measurable c :=
    Measurable.iSup fun n ↦ Measurable.iInf fun m ↦
      TauCeti.measurable_gridLevelHit hX_meas (a n) m
  have hsup_lt_of_forall {t : ℝ≥0} {ω : Ω} (hcω : Continuous fun s ↦ X s ω)
      (h : ∀ s ∈ Set.Icc 0 t, X s ω < R) : sSup ((fun s ↦ X s ω) '' Set.Icc 0 t) < R := by
    obtain ⟨s, hs, hsM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, bot_le⟩⟩ hcω.continuousOn
    have hM_eq : sSup ((fun s ↦ X s ω) '' Set.Icc 0 t) = X s ω :=
      le_antisymm (csSup_le ⟨X 0 ω, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
        (by rintro _ ⟨r, hr, rfl⟩; exact hsM hr))
        (le_csSup (isCompact_Icc.image hcω).bddAbove ⟨s, hs, rfl⟩)
    rw [hM_eq]; exact h s hs
  have hc_eq_hit : ∀ᵐ ω ∂P, c ω = Function.hittingAfter (X · ω) (Set.Ici R) 0 := by
    filter_upwards [hX_cont] with ω hcω
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      cases hhit : Function.hittingAfter (X · ω) (Set.Ici R) 0 with
      | top => exact le_top
      | coe t =>
        obtain ⟨u, hu_eq, _, huR⟩ :=
          isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous hcω.isRightContinuous
            (by rw [hhit]; exact WithTop.coe_ne_top)
        have hut : u = t := WithTop.coe_injective (hu_eq.symm.trans hhit)
        subst hut
        obtain ⟨m, hm⟩ := (TauCeti.eventually_gridLevelHit_le hcω.continuousAt
          ((ha_lt n).trans_le huR)).exists
        exact (iInf_le (fun k ↦ TauCeti.gridLevelHit X (a n) k ω) m).trans hm
    · refine le_of_forall_lt fun z hz ↦ ?_
      induction z using WithTop.recTopCoe with
      | top => exact absurd hz (not_lt_of_ge le_top)
      | coe t =>
        have hnot_le : ¬ (Function.hittingAfter (X · ω) (Set.Ici R) 0 ≤ t) := not_le_of_gt hz
        rw [isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous hcω.isRightContinuous] at hnot_le
        push Not at hnot_le
        let M : ℝ := sSup ((fun s ↦ X s ω) '' Set.Icc 0 t)
        have hM_lt : M < R := hsup_lt_of_forall hcω fun s hs ↦ lt_of_not_ge (hnot_le s hs)
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hM_lt)
          (by norm_num : ((2 : ℝ)⁻¹ : ℝ) < 1)
        have hlt_an : M < a (n + 1) := by
          dsimp [a]
          have hp : ((2 : ℝ)⁻¹ : ℝ) ^ (n + 2) ≤ ((2 : ℝ)⁻¹ : ℝ) ^ n :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
        have hgt_n : (t : WithTop ℝ≥0) < ⨅ m : ℕ, TauCeti.gridLevelHit X (a (n + 1)) m ω := by
          have hex_δ : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s ∈ Set.Icc 0 (t + δ), X s ω < a (n + 1) := by
            obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
              (isCompact_Icc.uniformContinuousOn_of_continuous hcω.continuousOn)
              ((a (n + 1) - M) / 2) (half_pos (sub_pos.mpr hlt_an))
            have hδ_pos : (0 : ℝ≥0) < ⟨min (η / 2) 1, le_min (half_pos hη_pos).le zero_le_one⟩ :=
              NNReal.coe_lt_coe.mp (lt_min (half_pos hη_pos) zero_lt_one)
            refine ⟨⟨min (η / 2) 1, le_min (half_pos hη_pos).le zero_le_one⟩, hδ_pos, fun s hs ↦ ?_⟩
            have hs_mem : s ∈ Set.Icc 0 (t + 1) :=
              ⟨hs.1, hs.2.trans (add_le_add_right (NNReal.coe_le_coe.mp (min_le_right _ _)) t)⟩
            have hmin_mem : min s t ∈ Set.Icc 0 (t + 1) :=
              ⟨le_min hs.1 bot_le, (min_le_right s t).trans (le_add_right le_rfl)⟩
            have hdist : dist s (min s t) < η := by
              rw [NNReal.dist_eq]
              rcases le_total s t with hst | hts
              · rw [min_eq_left hst, sub_self, abs_zero]; exact hη_pos
              · rw [min_eq_right hts, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
                have h1 : (s : ℝ) ≤ (t : ℝ) + min (η / 2) 1 := by exact_mod_cast hs.2
                linarith [min_le_left (η / 2) (1 : ℝ)]
            have hclose := hη s hs_mem (min s t) hmin_mem hdist
            rw [Real.dist_eq] at hclose
            have hmin_le_M : X (min s t) ω ≤ M :=
              le_csSup (isCompact_Icc.image hcω).bddAbove
                ⟨min s t, ⟨le_min hs.1 bot_le, min_le_right s t⟩, rfl⟩
            linarith [(abs_lt.mp hclose).2]
          obtain ⟨δ, hδ_pos, hδ_lt⟩ := hex_δ
          refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right t hδ_pos))
            (le_iInf fun m ↦ ?_)
          by_contra hnot
          push Not at hnot
          obtain ⟨k, hk_le, hk_gt⟩ := TauCeti.gridLevelHit_le_iff.mp hnot.le
          exact not_lt_of_gt (hδ_lt _ ⟨bot_le, hk_le⟩) hk_gt
        exact lt_of_lt_of_le hgt_n
          (le_iSup (fun k ↦ ⨅ m : ℕ, TauCeti.gridLevelHit X (a k) m ω) (n + 1))
  have hc_level (j : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, c ω = t → a j < X t ω := by
    filter_upwards [hX_cont, hc_eq_hit] with ω hcω hceq t hct
    rw [hceq] at hct
    obtain ⟨u, hu_eq, _, huR⟩ :=
      isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous hcω.isRightContinuous
        (by rw [hct]; exact WithTop.coe_ne_top)
    have hut : u = t := WithTop.coe_injective (hu_eq.symm.trans hct)
    subst hut
    exact (ha_lt j).trans_le huR
  obtain ⟨q, _, hmiss⟩ :=
    TauCeti.exists_gridLevelHit_summable_misses hX_meas hX_cont hc_meas hc_level
  let τ (j : ℕ) : Ω → WithTop ℝ≥0 := TauCeti.gridLevelHit X (a j) (q j)
  have hbound : ∀ᵐ ω ∂P, ∀ j : ℕ, b j ω ≤ τ j ω := .of_forall fun ω j ↦ by
    cases hτw : τ j ω with
    | top => exact le_top
    | coe u =>
      obtain ⟨k, hku, hka⟩ := TauCeti.gridLevelHit_le_iff.mp hτw.le
      exact (Function.hittingAfter_le_of_mem bot_le (le_of_lt hka)).trans
        (WithTop.coe_le_coe.mpr hku)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun j : ℕ ↦ b j ω) atTop (𝓝 (c ω)) := by
    filter_upwards [hX_cont, hc_eq_hit] with ω hcω hceq
    rw [hceq]
    have hb_le (j : ℕ) : b j ω ≤ Function.hittingAfter (X · ω) (Set.Ici R) 0 := by
      cases hhit : Function.hittingAfter (X · ω) (Set.Ici R) 0 with
      | top => exact le_top
      | coe t =>
        obtain ⟨u, hu_eq, _, huR⟩ :=
          isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous hcω.isRightContinuous
            (by rw [hhit]; exact WithTop.coe_ne_top)
        exact (Function.hittingAfter_le_of_mem bot_le ((ha_lt j).le.trans huR)).trans
          (WithTop.coe_le_coe.mpr (WithTop.coe_injective (hu_eq.symm.trans hhit)).le)
    refine tendsto_order.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ .of_forall fun j ↦ (hb_le j).trans_lt hz⟩
    induction z using WithTop.recTopCoe with
    | top => exact absurd hz (not_lt_of_ge le_top)
    | coe t =>
      have hnot_le : ¬ (Function.hittingAfter (X · ω) (Set.Ici R) 0 ≤ t) := not_le_of_gt hz
      rw [isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous hcω.isRightContinuous] at hnot_le
      push Not at hnot_le
      let M : ℝ := sSup ((fun s ↦ X s ω) '' Set.Icc 0 t)
      have hM_lt : M < R := hsup_lt_of_forall hcω fun s hs ↦ lt_of_not_ge (hnot_le s hs)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hM_lt)
        (by norm_num : ((2 : ℝ)⁻¹ : ℝ) < 1)
      refine (eventually_ge_atTop N).mono fun j hj ↦ ?_
      have hM_lt_aj : M < a j := by
        dsimp [a]
        have hp : ((2 : ℝ)⁻¹ : ℝ) ^ (j + 1) ≤ ((2 : ℝ)⁻¹ : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      by_contra hnot
      push Not at hnot
      obtain ⟨s, hs, hsa⟩ :=
        (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous hcω.isRightContinuous).mp hnot
      have hsM : X s ω ≤ M := le_csSup (isCompact_Icc.image hcω).bddAbove ⟨s, hs, rfl⟩
      linarith [Set.mem_Ici.mp hsa]
  obtain ⟨ρ, hρ_st, -, hρ_ae⟩ :=
    TauCeti.exists_countable_range_isStoppingTime_ae_eq_iInf
      (fun j ↦ TauCeti.isStoppingTime_gridLevelHit hX_adap (a j) (q j))
      (fun j ↦ TauCeti.countable_range_gridLevelHit X (a j) (q j)) hlim hbound hmiss.ne
  refine ⟨ρ, hρ_st, ?_, ?_⟩
  · filter_upwards [hX_cont, hX_zero, hc_eq_hit, hρ_ae] with ω hcω h0ω hceq ⟨_, hρ_le_c⟩ t
    rw [hceq] at hρ_le_c
    have hX_le_R : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ ρ ω → X s ω ≤ R := by
      intro s hs_le
      by_contra hgt
      push Not at hgt
      obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc bot_le hcω.continuousOn
        ⟨(by simpa [h0ω] using hR_pos : X 0 ω < R).le, hgt.le⟩
      have hu_lt_s : u < s := lt_of_le_of_ne hu_mem.2 fun h_eq ↦ by rw [h_eq] at hu_eq; linarith
      exact not_lt_of_ge ((hs_le.trans hρ_le_c).trans
        (Function.hittingAfter_le_of_mem bot_le (by simp [hu_eq])))
        (WithTop.coe_lt_coe.mpr hu_lt_s)
    by_cases ht_le : (t : WithTop ℝ≥0) ≤ ρ ω
    · rw [MeasureTheory.stoppedProcess_eq_of_le ht_le]; exact hX_le_R t ht_le
    · push Not at ht_le
      cases hρw : ρ ω with
      | top => exact absurd (hρw ▸ le_top) ht_le.not_ge
      | coe u =>
        have hut : u ≤ t := (WithTop.coe_lt_coe.mp (hρw ▸ ht_le)).le
        rw [MeasureTheory.stoppedProcess_eq_of_ge (hρw ▸ WithTop.coe_le_coe.mpr hut),
          show (ρ ω).untopA = u by rw [hρw]; rfl]
        exact hX_le_R u (hρw ▸ le_rfl)
  · filter_upwards [hX_cont, hρ_ae] with ω hcω ⟨hρ_inf, _⟩ T hsup_le t ht
    have hT_le_ρ : (T : WithTop ℝ≥0) ≤ ρ ω := by
      rw [hρ_inf]
      refine le_iInf fun j ↦ ?_
      by_contra hnot
      push Not at hnot
      obtain ⟨k, hk_le, hk_gt⟩ := TauCeti.gridLevelHit_le_iff.mp hnot.le
      have hle_K : X ((k : ℝ≥0) / 2 ^ (q j)) ω ≤ (K : ℝ) :=
        (le_csSup (isCompact_Icc.image hcω).bddAbove
          ⟨(k : ℝ≥0) / 2 ^ (q j), ⟨bot_le, hk_le⟩, rfl⟩).trans hsup_le
      linarith [ha_ge j]
    exact MeasureTheory.stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr ht.2).trans hT_le_ρ)

private lemma memLp_and_bdg_of_stopping
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    (hQ_int : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2)) P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
        brownianBdgConst p *
          ∫ ω, (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let Q : Ω → ℝ := fun ω ↦ ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume
  let I := hW.itoIntegral H
  let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |I t ω|) '' Set.Icc 0 T)
  have hQ_nn : ∀ ω, 0 ≤ Q ω := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hQ_int_nn : 0 ≤ ∫ ω, Q ω ^ (p / 2) ∂P := integral_nonneg fun ω ↦ Real.rpow_nonneg (hQ_nn ω) _
  have hB_nn : 0 ≤ brownianBdgConst p * ∫ ω, Q ω ^ (p / 2) ∂P :=
    mul_nonneg (brownianBdgConst_pos ((one_lt_two : (1 : ℝ) < 2).trans_le hp)).le hQ_int_nn
  have hM_dyad_meas : StronglyMeasurable
      (fun ω ↦ ⨆ m : ℕ, partialSups (fun j ↦ |I (dyadicTimeLp T m j) ω|) (2 ^ m)) :=
    (Measurable.iSup fun m ↦ (by
      convert partialSups_meas_of_meas (g := fun j ω' ↦ |I (dyadicTimeLp T m j) ω'|)
        (fun j ↦ (((hW.isStronglyPredictable_itoIntegral hc hH).stronglyAdapted _).mono
          (ℱ.le _)).norm) (2 ^ m) using 1
      ext ω; simp [partialSups_apply] : StronglyMeasurable
        (fun ω ↦ partialSups (fun j ↦ |I (dyadicTimeLp T m j) ω|) (2 ^ m))).measurable)
      |>.stronglyMeasurable
  have hM_aem : AEStronglyMeasurable M P :=
    hM_dyad_meas.aestronglyMeasurable.congr ((hW.ae_continuous_itoIntegral hc hH).mono
      fun ω hcω ↦ (sSup_image_Icc_eq_iSup_dyadic hcω.abs T).symm)
  have hM_nn : 0 ≤ᵐ[P] M := ae_nonneg_sSup_abs_itoIntegral hW hc hH T
  choose ρ hρ_st hρ_bdd hρ_agree using fun K : ℕ ↦ hW.exists_stopped_bdg_localizer hc hH K
  let H_K (K : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ ρ K ω then H s ω else 0
  have hH_K (K : ℕ) : BrownianIntegrable ℱ P (H_K K) := by
    have hp_pred : IsStronglyPredictable ℱ (H_K K) :=
      MeasureTheory.IsStronglyPredictable.ite_le hH.isStronglyPredictable (hρ_st K)
    refine ⟨hp_pred, fun t ↦ ((hH.memLp t).mono
      (hp_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun z ↦ ?_))⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [Function.uncurry, H_K]; split_ifs <;> simp
  let I_K (K : ℕ) := hW.itoIntegral (H_K K)
  let M_K (K : ℕ) (ω : Ω) : ℝ := sSup ((fun t ↦ |I_K K t ω|) '' Set.Icc 0 T)
  have hIK_indist (K : ℕ) : I_K K ≡ᵐ[P] MeasureTheory.stoppedProcess I (ρ K) := by
    have hstop := (isItoProcess_itoIntegral hW hc hH).stoppedProcess (hρ_st K)
    filter_upwards [hstop.eq_indist, hW.itoIntegral_zero_ae_eq hc hH,
      hW.localItoIntegral_eq_itoIntegral_indist hc (hH_K K)] with ω h1 h0 hloc t
    have h1t := h1 t
    have h0' : MeasureTheory.stoppedProcess I (ρ K) 0 ω = 0 := by
      rw [MeasureTheory.stoppedProcess_eq_of_le (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)]; exact h0
    dsimp only [I] at h0'
    simp only [h0', Pi.zero_apply, ite_self, integral_zero, zero_add] at h1t
    exact (hloc t).symm.trans h1t.symm
  have hMK_aem (K : ℕ) : AEStronglyMeasurable (M_K K) P := by
    have hmeas : StronglyMeasurable
        (fun ω ↦ ⨆ m : ℕ, partialSups (fun j ↦ |I_K K (dyadicTimeLp T m j) ω|) (2 ^ m)) :=
      (Measurable.iSup fun m ↦ (by
        convert partialSups_meas_of_meas (g := fun j ω' ↦ |I_K K (dyadicTimeLp T m j) ω'|)
          (fun j ↦ (((hW.isStronglyPredictable_itoIntegral hc (hH_K K)).stronglyAdapted _).mono
            (ℱ.le _)).norm) (2 ^ m) using 1
        ext ω; simp [partialSups_apply] : StronglyMeasurable
          (fun ω ↦ partialSups (fun j ↦ |I_K K (dyadicTimeLp T m j) ω|) (2 ^ m))).measurable)
        |>.stronglyMeasurable
    refine hmeas.aestronglyMeasurable.congr ((hW.ae_continuous_itoIntegral hc (hH_K K)).mono
      fun ω hcω ↦ (sSup_image_Icc_eq_iSup_dyadic hcω.abs T).symm)
  have hMK_nn (K : ℕ) : 0 ≤ᵐ[P] M_K K := ae_nonneg_sSup_abs_itoIntegral hW hc (hH_K K) T
  have hMK_lint_le (K : ℕ) :
      ∫⁻ ω, ‖M_K K ω‖ₑ ^ p ∂P ≤
        ENNReal.ofReal (brownianBdgConst p * ∫ ω, Q ω ^ (p / 2) ∂P) := by
    have hMK_lp : MemLp (M_K K) (ENNReal.ofReal p) P := by
      refine MemLp.of_bound (hMK_aem K) ((K + 1 : ℕ) : ℝ) ?_
      filter_upwards [hMK_nn K, hρ_bdd K, hIK_indist K] with ω h0 hbdd hind
      rw [Real.norm_of_nonneg h0]
      refine csSup_le ⟨|I_K K 0 ω|, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩ ?_
      rintro _ ⟨t, _, rfl⟩
      dsimp only; rw [hind t]; exact hbdd t
    let Q_K : Ω → ℝ := fun ω ↦ ∫ s in Set.Ioc 0 T, (H_K K s ω) ^ 2 ∂nnvolume
    have hQK_nn (ω : Ω) : 0 ≤ Q_K ω := integral_nonneg fun _ ↦ sq_nonneg _
    have hQK_aem : AEStronglyMeasurable Q_K P := aestronglyMeasurable_itoQuadraticVar (hH_K K) T
    have hae_QK_le : Q_K ≤ᵐ[P] Q := by
      filter_upwards [((hH_K K).memLp_timeMeasure T).integrable_sq.prod_left_ae,
        (hH.memLp_timeMeasure T).integrable_sq.prod_left_ae] with ω h1 h2
      have h1' : IntegrableOn (fun s ↦ (H_K K s ω) ^ 2) (Set.Ioc 0 T) nnvolume := by
        simpa only [IntegrableOn, Function.uncurry_apply_pair, timeMeasure_def, nnvolume_def]
          using h1
      have h2' : IntegrableOn (fun s ↦ (H s ω) ^ 2) (Set.Ioc 0 T) nnvolume := by
        simpa only [IntegrableOn, Function.uncurry_apply_pair, timeMeasure_def, nnvolume_def]
          using h2
      refine integral_mono h1' h2' fun s ↦ ?_
      dsimp only [H_K]; split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    have hae_QKp_le : (fun ω ↦ Q_K ω ^ (p / 2)) ≤ᵐ[P] fun ω ↦ Q ω ^ (p / 2) :=
      hae_QK_le.mono fun ω hω ↦ Real.rpow_le_rpow (hQK_nn ω) hω (half_pos hp0).le
    have hQK_int : Integrable (fun ω ↦ Q_K ω ^ (p / 2)) P := by
      refine hQ_int.mono' ((hQK_aem.aemeasurable.pow_const (p / 2)).aestronglyMeasurable) ?_
      filter_upwards [hae_QKp_le] with ω hω
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (hQK_nn ω) _)]
    have hbdg_K : ∫ ω, M_K K ω ^ p ∂P ≤ brownianBdgConst p * ∫ ω, Q ω ^ (p / 2) ∂P :=
      (hW.bdg_of_memLp hc (hH_K K) T hp hQK_int hMK_lp).trans
        (mul_le_mul_of_nonneg_left (integral_mono_ae hQK_int hQ_int hae_QKp_le)
          (brownianBdgConst_pos ((one_lt_two : (1 : ℝ) < 2).trans_le hp)).le)
    have hMKp_int : Integrable (fun ω ↦ M_K K ω ^ p) P := by
      refine ((hMK_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr
        ((hMK_nn K).mono fun ω hω ↦ ?_))
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg hω]
    have hlint_eq : ∫⁻ ω, ‖M_K K ω‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, M_K K ω ^ p ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hMKp_int
        ((hMK_nn K).mono fun _ hω ↦ Real.rpow_nonneg hω p)]
      refine lintegral_congr_ae ((hMK_nn K).mono fun ω hω ↦ ?_)
      dsimp only; rw [Real.eNorm_eq_ofReal hω, ENNReal.ofReal_rpow_of_nonneg hω hp0.le]
    rw [hlint_eq]; exact ENNReal.ofReal_le_ofReal hbdg_K
  have hae_lim : ∀ᵐ ω ∂P, Filter.liminf (fun K : ℕ ↦ ‖M_K K ω‖ₑ ^ p) atTop = ‖M ω‖ₑ ^ p := by
    filter_upwards [ae_all_iff.mpr hρ_agree, ae_all_iff.mpr hIK_indist] with ω hagree hind
    have hev : ∀ᶠ K : ℕ in atTop, M_K K ω = M ω := by
      refine (eventually_ge_atTop (Nat.ceil (M ω))).mono fun K hK ↦ ?_
      have hM_le_K : M ω ≤ (K : ℝ) := (Nat.le_ceil (M ω)).trans (by exact_mod_cast hK)
      have hcongr_set : ((fun t ↦ |I_K K t ω|) '' Set.Icc 0 T) =
          ((fun t ↦ |I t ω|) '' Set.Icc 0 T) := by
        ext y; constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩ <;>
          · dsimp only; rw [hind K t, hagree K T hM_le_K t ht]
      dsimp only [M_K, M]; rw [hcongr_set]
    exact Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' (hev.mono fun K hK ↦ by simp [hK]))
  have hfatou : ∫⁻ ω, ‖M ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (brownianBdgConst p * ∫ ω, Q ω ^ (p / 2) ∂P) := by
    calc ∫⁻ ω, ‖M ω‖ₑ ^ p ∂P
        = ∫⁻ ω, Filter.liminf (fun K : ℕ ↦ ‖M_K K ω‖ₑ ^ p) atTop ∂P :=
          lintegral_congr_ae (hae_lim.mono fun _ h ↦ h.symm)
      _ ≤ Filter.liminf (fun K : ℕ ↦ ∫⁻ ω, ‖M_K K ω‖ₑ ^ p ∂P) atTop :=
          lintegral_liminf_le' fun K ↦ (hMK_aem K).aemeasurable.eNorm.pow_const p
      _ ≤ ENNReal.ofReal (brownianBdgConst p * ∫ ω, Q ω ^ (p / 2) ∂P) :=
          Filter.liminf_le_of_frequently_le' (Frequently.of_forall hMK_lint_le)
  have hM_lp : MemLp M (ENNReal.ofReal p) P :=
    memLp_mk_of_lintegral hp0 hM_aem (hfatou.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hM_lp, ?_⟩
  rw [eLpNorm_ofReal_rpow_integral_eq hp0 hM_nn hM_lp, ← ENNReal.ofReal_le_ofReal_iff hB_nn,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
    ENNReal.ofReal_toReal hM_lp.eLpNorm_ne_top,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hM_aem,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  exact hfatou

end BdgProof

section BdgPublic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ}

/-- Running maximum `sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)` of a Brownian Itô
integral belongs to `L^p(P)` (`2 ≤ p`) whenever `∫ s in Ioc 0 T, (H s ω) ^ 2` lies in
`L^{p/2}(P)`. -/
theorem memLp_sSup_abs_itoIntegral_ofReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0)
    {p : ℝ} (hp : 2 ≤ p)
    (hQ_int : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2)) P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal p) P :=
  (hW.memLp_and_bdg_of_stopping hc hH T hp hQ_int).1

/-- **Continuous-time Burkholder–Davis–Gundy `L^p` maximal inequality (`2 ≤ p`)** for the
Brownian Itô stochastic integral on `[0, T]`. -/
theorem integral_rpow_sSup_abs_itoIntegral_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0)
    {p : ℝ} (hp : 2 ≤ p)
    (hQ_int : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2)) P) :
    ∫ ω, (sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
      brownianBdgConst p *
        ∫ ω, (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2) ∂P :=
  (hW.memLp_and_bdg_of_stopping hc hH T hp hQ_int).2

/-- **Time-integral Hölder corollary of the `L^p` Burkholder–Davis–Gundy inequality (`2 ≤ p`)**. -/
theorem integral_rpow_sSup_abs_itoIntegral_le_integral_time (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0)
    {p : ℝ} (hp : 2 ≤ p)
    (hH_lp : MemLp (Function.uncurry H) (ENNReal.ofReal p) ((timeMeasure T).prod P)) :
    ∫ ω, (sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
      brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) *
        ∫ z, |H z.1 z.2| ^ p ∂((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hH_pow_int : Integrable (fun z : ℝ≥0 × Ω ↦ |H z.1 z.2| ^ p) ((timeMeasure T).prod P) :=
    (hH_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr (.of_forall fun z ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, Function.uncurry_apply_pair])
  have hsec_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, |H s ω| ^ p ∂nnvolume) P :=
    hH_pow_int.integral_prod_right.congr (.of_forall fun _ ↦ by
      dsimp only; rw [timeMeasure_def, nnvolume_def])
  have hQ_nn (ω : Ω) : 0 ≤ ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hQ_aem : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) P :=
    aestronglyMeasurable_itoQuadraticVar hH T
  have hae_holder : ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2) ≤
        (T : ℝ) ^ (p / 2 - 1) * ∫ s in Set.Ioc 0 T, |H s ω| ^ p ∂nnvolume := by
    rcases eq_or_lt_of_le hp with rfl | hp_gt
    · exact .of_forall fun ω ↦ by
        rw [show (2 : ℝ) / 2 = 1 by norm_num]; simp [sq_abs]
    · have hp2_pos : 0 < p / 2 := half_pos hp0
      have hconj : Real.HolderConjugate (p / 2) ((p / 2) / (p / 2 - 1)) :=
        Real.holderConjugate_iff.mpr ⟨by linarith, by
          field_simp [(by linarith : p / 2 ≠ 0), (by linarith : p / 2 - 1 ≠ 0)]; ring⟩
      let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc 0 T)
      have hμT_fin : IsFiniteMeasure μT := by
        rw [show μT = timeMeasure T by dsimp only [μT]; rw [timeMeasure_def, nnvolume_def]]
        infer_instance
      have hμT_univ : μT.real Set.univ = (T : ℝ) := by
        dsimp only [μT]
        rw [Measure.real, Measure.restrict_apply_univ, nnvolume_Ioc, ENNReal.coe_toReal, tsub_zero]
      filter_upwards [(hH.memLp_timeMeasure T).integrable_sq.prod_left_ae,
        hH_pow_int.prod_left_ae] with ω hHsq_ω hint_p_ω
      have hHsq_ω' : Integrable (fun s ↦ (H s ω) ^ 2) μT := by
        simpa [μT, timeMeasure_def, nnvolume_def] using hHsq_ω
      have hint_p_ω' : Integrable (fun s ↦ |H s ω| ^ p) μT := by
        simpa [μT, timeMeasure_def, nnvolume_def] using hint_p_ω
      have hmem_sq : MemLp (fun s ↦ (H s ω) ^ 2) (ENNReal.ofReal (p / 2)) μT := by
        refine memLp_mk_of_lintegral hp2_pos hHsq_ω'.aestronglyMeasurable ?_
        have hcongr : (fun s ↦ ‖(H s ω) ^ 2‖ₑ ^ (p / 2)) =
            fun s ↦ ENNReal.ofReal (|H s ω| ^ p) := by
          ext s; rw [Real.eNorm_eq_ofReal (sq_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hp2_pos.le,
            ← sq_abs, ← Real.rpow_natCast |H s ω| 2, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _),
            show (2 : ℝ) * (p / 2) = p by ring]
        rw [hcongr]
        exact (hasFiniteIntegral_iff_ofReal
          (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hint_p_ω'.2
      have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
        (.of_forall fun s ↦ sq_nonneg (H s ω)) (.of_forall fun _ ↦ zero_le_one)
        hmem_sq (memLp_const (1 : ℝ))
      simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, hμT_univ] at hholder
      have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hholder hp2_pos.le
      rw [Real.mul_rpow
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _) _)
          (Real.rpow_nonneg NNReal.zero_le_coe _),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _),
        one_div_mul_cancel hp2_pos.ne', Real.rpow_one, ← Real.rpow_mul NNReal.zero_le_coe,
        show 1 / ((p / 2) / (p / 2 - 1)) * (p / 2) = p / 2 - 1 by
          field_simp [hp2_pos.ne', (by linarith : p / 2 - 1 ≠ 0)], mul_comm] at hrpow
      refine hrpow.trans_eq ?_; congr 2; ext s
      rw [← sq_abs, ← Real.rpow_natCast |H s ω| 2, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _),
        show (2 : ℝ) * (p / 2) = p by ring]
  have hQ_int : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2)) P :=
    (hsec_int.const_mul ((T : ℝ) ^ (p / 2 - 1))).mono'
      ((hQ_aem.aemeasurable.pow_const (p / 2)).aestronglyMeasurable)
      (hae_holder.mono fun ω hω ↦ by
        rwa [Real.norm_of_nonneg (Real.rpow_nonneg (hQ_nn ω) _)])
  calc ∫ ω, (sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)) ^ p ∂P
      ≤ brownianBdgConst p *
          ∫ ω, (∫ s in Set.Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ (p / 2) ∂P :=
        hW.integral_rpow_sSup_abs_itoIntegral_le hc hH T hp hQ_int
    _ ≤ brownianBdgConst p *
          ∫ ω, (T : ℝ) ^ (p / 2 - 1) * ∫ s in Set.Ioc 0 T, |H s ω| ^ p ∂nnvolume ∂P :=
        mul_le_mul_of_nonneg_left (integral_mono_ae hQ_int (hsec_int.const_mul _) hae_holder)
          (brownianBdgConst_pos ((one_lt_two : (1 : ℝ) < 2).trans_le hp)).le
    _ = brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) *
          ∫ z, |H z.1 z.2| ^ p ∂((timeMeasure T).prod P) := by
        rw [integral_const_mul, ← mul_assoc]; congr 1
        simp_rw [nnvolume_def, ← timeMeasure_def]
        exact (integral_prod_symm (fun z : ℝ≥0 × Ω ↦ |H z.1 z.2| ^ p) hH_pow_int).symm

end BdgPublic
end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

/-- **Domain-authentic Wiener space witness** for the continuous-time Burkholder–Davis–Gundy `L^p`
maximal inequality (`2 ≤ p`): on the canonical Wiener probability space carrying standard Brownian
motion `gluedWienerProcess`, every constant integrand `H ≡ 1` admits a continuous-time Brownian Itô
integral satisfying the `L^p` BDG upper bound on `[0, T]`. -/
theorem exists_isBrownianItoIntegral_rpow_sSup_le (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : @Filtration Ω ℝ≥0 _ mΩ)
      (W H I : ℝ≥0 → Ω → ℝ),
      @TauCeti.Probability.IsFilteredPreBrownianReal Ω mΩ ℱ W P ∧
      @BrownianIntegrable Ω mΩ ℱ P H ∧
      @IsBrownianItoIntegral Ω mΩ ℱ W P H I ∧
      ∫ ω, (sSup ((fun t ↦ |I t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤
        brownianBdgConst p * (T : ℝ) ^ (p / 2 - 1) *
          ∫ z, |H z.1 z.2| ^ p ∂((timeMeasure T).prod P) := by
  have hm : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let hW :=
    isBrownianReal_gluedWienerProcess.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hm
  have hH : BrownianIntegrable (Filtration.natural gluedWienerProcess hm) stdWienerInfinitePi
      (fun _ _ ↦ (1 : ℝ)) := ⟨stronglyMeasurable_const, fun _ ↦ memLp_const 1⟩
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, _,
    gluedWienerProcess, _, hW.itoIntegral (fun _ _ ↦ 1), hW, hH,
    hW.isBrownianItoIntegral_itoIntegral (.of_forall continuous_gluedWienerProcess) hH,
    hW.integral_rpow_sSup_abs_itoIntegral_le_integral_time
      (.of_forall continuous_gluedWienerProcess) hH T hp (memLp_const 1)⟩

end ProbabilityTheory
end BrownianBdg
