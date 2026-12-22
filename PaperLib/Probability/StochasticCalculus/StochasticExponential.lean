module

public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import TauCeti.Probability.BrownianMotion.ExponentialMartingale

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Doléans–Dade Stochastic Exponentials

This module defines and develops the basic calculus and bounded-integrand martingale theory of the
continuous Brownian Doléans–Dade stochastic exponential directly on
`TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral` and
`ProbabilityTheory.itoQuadVar`, without opaque proxy predicates or usual-conditions hypotheses:

1. **Definitions and algebraic calculus**: `ProbabilityTheory.doleansDadeExp` and
   `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp`, strict positivity, time-zero
   normalization, reduction to `TauCeti.Probability.exponentialMartingale` on constant integrands,
   stopping-time commutation, Yor's multiplicative identity, and the real power identity.
2. **Bounded-integrand `L²`-martingales**: passing from discrete-grid exponential martingales
   along clamped `L²`-approximating simple holdings proves that `hW.stochasticExp H` is a true
   `L²`-martingale with `∫ (Z_t)^2 ≤ exp (K^2 t)` for every uniformly bounded predictable
   integrand `H`.
3. **Uniform-integrability and quadratic-variation convergence tools**: set-integral passage
   to the limit under uniform `Lᵖ` bounds (via `TauCeti.unifIntegrable_of_lintegral_ofReal_le`),
   and convergence in measure of `itoQuadVar` under `L²` convergence of integrands.

## Main declarations

* `MeasureTheory.tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le`,
  `ProbabilityTheory.tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm`,
  `ProbabilityTheory.exists_seq_simpleHolding_bdd_tendsto_eLpNorm`.
* `ProbabilityTheory.doleansDadeExp`, `ProbabilityTheory.doleansDadeExp_def`,
  `ProbabilityTheory.doleansDadeExp_apply`, `ProbabilityTheory.doleansDadeExp_pos`,
  `ProbabilityTheory.doleansDadeExp_nonneg`, `ProbabilityTheory.doleansDadeExp_zero`,
  `ProbabilityTheory.stoppedProcess_doleansDadeExp`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_def`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_apply`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_const_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stoppedProcess_itoQuadVar_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stoppedProcess_stochasticExp_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_mul_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_rpow_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_stochasticExp_of_bdd`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Uniform-integrability and quadratic-variation convergence tools -/

namespace MeasureTheory

/-- An a.e.-convergent sequence of `Lᵖ`-bounded (`p > 1`) functions into a real normed space on a
finite measure space converges in `L¹(P)`, so its integrals over any set converge to the limit's
integral. -/
theorem tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → Ω → E} {g : Ω → E}
    {p : ℝ} (hp : 1 < p) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) P)
    (hbound : ∀ n, ∫⁻ ω, ‖f n ω‖ₑ ^ p ∂P ≤ B)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    Integrable g P ∧ (∫⁻ ω, ‖g ω‖ₑ ^ p ∂P ≤ B) ∧ ∀ s : Set Ω,
      Tendsto (fun n ↦ ∫ ω in s, f n ω ∂P) atTop (𝓝 (∫ ω in s, g ω ∂P)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hg_meas : AEStronglyMeasurable g P := aestronglyMeasurable_of_tendsto_ae atTop hf_meas hlim
  have hg_rpow : ∫⁻ ω, ‖g ω‖ₑ ^ p ∂P ≤ B := by
    have hlim_rpow : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖f n ω‖ₑ ^ p) atTop (𝓝 (‖g ω‖ₑ ^ p)) :=
      hlim.mono fun ω hω ↦
        (ENNReal.continuous_rpow_const.tendsto _).comp hω.eNorm
    calc ∫⁻ ω, ‖g ω‖ₑ ^ p ∂P
        = ∫⁻ ω, liminf (fun n ↦ ‖f n ω‖ₑ ^ p) atTop ∂P :=
          lintegral_congr_ae (hlim_rpow.mono fun ω hω ↦ hω.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ‖f n ω‖ₑ ^ p ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (hf_meas n).eNorm.pow_const p
      _ ≤ liminf (fun _ : ℕ ↦ B) atTop := liminf_le_liminf (.of_forall hbound)
      _ = B := liminf_const B
  have hg_memLp_p : MemLp g (ENNReal.ofReal p) P :=
    (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hg_meas).mpr <| by
      rw [ENNReal.toReal_ofReal hp0.le]
      exact hg_rpow.trans_lt hB.lt_top
  have hg_memLp : MemLp g 1 P :=
    hg_memLp_p.mono_exponent (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)
  have hUI : UnifIntegrable f 1 P :=
    unifIntegrable_of_lintegral_ofReal_le (Φ := fun t ↦ t ^ p)
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).congr' <| by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact Real.rpow_sub_one ht.ne' p)
      hf_meas hB fun n ↦ by
        refine (lintegral_congr fun ω ↦ ?_).trans_le (hbound n)
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  have hL1 : Tendsto (fun n ↦ eLpNorm (f n - g) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf_meas hg_memLp hUI hlim
  have hL1_real : Tendsto (fun n ↦ (eLpNorm (f n - g) 1 P).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
  have hf_int : ∀ n, Integrable (f n) P := fun n ↦ by
    have hmem : MemLp (f n) (ENNReal.ofReal p) P :=
      (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top (hf_meas n)).mpr <| by
        rw [ENNReal.toReal_ofReal hp0.le]
        exact (hbound n).trans_lt hB.lt_top
    exact memLp_one_iff_integrable.mp
      (hmem.mono_exponent (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le))
  refine ⟨memLp_one_iff_integrable.mp hg_memLp, hg_rpow, fun s ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hL1_real
  have hint_diff : Integrable (f n - g) P := (hf_int n).sub (memLp_one_iff_integrable.mp hg_memLp)
  rw [← integral_sub (hf_int n).integrableOn (memLp_one_iff_integrable.mp hg_memLp).integrableOn]
  calc ‖∫ ω in s, f n ω - g ω ∂P‖
      ≤ ∫ ω in s, ‖f n ω - g ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖f n ω - g ω‖ ∂P :=
        setIntegral_le_integral hint_diff.norm (.of_forall fun _ ↦ norm_nonneg _)
    _ = (eLpNorm (f n - g) 1 P).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hint_diff,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        rfl

end MeasureTheory

namespace ProbabilityTheory

/-- If `h_m → H` in `L²((timeMeasure t).prod P)`, then `itoQuadVar (h_m) t → itoQuadVar H t` in
`L¹(P)` (hence in measure). -/
theorem tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {h : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hh : ∀ m, MemLp (Function.uncurry (h m)) 2 ((timeMeasure t).prod P))
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure t).prod P))
    (ht : Tendsto (fun m ↦ eLpNorm (Function.uncurry (h m) - Function.uncurry H) 2
      ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun m ω ↦ itoQuadVar (h m) t ω) atTop (fun ω ↦ itoQuadVar H t ω) := by
  have hL1 : Tendsto (fun m ↦ eLpNorm (fun ω ↦ itoQuadVar (h m) t ω - itoQuadVar H t ω) 1 P)
      atTop (𝓝 0) := by
    have hsum_le : ∀ m, eLpNorm (Function.uncurry (h m) + Function.uncurry H) 2
        ((timeMeasure t).prod P) ≤
        eLpNorm (Function.uncurry (h m) - Function.uncurry H) 2 ((timeMeasure t).prod P) +
        2 * eLpNorm (Function.uncurry H) 2 ((timeMeasure t).prod P) := fun m ↦ by
      have heq : Function.uncurry (h m) + Function.uncurry H =
          (Function.uncurry (h m) - Function.uncurry H) + (2 : ℝ) • Function.uncurry H := by
        ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      refine (eLpNorm_add_le one_le_two).trans ?_
      rw [eLpNorm_const_smul]
      simp [Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    have hupper : Tendsto (fun m ↦
        eLpNorm (Function.uncurry (h m) - Function.uncurry H) 2 ((timeMeasure t).prod P) *
          (eLpNorm (Function.uncurry (h m) - Function.uncurry H) 2 ((timeMeasure t).prod P) +
            2 * eLpNorm (Function.uncurry H) 2 ((timeMeasure t).prod P))) atTop (𝓝 0) := by
      have hfin : 0 + 2 * eLpNorm (Function.uncurry H) 2 ((timeMeasure t).prod P) ≠ ∞ := by
        simp only [zero_add]
        exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hH.eLpNorm_ne_top
      simpa only [zero_mul] using ENNReal.Tendsto.mul ht (Or.inr hfin)
        (ht.add tendsto_const_nhds) (Or.inr ENNReal.zero_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ bot_le) fun m ↦ ?_
    have hdiff_meas : AEStronglyMeasurable (fun ω ↦ itoQuadVar (h m) t ω - itoQuadVar H t ω) P := by
      have h1 : AEStronglyMeasurable (fun ω ↦ itoQuadVar (h m) t ω) P :=
        (hh m).integrable_sq.integral_prod_right.aestronglyMeasurable.congr
          (.of_forall fun ω ↦ by
            dsimp only; rw [itoQuadVar_apply, timeMeasure_def, nnvolume_def]; rfl)
      have h2 : AEStronglyMeasurable (fun ω ↦ itoQuadVar H t ω) P :=
        hH.integrable_sq.integral_prod_right.aestronglyMeasurable.congr
          (.of_forall fun ω ↦ by
            dsimp only; rw [itoQuadVar_apply, timeMeasure_def, nnvolume_def]; rfl)
      exact h1.sub h2
    rw [eLpNorm_one_eq_lintegral_eNorm hdiff_meas]
    have hae_hm : ∀ᵐ ω ∂P, Integrable (fun s ↦ (h m s ω) ^ 2) (timeMeasure t) :=
      (hh m).integrable_sq.prod_left_ae
    have hae_H : ∀ᵐ ω ∂P, Integrable (fun s ↦ (H s ω) ^ 2) (timeMeasure t) :=
      hH.integrable_sq.prod_left_ae
    have hstep1 : ∫⁻ ω, ‖itoQuadVar (h m) t ω - itoQuadVar H t ω‖ₑ ∂P ≤
        ∫⁻ p : ℝ≥0 × Ω, ‖(h m p.1 p.2 - H p.1 p.2)‖ₑ * ‖(h m p.1 p.2 + H p.1 p.2)‖ₑ
          ∂((timeMeasure t).prod P) := by
      rw [lintegral_prod_symm
        (fun p : ℝ≥0 × Ω ↦ ‖h m p.1 p.2 - H p.1 p.2‖ₑ * ‖h m p.1 p.2 + H p.1 p.2‖ₑ)
        (((hh m).sub hH).aestronglyMeasurable.eNorm.mul
          ((hh m).add hH).aestronglyMeasurable.eNorm)]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_hm, hae_H] with ω hωm hωH
      have hq1 : itoQuadVar (h m) t ω = ∫ s, (h m s ω) ^ 2 ∂(timeMeasure t) := by
        rw [itoQuadVar_apply, timeMeasure_def, nnvolume_def]
      have hq2 : itoQuadVar H t ω = ∫ s, (H s ω) ^ 2 ∂(timeMeasure t) := by
        rw [itoQuadVar_apply, timeMeasure_def, nnvolume_def]
      rw [hq1, hq2, ← integral_sub hωm hωH]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      refine lintegral_congr fun s ↦ ?_
      rw [show (h m s ω) ^ 2 - (H s ω) ^ 2 = (h m s ω - H s ω) * (h m s ω + H s ω) by ring,
        eNorm_mul]
    have hcs : ∫⁻ p : ℝ≥0 × Ω, ‖(h m p.1 p.2 - H p.1 p.2)‖ₑ * ‖(h m p.1 p.2 + H p.1 p.2)‖ₑ
        ∂((timeMeasure t).prod P) ≤
        eLpNorm (Function.uncurry (h m) - Function.uncurry H) 2 ((timeMeasure t).prod P) *
          eLpNorm (Function.uncurry (h m) + Function.uncurry H) 2 ((timeMeasure t).prod P) := by
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq ((timeMeasure t).prod P)
        (Real.HolderConjugate.two_two)
        (((hh m).sub hH).aestronglyMeasurable.eNorm)
        (((hh m).add hH).aestronglyMeasurable.eNorm)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
          ((hh m).sub hH).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
          ((hh m).add hH).aestronglyMeasurable]
      have hhol' : ∫⁻ p : ℝ≥0 × Ω,
          ‖h m p.1 p.2 - H p.1 p.2‖ₑ * ‖h m p.1 p.2 + H p.1 p.2‖ₑ ∂((timeMeasure t).prod P) ≤
          (∫⁻ a : ℝ≥0 × Ω, ‖(Function.uncurry (h m) - Function.uncurry H) a‖ₑ ^ (2 : ℝ)
            ∂((timeMeasure t).prod P)) ^ (1 / (2 : ℝ)) *
          (∫⁻ a : ℝ≥0 × Ω, ‖(Function.uncurry (h m) + Function.uncurry H) a‖ₑ ^ (2 : ℝ)
            ∂((timeMeasure t).prod P)) ^ (1 / (2 : ℝ)) := by
        refine (lintegral_congr
          (g := fun a ↦ ‖(Function.uncurry (h m) - Function.uncurry H) a‖ₑ *
            ‖(Function.uncurry (h m) + Function.uncurry H) a‖ₑ)
          fun ⟨s, ω⟩ ↦ rfl).trans_le ?_
        simpa only [Pi.mul_apply] using hhol
      simpa only [ENNReal.toReal_ofNat] using hhol'.trans_eq (by norm_num)
    refine hstep1.trans (hcs.trans ?_)
    gcongr
    exact hsum_le m
  exact tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero hL1

end ProbabilityTheory

/-! ### Private clamping and grid-exponential helpers -/

section PrivateHelpers

/-- Clamping into `[-K, K]` is nonexpansive relative to any target in `[-K, K]`. -/
private lemma abs_clamp_sub_le {K x y : ℝ} (hK : 0 ≤ K) (hy : |y| ≤ K) :
    |max (-K) (min K x) - y| ≤ |x - y| := by
  rw [abs_le] at hy
  by_cases h1 : K ≤ x
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · push Not at h1
    rw [min_eq_right h1.le]
    by_cases h2 : x ≤ -K
    · rw [max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · push Not at h2
      rw [max_eq_right h2.le]

/-- Clamping into `[-K, K]` has absolute value bounded by both `K` and `|x|`. -/
private lemma abs_clamp_le {K x : ℝ} (hK : 0 ≤ K) :
    |max (-K) (min K x)| ≤ K ∧ |max (-K) (min K x)| ≤ |x| := by
  refine ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  simpa only [sub_zero] using abs_clamp_sub_le (y := 0) hK (by simpa [abs_zero] using hK)

/-- Single-interval Doléans–Dade exponential factor
`exp (c ω * (W r₂ ω - W r₁ ω) - (1 / 2) * (c ω) ^ 2 * (r₂ - r₁))`. -/
private def gridExpFactor {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (r₁ r₂ : ℝ≥0) (c : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (c ω * (W r₂ ω - W r₁ ω) - (1 / 2) * (c ω) ^ 2 * ((r₂ : ℝ) - (r₁ : ℝ)))

private lemma lintegral_exp_sub_half_sq_gaussianReal (v : ℝ≥0) (c : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (c * y - (1 / 2) * c ^ 2 * (v : ℝ)))
      ∂gaussianReal 0 v = 1 := by
  have heq : (fun y : ℝ ↦ Real.exp (c * y - (1 / 2) * c ^ 2 * (v : ℝ))) =
      fun y ↦ Real.exp (-((1 / 2) * c ^ 2 * (v : ℝ))) * Real.exp (c * y) := by
    ext y; rw [← Real.exp_add]; congr 1; ring
  have hint : Integrable (fun y : ℝ ↦ Real.exp (c * y - (1 / 2) * c ^ 2 * (v : ℝ)))
      (gaussianReal 0 v) := by
    rw [heq]
    exact (integrable_exp_mul_gaussianReal c).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le), heq,
    integral_const_mul]
  have hmgf : ∫ y, Real.exp (c * y) ∂gaussianReal 0 v = Real.exp ((v : ℝ) * c ^ 2 / 2) := by
    have h := congr_fun (mgf_id_gaussianReal (μ := 0) (v := v)) c
    simpa [mgf] using h
  rw [hmgf, ← Real.exp_add]
  have h0 : -((1 / 2) * c ^ 2 * (v : ℝ)) + (v : ℝ) * c ^ 2 / 2 = 0 := by ring
  rw [h0, Real.exp_zero, ENNReal.ofReal_one]

private lemma lintegral_mul_gridExpFactor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {r₁ r₂ : ℝ≥0} (hr : r₁ ≤ r₂)
    {X : Ω → ℝ≥0∞} {c : Ω → ℝ} (hX : Measurable[ℱ r₁] X) (hc : Measurable[ℱ r₁] c) :
    ∫⁻ ω, X ω * ENNReal.ofReal (gridExpFactor W r₁ r₂ c ω) ∂P = ∫⁻ ω, X ω ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hXc : Measurable[ℱ r₁] (fun ω ↦ (X ω, c ω)) := hX.prodMk hc
  have hXc_m : Measurable (fun ω ↦ (X ω, c ω)) := hXc.mono (ℱ.le r₁) le_rfl
  have hΔ_m : Measurable (W r₂ - W r₁) :=
    ((hW.adapted r₂).mono (ℱ.le r₂) le_rfl).sub ((hW.adapted r₁).mono (ℱ.le r₁) le_rfl)
  have hindep : IndepFun (fun ω ↦ (X ω, c ω)) (W r₂ - W r₁) P :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (hW.indep_sub hr).symm hXc.comap_le)
  have hmap : Measure.map (fun ω ↦ ((X ω, c ω), (W r₂ - W r₁) ω)) P =
      (Measure.map (fun ω ↦ (X ω, c ω)) P).prod (gaussianReal 0 (r₂ - r₁)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXc_m.aemeasurable hΔ_m.aemeasurable).mp hindep,
      (hW.hasLaw_sub_of_le hr).map_eq]
  let g : (ℝ≥0∞ × ℝ) × ℝ → ℝ≥0∞ := fun p ↦
    p.1.1 * ENNReal.ofReal (Real.exp (p.1.2 * p.2 - (1 / 2) * p.1.2 ^ 2 * ((r₂ - r₁ : ℝ≥0) : ℝ)))
  have hg_meas : Measurable g :=
    measurable_fst.fst.mul (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((measurable_fst.snd.mul measurable_snd).sub
        ((measurable_const.mul (measurable_fst.snd.pow_const 2)).mul measurable_const))))
  have hrew : (fun ω ↦ X ω * ENNReal.ofReal (gridExpFactor W r₁ r₂ c ω)) =
      fun ω ↦ g ((X ω, c ω), (W r₂ - W r₁) ω) := by
    ext ω
    simp only [g, gridExpFactor, Pi.sub_apply, NNReal.coe_sub hr]
  rw [hrew, ← lintegral_map hg_meas (hXc_m.prodMk hΔ_m), hmap,
    lintegral_prod g hg_meas.aemeasurable]
  have hinner : ∀ xc : ℝ≥0∞ × ℝ,
      ∫⁻ y, g (xc, y) ∂gaussianReal 0 (r₂ - r₁) = xc.1 := fun ⟨x, c₀⟩ ↦ by
    simp only [g]
    have hm : Measurable (fun y : ℝ ↦
        ENNReal.ofReal (Real.exp (c₀ * y - (1 / 2) * c₀ ^ 2 * ((r₂ - r₁ : ℝ≥0) : ℝ)))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.mul measurable_id).sub measurable_const))
    rw [lintegral_const_mul _ hm, lintegral_exp_sub_half_sq_gaussianReal, mul_one]
  simp_rw [hinner]
  exact lintegral_map measurable_fst hXc_m

private lemma lintegral_mul_sq_gridExpFactor_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {r₁ r₂ : ℝ≥0} (hr : r₁ ≤ r₂)
    {X : Ω → ℝ≥0∞} {c : Ω → ℝ} {K : ℝ}
    (hX : Measurable[ℱ r₁] X) (hc : Measurable[ℱ r₁] c) (hb : ∀ ω, |c ω| ≤ K) :
    ∫⁻ ω, X ω * ENNReal.ofReal ((gridExpFactor W r₁ r₂ c ω) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (K ^ 2 * ((r₂ : ℝ) - (r₁ : ℝ)))) * ∫⁻ ω, X ω ∂P := by
  have hrew : (fun ω ↦ X ω * ENNReal.ofReal ((gridExpFactor W r₁ r₂ c ω) ^ 2)) =
      fun ω ↦ (X ω * ENNReal.ofReal (Real.exp ((c ω) ^ 2 * ((r₂ : ℝ) - (r₁ : ℝ))))) *
        ENNReal.ofReal (gridExpFactor W r₁ r₂ (fun ω' ↦ 2 * c ω') ω) := by
    ext ω
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    simp only [gridExpFactor, sq, ← Real.exp_add]
    congr 1; ring
  have hX' : Measurable[ℱ r₁]
      (fun ω ↦ X ω * ENNReal.ofReal (Real.exp ((c ω) ^ 2 * ((r₂ : ℝ) - (r₁ : ℝ))))) :=
    hX.mul (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((hc.pow_const 2).mul measurable_const)))
  have hc2 : Measurable[ℱ r₁] (fun ω' ↦ 2 * c ω') := measurable_const.mul hc
  rw [hrew, lintegral_mul_gridExpFactor hW hr hX' hc2,
    ← lintegral_const_mul _ (hX.mono (ℱ.le r₁) le_rfl)]
  refine lintegral_mono fun ω ↦ ?_
  rw [mul_comm (X ω)]
  have hsq : (c ω) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs (c ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2
  have hr' : 0 ≤ (r₂ : ℝ) - (r₁ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr)
  gcongr

/-- Martingale set-integral identity, unit expectation, and uniform `L²` bound for the stochastic
exponential of a bounded `simpleHolding`. -/
private lemma simpleHolding_exp_grid_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {K : ℝ}
    (hτ0 : τ 0 = 0) (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∀ ω, |a j ω| ≤ K) {s t : ℝ≥0} (hst : s ≤ t) :
    let Z : ℝ≥0 → Ω → ℝ := fun u ω ↦ Real.exp (simpleGains τ n a W u ω -
      (1 / 2) * itoQuadVar (simpleHolding τ n a) u ω)
    (∀ A, MeasurableSet[ℱ s] A → ∫ ω in A, Z t ω ∂P = ∫ ω in A, Z s ω ∂P) ∧
      (∫ ω, Z t ω ∂P = 1) ∧
      MemLp (Z t) 2 P ∧
      (∫ ω, (Z t ω) ^ 2 ∂P ≤ Real.exp (K ^ 2 * (t : ℝ))) := by
  intro Z
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let G : ℕ → ℝ≥0 → Ω → ℝ := fun k u ω ↦
    ∏ j ∈ Finset.range k, gridExpFactor W (min (τ j) u) (min (τ (j + 1)) u) (a j) ω
  have hG_pos (k : ℕ) (u : ℝ≥0) (ω : Ω) : 0 < G k u ω :=
    Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hZ_eq : ∀ u ω, Z u ω = G n u ω := fun u ω ↦ by
    dsimp only [Z, G]
    rw [itoQuadVar_apply, nnvolume_def, setIntegral_sq_simpleHolding hτ a u ω, simpleGains_def,
      Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [gridExpFactor]
    rw [min_comm (τ (j + 1)) u, min_comm (τ j) u, NNReal.coe_min, NNReal.coe_min,
      min_comm (τ (j + 1) : ℝ) (u : ℝ), min_comm (τ j : ℝ) (u : ℝ)]
    congr 1; ring
  have hG_meas : ∀ k ≤ n, ∀ u : ℝ≥0, Measurable[ℱ (min (τ k) u)] (G k u) := by
    intro k
    induction k with
    | zero => intro _ u; exact measurable_const
    | succ k ih =>
      intro hk u
      have hτk : τ k ≤ τ (k + 1) :=
        hτ (mem_Iic.mpr (by omega)) (mem_Iic.mpr hk) (Nat.le_succ k)
      have hmin_le : min (τ k) u ≤ min (τ (k + 1)) u := min_le_min_right u hτk
      have hstep : (G (k + 1) u) = fun ω ↦
          G k u ω * gridExpFactor W (min (τ k) u) (min (τ (k + 1)) u) (a k) ω := by
        ext ω; exact Finset.prod_range_succ _ k
      rw [hstep]
      refine ((ih (by omega) u).mono (ℱ.mono hmin_le) le_rfl).mul ?_
      by_cases hu : u ≤ τ k
      · have h1 : min (τ k) u = u := min_eq_right hu
        have h2 : min (τ (k + 1)) u = u := min_eq_right (hu.trans hτk)
        have hconst : gridExpFactor W (min (τ k) u) (min (τ (k + 1)) u) (a k) = fun _ ↦ 1 := by
          ext ω; simp [gridExpFactor, h1, h2]
        rw [hconst]; exact measurable_const
      · push Not at hu
        have htk_le : τ k ≤ min (τ (k + 1)) u := le_min hτk hu.le
        have ha_m : Measurable[ℱ (min (τ (k + 1)) u)] (a k) :=
          (ha k (by omega)).measurable.mono (ℱ.mono htk_le) le_rfl
        have hW2 : Measurable[ℱ (min (τ (k + 1)) u)] (W (min (τ (k + 1)) u)) :=
          hW.adapted _
        have hW1 : Measurable[ℱ (min (τ (k + 1)) u)] (W (min (τ k) u)) :=
          (hW.adapted _).mono (ℱ.mono hmin_le) le_rfl
        exact Real.continuous_exp.measurable.comp
          ((ha_m.mul (hW2.sub hW1)).sub ((measurable_const.mul (ha_m.pow_const 2)).mul
            measurable_const))
  have hG_L2 : ∀ k ≤ n, ∀ u : ℝ≥0,
      ∫⁻ ω, ENNReal.ofReal ((G k u ω) ^ 2) ∂P ≤
        ENNReal.ofReal (Real.exp (K ^ 2 * (((min (τ k) u : ℝ≥0) : ℝ) - (τ 0 : ℝ)))) := by
    intro k
    induction k with
    | zero =>
      intro _ u
      simp [G, hτ0]
    | succ k ih =>
      intro hk u
      have hτk : τ k ≤ τ (k + 1) :=
        hτ (mem_Iic.mpr (by omega)) (mem_Iic.mpr hk) (Nat.le_succ k)
      have hstep (ω : Ω) : (G (k + 1) u ω) ^ 2 = (G k u ω) ^ 2 *
          (gridExpFactor W (min (τ k) u) (min (τ (k + 1)) u) (a k) ω) ^ 2 := by
        rw [show G (k + 1) u ω = G k u ω *
            gridExpFactor W (min (τ k) u) (min (τ (k + 1)) u) (a k) ω from
          Finset.prod_range_succ _ k, mul_pow]
      by_cases hu : u ≤ τ k
      · have h1 : min (τ k) u = u := min_eq_right hu
        have h2 : min (τ (k + 1)) u = u := min_eq_right (hu.trans hτk)
        have hmin : min (τ (k + 1)) u = min (τ k) u := h2.trans h1.symm
        have heq : (fun ω ↦ ENNReal.ofReal ((G (k + 1) u ω) ^ 2)) =
            fun ω ↦ ENNReal.ofReal ((G k u ω) ^ 2) := by
          ext ω; simp [hstep ω, gridExpFactor, h1, h2]
        rw [heq, hmin]
        exact ih (by omega) u
      · push Not at hu
        have h1 : min (τ k) u = τ k := min_eq_left hu.le
        have hle : τ k ≤ min (τ (k + 1)) u := le_min hτk hu.le
        have hrew : (fun ω ↦ ENNReal.ofReal ((G (k + 1) u ω) ^ 2)) = fun ω ↦
            ENNReal.ofReal ((G k u ω) ^ 2) *
              ENNReal.ofReal ((gridExpFactor W (τ k) (min (τ (k + 1)) u) (a k) ω) ^ 2) := by
          ext ω; rw [hstep ω, h1, ENNReal.ofReal_mul (sq_nonneg _)]
        have hX_m : Measurable[ℱ (τ k)] (fun ω ↦ ENNReal.ofReal ((G k u ω) ^ 2)) :=
          ENNReal.measurable_ofReal.comp
            (((hG_meas k (by omega) u).mono (ℱ.mono (min_le_left _ _)) le_rfl).pow_const 2)
        rw [hrew]
        refine (lintegral_mul_sq_gridExpFactor_le hW hle hX_m (ha k (by omega)).measurable
          (hb k (by omega))).trans ?_
        calc ENNReal.ofReal (Real.exp (K ^ 2 * (((min (τ (k + 1)) u : ℝ≥0) : ℝ) - (τ k : ℝ)))) *
              ∫⁻ ω, ENNReal.ofReal ((G k u ω) ^ 2) ∂P
            ≤ ENNReal.ofReal (Real.exp (K ^ 2 * (((min (τ (k + 1)) u : ℝ≥0) : ℝ) - (τ k : ℝ)))) *
              ENNReal.ofReal (Real.exp (K ^ 2 * (((min (τ k) u : ℝ≥0) : ℝ) - (τ 0 : ℝ)))) := by
              gcongr; exact ih (by omega) u
          _ = ENNReal.ofReal
                (Real.exp (K ^ 2 * (((min (τ (k + 1)) u : ℝ≥0) : ℝ) - (τ 0 : ℝ)))) := by
              rw [h1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              congr 2; ring
  have hG_one : ∀ k ≤ n, ∀ u : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (G k u ω) ∂P = 1 := by
    intro k
    induction k with
    | zero => intro _ u; simp [G]
    | succ k ih =>
      intro hk u
      have hτk : τ k ≤ τ (k + 1) :=
        hτ (mem_Iic.mpr (by omega)) (mem_Iic.mpr hk) (Nat.le_succ k)
      have hstep (ω : Ω) : G (k + 1) u ω = G k u ω *
          gridExpFactor W (min (τ k) u) (min (τ (k + 1)) u) (a k) ω :=
        Finset.prod_range_succ _ k
      by_cases hu : u ≤ τ k
      · have h1 : min (τ k) u = u := min_eq_right hu
        have h2 : min (τ (k + 1)) u = u := min_eq_right (hu.trans hτk)
        have heq : (fun ω ↦ ENNReal.ofReal (G (k + 1) u ω)) =
            fun ω ↦ ENNReal.ofReal (G k u ω) := by
          ext ω; simp [hstep ω, gridExpFactor, h1, h2]
        rw [heq]
        exact ih (by omega) u
      · push Not at hu
        have h1 : min (τ k) u = τ k := min_eq_left hu.le
        have hle : τ k ≤ min (τ (k + 1)) u := le_min hτk hu.le
        have hrew : (fun ω ↦ ENNReal.ofReal (G (k + 1) u ω)) = fun ω ↦
            ENNReal.ofReal (G k u ω) *
              ENNReal.ofReal (gridExpFactor W (τ k) (min (τ (k + 1)) u) (a k) ω) := by
          ext ω; rw [hstep ω, h1, ENNReal.ofReal_mul (hG_pos k u ω).le]
        have hX_m : Measurable[ℱ (τ k)] (fun ω ↦ ENNReal.ofReal (G k u ω)) :=
          ENNReal.measurable_ofReal.comp
            ((hG_meas k (by omega) u).mono (ℱ.mono (min_le_left _ _)) le_rfl)
        rw [hrew, lintegral_mul_gridExpFactor hW hle hX_m (ha k (by omega)).measurable]
        exact ih (by omega) u
  have hG_mart : ∀ k ≤ n, ∀ A, MeasurableSet[ℱ s] A →
      ∫⁻ ω, A.indicator (fun ω ↦ ENNReal.ofReal (G k t ω)) ω ∂P =
        ∫⁻ ω, A.indicator (fun ω ↦ ENNReal.ofReal (G k s ω)) ω ∂P := by
    intro k
    induction k with
    | zero => intro _ A _; rfl
    | succ k ih =>
      intro hk A hA
      have hτk : τ k ≤ τ (k + 1) :=
        hτ (mem_Iic.mpr (by omega)) (mem_Iic.mpr hk) (Nat.le_succ k)
      have hstep (u : ℝ≥0) (ω : Ω) : G (k + 1) u ω = G k u ω *
          gridExpFactor W (min (τ k) u) (min (τ (k + 1)) u) (a k) ω :=
        Finset.prod_range_succ _ k
      by_cases hs : s ≤ τ k
      · have hs_eq : G (k + 1) s = G k s := by
          ext ω
          have h1 : min (τ k) s = s := min_eq_right hs
          have h2 : min (τ (k + 1)) s = s := min_eq_right (hs.trans hτk)
          simp [hstep s ω, gridExpFactor, h1, h2]
        rw [hs_eq]
        by_cases ht : t ≤ τ k
        · have ht_eq : G (k + 1) t = G k t := by
            ext ω
            have h1 : min (τ k) t = t := min_eq_right ht
            have h2 : min (τ (k + 1)) t = t := min_eq_right (ht.trans hτk)
            simp [hstep t ω, gridExpFactor, h1, h2]
          rw [ht_eq]
          exact ih (by omega) A hA
        · push Not at ht
          have h1 : min (τ k) t = τ k := min_eq_left ht.le
          have hle : τ k ≤ min (τ (k + 1)) t := le_min hτk ht.le
          have hrew : A.indicator (fun ω ↦ ENNReal.ofReal (G (k + 1) t ω)) = fun ω ↦
              A.indicator (fun ω' ↦ ENNReal.ofReal (G k t ω')) ω *
                ENNReal.ofReal (gridExpFactor W (τ k) (min (τ (k + 1)) t) (a k) ω) := by
            ext ω
            by_cases hω : ω ∈ A
            · simp [hω, hstep t ω, h1, ENNReal.ofReal_mul (hG_pos k t ω).le]
            · simp [hω]
          have hX_m : Measurable[ℱ (τ k)] (A.indicator (fun ω' ↦ ENNReal.ofReal (G k t ω'))) :=
            (ENNReal.measurable_ofReal.comp
              ((hG_meas k (by omega) t).mono (ℱ.mono (min_le_left _ _)) le_rfl)).indicator
              (ℱ.mono hs A hA)
          rw [hrew, lintegral_mul_gridExpFactor hW hle hX_m (ha k (by omega)).measurable]
          exact ih (by omega) A hA
      · push Not at hs
        have ht : τ k < t := hs.trans_le hst
        by_cases hs2 : τ (k + 1) ≤ s
        · have hts_eq : G (k + 1) t = G (k + 1) s := by
            ext ω
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hj' : j < k + 1 := mem_range.mp hj
            have hj1 : τ j ≤ s :=
              (hτ (mem_Iic.mpr (by omega)) (mem_Iic.mpr hk) (by omega)).trans hs2
            have hj2 : τ (j + 1) ≤ s :=
              (hτ (mem_Iic.mpr (by omega)) (mem_Iic.mpr hk) (by omega)).trans hs2
            rw [min_eq_left (hj1.trans hst), min_eq_left (hj2.trans hst),
              min_eq_left hj1, min_eq_left hj2]
          rw [hts_eq]
        · push Not at hs2
          have hGk_eq : G k t = G k s := by
            ext ω
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hj' : j < k := mem_range.mp hj
            have hj1 : τ j ≤ s :=
              (hτ (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)).trans hs.le
            have hj2 : τ (j + 1) ≤ s :=
              (hτ (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)).trans hs.le
            rw [min_eq_left (hj1.trans hst), min_eq_left (hj2.trans hst),
              min_eq_left hj1, min_eq_left hj2]
          have hfac : ∀ ω, G (k + 1) t ω =
              G (k + 1) s ω * gridExpFactor W s (min (τ (k + 1)) t) (a k) ω := fun ω ↦ by
            rw [hstep t ω, hstep s ω, hGk_eq, min_eq_left ht.le, min_eq_left hs.le,
              min_eq_right hs2.le, mul_assoc]
            congr 1
            simp only [gridExpFactor, ← Real.exp_add]
            congr 1; ring
          have hle : s ≤ min (τ (k + 1)) t := le_min hs2.le hst
          have hrew : A.indicator (fun ω ↦ ENNReal.ofReal (G (k + 1) t ω)) = fun ω ↦
              A.indicator (fun ω' ↦ ENNReal.ofReal (G (k + 1) s ω')) ω *
                ENNReal.ofReal (gridExpFactor W s (min (τ (k + 1)) t) (a k) ω) := by
            ext ω
            by_cases hω : ω ∈ A
            · simp [hω, hfac ω, ENNReal.ofReal_mul (hG_pos (k + 1) s ω).le]
            · simp [hω]
          have hX_m : Measurable[ℱ s] (A.indicator (fun ω' ↦ ENNReal.ofReal (G (k + 1) s ω'))) :=
            (ENNReal.measurable_ofReal.comp
              ((hG_meas (k + 1) hk s).mono (ℱ.mono (min_le_right _ _)) le_rfl)).indicator hA
          have ha_s : Measurable[ℱ s] (a k) :=
            (ha k (by omega)).measurable.mono (ℱ.mono hs.le) le_rfl
          rw [hrew, lintegral_mul_gridExpFactor hW hle hX_m ha_s]
  have hZ_meas (u : ℝ≥0) : Measurable (Z u) := by
    have heq : Z u = G n u := funext (hZ_eq u)
    rw [heq]
    exact (hG_meas n le_rfl u).mono (ℱ.le _) le_rfl
  have hZ_L2 (u : ℝ≥0) : ∫⁻ ω, ENNReal.ofReal ((Z u ω) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (K ^ 2 * (u : ℝ))) := by
    have heq : (fun ω ↦ ENNReal.ofReal ((Z u ω) ^ 2)) = fun ω ↦ ENNReal.ofReal ((G n u ω) ^ 2) := by
      ext ω; rw [hZ_eq]
    rw [heq]
    refine (hG_L2 n le_rfl u).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    rw [hτ0, NNReal.coe_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right _ _)) (sq_nonneg K)
  have hZ_memLp (u : ℝ≥0) : MemLp (Z u) 2 P := by
    refine (memLp_iff_lintegral_rpow_eNorm_lt_top (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
      (hZ_meas u).aestronglyMeasurable).mpr ?_
    have hcongr : (∫⁻ ω, ‖Z u ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂P) =
        ∫⁻ ω, ENNReal.ofReal ((Z u ω) ^ 2) ∂P := lintegral_congr fun ω ↦ by
      rw [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal (Real.exp_pos _).le, ENNReal.rpow_two,
        ENNReal.ofReal_pow (Real.exp_pos _).le 2]
    rw [hcongr]
    exact (hZ_L2 u).trans_lt ENNReal.ofReal_lt_top
  refine ⟨fun A hA ↦ ?_, ?_, hZ_memLp t, ?_⟩
  · have hA_m : MeasurableSet A := ℱ.le s A hA
    have ht_int : IntegrableOn (Z t) A P := ((hZ_memLp t).integrable one_le_two).integrableOn
    have hs_int : IntegrableOn (Z s) A P := ((hZ_memLp s).integrable one_le_two).integrableOn
    have hof : ENNReal.ofReal (∫ ω in A, Z t ω ∂P) = ENNReal.ofReal (∫ ω in A, Z s ω ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal ht_int (.of_forall fun _ ↦ (Real.exp_pos _).le),
        ofReal_integral_eq_lintegral_ofReal hs_int (.of_forall fun _ ↦ (Real.exp_pos _).le),
        ← lintegral_indicator hA_m, ← lintegral_indicator hA_m]
      have h1 : A.indicator (fun ω ↦ ENNReal.ofReal (Z t ω)) =
          A.indicator (fun ω ↦ ENNReal.ofReal (G n t ω)) := by
        ext ω; by_cases hω : ω ∈ A <;> simp [hω, hZ_eq]
      have h2 : A.indicator (fun ω ↦ ENNReal.ofReal (Z s ω)) =
          A.indicator (fun ω ↦ ENNReal.ofReal (G n s ω)) := by
        ext ω; by_cases hω : ω ∈ A <;> simp [hω, hZ_eq]
      rw [h1, h2]
      exact hG_mart n le_rfl A hA
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg hA_m fun _ _ ↦ (Real.exp_pos _).le)
      (setIntegral_nonneg hA_m fun _ _ ↦ (Real.exp_pos _).le)).mp hof
  · have ht_int : Integrable (Z t) P := (hZ_memLp t).integrable one_le_two
    have hof : ENNReal.ofReal (∫ ω, Z t ω ∂P) = ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal ht_int (.of_forall fun _ ↦ (Real.exp_pos _).le),
        ENNReal.ofReal_one]
      have h1 : (fun ω ↦ ENNReal.ofReal (Z t ω)) = fun ω ↦ ENNReal.ofReal (G n t ω) := by
        ext ω; rw [hZ_eq]
      rw [h1]
      exact hG_one n le_rfl t
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le) zero_le_one).mp hof
  · have hsq_int : Integrable (fun ω ↦ (Z t ω) ^ 2) P := (hZ_memLp t).integrable_sq
    have hof : ENNReal.ofReal (∫ ω, (Z t ω) ^ 2 ∂P) ≤
        ENNReal.ofReal (Real.exp (K ^ 2 * (t : ℝ))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
      exact hZ_L2 t
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hof

/-- Pointwise clamping commutes with `simpleHolding` on any monotone partition. -/
private lemma simpleHolding_clamp_eq {Ω : Type*} {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {K : ℝ}
    (hK0 : 0 ≤ K) (hτ_mono : MonotoneOn τ (Set.Iic n)) (s : ℝ≥0) (ω : Ω) :
    simpleHolding τ n (fun j ω' ↦ max (-K) (min K (a j ω'))) s ω =
      max (-K) (min K (simpleHolding τ n a s ω)) := by
  by_cases hex : ∃ j ∈ range n, s ∈ Ioc (τ j) (τ (j + 1))
  · obtain ⟨j, hj, hsj⟩ := hex
    have huniq (b : ℕ → Ω → ℝ) : simpleHolding τ n b s ω = b j ω := by
      rw [simpleHolding_def, Finset.sum_eq_single j]
      · exact indicator_of_mem hsj _
      · intro k hk hkj
        refine indicator_of_notMem (fun hsk ↦ ?_) _
        have hj' := mem_range.mp hj
        have hk' := mem_range.mp hk
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · exact (hsj.1.trans_le hsk.2).not_ge
            (hτ_mono (mem_Iic.mpr (by omega)) (mem_Iic.mpr hj'.le) (by omega))
        · exact (hsk.1.trans_le hsj.2).not_ge
            (hτ_mono (mem_Iic.mpr (by omega)) (mem_Iic.mpr hk'.le) (by omega))
      · intro h; exact absurd hj h
    rw [huniq (fun j ω' ↦ max (-K) (min K (a j ω'))), huniq a]
  · push Not at hex
    have hzero (b : ℕ → Ω → ℝ) : simpleHolding τ n b s ω = 0 := by
      rw [simpleHolding_def]
      exact Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (hex j hj) _
    rw [hzero (fun j ω' ↦ max (-K) (min K (a j ω'))), hzero a, min_eq_right hK0,
      max_eq_right (neg_nonpos.mpr hK0)]

end PrivateHelpers

namespace ProbabilityTheory

/-- Every uniformly bounded strongly predictable process admits a sequence of `[-K, K]`-bounded
simple holdings converging to it in `L²((timeMeasure T).prod P)` for every horizon `T : ℝ≥0`. -/
theorem exists_seq_simpleHolding_bdd_tendsto_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ s ω, |H s ω| ≤ K) :
    ∃ (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ),
      (∀ m, τ m 0 = 0) ∧ (∀ m, MonotoneOn (τ m) (Set.Iic (n m))) ∧
      (∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j)) ∧
      (∀ m j, j < n m → ∀ ω, |a m j ω| ≤ K) ∧
      ∀ T : ℝ≥0, Tendsto (fun m ↦ eLpNorm
        (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure T).prod P)) atTop (𝓝 0) := by
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH_pred, fun _ ↦
    MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hHb p.1 p.2)⟩
  obtain ⟨n, τ, a, -, hτ0, hτ_strict, ha, -, herr⟩ := hH_bi.exists_seq_simpleHolding_tendsto_eLpNorm
  let a' : ℕ → ℕ → Ω → ℝ := fun m j ω ↦ max (-K) (min K (a m j ω))
  have ha'_sm (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ m j)] (a' m j) :=
    (measurable_const.sup (measurable_const.inf (ha m j hj).measurable)).stronglyMeasurable
  have ha'_bdd (m j : ℕ) (_ : j < n m) (ω : Ω) : |a' m j ω| ≤ K := (abs_clamp_le hK0).1
  have hτ_mono (m : ℕ) : MonotoneOn (τ m) (Set.Iic (n m)) := (hτ_strict m).monotoneOn
  have ha'_bi (m : ℕ) : BrownianIntegrable ℱ P (simpleHolding (τ m) (n m) (a' m)) :=
    brownianIntegrable_simpleHolding (P := P) (ha'_sm m)
      (fun j hj ↦ MemLp.of_bound ((ha'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha'_bdd m j hj ω))
  refine ⟨n, τ, a', hτ0, hτ_mono, ha'_sm, ha'_bdd, fun T ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr T)
    (fun _ ↦ bot_le) fun m ↦ eLpNorm_mono_eNorm
      (((ha'_bi m).memLp_timeMeasure T).aestronglyMeasurable.sub
        (hH_bi.memLp_timeMeasure T).aestronglyMeasurable) fun p ↦ ?_
  rw [simpleHolding_clamp_eq hK0 (hτ_mono m) p.1 p.2]
  simpa only [Real.eNorm_eq_ofReal_abs] using
    ENNReal.ofReal_le_ofReal (abs_clamp_sub_le hK0 (hHb p.1 p.2))

end ProbabilityTheory

/-! ### Doléans–Dade exponential definitions and algebraic calculus -/

namespace ProbabilityTheory

variable {Ω : Type*}

/-- The continuous **Doléans–Dade stochastic exponential** associated with a pair `(M, A)`:
`doleansDadeExp M A t ω = Real.exp (M t ω - (1 / 2) * A t ω)`. -/
def doleansDadeExp (M A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (M t ω - (1 / 2) * A t ω)

/-- Function-level unfolding lemma for `ProbabilityTheory.doleansDadeExp`. -/
theorem doleansDadeExp_def (M A : ℝ≥0 → Ω → ℝ) :
    doleansDadeExp M A = fun t ω ↦ Real.exp (M t ω - (1 / 2) * A t ω) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.doleansDadeExp`. -/
@[simp, grind =]
theorem doleansDadeExp_apply (M A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    doleansDadeExp M A t ω = Real.exp (M t ω - (1 / 2) * A t ω) := by rfl

/-- `doleansDadeExp` is strictly positive everywhere. -/
theorem doleansDadeExp_pos (M A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < doleansDadeExp M A t ω := Real.exp_pos _

/-- `doleansDadeExp` is nonnegative everywhere. -/
theorem doleansDadeExp_nonneg (M A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ doleansDadeExp M A t ω := (doleansDadeExp_pos M A t ω).le

/-- The Doléans–Dade exponential of `(0, 0)` is identically `1`. -/
@[simp]
theorem doleansDadeExp_zero : doleansDadeExp (0 : ℝ≥0 → Ω → ℝ) 0 = 1 := by
  ext t ω; simp

/-- Stopping commutes pointwise with `doleansDadeExp`. -/
@[simp, grind =]
theorem stoppedProcess_doleansDadeExp (M A : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    stoppedProcess (doleansDadeExp M A) τ =
      doleansDadeExp (stoppedProcess M τ) (stoppedProcess A τ) := by
  ext t ω; simp [stoppedProcess, doleansDadeExp_apply]

end ProbabilityTheory

/-! ### Brownian stochastic exponential: calculus, martingales, and Novikov's criterion -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H K : ℝ≥0 → Ω → ℝ}

/-- The **Brownian Doléans–Dade stochastic exponential** of `H` driven by `W`:
`hW.stochasticExp H t ω = exp (hW.localItoIntegral H t ω - (1 / 2) * itoQuadVar H t ω)`. -/
def stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  doleansDadeExp (hW.localItoIntegral H) (itoQuadVar H)

/-- Function-level unfolding lemma for `IsFilteredPreBrownianReal.stochasticExp`. -/
theorem stochasticExp_def (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ) :
    hW.stochasticExp H = doleansDadeExp (hW.localItoIntegral H) (itoQuadVar H) := by rfl

/-- Pointwise evaluation formula for `IsFilteredPreBrownianReal.stochasticExp`. -/
@[simp, grind =]
theorem stochasticExp_apply (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    hW.stochasticExp H t ω = Real.exp (hW.localItoIntegral H t ω - (1 / 2) * itoQuadVar H t ω) := by
  rfl

/-- `hW.stochasticExp H` is strictly positive everywhere. -/
theorem stochasticExp_pos (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 < hW.stochasticExp H t ω :=
  doleansDadeExp_pos _ _ t ω

/-- `hW.stochasticExp H` is nonnegative everywhere. -/
theorem stochasticExp_nonneg (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 ≤ hW.stochasticExp H t ω :=
  (hW.stochasticExp_pos H t ω).le

/-- `hW.stochasticExp H` is strongly predictable on any raw filtration `ℱ` whenever `H` is. -/
theorem isStronglyPredictable_stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : IsStronglyPredictable ℱ H) : IsStronglyPredictable ℱ (hW.stochasticExp H) :=
  Real.continuous_exp.comp_stronglyMeasurable <|
    (hW.isStronglyPredictable_localItoIntegral H).sub
      ((isStronglyPredictable_itoQuadVar hH).const_mul (1 / 2))

/-- `hW.stochasticExp H` is strongly adapted on `ℱ` whenever `H` is strongly predictable. -/
theorem stronglyAdapted_stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : IsStronglyPredictable ℱ H) : StronglyAdapted ℱ (hW.stochasticExp H) :=
  (hW.isStronglyPredictable_stochasticExp hH).stronglyAdapted

/-- Sample paths of `hW.stochasticExp H` are `P`-a.s. continuous for
`H ∈ LocallyBrownianIntegrable ℱ P`. -/
theorem ae_continuous_stochasticExp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ hW.stochasticExp H t ω) := by
  filter_upwards [hW.ae_continuous_localItoIntegral hc hH, ae_continuous_itoQuadVar hH]
    with ω hI hQ
  exact Real.continuous_exp.comp (hI.sub (continuous_const.mul hQ))

/-- `hW.stochasticExp H 0 = 1` `P`-almost surely. -/
theorem stochasticExp_zero_time_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.stochasticExp H 0 =ᵐ[P] 1 := by
  filter_upwards [hW.localItoIntegral_zero_time_ae_eq hc hH] with ω h0
  simp [stochasticExp_apply, h0]

/-- The stochastic exponential of `0` is `P`-indistinguishable from `1`. -/
theorem stochasticExp_zero_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) : hW.stochasticExp 0 ≡ᵐ[P] 1 :=
  (hW.localItoIntegral_zero_indist hc).mono fun ω hω t ↦ by simp [stochasticExp_apply, hω t]

/-- On a constant integrand `c`, `hW.stochasticExp` agrees up to `P`-indistinguishability with
`TauCeti.Probability.exponentialMartingale c W`. -/
theorem stochasticExp_const_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (c : ℝ) :
    hW.stochasticExp (fun _ _ ↦ c) ≡ᵐ[P] exponentialMartingale c W := by
  have hconst := hW.localItoIntegral_const_indist hc (ξ := fun _ ↦ c) stronglyMeasurable_const
  filter_upwards [hconst, hW.eval_zero_ae_eq_zero] with ω hω hW0 t
  have hqv : itoQuadVar (fun _ _ ↦ c) t ω = c ^ 2 * (t : ℝ) := by
    rw [itoQuadVar_apply, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
      tsub_zero, ENNReal.coe_toReal, mul_comm]
  rw [stochasticExp_apply, hω t, hqv, exponentialMartingale_def, hW0, sub_zero]
  congr 1; ring

/-- Stopping `itoQuadVar H` at any `ℱ`-stopping time `τ` is `P`-indistinguishable from
`itoQuadVar (H · 1_{⟦0, τ⟧})`. -/
theorem stoppedProcess_itoQuadVar_indist (hH : LocallyBrownianIntegrable ℱ P H)
    {τ : Ω → WithTop ℝ≥0} :
    stoppedProcess (itoQuadVar H) τ ≡ᵐ[P]
      itoQuadVar (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) := by
  classical
  filter_upwards [hH.ae_integrableOn_sq] with ω hsq t
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle, itoQuadVar_apply, itoQuadVar_apply]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hle)]
  · have hlt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge hle
    cases hτ : τ ω with
    | top => exact absurd (hτ ▸ hlt) (not_lt_of_ge le_top)
    | coe u =>
      have hut : u < t := WithTop.coe_lt_coe.mp (hτ ▸ hlt)
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hτ]; rfl,
        itoQuadVar_apply, itoQuadVar_apply]
      have hdisj : Disjoint (Ioc 0 u) (Ioc u t) :=
        disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
      have hunion : Ioc 0 u ∪ Ioc u t = Ioc 0 t := Ioc_union_Ioc_eq_Ioc zero_le hut.le
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
        ((hsq t).mono_set (Ioc_subset_Ioc_right hut.le) |>.congr_fun (fun s hs ↦ by
          rw [ite_eq_left (hτ ▸ WithTop.coe_le_coe.mpr hs.2)]) measurableSet_Ioc)
        ((integrableOn_zero (μ := nnvolume)).congr_fun (fun s hs ↦ by
          rw [ite_eq_right (hτ ▸ not_le_of_gt (WithTop.coe_lt_coe.mpr hs.1))]; simp)
          measurableSet_Ioc)]
      have h1 : ∫ s in Ioc 0 u,
          (if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0) ^ 2 ∂nnvolume =
          ∫ s in Ioc 0 u, (H s ω) ^ 2 ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          rw [ite_eq_left (hτ ▸ WithTop.coe_le_coe.mpr hs.2)]
      have h2 : ∫ s in Ioc u t,
          (if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0) ^ 2 ∂nnvolume = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
          rw [ite_eq_right (hτ ▸ not_le_of_gt (WithTop.coe_lt_coe.mpr hs.1))]; simp, integral_zero]
      rw [h1, h2, add_zero]

/-- **Stopping-time commutation of `stochasticExp`**: stopping `hW.stochasticExp H` at any
`ℱ`-stopping time `τ` is `P`-indistinguishable from `hW.stochasticExp (H · 1_{⟦0, τ⟧})`. -/
theorem stoppedProcess_stochasticExp_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    stoppedProcess (hW.stochasticExp H) τ ≡ᵐ[P]
      hW.stochasticExp (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) := by
  classical
  filter_upwards [hW.stoppedProcess_localItoIntegral_indist hc hH hτ,
    stoppedProcess_itoQuadVar_indist (τ := τ) hH] with ω hI hQ t
  rw [stochasticExp_def, stoppedProcess_doleansDadeExp, doleansDadeExp_apply,
    stochasticExp_apply, hI t, hQ t]

/-- **Yor's multiplicative identity** for Brownian Doléans–Dade stochastic exponentials. -/
theorem stochasticExp_mul_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (hK : LocallyBrownianIntegrable ℱ P K) :
    (fun t ω ↦ hW.stochasticExp H t ω * hW.stochasticExp K t ω) ≡ᵐ[P]
      fun t ω ↦ hW.stochasticExp (H + K) t ω * Real.exp (itoCovariation H K t ω) := by
  filter_upwards [hW.localItoIntegral_add_indist hc hH hK, hH.ae_integrableOn_sq,
    hK.ae_integrableOn_sq, hH.ae_integrableOn_mul hK] with ω hadd hHsq hKsq hHK t
  have hq : itoQuadVar (H + K) t ω =
      itoQuadVar H t ω + 2 * itoCovariation H K t ω + itoQuadVar K t ω := by
    simp only [itoQuadVar_apply, itoCovariation_apply, Pi.add_apply]
    have h12 : IntegrableOn (fun s ↦ (H s ω) ^ 2 + 2 * (H s ω * K s ω)) (Ioc 0 t) nnvolume :=
      (hHsq t).add ((hHK t).const_mul 2)
    calc ∫ s in Ioc 0 t, (H s ω + K s ω) ^ 2 ∂nnvolume
        = ∫ s in Ioc 0 t, ((H s ω) ^ 2 + 2 * (H s ω * K s ω)) + (K s ω) ^ 2 ∂nnvolume :=
          integral_congr_ae (.of_forall fun s ↦ by ring)
      _ = (∫ s in Ioc 0 t, (H s ω) ^ 2 + 2 * (H s ω * K s ω) ∂nnvolume) +
            ∫ s in Ioc 0 t, (K s ω) ^ 2 ∂nnvolume := integral_add h12 (hKsq t)
      _ = (∫ s in Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) +
            2 * (∫ s in Ioc 0 t, H s ω * K s ω ∂nnvolume) +
            ∫ s in Ioc 0 t, (K s ω) ^ 2 ∂nnvolume := by
          rw [integral_add (hHsq t) ((hHK t).const_mul 2), integral_const_mul]
  rw [stochasticExp_apply, stochasticExp_apply, stochasticExp_apply, ← Real.exp_add,
    ← Real.exp_add, hadd t, Pi.add_apply, Pi.add_apply, hq]
  congr 1; ring

/-- **Real power identity** for Brownian Doléans–Dade stochastic exponentials. -/
theorem stochasticExp_rpow_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) (q : ℝ) :
    (fun t ω ↦ (hW.stochasticExp H t ω) ^ q) ≡ᵐ[P]
      fun t ω ↦ hW.stochasticExp (fun s ω' ↦ q * H s ω') t ω *
        Real.exp ((q * (q - 1) / 2) * itoQuadVar H t ω) := by
  filter_upwards [hW.localItoIntegral_const_mul_indist hc q hH] with ω hmul t
  rw [stochasticExp_apply, stochasticExp_apply, ← Real.exp_mul, ← Real.exp_add, hmul t,
    itoQuadVar_const_mul]
  congr 1; ring

/-- **Uniformly bounded predictable integrand**: `hW.stochasticExp H` is a true `L²`-martingale
satisfying `∫ (Z_t)^2 ≤ exp (K^2 t)` and `∫ Z_t = 1`. -/
theorem martingale_stochasticExp_of_bdd (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH_pred : IsStronglyPredictable ℱ H)
    {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ s ω, |H s ω| ≤ K) :
    Martingale (hW.stochasticExp H) ℱ P ∧
      (∀ t : ℝ≥0, ∫ ω, hW.stochasticExp H t ω ∂P = 1) ∧
      (∀ t : ℝ≥0, ∫ ω, (hW.stochasticExp H t ω) ^ 2 ∂P ≤ Real.exp (K ^ 2 * (t : ℝ))) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH_pred, fun _ ↦
    MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hHb p.1 p.2)⟩
  obtain ⟨n, τ, a', hτ0, hτ_mono, ha'_sm, ha'_bdd, herr'⟩ :=
    exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := P) hH_pred hK0 hHb
  have ha'_bi (m : ℕ) : BrownianIntegrable ℱ P (simpleHolding (τ m) (n m) (a' m)) :=
    brownianIntegrable_simpleHolding (P := P) (ha'_sm m)
      (fun j hj ↦ MemLp.of_bound ((ha'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha'_bdd m j hj ω))
  let Z : ℕ → ℝ≥0 → Ω → ℝ := fun m u ω ↦ Real.exp
    (simpleGains (τ m) (n m) (a' m) W u ω -
      (1 / 2) * itoQuadVar (simpleHolding (τ m) (n m) (a' m)) u ω)
  have hZ_meas (m : ℕ) (u : ℝ≥0) : AEStronglyMeasurable (Z m u) P := by
    have hG := (hW.memLp_simpleGains (hτ_mono m) (ha'_sm m)
      (fun j hj ↦ MemLp.of_bound ((ha'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha'_bdd m j hj ω)) u)
      |>.aestronglyMeasurable
    have hQ : AEStronglyMeasurable
        (fun ω ↦ itoQuadVar (simpleHolding (τ m) (n m) (a' m)) u ω) P := by
      have hm := (ha'_bi m).memLp_timeMeasure u
      exact hm.integrable_sq.integral_prod_right.aestronglyMeasurable.congr
        (.of_forall fun ω ↦ by
          dsimp only; rw [itoQuadVar_apply, timeMeasure_def, nnvolume_def]; rfl)
    exact Real.continuous_exp.comp_aestronglyMeasurable (hG.sub (hQ.const_mul (1 / 2)))
  have hZ_conv (u : ℝ≥0) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
        Tendsto (fun k ↦ Z (φ k) u ω) atTop (𝓝 (hW.stochasticExp H u ω)) := by
    have hG_L2 : Tendsto (fun m ↦ eLpNorm
        (simpleGains (τ m) (n m) (a' m) W u - hW.itoIntegral H u) 2 P) atTop (𝓝 0) :=
      (hW.isBrownianItoIntegral_itoIntegral hc hH_bi).tendsto_simpleGains u n τ a' hτ_mono ha'_sm
        (fun m j hj ↦ MemLp.of_bound ((ha'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
          (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha'_bdd m j hj ω)) (herr' u)
    have hG_meas : TendstoInMeasure P (fun m ↦ simpleGains (τ m) (n m) (a' m) W u) atTop
        (hW.itoIntegral H u) :=
      tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hG_L2
    have hQ_meas : TendstoInMeasure P
        (fun m ω ↦ itoQuadVar (simpleHolding (τ m) (n m) (a' m)) u ω) atTop
        (fun ω ↦ itoQuadVar H u ω) :=
      tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
        (fun m ↦ (ha'_bi m).memLp_timeMeasure u) (hH_bi.memLp_timeMeasure u) (herr' u)
    obtain ⟨φ₁, hφ₁, hG_ae⟩ := hG_meas.exists_seq_tendsto_ae
    obtain ⟨φ₂, hφ₂, hQ_ae⟩ := (hQ_meas.comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_⟩
    filter_upwards [hG_ae, hQ_ae, (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval u]
      with ω hGω hQω heq
    rw [stochasticExp_apply, heq]
    exact (Real.continuous_exp.tendsto _).comp
      ((hGω.comp hφ₂.tendsto_atTop).sub (tendsto_const_nhds.mul hQω))
  have hpair (s t : ℝ≥0) (hst : s ≤ t) :
      Integrable (hW.stochasticExp H t) P ∧
      (∀ A, MeasurableSet[ℱ s] A →
        ∫ ω in A, hW.stochasticExp H t ω ∂P = ∫ ω in A, hW.stochasticExp H s ω ∂P) ∧
      (∫ ω, hW.stochasticExp H t ω ∂P = 1) ∧
      (∫ ω, (hW.stochasticExp H t ω) ^ 2 ∂P ≤ Real.exp (K ^ 2 * (t : ℝ))) := by
    have hG_t_meas : TendstoInMeasure P (fun m ↦ simpleGains (τ m) (n m) (a' m) W t) atTop
        (hW.itoIntegral H t) :=
      tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2)
        ((hW.isBrownianItoIntegral_itoIntegral hc hH_bi).tendsto_simpleGains t n τ a' hτ_mono ha'_sm
          (fun m j hj ↦ MemLp.of_bound ((ha'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
            (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha'_bdd m j hj ω)) (herr' t))
    have hQ_t_meas : TendstoInMeasure P
        (fun m ω ↦ itoQuadVar (simpleHolding (τ m) (n m) (a' m)) t ω) atTop
        (fun ω ↦ itoQuadVar H t ω) :=
      tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
        (fun m ↦ (ha'_bi m).memLp_timeMeasure t) (hH_bi.memLp_timeMeasure t) (herr' t)
    obtain ⟨φ₀, hφ₀, hs_ae⟩ := hZ_conv s
    obtain ⟨φ₁, hφ₁, hGt_ae⟩ := (hG_t_meas.comp hφ₀.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨φ₂, hφ₂, hQt_ae⟩ :=
      ((hQ_t_meas.comp hφ₀.tendsto_atTop).comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
    let ψ : ℕ → ℕ := φ₀ ∘ φ₁ ∘ φ₂
    have ht_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z (ψ k) t ω) atTop (𝓝 (hW.stochasticExp H t ω)) := by
      filter_upwards [hGt_ae, hQt_ae,
        (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval t] with ω hGω hQω heq
      rw [stochasticExp_apply, heq]
      exact (Real.continuous_exp.tendsto _).comp
        ((hGω.comp hφ₂.tendsto_atTop).sub (tendsto_const_nhds.mul hQω))
    have hs_ae' : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z (ψ k) s ω) atTop (𝓝 (hW.stochasticExp H s ω)) :=
      hs_ae.mono fun ω hω ↦ hω.comp (hφ₁.comp hφ₂).tendsto_atTop
    have hL2_bd (u : ℝ≥0) (k : ℕ) :
        ∫⁻ ω, ‖Z (ψ k) u ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (Real.exp (K ^ 2 * (u : ℝ))) := by
      have hprops := simpleHolding_exp_grid_props hW (hτ0 (ψ k)) (hτ_mono (ψ k))
        (ha'_sm (ψ k)) (ha'_bdd (ψ k)) (le_refl u)
      have hsq_int : Integrable (fun ω ↦ (Z (ψ k) u ω) ^ 2) P := hprops.2.2.1.integrable_sq
      have hcongr : (∫⁻ ω, ‖Z (ψ k) u ω‖ₑ ^ (2 : ℝ) ∂P) =
          ∫⁻ ω, ENNReal.ofReal ((Z (ψ k) u ω) ^ 2) ∂P := lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le, ENNReal.rpow_two,
          ENNReal.ofReal_pow (Real.exp_pos _).le 2]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hprops.2.2.2
    obtain ⟨ht_int, ht_rpow, ht_set⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
      (one_lt_two) ENNReal.ofReal_ne_top (fun k ↦ hZ_meas (ψ k) t) (hL2_bd t) ht_ae
    obtain ⟨_, _, hs_set⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
      (one_lt_two) ENNReal.ofReal_ne_top (fun k ↦ hZ_meas (ψ k) s) (hL2_bd s) hs_ae'
    refine ⟨ht_int, fun A hA ↦ ?_, ?_, ?_⟩
    · refine tendsto_nhds_unique (ht_set A) ((hs_set A).congr fun k ↦ ?_)
      exact ((simpleHolding_exp_grid_props hW (hτ0 (ψ k)) (hτ_mono (ψ k))
        (ha'_sm (ψ k)) (ha'_bdd (ψ k)) hst).1 A hA).symm
    · have h1 := ht_set univ
      simp only [setIntegral_univ] at h1
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k ↦
        ((simpleHolding_exp_grid_props hW (hτ0 (ψ k)) (hτ_mono (ψ k))
          (ha'_sm (ψ k)) (ha'_bdd (ψ k)) hst).2.1).symm)
    · have hsq_int : Integrable (fun ω ↦ (hW.stochasticExp H t ω) ^ 2) P := by
        refine ⟨(ht_int.aestronglyMeasurable.pow 2), hasFiniteIntegral_iff_eNorm.mpr ?_⟩
        refine (lintegral_congr fun ω ↦ ?_).trans_lt (ht_rpow.trans_lt ENNReal.ofReal_lt_top)
        rw [eNorm_pow, ENNReal.rpow_two]
      have hof : ENNReal.ofReal (∫ ω, (hW.stochasticExp H t ω) ^ 2 ∂P) ≤
          ENNReal.ofReal (Real.exp (K ^ 2 * (t : ℝ))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
        refine (lintegral_congr fun ω ↦ ?_).trans_le ht_rpow
        rw [Real.eNorm_eq_ofReal (hW.stochasticExp_nonneg H t ω), ENNReal.rpow_two,
          ENNReal.ofReal_pow (hW.stochasticExp_nonneg H t ω) 2]
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hof
  refine ⟨⟨hW.stronglyAdapted_stochasticExp hH_pred, fun {s t} hst ↦ ?_⟩,
    fun t ↦ (hpair t t le_rfl).2.2.1, fun t ↦ (hpair t t le_rfl).2.2.2⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hpair t t le_rfl).1
    (fun A _ _ ↦ (hpair s s le_rfl).1.integrableOn)
    (fun A hA _ ↦ ((hpair s t hst).2.1 A hA).symm)
    (hW.stronglyAdapted_stochasticExp hH_pred s).aestronglyMeasurable).symm

end TauCeti.Probability.IsFilteredPreBrownianReal

end
