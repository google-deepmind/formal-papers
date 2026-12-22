module

public import PaperLib.Probability.LevyProcess.OrnsteinUhlenbeckKernel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Stationary Distributions of Lévy-Driven Ornstein–Uhlenbeck Processes

Develops the theory of invariant probability measures for the Lévy-driven Ornstein–Uhlenbeck
transition semigroup `levyOUTransitionKernel` on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`),
culminating in Sato's logarithmic-moment characterization:

1. **Fourier criterion and automatic infinite divisibility**
   (`invariant_levyOUTransitionKernel_iff_charFun`,
   `isInfinitelyDivisible_of_invariant_levyOUTransitionKernel`,
   `charFun_levyOUTransitionKernel_of_invariant`).
2. **Sato's logarithmic-moment characterization**
   (`exists_invariant_levyOUTransitionKernel_iff_log_moment`): an invariant probability measure
   exists if and only if $\int_{\{\|y\| > 2\}} \log \|y\|\,d\nu(y) < \infty$ for the canonical
   Lévy measure $\nu$ of the background driving law.
3. **Concrete positive and negative witnesses**
   (`exists_invariant_levyOUTransitionKernel_stdGaussian`,
   `exists_invariant_levyOUTransitionKernel_compoundPoisson`, `logParetoJumpMeasure`,
   `not_exists_invariant_levyOUTransitionKernel_logPareto`).

## Main declarations

* `ProbabilityTheory.invariant_levyOUTransitionKernel_iff_charFun`: characteristic-function
  criterion for invariance of a probability measure under `levyOUTransitionKernel`.
* `ProbabilityTheory.isInfinitelyDivisible_of_invariant_levyOUTransitionKernel`: every invariant
  probability measure is infinitely divisible.
* `ProbabilityTheory.charFun_levyOUTransitionKernel_of_invariant`: transition characteristic
  function expressed via the stationary log-characteristic function.
* `ProbabilityTheory.exists_invariant_levyOUTransitionKernel_iff_log_moment`: Sato's
  logarithmic-moment necessary and sufficient condition for existence of a stationary law.
* `ProbabilityTheory.logParetoJumpMeasure`,
  `ProbabilityTheory.not_exists_invariant_levyOUTransitionKernel_logPareto`: finite Lévy measure
  witness failing the logarithmic moment condition.

## References

* Michael Grabchak, Piergiacomo Sabino, *Efficient Simulation of $p$-Tempered $\alpha$-Stable OU
  Processes*, arXiv:2203.00635 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace WithLp
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section StationaryHelpers

variable {d : ℕ}

private lemma levyKhintchineExponent_mapLinear_smul_id (τ : LevyTriplet d) (c : ℝ) (z : Euc d) :
    levyKhintchineExponent (τ.mapLinear (c • LinearMap.id)) z =
      levyKhintchineExponent τ (c • z) := by
  rw [levyKhintchineExponent_mapLinear]; congr 1; ext i
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]

private lemma norm_ouDrift_integrand_le {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) (y : Euc d) :
    ‖(1 / (1 + ‖Real.exp (-lam * s) • y‖ ^ 2) - 1 / (1 + ‖y‖ ^ 2)) •
      (Real.exp (-lam * s) • y)‖ ≤ 2 * min 1 (‖y‖ ^ 2) := by
  set c := Real.exp (-lam * s)
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : 0 < 1 + ‖c • y‖ ^ 2 := by positivity
  have h2 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hcy : ‖c • y‖ = c * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hc0.le]
  have hdiff_nonneg : 0 ≤ 1 / (1 + ‖c • y‖ ^ 2) - 1 / (1 + ‖y‖ ^ 2) := by
    rw [sub_nonneg]; refine one_div_le_one_div_of_le h1 ?_
    rw [hcy, mul_pow]; have : c ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖y‖]
  rw [norm_smul, Real.norm_of_nonneg hdiff_nonneg, hcy]
  have h1' : 0 < 1 + (c * ‖y‖) ^ 2 := by positivity
  by_cases hy : ‖y‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg y])]
    have hrew : (1 / (1 + (c * ‖y‖) ^ 2) - 1 / (1 + ‖y‖ ^ 2)) * (c * ‖y‖) =
        (1 - c ^ 2) * ‖y‖ ^ 2 * (c * ‖y‖) / ((1 + (c * ‖y‖) ^ 2) * (1 + ‖y‖ ^ 2)) := by
      field_simp [h1'.ne', h2.ne']; ring
    rw [hrew, div_le_iff₀ (mul_pos h1' h2)]
    have hcy1 : c * ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
    have h1c2 : 1 - c ^ 2 ≤ 1 := by nlinarith
    calc (1 - c ^ 2) * ‖y‖ ^ 2 * (c * ‖y‖)
        ≤ 1 * ‖y‖ ^ 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h1c2 (sq_nonneg _)) hcy1
          (by positivity) (by nlinarith)
      _ ≤ 2 * ‖y‖ ^ 2 * ((1 + (c * ‖y‖) ^ 2) * (1 + ‖y‖ ^ 2)) := by
          have : 1 ≤ (1 + (c * ‖y‖) ^ 2) * (1 + ‖y‖ ^ 2) := by
            nlinarith [sq_nonneg (c * ‖y‖), sq_nonneg ‖y‖]
          nlinarith [sq_nonneg ‖y‖]
  · rw [min_eq_left (by nlinarith [not_le.mp hy]), mul_one]
    calc (1 / (1 + (c * ‖y‖) ^ 2) - 1 / (1 + ‖y‖ ^ 2)) * (c * ‖y‖)
        ≤ (1 / (1 + (c * ‖y‖) ^ 2)) * (c * ‖y‖) :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ 2 := by
          rw [one_div_mul_eq_div, div_le_iff₀ h1']; nlinarith [sq_nonneg (c * ‖y‖ - 1)]

private lemma continuous_levyKhintchineKernel_aux (z : Euc d) :
    Continuous (levyKhintchineKernel z) := by
  rw [show levyKhintchineKernel z = fun y ↦ Complex.exp ((⟪y, z⟫ : ℂ) * Complex.I) - 1 -
      (((⟪y, z⟫ / (1 + ‖y‖ ^ 2) : ℝ) : ℂ) * Complex.I) from funext (levyKhintchineKernel_def z)]
  fun_prop (disch := intro y; exact (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne')

end StationaryHelpers

/-! ### Stationary distributions and Sato's logarithmic-moment characterization -/

section StationaryLawsAndSato

variable {d : ℕ}

/-- Fourier characterization of invariant probability measures for `levyOUTransitionKernel`:
$\pi$ is invariant for every $t > 0$ iff
$\widehat{\pi}(z) = \widehat{\pi}(e^{-\lambda t} z)
\exp\bigl(\int_0^t \psi_\mu(e^{-\lambda s} z)\,ds\bigr)$. -/
theorem invariant_levyOUTransitionKernel_iff_charFun {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ)
    {π : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure π] :
    (∀ t > 0, (levyOUTransitionKernel lam μ t).Invariant π) ↔
      ∀ t > 0, ∀ z : EuclideanSpace ℝ (Fin d),
        charFun π z = charFun π (Real.exp (-lam * t) • z) *
          Complex.exp (∫ s in (0 : ℝ)..t, hμ.logCharFun (Real.exp (-lam * s) • z)) := by
  constructor
  · intro hinv t ht z
    have hbind : π.bind (levyOUTransitionKernel lam μ t) = π := hinv t ht
    have hchar := congrFun (congrArg charFun hbind.symm) z
    have : IsFiniteMeasure (π.map (Real.exp (-lam * t) • ·)) :=
      ⟨by rw [Measure.map_apply (by fun_prop) .univ]; exact measure_lt_top π _⟩
    rwa [bind_levyOUTransitionKernel, charFun_conv, charFun_map_smul,
      charFun_levyOUInnovationMeasure hlam hμ ht.le] at hchar
  · intro hchar t ht
    rw [Kernel.Invariant, bind_levyOUTransitionKernel]
    have : IsFiniteMeasure (π.map (Real.exp (-lam * t) • ·)) :=
      ⟨by rw [Measure.map_apply (by fun_prop) .univ]; exact measure_lt_top π _⟩
    refine Measure.ext_of_charFun <| funext fun z ↦ ?_
    rw [charFun_conv, charFun_map_smul, charFun_levyOUInnovationMeasure hlam hμ ht.le, ← hchar t ht]

/-- Every probability measure invariant for the Ornstein–Uhlenbeck transition semigroup is
infinitely divisible (in fact self-decomposable). -/
theorem isInfinitelyDivisible_of_invariant_levyOUTransitionKernel {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ)
    {π : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure π]
    (hinv : ∀ t > 0, (levyOUTransitionKernel lam μ t).Invariant π) :
    IsInfinitelyDivisible π := by
  have hchar := (invariant_levyOUTransitionKernel_iff_charFun hlam hμ).mp hinv
  refine isInfinitelyDivisible_of_tendsto_charFun
    (μ := fun n : ℕ ↦ levyOUInnovationMeasure lam μ ((n : ℝ) + 1))
    (fun n ↦ isInfinitelyDivisible_levyOUInnovationMeasure lam μ _) fun z ↦ ?_
  have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-lam * ((n : ℝ) + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hlam)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hsmul0 : Tendsto (fun n : ℕ ↦ Real.exp (-lam * ((n : ℝ) + 1)) • z) atTop (𝓝 0) := by
    simpa using hexp0.smul_const z
  have hπ1 : Tendsto (fun n : ℕ ↦ charFun π (Real.exp (-lam * ((n : ℝ) + 1)) • z)) atTop (𝓝 1) := by
    have hcont := (Continuous.tendsto (continuous_charFun (μ := π)) 0).comp hsmul0
    simpa [Function.comp_def, charFun_zero] using hcont
  have hdiv : Tendsto (fun n : ℕ ↦ charFun π z /
      charFun π (Real.exp (-lam * ((n : ℝ) + 1)) • z)) atTop (𝓝 (charFun π z)) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := charFun π z)).div hπ1 one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [hπ1.eventually_ne one_ne_zero] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [charFun_levyOUInnovationMeasure hlam hμ hn_pos.le, hchar _ hn_pos z,
    mul_div_cancel_left₀ _ hn]

/-- Exact characteristic function of `levyOUTransitionKernel` in terms of the continuous
characteristic-function logarithm `hπ.logCharFun` of an invariant probability measure `π`. -/
theorem charFun_levyOUTransitionKernel_of_invariant {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ)
    {π : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure π]
    (hinv : ∀ t > 0, (levyOUTransitionKernel lam μ t).Invariant π) {t : ℝ} (ht : 0 < t)
    (y z : EuclideanSpace ℝ (Fin d)) :
    let hπ := isInfinitelyDivisible_of_invariant_levyOUTransitionKernel hlam hμ hinv
    charFun (levyOUTransitionKernel lam μ t y) z =
      Complex.exp ((⟪Real.exp (-lam * t) • y, z⟫ : ℂ) * Complex.I +
        hπ.logCharFun z - hπ.logCharFun (Real.exp (-lam * t) • z)) := by
  intro hπ
  have hchar := (invariant_levyOUTransitionKernel_iff_charFun hlam hμ).mp hinv
  let ψ : Euc d → ℂ := fun w ↦ hπ.logCharFun (Real.exp (-lam * t) • w) +
    ∫ s in (0 : ℝ)..t, hμ.logCharFun (Real.exp (-lam * s) • w)
  have hψ_cont : Continuous ψ := by
    have h2 : Continuous (fun w : Euc d ↦
        levyKhintchineExponent (levyOUTransitionTriplet lam
          (LevyTriplet.ofInfinitelyDivisible hμ) t) w) := continuous_levyKhintchineExponent _
    have h2' : Continuous (fun w : Euc d ↦
        ∫ s in (0 : ℝ)..t, hμ.logCharFun (Real.exp (-lam * s) • w)) := by
      refine h2.congr fun w ↦ ?_
      rw [levyKhintchineExponent_levyOUTransitionTriplet hlam _ ht.le]
      simp [levyKhintchineExponent_ofInfinitelyDivisible hμ]
    exact (hπ.continuous_logCharFun.comp (continuous_const_smul _)).add h2'
  have hψ_eq : ψ = hπ.logCharFun :=
    hπ.logCharFun_eq hψ_cont (by simp [ψ]) fun w ↦ by
      rw [hchar t ht w, ← hπ.exp_logCharFun, ← Complex.exp_add]
  have hint_eq : (∫ s in (0 : ℝ)..t, hμ.logCharFun (Real.exp (-lam * s) • z)) =
      hπ.logCharFun z - hπ.logCharFun (Real.exp (-lam * t) • z) := by
    have hz := congrFun hψ_eq z; dsimp [ψ] at hz; linear_combination hz
  rw [charFun_levyOUTransitionKernel hlam hμ ht.le y z, hint_eq]; ring_nf

private lemma lintegral_min_exp_sq_one_Ioi_le {lam : ℝ} (hlam : 0 < lam) (y : Euc d) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (min (‖Real.exp (-lam * s) • y‖ ^ 2) 1)) ≤
      ENNReal.ofReal (1 / (2 * lam) * min (‖y‖ ^ 2) 1) +
        ENNReal.ofReal (1 / lam) * ({y : Euc d | 1 < ‖y‖}.indicator
          (fun y ↦ ENNReal.ofReal (Real.log ‖y‖)) y) := by
  have hexp_int : ∀ a : ℝ, (∫⁻ s in Ioi a, ENNReal.ofReal (Real.exp (-2 * lam * s))) =
      ENNReal.ofReal (Real.exp (-2 * lam * a) / (2 * lam)) := fun a ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) a)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith) a]
    congr 1; field_simp
  have hnorm_eq : ∀ s : ℝ, ‖Real.exp (-lam * s) • y‖ ^ 2 = Real.exp (-2 * lam * s) * ‖y‖ ^ 2 := by
    intro s; rw [norm_smul, Real.norm_of_nonneg
        (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul]
    congr 2; ring
  by_cases hy : ‖y‖ ≤ 1
  · have hnot : y ∉ {y : Euc d | 1 < ‖y‖} := not_lt.mpr hy
    rw [Set.indicator_of_notMem hnot, mul_zero, add_zero,
      min_eq_left (by nlinarith [norm_nonneg y])]
    calc _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * lam * s) * ‖y‖ ^ 2) :=
            lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal
              (by rw [hnorm_eq]; exact min_le_left _ _)
      _ = ENNReal.ofReal (‖y‖ ^ 2) *
            ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * lam * s)) := by
            simp_rw [mul_comm (Real.exp _) (‖y‖ ^ 2), ENNReal.ofReal_mul (sq_nonneg _)]
            exact lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (1 / (2 * lam) * ‖y‖ ^ 2) := by
            rw [hexp_int 0, mul_zero, Real.exp_zero, ← ENNReal.ofReal_mul (sq_nonneg _)]
            congr 1; ring
  · have hy1 : 1 < ‖y‖ := not_le.mp hy
    set s0 := Real.log ‖y‖ / lam
    have hs0 : 0 < s0 := div_pos (Real.log_pos hy1) hlam
    have hsplit : Ioi (0 : ℝ) = Ioc 0 s0 ∪ Ioi s0 := (Ioc_union_Ioi_eq_Ioi hs0.le).symm
    rw [Set.indicator_of_mem hy1, min_eq_right (by nlinarith), mul_one,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / lam), hsplit,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    have hp1 : (∫⁻ s in Ioc 0 s0, ENNReal.ofReal (min (‖Real.exp (-lam * s) • y‖ ^ 2) 1)) ≤
        ENNReal.ofReal (1 / lam * Real.log ‖y‖) := by
      calc _ ≤ ∫⁻ _ in Ioc 0 s0, (1 : ℝ≥0∞) :=
              lintegral_mono fun _ ↦ (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq
                ENNReal.ofReal_one
        _ = ENNReal.ofReal s0 := by
              rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
        _ = ENNReal.ofReal (1 / lam * Real.log ‖y‖) := by congr 1; dsimp [s0]; ring
    have hp2 : (∫⁻ s in Ioi s0, ENNReal.ofReal (min (‖Real.exp (-lam * s) • y‖ ^ 2) 1)) ≤
        ENNReal.ofReal (1 / (2 * lam)) := by
      calc _ ≤ ∫⁻ s in Ioi s0, ENNReal.ofReal (Real.exp (-2 * lam * s) * ‖y‖ ^ 2) :=
              lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal
                (by rw [hnorm_eq]; exact min_le_left _ _)
        _ = ENNReal.ofReal (‖y‖ ^ 2) *
              ∫⁻ s in Ioi s0, ENNReal.ofReal (Real.exp (-2 * lam * s)) := by
              simp_rw [mul_comm (Real.exp _) (‖y‖ ^ 2), ENNReal.ofReal_mul (sq_nonneg _)]
              exact lintegral_const_mul _ (by fun_prop)
        _ = ENNReal.ofReal (1 / (2 * lam)) := by
              rw [hexp_int s0, ← ENNReal.ofReal_mul (sq_nonneg _)]
              congr 1
              have hexp_s0 : Real.exp (-2 * lam * s0) = (‖y‖ ^ 2)⁻¹ := by
                have hy0 : (0 : ℝ) < ‖y‖ := by linarith
                rw [show -2 * lam * s0 = -(2 * Real.log ‖y‖) by
                  dsimp [s0]; field_simp [hlam.ne'], Real.exp_neg,
                  show 2 * Real.log ‖y‖ = Real.log (‖y‖ ^ 2) by rw [Real.log_pow]; simp,
                  Real.exp_log (pow_pos hy0 2)]
              rw [hexp_s0]; field_simp [(by linarith : ‖y‖ ≠ 0)]
    exact (add_le_add hp1 hp2).trans_eq (add_comm _ _)

private lemma lintegral_log_gt_one_lt_top {ν : Measure (Euc d)} (hν : IsLevyMeasure ν)
    (hlog : ∫⁻ y in {y : Euc d | 2 < ‖y‖}, ENNReal.ofReal (Real.log ‖y‖) ∂ν < ⊤) :
    ∫⁻ y in {y : Euc d | 1 < ‖y‖}, ENNReal.ofReal (Real.log ‖y‖) ∂ν < ⊤ := by
  have hsub : {y : Euc d | 1 < ‖y‖} ⊆ {y : Euc d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2} ∪ {y : Euc d | 2 < ‖y‖} := by
    intro y hy; by_cases h2 : ‖y‖ ≤ 2
    · exact Or.inl ⟨hy, h2⟩
    · exact Or.inr (lt_of_not_ge h2)
  refine (lintegral_mono_set hsub).trans_lt ((lintegral_union_le _ _ _).trans_lt ?_)
  refine ENNReal.add_lt_top.mpr ⟨?_, hlog⟩
  have hle : (∫⁻ y in {y : Euc d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2}, ENNReal.ofReal (Real.log ‖y‖) ∂ν) ≤
      ENNReal.ofReal (Real.log 2) * ν {y : Euc d | 1 ≤ ‖y‖} := by
    calc _ ≤ ∫⁻ _ in {y : Euc d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2}, ENNReal.ofReal (Real.log 2) ∂ν :=
            setLIntegral_mono'
              ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
                (isClosed_le continuous_norm continuous_const).measurableSet)
              fun y hy ↦ ENNReal.ofReal_le_ofReal
                (Real.log_le_log (by linarith [hy.1]) hy.2)
      _ = ENNReal.ofReal (Real.log 2) * ν {y : Euc d | 1 < ‖y‖ ∧ ‖y‖ ≤ 2} := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.log 2) * ν {y : Euc d | 1 ≤ ‖y‖} :=
            mul_le_mul_of_nonneg_left (measure_mono fun _ (hy : 1 < ‖_‖ ∧ ‖_‖ ≤ 2) ↦ hy.1.le)
              bot_le
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hν.measure_norm_ge_lt_top one_pos))

private lemma lintegral_ouDrift_Ioi_le {lam : ℝ} (hlam : 0 < lam) (y : Euc d) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
      ‖(1 / (1 + ‖Real.exp (-lam * s) • y‖ ^ 2) - 1 / (1 + ‖y‖ ^ 2)) •
        (Real.exp (-lam * s) • y)‖) ≤
      ENNReal.ofReal (2 / lam * min (‖y‖ ^ 2) 1) +
        ENNReal.ofReal (2 / lam) * ({y : Euc d | 1 < ‖y‖}.indicator
          (fun y ↦ ENNReal.ofReal (Real.log ‖y‖)) y) := by
  have hexp_int : ∀ a : ℝ, (∫⁻ s in Ioi a, ENNReal.ofReal (Real.exp (-lam * s))) =
      ENNReal.ofReal (Real.exp (-lam * a) / lam) := fun a ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) a)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith) a]
    congr 1; field_simp
  have hpt_le : ∀ s : ℝ, 0 ≤ s →
      ‖(1 / (1 + ‖Real.exp (-lam * s) • y‖ ^ 2) - 1 / (1 + ‖y‖ ^ 2)) •
        (Real.exp (-lam * s) • y)‖ ≤ Real.exp (-lam * s) * ‖y‖ ^ 3 ∧
      ‖(1 / (1 + ‖Real.exp (-lam * s) • y‖ ^ 2) - 1 / (1 + ‖y‖ ^ 2)) •
        (Real.exp (-lam * s) • y)‖ ≤ Real.exp (-lam * s) * ‖y‖ ∧
      ‖(1 / (1 + ‖Real.exp (-lam * s) • y‖ ^ 2) - 1 / (1 + ‖y‖ ^ 2)) •
        (Real.exp (-lam * s) • y)‖ ≤ 2 := fun s hs ↦ by
    set c := Real.exp (-lam * s)
    have hc0 : 0 < c := Real.exp_pos _
    have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hcy : ‖c • y‖ = c * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hc0.le]
    have h1 : 0 < 1 + (c * ‖y‖) ^ 2 := by positivity
    have h2 : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hdiff : 0 ≤ 1 / (1 + (c * ‖y‖) ^ 2) - 1 / (1 + ‖y‖ ^ 2) := by
      rw [sub_nonneg]; refine one_div_le_one_div_of_le h1 ?_
      rw [mul_pow]; have : c ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖y‖]
    have hnorm : ‖(1 / (1 + ‖c • y‖ ^ 2) - 1 / (1 + ‖y‖ ^ 2)) • (c • y)‖ =
        (1 / (1 + (c * ‖y‖) ^ 2) - 1 / (1 + ‖y‖ ^ 2)) * (c * ‖y‖) := by
      rw [norm_smul, hcy, Real.norm_of_nonneg hdiff]
    rw [hnorm]
    refine ⟨?_, ?_, ?_⟩
    · have hrew : (1 / (1 + (c * ‖y‖) ^ 2) - 1 / (1 + ‖y‖ ^ 2)) * (c * ‖y‖) =
          (1 - c ^ 2) * (c * ‖y‖ ^ 3) / ((1 + (c * ‖y‖) ^ 2) * (1 + ‖y‖ ^ 2)) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [hrew, div_le_iff₀ (mul_pos h1 h2)]
      have hden : 1 ≤ (1 + (c * ‖y‖) ^ 2) * (1 + ‖y‖ ^ 2) := by
        nlinarith [sq_nonneg (c * ‖y‖), sq_nonneg ‖y‖]
      have h1c2 : 1 - c ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hc0.le (pow_nonneg (norm_nonneg y) 3)]
    · have hsub1 : 1 / (1 + (c * ‖y‖) ^ 2) - 1 / (1 + ‖y‖ ^ 2) ≤ 1 :=
        (sub_le_self _ (by positivity)).trans
          ((div_le_one h1).mpr (by nlinarith [sq_nonneg (c * ‖y‖)]))
      nlinarith [mul_nonneg hc0.le (norm_nonneg y)]
    · exact (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)).trans
        (by rw [one_div_mul_eq_div, div_le_iff₀ h1]; nlinarith [sq_nonneg (c * ‖y‖ - 1)])
  by_cases hy : ‖y‖ ≤ 1
  · rw [Set.indicator_of_notMem (not_lt.mpr hy), mul_zero, add_zero,
      min_eq_left (by nlinarith [norm_nonneg y])]
    have hcube : ‖y‖ ^ 3 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖, norm_nonneg y]
    calc _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * s) * ‖y‖ ^ 2) :=
            setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ENNReal.ofReal_le_ofReal
              ((hpt_le s hs.le).1.trans (mul_le_mul_of_nonneg_left hcube (Real.exp_pos _).le))
      _ = ENNReal.ofReal (‖y‖ ^ 2) * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * s)) := by
            simp_rw [mul_comm (Real.exp _) (‖y‖ ^ 2), ENNReal.ofReal_mul (sq_nonneg _)]
            exact lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (2 / lam * ‖y‖ ^ 2) := by
            rw [hexp_int 0, mul_zero, Real.exp_zero, ← ENNReal.ofReal_mul (sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (by
              have : 0 ≤ ‖y‖ ^ 2 / lam := div_nonneg (sq_nonneg _) hlam.le
              have hrew : 2 / lam * ‖y‖ ^ 2 = 2 * (‖y‖ ^ 2 / lam) := by ring
              have hrew2 : ‖y‖ ^ 2 * (1 / lam) = ‖y‖ ^ 2 / lam := by ring
              linarith)
  · have hy1 : 1 < ‖y‖ := not_le.mp hy
    set s0 := Real.log ‖y‖ / lam
    have hs0 : 0 < s0 := div_pos (Real.log_pos hy1) hlam
    have hsplit : Ioi (0 : ℝ) = Ioc 0 s0 ∪ Ioi s0 := (Ioc_union_Ioi_eq_Ioi hs0.le).symm
    rw [Set.indicator_of_mem hy1, min_eq_right (by nlinarith), mul_one,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / lam), hsplit,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    have hp1 : (∫⁻ s in Ioc 0 s0, ENNReal.ofReal
        ‖(1 / (1 + ‖Real.exp (-lam * s) • y‖ ^ 2) - 1 / (1 + ‖y‖ ^ 2)) •
          (Real.exp (-lam * s) • y)‖) ≤ ENNReal.ofReal (2 / lam * Real.log ‖y‖) := by
      calc _ ≤ ∫⁻ _ in Ioc 0 s0, ENNReal.ofReal 2 :=
              setLIntegral_mono' measurableSet_Ioc fun s hs ↦
                ENNReal.ofReal_le_ofReal (hpt_le s hs.1.le).2.2
        _ = ENNReal.ofReal (2 / lam * Real.log ‖y‖) := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
                ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; dsimp [s0]; ring
    have hp2 : (∫⁻ s in Ioi s0, ENNReal.ofReal
        ‖(1 / (1 + ‖Real.exp (-lam * s) • y‖ ^ 2) - 1 / (1 + ‖y‖ ^ 2)) •
          (Real.exp (-lam * s) • y)‖) ≤ ENNReal.ofReal (2 / lam) := by
      calc _ ≤ ∫⁻ s in Ioi s0, ENNReal.ofReal (Real.exp (-lam * s) * ‖y‖) :=
              setLIntegral_mono' measurableSet_Ioi fun s hs ↦
                ENNReal.ofReal_le_ofReal (hpt_le s (hs0.le.trans hs.le)).2.1
        _ = ENNReal.ofReal ‖y‖ * ∫⁻ s in Ioi s0, ENNReal.ofReal (Real.exp (-lam * s)) := by
              simp_rw [mul_comm (Real.exp _) ‖y‖, ENNReal.ofReal_mul (norm_nonneg _)]
              exact lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (2 / lam) := by
              rw [hexp_int s0, ← ENNReal.ofReal_mul (norm_nonneg _)]
              have hexp_s0 : Real.exp (-lam * s0) = ‖y‖⁻¹ := by
                rw [show -lam * s0 = -Real.log ‖y‖ by dsimp [s0]; field_simp [hlam.ne'],
                  Real.exp_neg, Real.exp_log (by linarith)]
              rw [hexp_s0, show ‖y‖ * (‖y‖⁻¹ / lam) = 1 / lam by
                field_simp [(by linarith : ‖y‖ ≠ 0)]]
              exact ENNReal.ofReal_le_ofReal (by
                exact div_le_div_of_nonneg_right (by norm_num) hlam.le)
    exact (add_le_add hp1 hp2).trans_eq (add_comm _ _)

/-- **Sato Theorem 17.5**: the Ornstein–Uhlenbeck transition semigroup driven by an infinitely
divisible law `μ` with damping `lam > 0` admits an invariant probability measure if and only if
the canonical Lévy measure of `μ` has finite logarithmic tail moment
$\int_{\{\|y\| > 2\}} \log \|y\|\,\mathrm{d}\nu(y) < \infty$. -/
theorem exists_invariant_levyOUTransitionKernel_iff_log_moment {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ) :
    (∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
      ∀ t > 0, (levyOUTransitionKernel lam μ t).Invariant π) ↔
      ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | 2 < ‖y‖},
        ENNReal.ofReal (Real.log ‖y‖) ∂(LevyTriplet.ofInfinitelyDivisible hμ).levyMeasure < ⊤ := by
  set τ := LevyTriplet.ofInfinitelyDivisible hμ
  have := τ.isLevyMeasure.sigmaFinite
  constructor
  · rintro ⟨π, hπprob, hinv⟩
    have hπ : IsInfinitelyDivisible π :=
      isInfinitelyDivisible_of_invariant_levyOUTransitionKernel hlam hμ hinv
    set τπ := LevyTriplet.ofInfinitelyDivisible hπ
    have hle_t : ∀ t > 0, (levyOUTransitionTriplet lam τ t).levyMeasure ≤ τπ.levyMeasure := by
      intro t ht
      have hchar := (invariant_levyOUTransitionKernel_iff_charFun hlam hμ).mp hinv t ht
      set L_t : Euc d →ₗ[ℝ] Euc d := Real.exp (-lam * t) • LinearMap.id
      have hexp_eq : levyKhintchineExponent τπ =
          levyKhintchineExponent ((τπ.mapLinear L_t).add (levyOUTransitionTriplet lam τ t)) := by
        have hsum_eq : (fun z ↦ levyKhintchineExponent ((τπ.mapLinear L_t).add
            (levyOUTransitionTriplet lam τ t)) z) = hπ.logCharFun :=
          hπ.logCharFun_eq (continuous_levyKhintchineExponent _) (levyKhintchineExponent_zero _)
            fun z ↦ by
              rw [hchar z, levyKhintchineExponent_add, levyKhintchineExponent_mapLinear_smul_id,
                levyKhintchineExponent_ofInfinitelyDivisible hπ,
                levyKhintchineExponent_levyOUTransitionTriplet hlam τ ht.le,
                levyKhintchineExponent_ofInfinitelyDivisible hμ, Complex.exp_add,
                hπ.exp_logCharFun]
        rw [levyKhintchineExponent_ofInfinitelyDivisible hπ, ← hsum_eq]
      have htri : τπ = (τπ.mapLinear L_t).add (levyOUTransitionTriplet lam τ t) :=
        levyTriplet_eq_of_levyKhintchineExponent_eq hexp_eq
      rw [htri, LevyTriplet.add_levyMeasure]; exact Measure.le_add_left le_rfl
    have hfin_sup : (∫⁻ y, ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (min (‖Real.exp (-lam * s) • y‖ ^ 2) 1) ∂volume ∂τ.levyMeasure) < ⊤ := by
      have hstep : ∀ n : ℕ, (∫⁻ y, ∫⁻ s in Ioo (0 : ℝ) ((n : ℝ) + 1),
          ENNReal.ofReal (min (‖Real.exp (-lam * s) • y‖ ^ 2) 1) ∂volume ∂τ.levyMeasure) ≤
          ∫⁻ w, ENNReal.ofReal (min (‖w‖ ^ 2) 1) ∂τπ.levyMeasure := fun n ↦ by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        calc _ = ∫⁻ s in Ioo (0 : ℝ) ((n : ℝ) + 1), ∫⁻ y,
                  ENNReal.ofReal (min (‖Real.exp (-lam * s) • y‖ ^ 2) 1) ∂τ.levyMeasure ∂volume :=
                (lintegral_lintegral_swap (by fun_prop)).symm
          _ = ∫⁻ w, ENNReal.ofReal (min (‖w‖ ^ 2) 1)
                ∂(levyOUTransitionTriplet lam τ ((n : ℝ) + 1)).levyMeasure := by
                rw [levyOUTransitionTriplet_levyMeasure_of_pos hlam τ hn,
                  lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]
          _ ≤ ∫⁻ w, ENNReal.ofReal (min (‖w‖ ^ 2) 1) ∂τπ.levyMeasure :=
                lintegral_mono' (hle_t _ hn) le_rfl
      have hinner : ∀ y : Euc d,
          (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (min (‖Real.exp (-lam * s) • y‖ ^ 2) 1)) =
            ⨆ n : ℕ, ∫⁻ s in Ioo (0 : ℝ) ((n : ℝ) + 1),
              ENNReal.ofReal (min (‖Real.exp (-lam * s) • y‖ ^ 2) 1) := fun y ↦ by
        simp_rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        rw [← lintegral_iSup (fun n ↦ (by fun_prop : Measurable _).indicator measurableSet_Ioo)
          (fun m n hmn s ↦ Set.indicator_le_indicator_of_subset
            (Ioo_subset_Ioo_right (by exact_mod_cast Nat.add_le_add_right hmn 1))
            (fun _ ↦ zero_le) s)]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : 0 < s
        · rw [Set.indicator_of_mem hs]
          refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_self _ _ s)
          obtain ⟨N, hN⟩ := exists_nat_gt s
          exact le_iSup_of_le N (by
            rw [Set.indicator_of_mem (show s ∈ Ioo 0 ((N : ℝ) + 1) from ⟨hs, by linarith⟩)])
        · rw [Set.indicator_of_notMem hs]
          exact (ENNReal.iSup_eq_zero.mpr fun (n : ℕ) ↦
            Set.indicator_of_notMem (fun (h : s ∈ Ioo 0 ((n : ℝ) + 1)) ↦ hs h.1) _).symm
      simp_rw [hinner]
      rw [lintegral_iSup
        (fun n ↦ (by fun_prop : Measurable fun p : Euc d × ℝ ↦
          ENNReal.ofReal (min (‖Real.exp (-lam * p.2) • p.1‖ ^ 2) 1)).lintegral_prod_right')
        (fun m n hmn y ↦ lintegral_mono_set
          (Ioo_subset_Ioo_right (by exact_mod_cast Nat.add_le_add_right hmn 1)))]
      exact (iSup_le hstep).trans_lt τπ.isLevyMeasure.2
    have hlow : ENNReal.ofReal (1 / lam) *
        (∫⁻ y in {y : Euc d | 2 < ‖y‖}, ENNReal.ofReal (Real.log ‖y‖) ∂τ.levyMeasure) ≤
        ∫⁻ y, ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (min (‖Real.exp (-lam * s) • y‖ ^ 2) 1) ∂volume ∂τ.levyMeasure := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine (setLIntegral_le_lintegral {y : Euc d | 2 < ‖y‖} _).trans' ?_
      refine setLIntegral_mono' (isOpen_lt continuous_const continuous_norm).measurableSet
        fun y (hy : 2 < ‖y‖) ↦ ?_
      have hsub : Ioo (0 : ℝ) (Real.log ‖y‖ / lam) ⊆ Ioi (0 : ℝ) := fun _ hs ↦ hs.1
      have hlog_pos : 0 < Real.log ‖y‖ := Real.log_pos (by linarith [hy])
      calc ENNReal.ofReal (1 / lam) * ENNReal.ofReal (Real.log ‖y‖)
          = ENNReal.ofReal (Real.log ‖y‖ / lam) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ = ∫⁻ _ in Ioo (0 : ℝ) (Real.log ‖y‖ / lam), (1 : ℝ≥0∞) := by
            rw [setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero]
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) (Real.log ‖y‖ / lam),
              ENNReal.ofReal (min (‖Real.exp (-lam * s) • y‖ ^ 2) 1) :=
            setLIntegral_mono' measurableSet_Ioo fun s hs ↦ by
              have hgt1 : 1 ≤ Real.exp (-lam * s) * ‖y‖ := by
                have hlt : lam * s < Real.log ‖y‖ := (lt_div_iff₀' hlam).mp hs.2
                have hexp : Real.exp (lam * s) < ‖y‖ :=
                  (Real.exp_lt_exp.mpr hlt).trans_eq (Real.exp_log (by linarith [hy]))
                have hpos : 0 < Real.exp (lam * s) := Real.exp_pos _
                rw [show -lam * s = -(lam * s) by ring, Real.exp_neg, inv_mul_eq_div,
                  one_le_div hpos]
                exact hexp.le
              have hsq : 1 ≤ ‖Real.exp (-lam * s) • y‖ ^ 2 := by
                rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; nlinarith
              rw [min_eq_right hsq, ENNReal.ofReal_one]
        _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (min (‖Real.exp (-lam * s) • y‖ ^ 2) 1) :=
            lintegral_mono_set hsub
    have hmul_lt := hlow.trans_lt hfin_sup
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  · intro hlog
    have hlog1 := lintegral_log_gt_one_lt_top τ.isLevyMeasure hlog
    have hν_inf_levy : IsLevyMeasure (((volume.restrict (Ioi (0 : ℝ))).prod τ.levyMeasure).map
        (fun p : ℝ × Euc d ↦ Real.exp (-lam * p.1) • p.2)) := by
      have hm : Measurable (fun p : ℝ × Euc d ↦ Real.exp (-lam * p.1) • p.2) := by fun_prop
      refine ⟨?_, ?_⟩
      · rw [Measure.map_apply hm isClosed_singleton.measurableSet,
          show (fun p : ℝ × Euc d ↦ Real.exp (-lam * p.1) • p.2) ⁻¹' {0} =
            univ ×ˢ {0} by ext ⟨s, y⟩; simp [Real.exp_ne_zero],
          Measure.prod_prod, τ.isLevyMeasure.measure_singleton_zero, mul_zero]
      · rw [lintegral_map (by fun_prop) hm, lintegral_prod _ (by fun_prop),
          lintegral_lintegral_swap (by fun_prop)]
        calc _ ≤ ∫⁻ y, (ENNReal.ofReal (1 / (2 * lam) * min (‖y‖ ^ 2) 1) +
                  ENNReal.ofReal (1 / lam) * ({y : Euc d | 1 < ‖y‖}.indicator
                    (fun y ↦ ENNReal.ofReal (Real.log ‖y‖)) y)) ∂τ.levyMeasure :=
                lintegral_mono (lintegral_min_exp_sq_one_Ioi_le hlam)
          _ = ENNReal.ofReal (1 / (2 * lam)) *
                (∫⁻ y, ENNReal.ofReal (min (‖y‖ ^ 2) 1) ∂τ.levyMeasure) +
              ENNReal.ofReal (1 / lam) *
                (∫⁻ y in {y : Euc d | 1 < ‖y‖}, ENNReal.ofReal (Real.log ‖y‖) ∂τ.levyMeasure) := by
                rw [lintegral_add_left (by fun_prop)]
                congr 1
                · simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * lam))]
                  exact lintegral_const_mul _ (by fun_prop)
                · rw [lintegral_const_mul _ ((by fun_prop : Measurable _).indicator
                    (isOpen_lt continuous_const continuous_norm).measurableSet),
                    lintegral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet]
          _ < ⊤ := ENNReal.add_lt_top.mpr
                ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top τ.isLevyMeasure.2,
                 ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlog1⟩
    let g_drift : ℝ × Euc d → Euc d := fun p ↦
      (1 / (1 + ‖Real.exp (-lam * p.1) • p.2‖ ^ 2) - 1 / (1 + ‖p.2‖ ^ 2)) •
        (Real.exp (-lam * p.1) • p.2)
    have hg_cont : Continuous g_drift := by
      have h1 : Continuous (fun p : ℝ × Euc d ↦ 1 + ‖Real.exp (-lam * p.1) • p.2‖ ^ 2) := by
        fun_prop
      have h2 : Continuous (fun p : ℝ × Euc d ↦ 1 + ‖p.2‖ ^ 2) := by fun_prop
      exact ((continuous_const.div h1 fun p ↦ ne_of_gt (by positivity)).sub
        (continuous_const.div h2 fun p ↦ ne_of_gt (by positivity))).smul (by fun_prop)
    have hg_prod : Integrable g_drift ((volume.restrict (Ioi (0 : ℝ))).prod τ.levyMeasure) := by
      refine ⟨hg_cont.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ (by fun_prop),
        lintegral_lintegral_swap (by fun_prop)]
      have hrew : ∀ y s, ‖g_drift (s, y)‖ₑ = ENNReal.ofReal ‖g_drift (s, y)‖ := fun _ _ ↦
        (ofReal_norm _).symm
      simp_rw [hrew]
      calc _ ≤ ∫⁻ y, (ENNReal.ofReal (2 / lam * min (‖y‖ ^ 2) 1) +
                ENNReal.ofReal (2 / lam) * ({y : Euc d | 1 < ‖y‖}.indicator
                  (fun y ↦ ENNReal.ofReal (Real.log ‖y‖)) y)) ∂τ.levyMeasure :=
              lintegral_mono (lintegral_ouDrift_Ioi_le hlam)
        _ = ENNReal.ofReal (2 / lam) *
              (∫⁻ y, ENNReal.ofReal (min (‖y‖ ^ 2) 1) ∂τ.levyMeasure) +
            ENNReal.ofReal (2 / lam) *
              (∫⁻ y in {y : Euc d | 1 < ‖y‖}, ENNReal.ofReal (Real.log ‖y‖) ∂τ.levyMeasure) := by
              rw [lintegral_add_left (by fun_prop)]
              congr 1
              · simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / lam)]
                exact lintegral_const_mul _ (by fun_prop)
              · rw [lintegral_const_mul _ ((by fun_prop : Measurable _).indicator
                  (isOpen_lt continuous_const continuous_norm).measurableSet),
                  lintegral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet]
        _ < ⊤ := ENNReal.add_lt_top.mpr
              ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top τ.isLevyMeasure.2,
               ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlog1⟩
    let τ_inf : LevyTriplet d :=
      { drift := (1 / lam) • τ.drift +
          ∫ p, g_drift p ∂((volume.restrict (Ioi (0 : ℝ))).prod τ.levyMeasure)
        cov := (1 / (2 * lam)) • τ.cov
        cov_posSemidef := τ.cov_posSemidef.smul (by positivity)
        levyMeasure := ((volume.restrict (Ioi (0 : ℝ))).prod τ.levyMeasure).map
          (fun p ↦ Real.exp (-lam * p.1) • p.2)
        isLevyMeasure := hν_inf_levy }
    have hψ_inf : ∀ z : Euc d, IntegrableOn (fun s ↦ levyKhintchineExponent τ
        (Real.exp (-lam * s) • z)) (Ioi 0) volume ∧
        levyKhintchineExponent τ_inf z =
          ∫ s in Ioi (0 : ℝ), levyKhintchineExponent τ (Real.exp (-lam * s) • z) := fun z ↦ by
      let g_jump : ℝ × Euc d → ℂ := fun p ↦ levyKhintchineKernel z (Real.exp (-lam * p.1) • p.2)
      have hker := continuous_levyKhintchineKernel_aux z
      have hgj_cont : Continuous g_jump :=
        hker.comp ((Real.continuous_exp.comp
          (continuous_const.mul continuous_fst)).smul continuous_snd)
      have hgj_prod : Integrable g_jump ((volume.restrict (Ioi (0 : ℝ))).prod τ.levyMeasure) := by
        have hki := integrable_levyKhintchineKernel hν_inf_levy z
        exact (integrable_map_measure hker.aestronglyMeasurable (by fun_prop)).mp hki
      have hmap_jump : ∀ s : ℝ,
          (∫ y, levyKhintchineKernel z y
            ∂(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).levyMeasure) =
            ∫ y, g_jump (s, y) ∂τ.levyMeasure := fun s ↦ by
        set L_s : Euc d →ₗ[ℝ] Euc d := Real.exp (-lam * s) • LinearMap.id
        have hLm : Measurable L_s := L_s.continuous_of_finiteDimensional.measurable
        have hrest : ((τ.levyMeasure.map L_s).restrict {(0 : Euc d)}ᶜ) = τ.levyMeasure.map L_s := by
          refine Measure.restrict_eq_self_of_ae_mem ?_
          rw [ae_iff, show {a : Euc d | a ∉ ({0} : Set _)ᶜ} = {0} by ext; simp,
            Measure.map_apply hLm isClosed_singleton.measurableSet,
            show L_s ⁻¹' {0} = {0} by ext y; simp [L_s, Real.exp_ne_zero],
            τ.isLevyMeasure.measure_singleton_zero]
        rw [LevyTriplet.mapLinear_levyMeasure, hrest,
          integral_map hLm.aemeasurable hker.aestronglyMeasurable]; rfl
      have hi_dr1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) • τ.drift) (Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith) 0).smul_const τ.drift
      have hi_dr2 : IntegrableOn (fun s : ℝ ↦ ∫ y, g_drift (s, y) ∂τ.levyMeasure) (Ioi 0) volume :=
        hg_prod.integral_prod_left
      have hi_drift : IntegrableOn
          (fun s : ℝ ↦ (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift) (Ioi 0) volume :=
        (hi_dr1.add hi_dr2).congr_fun (fun s _ ↦ by simp [LevyTriplet.mapLinear_drift, g_drift])
          measurableSet_Ioi
      have hdrift_eq : τ_inf.drift =
          ∫ s in Ioi (0 : ℝ), (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift := by
        dsimp [τ_inf]
        have h1 : (1 / lam) • τ.drift = ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) • τ.drift := by
          rw [integral_smul_const, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]
          congr 1; field_simp
        rw [h1, integral_prod _ hg_prod, ← integral_add hi_dr1 hi_dr2]
      have hinner_drift : ⟪τ_inf.drift, z⟫ =
          ∫ s in Ioi (0 : ℝ), ⟪(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift, z⟫ := by
        rw [hdrift_eq]
        simpa [innerSL_apply_apply, real_inner_comm] using
          ((innerSL ℝ (E := Euc d) z).integral_comp_comm hi_drift).symm
      have hi_dr_c : IntegrableOn
          (fun s ↦ (⟪(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift, z⟫ : ℂ) * Complex.I)
          (Ioi 0) volume := by
        have hi_in : IntegrableOn
            (fun s ↦ ⟪(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift, z⟫)
            (Ioi 0) volume := by
          change Integrable _ (volume.restrict (Ioi 0))
          simpa [innerSL_apply_apply, real_inner_comm] using
            (innerSL ℝ (E := Euc d) z).integrable_comp hi_drift
        exact hi_in.ofReal.mul_const Complex.I
      have hcov_s : ∀ s : ℝ, z.ofLp ⬝ᵥ
          (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).cov.mulVec z.ofLp =
          Real.exp (-2 * lam * s) * (z.ofLp ⬝ᵥ τ.cov.mulVec z.ofLp) := fun s ↦ by
        have hmat : (Matrix.of fun i j : Fin d ↦
            (Real.exp (-lam * s) • (LinearMap.id : Euc d →ₗ[ℝ] Euc d))
              (EuclideanSpace.single j (1 : ℝ)) i) =
            Real.exp (-lam * s) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          ext i j; simp [EuclideanSpace.single, Matrix.one_apply]
        rw [LevyTriplet.mapLinear_cov, hmat, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
          ← Real.exp_add, show -lam * s + -lam * s = -2 * lam * s by ring,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hi_cov_c : IntegrableOn
          (fun s ↦ (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ
            (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).cov.mulVec z.ofLp) : ℝ) : ℂ))
          (Ioi 0) volume := by
        simp_rw [hcov_s]
        exact (((integrableOn_exp_mul_Ioi (by linarith) 0).mul_const _).const_mul _).ofReal
      have hi_jump : IntegrableOn
          (fun s ↦ ∫ y, levyKhintchineKernel z y
            ∂(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).levyMeasure) (Ioi 0) volume := by
        simp_rw [hmap_jump]; exact hgj_prod.integral_prod_left
      have htot_eq : ∀ s, levyKhintchineExponent τ (Real.exp (-lam * s) • z) =
          ((⟪(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).drift, z⟫ : ℂ) * Complex.I -
            (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ
              (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).cov.mulVec z.ofLp) : ℝ) : ℂ)) +
            ∫ y, levyKhintchineKernel z y
              ∂(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).levyMeasure := fun s ↦ by
        rw [← levyKhintchineExponent_mapLinear_smul_id, levyKhintchineExponent_def]
      refine ⟨((hi_dr_c.sub hi_cov_c).add hi_jump).congr_fun (fun s _ ↦ (htot_eq s).symm)
          measurableSet_Ioi, ?_⟩
      have hjump_eq : (∫ y, levyKhintchineKernel z y ∂τ_inf.levyMeasure) =
          ∫ s in Ioi (0 : ℝ), ∫ y, levyKhintchineKernel z y
            ∂(τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).levyMeasure := by
        dsimp [τ_inf]
        rw [integral_map (by fun_prop) hker.aestronglyMeasurable, integral_prod _ hgj_prod]
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (hmap_jump s).symm
      have hcov_eq : (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ τ_inf.cov.mulVec z.ofLp) : ℝ) : ℂ) =
          ∫ s in Ioi (0 : ℝ), (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ
            (τ.mapLinear (Real.exp (-lam * s) • LinearMap.id)).cov.mulVec z.ofLp) : ℝ) : ℂ) := by
        simp_rw [hcov_s]; dsimp [τ_inf]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, integral_complex_ofReal]
        congr 1
        rw [integral_const_mul, integral_mul_const, integral_exp_mul_Ioi (by linarith) 0,
          mul_zero, Real.exp_zero]
        field_simp
      rw [levyKhintchineExponent_def, hinner_drift, hcov_eq, hjump_eq,
        ← integral_complex_ofReal, ← integral_mul_const, ← integral_sub hi_dr_c hi_cov_c]
      exact (integral_add (hi_dr_c.sub hi_cov_c) hi_jump).symm.trans
        (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (htot_eq s).symm)
    refine ⟨levyKhintchineSemigroup τ_inf 1, inferInstance,
      (invariant_levyOUTransitionKernel_iff_charFun hlam hμ).mpr fun t ht z ↦ ?_⟩
    rw [charFun_levyKhintchineSemigroup, charFun_levyKhintchineSemigroup,
      NNReal.coe_one, Complex.ofReal_one, one_mul, one_mul, ← Complex.exp_add,
      (hψ_inf z).2, (hψ_inf (Real.exp (-lam * t) • z)).2]
    congr 1
    have hsplit : Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi ht.le).symm
    have hint0 := (hψ_inf z).1
    have h1 := hint0.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) t ⊆ Ioi 0)
    have h2 := hint0.mono_set (Ioi_subset_Ioi ht.le)
    conv_lhs =>
      rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2, add_comm]
    congr 1
    · have himage : (fun s : ℝ ↦ t + s) '' Ioi 0 = Ioi t := by
        ext x; simp only [Set.mem_image, Set.mem_Ioi]
        exact ⟨fun ⟨s, hs, hxs⟩ ↦ by linarith, fun hx ↦ ⟨x - t, by linarith, by ring⟩⟩
      rw [← himage, (measurePreserving_add_left volume t).setIntegral_image_emb
        (measurableEmbedding_addLeft t)]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        rw [smul_smul, ← Real.exp_add]; congr 2; ring_nf
    · rw [intervalIntegral.integral_of_le ht.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        rw [levyKhintchineExponent_ofInfinitelyDivisible hμ]

/-! ### Concrete positive and negative stationary-law witnesses -/

/-- Positive witness: for every dimension `d` and damping `lam > 0`, the Ornstein–Uhlenbeck
transition semigroup driven by the standard Gaussian distribution admits an invariant probability
measure. -/
theorem exists_invariant_levyOUTransitionKernel_stdGaussian (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
      ∀ t > 0,
        (levyOUTransitionKernel lam (stdGaussian (EuclideanSpace ℝ (Fin d))) t).Invariant π := by
  have hμ := isInfinitelyDivisible_stdGaussian d
  rw [exists_invariant_levyOUTransitionKernel_iff_log_moment hlam hμ]
  have htri : LevyTriplet.ofInfinitelyDivisible hμ =
      LevyTriplet.gaussian (0 : Euc d) 1 Matrix.PosSemidef.one :=
    ofInfinitelyDivisible_eq hμ (levyKhintchineSemigroup_stdGaussian d).symm
  rw [htri, LevyTriplet.gaussian_levyMeasure]; simp

/-- Positive witness with nontrivial jumps in `{y | 2 < ‖y‖}`: the unit-rate compound Poisson
process with jumps at $3 e_0 \in \mathbb{R}^1$ admits an invariant Ornstein–Uhlenbeck law. -/
theorem exists_invariant_levyOUTransitionKernel_compoundPoisson {lam : ℝ} (hlam : 0 < lam) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure π ∧
      ∀ t > 0, (levyOUTransitionKernel lam
        (compoundPoissonSemigroup (Measure.dirac (EuclideanSpace.single (0 : Fin 1) (3 : ℝ))) 1)
        t).Invariant π := by
  set v : Euc 1 := EuclideanSpace.single (0 : Fin 1) (3 : ℝ)
  have hv0 : v ≠ 0 := fun h ↦ by
    have := congrArg (fun x : Euc 1 ↦ x 0) h; simp [v] at this
  have h0 : (Measure.dirac v) {0} = 0 := (isLevyMeasure_dirac hv0).measure_singleton_zero
  have hμ : IsInfinitelyDivisible (compoundPoissonSemigroup (Measure.dirac v) 1) :=
    (isPureJumpInfDiv_compoundPoisson (Measure.dirac v) h0).isInfinitelyDivisible
  rw [exists_invariant_levyOUTransitionKernel_iff_log_moment hlam hμ]
  have htri : LevyTriplet.ofInfinitelyDivisible hμ =
      LevyTriplet.compoundPoisson (Measure.dirac v) h0 :=
    ofInfinitelyDivisible_eq hμ (levyKhintchineSemigroup_compoundPoisson _ h0 1).symm
  rw [htri, LevyTriplet.compoundPoisson_levyMeasure]
  exact (setLIntegral_le_lintegral _ _).trans_lt
    (by rw [lintegral_dirac]; exact ENNReal.ofReal_lt_top)

/-- Heavy log-Pareto jump measure on $\mathbb{R}^1$: pushforward along $x \mapsto x e_0$ of the
density $(x (\log x)^2)^{-1}$ on $(3, \infty)$, which has finite total mass $(\log 3)^{-1}$ yet
infinite logarithmic tail moment. -/
def logParetoJumpMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ((volume.restrict (Ioi (3 : ℝ))).withDensity
    (fun x ↦ ENNReal.ofReal (1 / (x * (Real.log x) ^ 2)))).map
      (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x)

/-- Defining equation for `ProbabilityTheory.logParetoJumpMeasure`. -/
theorem logParetoJumpMeasure_def :
    logParetoJumpMeasure =
      ((volume.restrict (Ioi (3 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (1 / (x * (Real.log x) ^ 2)))).map
          (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) := by
  rfl

private lemma integrableOn_logPareto_density :
    IntegrableOn (fun x : ℝ ↦ 1 / (x * (Real.log x) ^ 2)) (Ioi (3 : ℝ)) volume := by
  have hd : ∀ x ∈ Ioi (3 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(Real.log t)⁻¹) (1 / (x * (Real.log x) ^ 2)) x := fun x hx ↦ by
    have hx0 : 0 < x := lt_trans (by norm_num) hx
    have hl0 : 0 < Real.log x := Real.log_pos (lt_trans (by norm_num) hx)
    convert ((Real.hasDerivAt_log hx0.ne').inv hl0.ne').neg using 1
    field_simp [hx0.ne', hl0.ne']
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ -(Real.log t)⁻¹) (Ici (3 : ℝ)) 3 :=
    (((Real.continuousAt_log (by norm_num : (3 : ℝ) ≠ 0)).inv₀
      (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne').neg).continuousWithinAt
  have htend : Tendsto (fun t : ℝ ↦ -(Real.log t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg
  exact integrableOn_Ioi_deriv_of_nonneg hcont hd
    (fun x hx ↦ by
      have hx0 : 0 < x := lt_trans (by norm_num) hx
      have hl0 : 0 < Real.log x := Real.log_pos (lt_trans (by norm_num) hx)
      positivity) htend

/-- `logParetoJumpMeasure` is a finite measure on $\mathbb{R}^1$. -/
instance isFiniteMeasure_logParetoJumpMeasure : IsFiniteMeasure logParetoJumpMeasure := by
  rw [logParetoJumpMeasure_def]
  have hm : Measurable (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) := by
    have heq : (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) =
        fun x : ℝ ↦ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext x i; simp [EuclideanSpace.single]
    rw [heq]; exact (continuous_id.smul continuous_const).measurable
  refine ⟨?_⟩
  rw [Measure.map_apply hm .univ, Set.preimage_univ, withDensity_apply _ .univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrableOn_logPareto_density
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ by
      have hx0 : 0 < x := lt_trans (by norm_num) hx
      positivity))]
  exact ENNReal.ofReal_lt_top

/-- `logParetoJumpMeasure` is a valid Lévy measure on $\mathbb{R}^1$. -/
theorem isLevyMeasure_logParetoJumpMeasure : IsLevyMeasure logParetoJumpMeasure := by
  refine isLevyMeasure_of_isFiniteMeasure ?_
  rw [logParetoJumpMeasure_def]
  have hm : Measurable (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) := by
    have heq : (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) =
        fun x : ℝ ↦ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext x i; simp [EuclideanSpace.single]
    rw [heq]; exact (continuous_id.smul continuous_const).measurable
  rw [Measure.map_apply hm isClosed_singleton.measurableSet,
    show (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) ⁻¹' {0} = {0} by
      ext x; constructor
      · intro hx; have := congrArg (fun v : Euc 1 ↦ v 0) (Set.mem_singleton_iff.mp hx)
        simpa using this
      · intro hx; rw [Set.mem_singleton_iff.mp hx]; simp,
    withDensity_apply _ isClosed_singleton.measurableSet, Measure.restrict_restrict
      isClosed_singleton.measurableSet]
  have hemp : ({(0 : ℝ)} ∩ Ioi (3 : ℝ)) = ∅ := by ext x; simp
  rw [hemp, Measure.restrict_empty, lintegral_zero_measure]

/-- Negative sharpness witness for Sato Theorem 17.5: the compound Poisson law driven by
`logParetoJumpMeasure` is infinitely divisible, yet for every `lam > 0` its Ornstein–Uhlenbeck
transition semigroup admits no invariant probability measure on $\mathbb{R}^1$. -/
theorem not_exists_invariant_levyOUTransitionKernel_logPareto {lam : ℝ} (hlam : 0 < lam) :
    ¬ ∃ π : Measure (EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure π ∧
      ∀ t > 0, (levyOUTransitionKernel lam
        (compoundPoissonSemigroup logParetoJumpMeasure 1) t).Invariant π := by
  have h0 : logParetoJumpMeasure {0} = 0 :=
    isLevyMeasure_logParetoJumpMeasure.measure_singleton_zero
  have hμ : IsInfinitelyDivisible (compoundPoissonSemigroup logParetoJumpMeasure 1) :=
    (isPureJumpInfDiv_compoundPoisson logParetoJumpMeasure h0).isInfinitelyDivisible
  rw [exists_invariant_levyOUTransitionKernel_iff_log_moment hlam hμ]
  have htri : LevyTriplet.ofInfinitelyDivisible hμ =
      LevyTriplet.compoundPoisson logParetoJumpMeasure h0 :=
    ofInfinitelyDivisible_eq hμ (levyKhintchineSemigroup_compoundPoisson _ h0 1).symm
  rw [htri, LevyTriplet.compoundPoisson_levyMeasure, not_lt, top_le_iff]
  have hm : Measurable (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) := by
    have heq : (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) =
        fun x : ℝ ↦ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext x i; simp [EuclideanSpace.single]
    rw [heq]; exact (continuous_id.smul continuous_const).measurable
  rw [logParetoJumpMeasure_def, setLIntegral_map
    (isOpen_lt continuous_const continuous_norm).measurableSet (by fun_prop) hm]
  have hbound : ∀ R : ℝ, 3 < R →
      ENNReal.ofReal (Real.log (Real.log R) - Real.log (Real.log 3)) ≤
        ∫⁻ x in (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) ⁻¹' {y : Euc 1 | 2 < ‖y‖},
          ENNReal.ofReal (Real.log ‖EuclideanSpace.single (0 : Fin 1) x‖)
          ∂((volume.restrict (Ioi (3 : ℝ))).withDensity
            (fun x ↦ ENNReal.ofReal (1 / (x * (Real.log x) ^ 2)))) := fun R hR ↦ by
    have hsub : Ioc 3 R ⊆ (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) ⁻¹'
        {y : Euc 1 | 2 < ‖y‖} := fun x hx ↦ by
      change 2 < ‖EuclideanSpace.single (0 : Fin 1) x‖
      rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (lt_trans (by norm_num) hx.1)]
      linarith [hx.1]
    refine (lintegral_mono_set hsub).trans' ?_
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop)
        measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    have hd : ∀ x ∈ uIcc (3 : ℝ) R, HasDerivAt (fun t ↦ Real.log (Real.log t))
        (1 / (x * Real.log x)) x := fun x hx ↦ by
      rw [uIcc_of_le hR.le] at hx
      have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
      have hl0 : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx.1)
      simpa only [Function.comp_def, one_div, mul_inv, mul_comm] using
        (Real.hasDerivAt_log hl0.ne').comp x (Real.hasDerivAt_log hx0.ne')
    have hint_R : IntegrableOn (fun x : ℝ ↦ 1 / (x * Real.log x)) (Ioc 3 R) volume := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
      refine continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono fun x hx ↦
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hx.1).ne')) fun x hx ↦ ?_
      exact (mul_pos (lt_of_lt_of_le (by norm_num) hx.1)
        (Real.log_pos (lt_of_lt_of_le (by norm_num) hx.1))).ne'
    have hval : ∫ x in (3 : ℝ)..R, 1 / (x * Real.log x) =
        Real.log (Real.log R) - Real.log (Real.log 3) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hint_R)
    rw [← hval, intervalIntegral.integral_of_le hR.le,
      ofReal_integral_eq_lintegral_ofReal hint_R
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx ↦ by
          have hx0 : 0 < x := lt_trans (by norm_num) hx.1
          have hl0 : 0 < Real.log x := Real.log_pos (lt_trans (by norm_num) hx.1)
          positivity))]
    refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : 0 < x := lt_trans (by norm_num) hx.1
    have hl0 : 0 < Real.log x := Real.log_pos (lt_trans (by norm_num) hx.1)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), EuclideanSpace.single,
      PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hx0]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp [hx0.ne', hl0.ne']))
  have htop_lim : Tendsto
      (fun R : ℝ ↦ ENNReal.ofReal (Real.log (Real.log R) - Real.log (Real.log 3)))
      atTop (𝓝 ⊤) := by
    have h1 : Tendsto (fun R : ℝ ↦ Real.log (Real.log R) - Real.log (Real.log 3)) atTop atTop := by
      simpa only [sub_eq_add_neg, Function.comp_apply] using
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).atTop_add tendsto_const_nhds
    exact ENNReal.tendsto_ofReal_atTop.comp h1
  refine eq_top_iff.mpr (le_of_tendsto_of_tendsto htop_lim tendsto_const_nhds ?_)
  filter_upwards [Ioi_mem_atTop (3 : ℝ)] with R hR
  exact hbound R hR

end StationaryLawsAndSato

end ProbabilityTheory
