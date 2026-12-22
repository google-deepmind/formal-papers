module

public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Even-Order `L^{2k}` Itô Integral Moment Inequalities and Initial-Factor Extraction

This module develops initial-measurable multiplier extraction and continuous-time $L^{2k}$ and
$L^p$ Burkholder–Davis–Gundy-type moment inequalities for `itoIntegral` and `localItoIntegral` on
raw filtrations without right-continuity or null-completion hypotheses:

1. **$\mathcal{F}_0$-measurable multiplier extraction**:
   - Bounded $\mathcal{F}_0$-measurable factors preserve `TauCeti.BrownianIntegrable` and factor out
     of `itoIntegral` (`itoIntegral_mul_of_stronglyMeasurable_zero`).
   - Arbitrary $\mathcal{F}_0$-measurable factors (with no boundedness or moment hypothesis)
     preserve `TauCeti.LocallyBrownianIntegrable` and factor out of `localItoIntegral`
     (`localItoIntegral_mul_of_stronglyMeasurable_zero`).
2. **All-order running-maximum moments for bounded integrands**:
   - Via `martingale_stochasticExp_of_bdd`, Doob's $L^2$ maximal inequality
     (`MeasureTheory.Martingale.memLp_sSup_abs_Icc`), and `Real.pow_div_factorial_le_exp`,
     every uniformly bounded predictable integrand satisfies
     `MemLp (fun ω ↦ sSup ((fun s ↦ |hW.itoIntegral H s ω|) '' Icc 0 t) ^ m) 2 P` for all `m : ℕ`.
3. **Even-order $L^{2k}$ and general $L^p$ moment inequalities**:
   - Applying `IsItoProcess.comp_contDiff` and `IsItoProcess.stoppedProcess` to `F(x) = x ^ (2 * k)`
     along an energy-hitting localizing sequence, passing to the limit via dominated convergence,
     applying Hölder's inequality (`p = k / (k - 1)`, `q = k`), and taking running suprema over
     `[0, t]` gives the $L^{2k}$ bound with constant `Real.sqrt (k * (2 * k - 1))`.
   - Truncation `H_n = max (-n) (min n H)` and Fatou's lemma extend the bound to general
     `BrownianIntegrable` and `LocallyBrownianIntegrable` integrands, as well as arbitrary
     exponents `p ≥ 1` via `k = ⌈p / 2⌉₊`.
4. **Domain-authentic `[Nontrivial]` Wiener-space witness**:
   - `ProbabilityTheory.exists_gluedWiener_itoIntegral_moments_witness` instantiates these bounds on
     `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` for `H = gluedWienerProcess` and compares
     against exact Gaussian moments for `H = 1`.

## Main declarations

* `TauCeti.BrownianIntegrable.mul_of_stronglyMeasurable_zero`,
  `TauCeti.LocallyBrownianIntegrable.mul_of_stronglyMeasurable_zero`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_mul_of_stronglyMeasurable_zero`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral_mul_of_stronglyMeasurable_zero`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_sSup_abs_itoIntegral_pow_of_bdd`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_itoIntegral_two_mul_of_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_itoIntegral_two_mul_le_of_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_itoIntegral_two_mul`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_itoIntegral_two_mul_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_localItoIntegral_two_mul_of_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_localItoIntegral_two_mul_le_of_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_localItoIntegral_two_mul`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_localItoIntegral_two_mul_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_itoIntegral_of_rpow_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_itoIntegral_le_of_rpow_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_localItoIntegral_of_rpow_le`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_localItoIntegral_le_of_rpow_le`.
* `ProbabilityTheory.exists_gluedWiener_itoIntegral_moments_witness`.

## References

* Ramiro Scorolli, *A small-time approximation of Girsanov's exponential and short-time
  transition density estimations*, arXiv:2106.12217 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Nat

/-! ### 1. Initial-measurable multiplier extraction for `itoIntegral` and `localItoIntegral` -/

namespace TauCeti.BrownianIntegrable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ} {Z : Ω → ℝ}

/-- Multiplying a `BrownianIntegrable` integrand by a bounded `ℱ 0`-measurable random variable
preserves `BrownianIntegrable`. -/
theorem mul_of_stronglyMeasurable_zero (hH : BrownianIntegrable ℱ P H)
    (hZ : StronglyMeasurable[ℱ 0] Z) (hZ_bdd : ∃ K : ℝ, ∀ ω, |Z ω| ≤ K) :
    BrownianIntegrable ℱ P (fun t ω ↦ Z ω * H t ω) := by
  obtain ⟨K, hK⟩ := hZ_bdd
  let K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  have hZ_pred : IsStronglyPredictable ℱ (fun _ ω ↦ Z ω) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ hZ.mono (ℱ.mono (bot_le : 0 ≤ t))) (fun _ ↦ continuous_const)
  have hZH_pred : IsStronglyPredictable ℱ (fun t ω ↦ Z ω * H t ω) :=
    hZ_pred.mul hH.isStronglyPredictable
  refine ⟨hZH_pred, fun T ↦ ((hH.memLp T).const_mul K').mono
    (hZH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  dsimp only [Function.uncurry]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK']
  exact mul_le_mul_of_nonneg_right ((hK p.2).trans (le_max_left K 0)) (abs_nonneg _)

end TauCeti.BrownianIntegrable

namespace TauCeti.LocallyBrownianIntegrable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ} {Z : Ω → ℝ}

/-- Multiplying a `LocallyBrownianIntegrable` integrand by any `ℱ 0`-measurable random variable
(with no boundedness or moment hypothesis) preserves `LocallyBrownianIntegrable`. -/
theorem mul_of_stronglyMeasurable_zero
    (hH : LocallyBrownianIntegrable ℱ P H) (hZ : StronglyMeasurable[ℱ 0] Z) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ Z ω * H t ω) := by
  have hZ_pred : IsStronglyPredictable ℱ (fun _ ω ↦ Z ω) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ hZ.mono (ℱ.mono (bot_le : 0 ≤ t))) (fun _ ↦ continuous_const)
  exact ⟨hZ_pred.mul hH.isStronglyPredictable,
    hH.ae_memLp.mono fun ω hω T ↦ (hω T).const_mul (Z ω)⟩

end TauCeti.LocallyBrownianIntegrable

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section InitialFactorExtraction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ} {Z : Ω → ℝ}

/-- **Bounded $\mathcal{F}_0$-measurable factor extraction for `itoIntegral`**: if `Z` is
`ℱ 0`-measurable and uniformly bounded and `H ∈ BrownianIntegrable ℱ P`, then `Z * H` is
`BrownianIntegrable ℱ P` and `hW.itoIntegral (Z * H)` is `P`-indistinguishable from
`Z * hW.itoIntegral H`. -/
theorem itoIntegral_mul_of_stronglyMeasurable_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    (hZ : StronglyMeasurable[ℱ 0] Z) (hZ_bdd : ∃ K : ℝ, ∀ ω, |Z ω| ≤ K) :
    hW.itoIntegral (fun t ω ↦ Z ω * H t ω) ≡ᵐ[P] fun t ω ↦ Z ω * hW.itoIntegral H t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨K, hK⟩ := hZ_bdd
  let K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  have hZ_abs (ω : Ω) : |Z ω| ≤ K' := (hK ω).trans (le_max_left K 0)
  have hZH := hH.mul_of_stronglyMeasurable_zero hZ ⟨K, hK⟩
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z ω * hW.itoIntegral H t ω) :=
    (hW.ae_continuous_itoIntegral hc hH).mono fun _ hω ↦ continuous_const.mul hω
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hZH) hcr]; intro t
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have hτ_mono (m : ℕ) : MonotoneOn (τ m) (Set.Iic (n m)) := (hτ m).monotoneOn
  have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
      (.of_forall (hb m j hj))
  let Za (m j : ℕ) (ω : Ω) : ℝ := Z ω * a m j ω
  have hZa_sm (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ m j)] (Za m j) :=
    (hZ.mono (ℱ.mono (zero_le : 0 ≤ τ m j))).mul (ha m j hj)
  have hZa_lp (m j : ℕ) (hj : j < n m) : MemLp (Za m j) 2 P :=
    ((ha₂ m j hj).const_mul K').mono ((hZa_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        simp only [Za, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK']
        exact mul_le_mul_of_nonneg_right (hZ_abs ω) (abs_nonneg _))
  have hhold_eq (m : ℕ) (s : ℝ≥0) (ω : Ω) :
      simpleHolding (τ m) (n m) (Za m) s ω = Z ω * simpleHolding (τ m) (n m) (a m) s ω := by
    simp only [simpleHolding_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hs : s ∈ Ioc (τ m j) (τ m (j + 1)) <;> simp [Za, hs]
  have hgains_eq (m : ℕ) (ω : Ω) :
      simpleGains (τ m) (n m) (Za m) W t ω = Z ω * simpleGains (τ m) (n m) (a m) W t ω := by
    simp only [simpleGains_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [Za]; ring
  have herr_Z : Tendsto (fun m ↦ eLpNorm
      (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (Za m) p.1 p.2 - Z p.2 * H p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hmul_lim : Tendsto (fun m ↦ ENNReal.ofReal K' * eLpNorm
        (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure t).prod P)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (herr t) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_lim
      (fun _ ↦ zero_le) fun m ↦ ?_
    calc eLpNorm (fun p : ℝ≥0 × Ω ↦
            simpleHolding (τ m) (n m) (Za m) p.1 p.2 - Z p.2 * H p.1 p.2) 2
            ((timeMeasure t).prod P)
        ≤ eLpNorm (K' • fun p : ℝ≥0 × Ω ↦
            simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
            ((timeMeasure t).prod P) := by
          refine eLpNorm_mono_ae
            (((brownianIntegrable_simpleHolding (hZa_sm m) (hZa_lp m)).memLp_timeMeasure t).sub
              (hZH.memLp_timeMeasure t)).aestronglyMeasurable
            (.of_forall fun p ↦ ?_)
          simp only [Pi.smul_apply, smul_eq_mul, hhold_eq m p.1 p.2, ← mul_sub, Real.norm_eq_abs,
            abs_mul, abs_of_nonneg hK']
          exact mul_le_mul_of_nonneg_right (hZ_abs p.2) (abs_nonneg _)
      _ = ENNReal.ofReal K' * eLpNorm
            (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
            ((timeMeasure t).prod P) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hK']
  have hZIt_lp : MemLp (fun ω ↦ Z ω * hW.itoIntegral H t ω) 2 P :=
    ((hW.memLp_itoIntegral hc hH t).const_mul K').mono
      ((hZ.mono (ℱ.le 0)).aestronglyMeasurable.mul
        (hW.memLp_itoIntegral hc hH t).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK']
        exact mul_le_mul_of_nonneg_right (hZ_abs ω) (abs_nonneg _))
  have ht2 : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ m) (n m) (Za m) W t - fun ω ↦ Z ω * hW.itoIntegral H t ω) 2 P)
      atTop (𝓝 0) := by
    have ht1 := (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t n τ a
      hτ_mono ha ha₂ (herr t)
    have hmul_lim : Tendsto (fun m ↦ ENNReal.ofReal K' *
        eLpNorm (simpleGains (τ m) (n m) (a m) W t - hW.itoIntegral H t) 2 P) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul ht1 (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_lim
      (fun _ ↦ zero_le) fun m ↦ ?_
    calc eLpNorm (simpleGains (τ m) (n m) (Za m) W t - fun ω ↦ Z ω * hW.itoIntegral H t ω) 2 P
        ≤ eLpNorm (K' • (simpleGains (τ m) (n m) (a m) W t - hW.itoIntegral H t)) 2 P := by
          refine eLpNorm_mono_ae
            ((hW.memLp_simpleGains (hτ_mono m) (hZa_sm m) (hZa_lp m) t).sub
              hZIt_lp).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hgains_eq m ω, ← mul_sub,
            Real.norm_eq_abs, abs_mul, abs_of_nonneg hK']
          exact mul_le_mul_of_nonneg_right (hZ_abs ω) (abs_nonneg _)
      _ = ENNReal.ofReal K' *
            eLpNorm (simpleGains (τ m) (n m) (a m) W t - hW.itoIntegral H t) 2 P := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hK']
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτ_mono m) (hZa_sm m) (hZa_lp m) t)
    (hW.memLp_itoIntegral hc hZH t) hZIt_lp
    ((hW.isBrownianItoIntegral_itoIntegral hc hZH).tendsto_simpleGains t n τ Za
      hτ_mono hZa_sm hZa_lp herr_Z) ht2

/-- **Unbounded $\mathcal{F}_0$-measurable factor extraction for `localItoIntegral`**: for any
`ℱ 0`-measurable random variable `Z` (with no boundedness or moment hypothesis) and any
`H ∈ LocallyBrownianIntegrable ℱ P`, `hW.localItoIntegral (fun t ω ↦ Z ω * H t ω)` is
`P`-indistinguishable from `fun t ω ↦ Z ω * hW.localItoIntegral H t ω`. -/
theorem localItoIntegral_mul_of_stronglyMeasurable_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (hZ : StronglyMeasurable[ℱ 0] Z) :
    hW.localItoIntegral (fun t ω ↦ Z ω * H t ω) ≡ᵐ[P]
      fun t ω ↦ Z ω * hW.localItoIntegral H t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hZH := hH.mul_of_stronglyMeasurable_zero hZ
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z ω * hW.localItoIntegral H t ω) :=
    (hW.ae_continuous_localItoIntegral hc hH).mono fun _ hω ↦ continuous_const.mul hω
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_localItoIntegral hc hZH) hcr]
  intro t
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let Zn (n : ℕ) (ω : Ω) : ℝ := {ω' | |Z ω'| ≤ (n : ℝ)}.indicator Z ω
  have hZn_sm (n : ℕ) : StronglyMeasurable[ℱ 0] (Zn n) :=
    hZ.indicator (measurableSet_le hZ.norm.measurable measurable_const)
  have hZn_bdd (n : ℕ) : ∃ K : ℝ, ∀ ω, |Zn n ω| ≤ K := ⟨n, fun ω ↦ by
    dsimp only [Zn]; by_cases h : |Z ω| ≤ (n : ℝ)
    · rwa [indicator_of_mem h]
    · rw [indicator_of_notMem h, abs_zero]; positivity⟩
  let Hτ (m : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ m ω then H s ω else 0
  have hZnHτ_bi (n m : ℕ) : BrownianIntegrable ℱ P (fun s ω ↦ Zn n ω * Hτ m s ω) :=
    (hτ_bi m).mul_of_stronglyMeasurable_zero (hZn_sm n) (hZn_bdd n)
  filter_upwards [hτ_loc.tendsto_top,
    ae_all_iff.mpr fun m ↦
      hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hH (hτ_bi m) t,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦
      hW.localItoIntegral_eq_zero_on_event_ae hc
        (hZH.sub (hZnHτ_bi n m).locallyBrownianIntegrable) t,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦
      (hW.localItoIntegral_sub_indist hc hZH
        (hZnHτ_bi n m).locallyBrownianIntegrable).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦
      (hW.localItoIntegral_eq_itoIntegral_indist hc (hZnHτ_bi n m)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦
      (hW.itoIntegral_mul_of_stronglyMeasurable_zero hc (hτ_bi m)
        (hZn_sm n) (hZn_bdd n)).ae_eq_eval t]
    with ω htop hH_ev hZH_zero hsub heq_ito hmul
  obtain ⟨n, hn⟩ := exists_nat_ge |Z ω|
  obtain ⟨m, hm⟩ := (htop.eventually (eventually_ge_nhds (WithTop.coe_lt_top t))).exists
  have hZn_eq : Zn n ω = Z ω := indicator_of_mem hn _
  have hH_eq : hW.localItoIntegral H t ω = hW.itoIntegral (Hτ m) t ω :=
    hH_ev m fun s hs ↦ (ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hm)).symm
  have hzero := hZH_zero n m fun s hs ↦ by
    dsimp only [Pi.sub_apply, Hτ]
    rw [hZn_eq, ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hm), sub_self]
  have h1 := hsub n m; have h2 := heq_ito n m; have h3 := hmul n m
  dsimp only [Pi.sub_apply] at h1
  rw [hH_eq, ← hZn_eq, ← h3, ← h2]
  linarith

end InitialFactorExtraction

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### 2. All-order running-maximum moments and even-integer `L^{2k}` BDG bounds -/

section PrivateMomentHelpers

private lemma memLp_two_mul_of_pow_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : 1 ≤ k) (hf_meas : AEStronglyMeasurable f P)
    (hf_nn : 0 ≤ᵐ[P] f) (hpow : MemLp (fun ω ↦ f ω ^ k) 2 P) :
    MemLp f (2 * k : ℕ) P := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrpow : (fun ω ↦ ‖f ω‖ ^ (k : ℝ)) =ᵐ[P] fun ω ↦ f ω ^ k :=
    hf_nn.mono fun ω (hω : 0 ≤ f ω) ↦ by
      dsimp only; rw [Real.norm_of_nonneg hω, Real.rpow_natCast]
  have heq : eLpNorm (fun ω ↦ ‖f ω‖ ^ (k : ℝ)) 2 P = eLpNorm f (2 * k : ℕ) P ^ (k : ℝ) := by
    rw [eLpNorm_norm_rpow f hf_meas hk_pos]
    congr 2
    rw [ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
  have hlt : eLpNorm f (2 * k : ℕ) P ^ (k : ℝ) < ∞ := by
    rw [← heq, eLpNorm_congr_ae hrpow]; exact hpow.eLpNorm_lt_top
  have hne : eLpNorm f (2 * k : ℕ) P ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_rpow_of_pos hk_pos] at hlt; exact lt_irrefl ∞ hlt
  exact (memLp_iff_eLpNorm_of_ne_zero (by positivity)).mpr (lt_top_iff_ne_top.mpr hne)

private lemma eLpNorm_two_mul_pow_eq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} {k : ℕ} (hk : 1 ≤ k) (hf : MemLp f (2 * k : ℕ) P) :
    (eLpNorm f (2 * k : ℕ) P).toReal ^ (2 * k) = ∫ ω, (f ω) ^ (2 * k) ∂P := by
  have hk0 : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hkt : ((2 * k : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hr := hf.eLpNorm_eq_integral_rpow_norm hk0 hkt
  rw [ENNReal.toReal_natCast] at hr
  have h0 : 0 ≤ ∫ ω, ‖f ω‖ ^ ((2 * k : ℕ) : ℝ) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hr, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast (_ ^ _),
    ← Real.rpow_mul h0, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, Real.rpow_natCast, pow_mul, pow_mul, sq_abs]

private lemma measurable_eLpNorm_section {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) (p : ℕ) (hp : p ≠ 0) :
    Measurable (fun s : ℝ≥0 ↦ (eLpNorm (H s) p P).toReal) := by
  have hH_meas : Measurable (fun q : ℝ≥0 × Ω ↦ H q.1 q.2) :=
    (hH_pred.mono ℱ.predictable_le_prod).measurable
  have hlint : Measurable (fun s : ℝ≥0 ↦ ∫⁻ ω, ‖H s ω‖ₑ ^ (p : ℝ) ∂P) :=
    Measurable.lintegral_prod_right (hH_meas.eNorm.pow_const (p : ℝ))
  have hfn : (fun s : ℝ≥0 ↦ (eLpNorm (H s) p P).toReal) =
      fun s ↦ ((∫⁻ ω, ‖H s ω‖ₑ ^ (p : ℝ) ∂P) ^ (1 / (p : ℝ))).toReal := by
    ext s
    have hs_meas : AEStronglyMeasurable (H s) P :=
      (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr hp)
      (ENNReal.natCast_ne_top p) hs_meas, ENNReal.toReal_natCast]
  rw [hfn]
  exact ENNReal.measurable_toReal.comp (hlint.pow_const (1 / (p : ℝ)))

private lemma memLp_section_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) {K : ℝ} (hHb : ∀ s ω, |H s ω| ≤ K)
    (p : ℕ) (s : ℝ≥0) : MemLp (H s) p P :=
  MemLp.of_bound (((hH_pred.mono ℱ.predictable_le_prod).measurable.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable) K
    (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hHb s ω)

private lemma integrableOn_eLpNorm_sq_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) {K : ℝ} (hK : 0 ≤ K) (hHb : ∀ s ω, |H s ω| ≤ K)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2) (Ioc 0 t) nnvolume := by
  have hmeas : Measurable (fun s ↦ (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2) :=
    (measurable_eLpNorm_section hH_pred (2 * k) (by omega)).pow_const 2
  refine ((integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top) :
    IntegrableOn (fun _ : ℝ≥0 ↦ K ^ 2) (Ioc 0 t) nnvolume)).mono'
    hmeas.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  have hHs_mem : MemLp (H s) (2 * k : ℕ) P := memLp_section_of_bdd hH_pred hHb (2 * k) s
  have hle : eLpNorm (H s) (2 * k : ℕ) P ≤ ENNReal.ofReal K := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top _) hHs_mem.aestronglyMeasurable, ENNReal.toReal_natCast]
    calc (∫⁻ ω, ‖H s ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P) ^ (1 / ((2 * k : ℕ) : ℝ))
        ≤ (∫⁻ _ : Ω, ENNReal.ofReal K ^ ((2 * k : ℕ) : ℝ) ∂P) ^ (1 / ((2 * k : ℕ) : ℝ)) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
            (by simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hHb s ω))
            (by positivity)) (by positivity)
      _ = ENNReal.ofReal K := by
          rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
            mul_one_div_cancel (by positivity), ENNReal.rpow_one]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hK hle) 2

private lemma contDiff_pow_two_mul (k : ℕ) : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ (2 * k)) := by
  simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow (2 * k)

private lemma deriv_pow_two_mul {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    deriv (fun y : ℝ ↦ y ^ (2 * k)) x = (2 * k : ℝ) * x ^ (2 * k - 1) ∧
    deriv (deriv (fun y : ℝ ↦ y ^ (2 * k))) x =
      (2 * k : ℝ) * (2 * k - 1 : ℝ) * x ^ (2 * k - 2) := by
  have hd1 : deriv (fun y : ℝ ↦ y ^ (2 * k)) = fun y : ℝ ↦ (2 * k : ℝ) * y ^ (2 * k - 1) := by
    ext y; simp [Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨congr_fun hd1 x, ?_⟩
  rw [hd1]
  have hd2 := ((hasDerivAt_pow (2 * k - 1) x).const_mul (2 * k : ℝ)).deriv
  have heq : ((2 * k - 1 : ℕ) : ℝ) = 2 * k - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [heq, show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hd2
  simpa only [mul_assoc] using hd2

private lemma integrable_pow_sub_two_mul_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {I H : ℝ≥0 → Ω → ℝ} {S : Ω → ℝ} {K : ℝ} {k : ℕ} {u t : ℝ≥0} (hut : u ≤ t)
    (hI_pred : IsStronglyPredictable ℱ I) (hH_pred : IsStronglyPredictable ℱ H)
    (hI_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ I s ω)) (hHb : ∀ s ω, |H s ω| ≤ K)
    (hS_pow : MemLp (fun ω ↦ S ω ^ (2 * k - 2)) 2 P)
    (hS_def : ∀ ω, S ω = sSup ((fun s ↦ |I s ω|) '' Icc 0 t)) :
    Integrable (fun p : ℝ≥0 × Ω ↦ (I p.1 p.2) ^ (2 * k - 2) * (H p.1 p.2) ^ 2)
      ((timeMeasure u).prod P) := by
  have haesm : AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ (I p.1 p.2) ^ (2 * k - 2) * (H p.1 p.2) ^ 2)
      ((timeMeasure u).prod P) :=
    (((hI_pred.pow (2 * k - 2)).mul (hH_pred.pow 2)).mono
      ℱ.predictable_le_prod).aestronglyMeasurable
  have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ S p.2 ^ (2 * k - 2) * K ^ 2)
      ((timeMeasure u).prod P) :=
    ((hS_pow.integrable one_le_two).mul_const (K ^ 2)).comp_snd (timeMeasure u)
  refine hdom.mono' haesm ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc),
    Measure.quasiMeasurePreserving_snd.ae hI_cont] with ⟨s, ω⟩ hs hcI
  have hIs : |I s ω| ≤ S ω := by
    rw [hS_def ω]
    exact le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨s, ⟨zero_le, hs.2.trans hut⟩, rfl⟩
  have hpow_le : (I s ω) ^ (2 * k - 2) ≤ S ω ^ (2 * k - 2) := by
    rw [show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul, pow_mul, ← sq_abs (I s ω)]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hIs 2) _
  have hH_le : (H s ω) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs (H s ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb s ω) 2
  have hnn : 0 ≤ (I s ω) ^ (2 * k - 2) * (H s ω) ^ 2 := by
    rw [show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul hpow_le hH_le (sq_nonneg _) (pow_nonneg ((abs_nonneg _).trans hIs) _)

private lemma drift_integral_ite_le_bound {Ω : Type*} {I H : ℝ≥0 → Ω → ℝ} {S : Ω → ℝ}
    {μY : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {K : ℝ} {k : ℕ} (hk : 1 ≤ k) {u t : ℝ≥0}
    (hut : u ≤ t) {ω : Ω} (hcI : Continuous (fun s ↦ I s ω)) (hHb : ∀ s ω', |H s ω'| ≤ K)
    (hS_def : S ω = sSup ((fun s ↦ |I s ω|) '' Icc 0 t))
    (hμY_eq : ∀ s ω', μY s ω' = (k : ℝ) * (2 * k - 1 : ℝ) * (I s ω') ^ (2 * k - 2) * (H s ω') ^ 2)
    (hdrift : IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ ω then μY s ω else 0)
      (Ioc 0 u) nnvolume) :
    ∫ s : ℝ≥0 in Ioc 0 u, (if (s : WithTop ℝ≥0) ≤ τ ω then μY s ω else 0) ∂nnvolume ≤
      ((k : ℝ) * (2 * k - 1 : ℝ) * K ^ 2 * (u : ℝ)) * S ω ^ (2 * k - 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcoeff_nn : 0 ≤ (k : ℝ) * (2 * k - 1 : ℝ) := by
    have h2k1 : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
    positivity
  have hS_nn : 0 ≤ S ω := by
    rw [hS_def]
    exact (abs_nonneg _).trans
      (le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  calc ∫ s : ℝ≥0 in Ioc 0 u, (if (s : WithTop ℝ≥0) ≤ τ ω then μY s ω else 0) ∂nnvolume
      ≤ ∫ _ : ℝ≥0 in Ioc 0 u, (k : ℝ) * (2 * k - 1 : ℝ) * S ω ^ (2 * k - 2) * K ^ 2
          ∂nnvolume := by
        refine setIntegral_mono_on hdrift
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc fun s hs ↦ ?_
        split_ifs
        · rw [hμY_eq]
          have hIs_le : |I s ω| ≤ S ω := by
            rw [hS_def]
            exact le_csSup (isCompact_Icc.image hcI.abs).bddAbove
              ⟨s, ⟨zero_le, hs.2.trans hut⟩, rfl⟩
          have hpow_le : (I s ω) ^ (2 * k - 2) ≤ S ω ^ (2 * k - 2) := by
            rw [show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul, pow_mul, ← sq_abs (I s ω)]
            exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hIs_le 2) _
          have hH_le : (H s ω) ^ 2 ≤ K ^ 2 := by
            rw [← sq_abs (H s ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb s ω) 2
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hcoeff_nn) hH_le
            (sq_nonneg _) (mul_nonneg hcoeff_nn (pow_nonneg hS_nn _))
        · exact mul_nonneg (mul_nonneg hcoeff_nn (pow_nonneg hS_nn _)) (sq_nonneg K)
    _ = ((k : ℝ) * (2 * k - 1 : ℝ) * K ^ 2 * (u : ℝ)) * S ω ^ (2 * k - 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal]
        ring

private lemma integral_pow_two_mul_sub_two_mul_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hf : MemLp f (2 * k : ℕ) P) (hg : MemLp g (2 * k : ℕ) P) :
    ∫ ω, (f ω) ^ (2 * k - 2) * (g ω) ^ 2 ∂P ≤
      (eLpNorm f (2 * k : ℕ) P).toReal ^ (2 * k - 2) *
        (eLpNorm g (2 * k : ℕ) P).toReal ^ 2 := by
  let p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  let q : ℝ := (k : ℝ)
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div (by linarith)).mpr (by linarith), ?_⟩
    dsimp only [p, q]; field_simp; ring
  have hprod_meas : AEStronglyMeasurable (fun ω ↦ (f ω) ^ (2 * k - 2) * (g ω) ^ 2) P :=
    (hf.aestronglyMeasurable.pow _).mul (hg.aestronglyMeasurable.pow 2)
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq
    (hf.aestronglyMeasurable.eNorm.pow_const ((2 * k - 2 : ℕ) : ℝ))
    (hg.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))
  have hnorm_f : (∫⁻ ω, (‖f ω‖ₑ ^ ((2 * k - 2 : ℕ) : ℝ)) ^ p ∂P) ^ (1 / p) =
      eLpNorm f (2 * k : ℕ) P ^ (2 * k - 2) := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top (2 * k)) hf.aestronglyMeasurable
    rw [ENNReal.toReal_natCast, one_div] at he
    have hexp : ((2 * k - 2 : ℕ) : ℝ) * p = ((2 * k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat]
      dsimp only [p]; field_simp
    have hexp2 : (1 : ℝ) / p = (((2 * k : ℕ) : ℝ)⁻¹) * ((2 * k - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat]
      dsimp only [p]; field_simp
    simp_rw [← ENNReal.rpow_mul, hexp]
    rw [hexp2, ENNReal.rpow_mul, ← he, ENNReal.rpow_natCast]
  have hnorm_g : (∫⁻ ω, (‖g ω‖ₑ ^ (2 : ℝ)) ^ q ∂P) ^ (1 / q) =
      eLpNorm g (2 * k : ℕ) P ^ 2 := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top (2 * k)) hg.aestronglyMeasurable
    rw [ENNReal.toReal_natCast, one_div] at he
    have hexp : (2 : ℝ) * q = ((2 * k : ℕ) : ℝ) := by
      dsimp only [q]; rw [Nat.cast_mul, Nat.cast_ofNat]
    have hexp2 : (1 : ℝ) / q = (((2 * k : ℕ) : ℝ)⁻¹) * (2 : ℝ) := by
      dsimp only [q]; rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp
    simp_rw [← ENNReal.rpow_mul, hexp]
    rw [hexp2, ENNReal.rpow_mul, ← he, ENNReal.rpow_two]
  have hlint_le : ∫⁻ ω, ‖(f ω) ^ (2 * k - 2) * (g ω) ^ 2‖ₑ ∂P ≤
      eLpNorm f (2 * k : ℕ) P ^ (2 * k - 2) * eLpNorm g (2 * k : ℕ) P ^ 2 := by
    calc ∫⁻ ω, ‖(f ω) ^ (2 * k - 2) * (g ω) ^ 2‖ₑ ∂P
        = ∫⁻ ω, ‖f ω‖ₑ ^ ((2 * k - 2 : ℕ) : ℝ) * ‖g ω‖ₑ ^ (2 : ℝ) ∂P :=
          lintegral_congr fun ω ↦ by
            rw [eNorm_mul, eNorm_pow, eNorm_pow, ENNReal.rpow_natCast, ENNReal.rpow_two]
      _ ≤ _ := by simpa only [Pi.mul_apply, hnorm_f, hnorm_g] using hhol
  have hfin : ∫⁻ ω, ‖(f ω) ^ (2 * k - 2) * (g ω) ^ 2‖ₑ ∂P < ∞ :=
    hlint_le.trans_lt (ENNReal.mul_lt_top
      (ENNReal.pow_lt_top hf.eLpNorm_lt_top) (ENNReal.pow_lt_top hg.eLpNorm_lt_top))
  have hint : Integrable (fun ω ↦ (f ω) ^ (2 * k - 2) * (g ω) ^ 2) P :=
    ⟨hprod_meas, hasFiniteIntegral_iff_eNorm.mpr hfin⟩
  have hnn : ∀ ω, 0 ≤ (f ω) ^ (2 * k - 2) * (g ω) ^ 2 := fun ω ↦ by
    rw [show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg ENNReal.toReal_nonneg _)
    (sq_nonneg _))).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)]
  calc ∫⁻ ω, ENNReal.ofReal ((f ω) ^ (2 * k - 2) * (g ω) ^ 2) ∂P
      = ∫⁻ ω, ‖(f ω) ^ (2 * k - 2) * (g ω) ^ 2‖ₑ ∂P :=
        lintegral_congr fun ω ↦ (Real.eNorm_eq_ofReal (hnn ω)).symm
    _ ≤ eLpNorm f (2 * k : ℕ) P ^ (2 * k - 2) * eLpNorm g (2 * k : ℕ) P ^ 2 := hlint_le
    _ = ENNReal.ofReal ((eLpNorm f (2 * k : ℕ) P).toReal ^ (2 * k - 2) *
          (eLpNorm g (2 * k : ℕ) P).toReal ^ 2) := by
        rw [ENNReal.ofReal_mul (pow_nonneg ENNReal.toReal_nonneg _),
          ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ENNReal.ofReal_toReal hg.eLpNorm_ne_top]

private lemma rpow_le_two_mul_ceil {p : ℝ} (hp : 1 ≤ p) :
    1 ≤ Nat.ceil (p / 2) ∧ ENNReal.ofReal p ≤ ((2 * Nat.ceil (p / 2) : ℕ) : ℝ≥0∞) := by
  refine ⟨Nat.one_le_ceil_iff.mpr (by linarith), ?_⟩
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have hceil : p / 2 ≤ (Nat.ceil (p / 2) : ℝ) := Nat.le_ceil (p / 2)
  push_cast; linarith

private lemma gaussian_pow_two_mul_moment {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hlaw : HasLaw X (gaussianReal 0 v) P) (k : ℕ) :
    ∫ ω, (X ω) ^ (2 * k) ∂P = ((2 * k - 1 : ℕ)‼ : ℝ) * (v : ℝ) ^ k := by
  have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ (x - 0) ^ (2 * k)) (by fun_prop)
  have hg := integral_sub_pow_two_mul_gaussianReal 0 v k
  simp only [sub_zero, Function.comp_def] at hcomp hg
  rw [hcomp, hg, mul_comm]

end PrivateMomentHelpers

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section BoundedMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}

private lemma itoQuadVar_le_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} {K' : ℝ} (hH : LocallyBrownianIntegrable ℱ P H)
    (hHb : ∀ s ω, |H s ω| ≤ K') (t : ℝ≥0) :
    ∀ᵐ ω ∂P, itoQuadVar H t ω ≤ K' ^ 2 * (t : ℝ) :=
  hH.ae_integrableOn_sq.mono fun ω hsq ↦ by
    rw [itoQuadVar_apply]
    calc ∫ s in Ioc 0 t, (H s ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc 0 t, K' ^ 2 ∂nnvolume :=
          setIntegral_mono_on (hsq t)
            (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun s _ ↦ by
              rw [← sq_abs (H s ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb s ω) 2
      _ = K' ^ 2 * (t : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, mul_comm]

private lemma exp_itoIntegral_le_sSup_stochasticExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {K' : ℝ}
    (hHb : ∀ s ω, |H s ω| ≤ K') {s₀ t : ℝ≥0} (hs₀ : s₀ ≤ t)
    {ω : Ω} (hsq : IntegrableOn (fun u ↦ (H u ω) ^ 2) (Ioc 0 t) nnvolume)
    (hloc : hW.localItoIntegral H s₀ ω = hW.itoIntegral H s₀ ω)
    {Z_sup : ℝ} (hZ_sup : |hW.stochasticExp H s₀ ω| ≤ Z_sup) :
    Real.exp (hW.itoIntegral H s₀ ω) ≤
      Real.exp ((1 / 2 : ℝ) * K' ^ 2 * (t : ℝ)) * Z_sup := by
  have hqv : itoQuadVar H s₀ ω ≤ K' ^ 2 * (t : ℝ) := by
    rw [itoQuadVar_apply]
    calc ∫ u in Ioc 0 s₀, (H u ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc 0 s₀, K' ^ 2 ∂nnvolume :=
          setIntegral_mono_on (hsq.mono_set (Ioc_subset_Ioc_right hs₀))
            (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun u _ ↦ by
              rw [← sq_abs (H u ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb u ω) 2
      _ = K' ^ 2 * (s₀ : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, mul_comm]
      _ ≤ K' ^ 2 * (t : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs₀) (sq_nonneg K')
  have h1 : Real.exp (hW.itoIntegral H s₀ ω) =
      Real.exp ((1 / 2 : ℝ) * itoQuadVar H s₀ ω) * hW.stochasticExp H s₀ ω := by
    rw [stochasticExp_apply, hloc, ← Real.exp_add]; congr 1; ring
  rw [abs_of_nonneg (hW.stochasticExp_nonneg H s₀ ω)] at hZ_sup
  rw [h1]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hZ_sup
    (hW.stochasticExp_nonneg H s₀ ω) (Real.exp_pos _).le

/-- **All-order running-maximum moments for bounded predictable integrands**: if `H` is strongly
predictable and uniformly bounded by `K`, then for every `t : ℝ≥0` and `m : ℕ`,
`sSup ((fun s ↦ |hW.itoIntegral H s ω|) '' Icc 0 t) ^ m` belongs to `L²(P)`. -/
theorem memLp_sSup_abs_itoIntegral_pow_of_bdd (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH_pred : IsStronglyPredictable ℱ H)
    {K : ℝ} (hHb : ∀ s ω, |H s ω| ≤ K) (t : ℝ≥0) (m : ℕ) :
    MemLp (fun ω ↦ sSup ((fun s ↦ |hW.itoIntegral H s ω|) '' Set.Icc 0 t) ^ m) 2 P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let K' : ℝ := max K 0
  have hK0 : 0 ≤ K' := le_max_right K 0
  have hHb' (s : ℝ≥0) (ω : Ω) : |H s ω| ≤ K' := (hHb s ω).trans (le_max_left K 0)
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH_pred, fun _ ↦
    MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K'
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hHb' p.1 p.2)⟩
  have hHm_pred : IsStronglyPredictable ℱ (-H) := continuous_neg.comp_stronglyMeasurable hH_pred
  have hHm_bi : BrownianIntegrable ℱ P (-H) := ⟨hHm_pred, fun _ ↦
    MemLp.of_bound (hHm_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K'
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hHb' p.1 p.2)⟩
  have hHb_neg : ∀ s ω, |(-H) s ω| ≤ K' := fun s ω ↦ by simpa using hHb' s ω
  have hZpos_mart := hW.martingale_stochasticExp_of_bdd hc hH_pred hK0 hHb'
  have hZneg_mart := hW.martingale_stochasticExp_of_bdd hc hHm_pred hK0 hHb_neg
  have hqv_pos := itoQuadVar_le_of_bdd hH_bi.locallyBrownianIntegrable hHb' t
  have hqv_neg := itoQuadVar_le_of_bdd hHm_bi.locallyBrownianIntegrable hHb_neg t
  have hZpos_L2 : MemLp (hW.stochasticExp H t) 2 P := by
    simpa only [ENNReal.ofReal_ofNat] using
      (hW.memLp_stochasticExp_of_itoQuadVar_le hc hH_bi.locallyBrownianIntegrable hqv_pos
        one_le_two).1
  have hZneg_L2 : MemLp (hW.stochasticExp (-H) t) 2 P := by
    simpa only [ENNReal.ofReal_ofNat] using
      (hW.memLp_stochasticExp_of_itoQuadVar_le hc hHm_bi.locallyBrownianIntegrable hqv_neg
        one_le_two).1
  have hSup_pos := hW.memLp_sSup_abs_itoIntegral hc hH_bi t
  have hSup_Zpos := hZpos_mart.1.memLp_sSup_abs_Icc
    (hW.ae_continuous_stochasticExp hc hH_bi.locallyBrownianIntegrable) t hZpos_L2
  have hSup_Zneg := hZneg_mart.1.memLp_sSup_abs_Icc
    (hW.ae_continuous_stochasticExp hc hHm_bi.locallyBrownianIntegrable) t hZneg_L2
  let S : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |hW.itoIntegral H s ω|) '' Icc 0 t)
  let Zp : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |hW.stochasticExp H s ω|) '' Icc 0 t)
  let Zm : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |hW.stochasticExp (-H) s ω|) '' Icc 0 t)
  let C_e : ℝ := ((2 * m)! : ℝ) * Real.exp ((1 / 2 : ℝ) * K' ^ 2 * (t : ℝ))
  have hdom_int : Integrable (fun ω ↦ C_e * (Zp ω + Zm ω)) P :=
    ((hSup_Zpos.integrable one_le_two).add (hSup_Zneg.integrable one_le_two)).const_mul C_e
  have hae_bound : ∀ᵐ ω ∂P, ‖S ω ^ m‖ ^ 2 ≤ C_e * (Zp ω + Zm ω) := by
    filter_upwards [hW.ae_continuous_itoIntegral hc hH_bi,
      hW.ae_continuous_stochasticExp hc hH_bi.locallyBrownianIntegrable,
      hW.ae_continuous_stochasticExp hc hHm_bi.locallyBrownianIntegrable,
      hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi,
      hW.itoIntegral_const_mul_indist hc hH_bi (-1),
      hW.localItoIntegral_eq_itoIntegral_indist hc hHm_bi,
      hH_bi.locallyBrownianIntegrable.ae_integrableOn_sq]
      with ω hcI hcZp hcZm hloc_pos hneg_ito hloc_neg hsq
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le) hcI.abs.continuousOn
    have hS_nn : 0 ≤ S ω :=
      (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcI.abs).bddAbove
        ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    have hS_eq : S ω = |hW.itoIntegral H s₀ ω| := le_antisymm
      (csSup_le ⟨|hW.itoIntegral H 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩
        (by rintro _ ⟨s, hs, rfl⟩; exact hs₀_max hs))
      (le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨s₀, hs₀_mem, rfl⟩)
    have hneg_eq : hW.itoIntegral (-H) s₀ ω = -hW.itoIntegral H s₀ ω := by
      have heq_f : (-H : ℝ≥0 → Ω → ℝ) = fun s ω' ↦ (-1 : ℝ) * H s ω' := by ext s ω'; simp
      simpa [heq_f] using hneg_ito s₀
    have hexp_pos := hW.exp_itoIntegral_le_sSup_stochasticExp hHb' hs₀_mem.2 (hsq t)
      (hloc_pos s₀) (le_csSup (isCompact_Icc.image hcZp.abs).bddAbove ⟨s₀, hs₀_mem, rfl⟩)
    have hexp_neg := hW.exp_itoIntegral_le_sSup_stochasticExp hHb_neg hs₀_mem.2
      (by simpa [neg_sq] using hsq t) (hloc_neg s₀)
      (le_csSup (isCompact_Icc.image hcZm.abs).bddAbove ⟨s₀, hs₀_mem, rfl⟩)
    rw [hneg_eq] at hexp_neg
    have hexp_abs : Real.exp |hW.itoIntegral H s₀ ω| ≤
        Real.exp ((1 / 2 : ℝ) * K' ^ 2 * (t : ℝ)) * (Zp ω + Zm ω) := by
      rcases le_total 0 (hW.itoIntegral H s₀ ω) with h0 | h0
      · rw [abs_of_nonneg h0, mul_add]
        exact le_add_of_le_of_nonneg hexp_pos
          (mul_nonneg (Real.exp_pos _).le ((abs_nonneg _).trans
            (le_csSup (isCompact_Icc.image hcZm.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)))
      · rw [abs_of_nonpos h0, mul_add]
        exact le_add_of_nonneg_of_le
          (mul_nonneg (Real.exp_pos _).le ((abs_nonneg _).trans
            (le_csSup (isCompact_Icc.image hcZp.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)))
          hexp_neg
    have hfac : S ω ^ (2 * m) ≤ ((2 * m)! : ℝ) * Real.exp (S ω) := by
      have hdiv := Real.pow_div_factorial_le_exp (S ω) hS_nn (2 * m)
      have hpos : (0 : ℝ) < ((2 * m)! : ℝ) := by positivity
      calc S ω ^ (2 * m) = ((2 * m)! : ℝ) * (S ω ^ (2 * m) / ((2 * m)! : ℝ)) := by field_simp
        _ ≤ ((2 * m)! : ℝ) * Real.exp (S ω) := mul_le_mul_of_nonneg_left hdiv hpos.le
    calc ‖S ω ^ m‖ ^ 2 = (S ω ^ m) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ = S ω ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
      _ ≤ ((2 * m)! : ℝ) * Real.exp (S ω) := hfac
      _ = ((2 * m)! : ℝ) * Real.exp |hW.itoIntegral H s₀ ω| := by rw [hS_eq]
      _ ≤ ((2 * m)! : ℝ) * (Real.exp ((1 / 2 : ℝ) * K' ^ 2 * (t : ℝ)) * (Zp ω + Zm ω)) :=
          mul_le_mul_of_nonneg_left hexp_abs (Nat.cast_nonneg _)
      _ = C_e * (Zp ω + Zm ω) := by dsimp only [C_e]; ring
  have hSm_aem : AEStronglyMeasurable (fun ω ↦ S ω ^ m) P :=
    hSup_pos.aestronglyMeasurable.pow m
  refine (memLp_two_iff_integrable_sq hSm_aem).mpr
    (hdom_int.mono' (hSm_aem.pow 2) (hae_bound.mono fun ω hω ↦ ?_))
  rwa [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]

private lemma integral_pow_two_mul_itoIntegral_of_bdd (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH_pred : IsStronglyPredictable ℱ H)
    {K' : ℝ} (hHb' : ∀ s ω, |H s ω| ≤ K') {k : ℕ} (hk : 1 ≤ k) {u t : ℝ≥0} (hut : u ≤ t) :
    let I := hW.itoIntegral H
    let S := fun ω ↦ sSup ((fun s ↦ |I s ω|) '' Icc 0 t)
    MemLp (fun ω ↦ S ω ^ (2 * k - 2)) 2 P →
    ∫ ω, (I u ω) ^ (2 * k) ∂P = (k : ℝ) * (2 * k - 1 : ℝ) *
      ∫ s in Ioc 0 u, (∫ ω, (I s ω) ^ (2 * k - 2) * (H s ω) ^ 2 ∂P) ∂nnvolume := by
  intro I S hS_pow_sub
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH_pred, fun _ ↦
    MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K'
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hHb' p.1 p.2)⟩
  have hS_pow_2k : MemLp (fun ω ↦ S ω ^ (2 * k)) 2 P :=
    hW.memLp_sSup_abs_itoIntegral_pow_of_bdd hc hH_pred hHb' t (2 * k)
  have hI_ito : IsItoProcess ℱ W P I 0 H := by
    refine ⟨hW, hc, hW.isStronglyPredictable_itoIntegral hc hH_bi,
      hW.ae_continuous_itoIntegral hc hH_bi, stronglyMeasurable_const,
      .of_forall fun _ _ ↦ integrableOn_zero, hH_bi.locallyBrownianIntegrable, ?_⟩
    filter_upwards [hW.itoIntegral_zero_ae_eq hc hH_bi,
      hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi] with ω h0 hloc s
    have h0' : I 0 ω = 0 := h0
    simp only [I, h0', Pi.zero_apply, integral_zero, add_zero, zero_add, hloc s]
  let F : ℝ → ℝ := fun x ↦ x ^ (2 * k)
  let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ F (I s ω)
  let μY : ℝ≥0 → Ω → ℝ := fun s ω ↦
    deriv F (I s ω) * (0 : ℝ≥0 → Ω → ℝ) s ω + (1 / 2) * deriv (deriv F) (I s ω) * (H s ω) ^ 2
  let σY : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv F (I s ω) * H s ω
  have hY_ito : IsItoProcess ℱ W P Y μY σY := hI_ito.comp_contDiff (contDiff_pow_two_mul k)
  have hμY_eq (s : ℝ≥0) (ω : Ω) :
      μY s ω = (k : ℝ) * (2 * k - 1 : ℝ) * (I s ω) ^ (2 * k - 2) * (H s ω) ^ 2 := by
    obtain ⟨_, hd2⟩ := deriv_pow_two_mul hk (I s ω)
    simp only [μY, Pi.zero_apply, mul_zero, zero_add]; rw [hd2]; ring
  have hμY_nonneg (s : ℝ≥0) (ω : Ω) : 0 ≤ μY s ω := by
    rw [hμY_eq]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2k1 : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
    have h3 : 0 ≤ (I s ω) ^ (2 * k - 2) := by
      rw [show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul]; exact pow_nonneg (sq_nonneg _) _
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) h2k1) h3) (sq_nonneg _)
  obtain ⟨τ, hτ_loc, -, -, hτ_qv⟩ :=
    exists_isLocalizingSequence_itoQuadVar_le hY_ito.locallyBrownianIntegrable_diff
  have hstage (n : ℕ) :
      ∫ ω, stoppedProcess Y (τ n) u ω ∂P =
        ∫ ω, (∫ s in Ioc 0 u, (if (s : WithTop ℝ≥0) ≤ τ n ω then μY s ω else 0)
          ∂nnvolume) ∂P := by
    let σYn : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then σY s ω else 0
    have hYn_ito := hY_ito.stoppedProcess (hτ_loc.isStoppingTime n)
    have hσYn_bi : BrownianIntegrable ℱ P σYn :=
      (brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le
        hYn_ito.locallyBrownianIntegrable_diff (fun T ↦ (hτ_qv n).mono fun ω hω ↦ hω T)).1
    have hY0_zero : Y 0 =ᵐ[P] 0 :=
      (hW.itoIntegral_zero_ae_eq hc hH_bi).mono fun ω (h0 : I 0 ω = 0) ↦ by
        simp only [Y, F, h0, zero_pow (by omega : 2 * k ≠ 0), Pi.zero_apply]
    have hstop_ae : stoppedProcess Y (τ n) u =ᵐ[P]
        fun ω ↦ (∫ s in Ioc 0 u, (if (s : WithTop ℝ≥0) ≤ τ n ω then μY s ω else 0)
          ∂nnvolume) + hW.itoIntegral σYn u ω := by
      filter_upwards [hYn_ito.eq_indist, hY0_zero,
        hW.localItoIntegral_eq_itoIntegral_indist hc hσYn_bi] with ω h1 h0 hloc
      have h_u := h1 u
      have h0_st : stoppedProcess Y (τ n) 0 ω = Y 0 ω :=
        stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω from
          WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)
      rw [h0_st, h0, Pi.zero_apply, zero_add, hloc u] at h_u
      exact h_u
    have hint_int : Integrable (fun ω ↦ ∫ s in Ioc 0 u,
        (if (s : WithTop ℝ≥0) ≤ τ n ω then μY s ω else 0) ∂nnvolume) P := by
      have haesm : AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 u,
          (if (s : WithTop ℝ≥0) ≤ τ n ω then μY s ω else 0) ∂nnvolume) P :=
        (((isStronglyPredictable_integral_Ioc hYn_ito.stronglyPredictable_drift).stronglyAdapted
          u).mono (ℱ.le u)).aestronglyMeasurable
      refine ((hS_pow_sub.integrable one_le_two).const_mul
        ((k : ℝ) * (2 * k - 1 : ℝ) * K' ^ 2 * (u : ℝ))).mono' haesm ?_
      filter_upwards [hW.ae_continuous_itoIntegral hc hH_bi,
        hYn_ito.ae_integrableOn_drift] with ω hcI hdrift
      have hnn : 0 ≤ ∫ s in Ioc 0 u,
          (if (s : WithTop ℝ≥0) ≤ τ n ω then μY s ω else 0) ∂nnvolume :=
        integral_nonneg fun s ↦ by split_ifs; exacts [hμY_nonneg s ω, le_rfl]
      rw [Real.norm_of_nonneg hnn]
      exact drift_integral_ite_le_bound hk hut hcI hHb' rfl hμY_eq (hdrift u)
    rw [integral_congr_ae hstop_ae,
      integral_add hint_int ((hW.memLp_itoIntegral hc hσYn_bi u).integrable one_le_two),
      hW.integral_itoIntegral_eq_zero hc hσYn_bi u, add_zero]
  have hLHS_lim : Tendsto (fun n ↦ ∫ ω, stoppedProcess Y (τ n) u ω ∂P) atTop
      (𝓝 (∫ ω, Y u ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ S ω ^ (2 * k))
      (fun n ↦ (((hY_ito.stoppedProcess (hτ_loc.isStoppingTime n)).stronglyAdapted_X u).mono
        (ℱ.le u)).aestronglyMeasurable)
      (hS_pow_2k.integrable one_le_two) (fun n ↦ ?_) ?_
    · filter_upwards [hW.ae_continuous_itoIntegral hc hH_bi] with ω hcI
      by_cases hle' : (u : WithTop ℝ≥0) ≤ τ n ω
      · rw [stoppedProcess_eq_of_le hle']; dsimp only [Y, F]; rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨u, ⟨zero_le, hut⟩, rfl⟩) (2 * k)
      · have hlt := lt_of_not_ge hle'
        rw [stoppedProcess_eq_of_ge hlt.le]; dsimp only [Y, F]; rw [Real.norm_eq_abs, abs_pow]
        cases hτw : τ n ω with
        | top => exact absurd (hτw ▸ le_top) hle'
        | coe v =>
          have hvu : v ≤ u := WithTop.coe_le_coe.mp (hτw ▸ hlt.le)
          exact pow_le_pow_left₀ (abs_nonneg _)
            (le_csSup (isCompact_Icc.image hcI.abs).bddAbove
              ⟨v, ⟨zero_le, hvu.trans hut⟩, rfl⟩) (2 * k)
    · filter_upwards [hτ_loc.tendsto_top] with ω htop
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (htop.eventually (eventually_ge_nhds (WithTop.coe_lt_top u)))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      exact (stoppedProcess_eq_of_le (hN n hn)).symm
  have hRHS_lim : Tendsto (fun n ↦ ∫ ω, (∫ s in Ioc 0 u,
        (if (s : WithTop ℝ≥0) ≤ τ n ω then μY s ω else 0) ∂nnvolume) ∂P)
      atTop (𝓝 (∫ ω, (∫ s in Ioc 0 u, μY s ω ∂nnvolume) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ ((k : ℝ) * (2 * k - 1 : ℝ) * K' ^ 2 * (u : ℝ)) * S ω ^ (2 * k - 2))
      (fun n ↦ (((isStronglyPredictable_integral_Ioc
        (hY_ito.stoppedProcess (hτ_loc.isStoppingTime n)).stronglyPredictable_drift).stronglyAdapted
          u).mono (ℱ.le u)).aestronglyMeasurable)
      ((hS_pow_sub.integrable one_le_two).const_mul _) (fun n ↦ ?_) ?_
    · filter_upwards [hW.ae_continuous_itoIntegral hc hH_bi,
        (hY_ito.stoppedProcess (hτ_loc.isStoppingTime n)).ae_integrableOn_drift]
        with ω hcI hdrift
      have hnn : 0 ≤ ∫ s in Ioc 0 u,
          (if (s : WithTop ℝ≥0) ≤ τ n ω then μY s ω else 0) ∂nnvolume :=
        integral_nonneg fun s ↦ by split_ifs; exacts [hμY_nonneg s ω, le_rfl]
      rw [Real.norm_of_nonneg hnn]
      exact drift_integral_ite_le_bound hk hut hcI hHb' rfl hμY_eq (hdrift u)
    · filter_upwards [hτ_loc.tendsto_top] with ω htop
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (htop.eventually (eventually_ge_nhds (WithTop.coe_lt_top u)))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        (ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans (hN n hn))).symm
  have hfub := integrable_pow_sub_two_mul_sq hut hI_ito.isStronglyPredictable_X hH_pred
    (hW.ae_continuous_itoIntegral hc hH_bi) hHb' hS_pow_sub (fun _ ↦ rfl)
  calc ∫ ω, (I u ω) ^ (2 * k) ∂P
      = ∫ ω, (∫ s in Ioc 0 u, μY s ω ∂nnvolume) ∂P :=
        tendsto_nhds_unique (hLHS_lim.congr fun n ↦ hstage n) hRHS_lim
    _ = ∫ ω, (k : ℝ) * (2 * k - 1 : ℝ) *
          (∫ s in Ioc 0 u, (I s ω) ^ (2 * k - 2) * (H s ω) ^ 2 ∂nnvolume) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by simp_rw [hμY_eq, mul_assoc, integral_const_mul])
    _ = (k : ℝ) * (2 * k - 1 : ℝ) *
          ∫ ω, (∫ s in Ioc 0 u, (I s ω) ^ (2 * k - 2) * (H s ω) ^ 2 ∂nnvolume) ∂P :=
        integral_const_mul _ _
    _ = (k : ℝ) * (2 * k - 1 : ℝ) *
          ∫ s in Ioc 0 u, (∫ ω, (I s ω) ^ (2 * k - 2) * (H s ω) ^ 2 ∂P) ∂nnvolume := by
        congr 1
        have h1 : (fun ω ↦ ∫ s in Ioc 0 u, (I s ω) ^ (2 * k - 2) * (H s ω) ^ 2 ∂nnvolume) =
            fun ω ↦ ∫ s, (I s ω) ^ (2 * k - 2) * (H s ω) ^ 2 ∂(timeMeasure u) := by
          ext ω; rw [timeMeasure_def, nnvolume_def]
        rw [h1, ← integral_prod_symm _ hfub, integral_prod _ hfub, timeMeasure_def, nnvolume_def]

private lemma itoIntegral_two_mul_le_of_bdd (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH_pred : IsStronglyPredictable ℱ H)
    {K : ℝ} (hHb : ∀ s ω, |H s ω| ≤ K) {k : ℕ} (hk : 1 ≤ k) (t : ℝ≥0) :
    MemLp (hW.itoIntegral H t) (2 * k : ℕ) P ∧
      (eLpNorm (hW.itoIntegral H t) (2 * k : ℕ) P).toReal ≤
        Real.sqrt (k * (2 * k - 1)) *
          Real.sqrt (∫ s in Ioc 0 t, (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2 ∂nnvolume) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let K' : ℝ := max K 0
  have hK0 : 0 ≤ K' := le_max_right K 0
  have hHb' (s : ℝ≥0) (ω : Ω) : |H s ω| ≤ K' := (hHb s ω).trans (le_max_left K 0)
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH_pred, fun _ ↦
    MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K'
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hHb' p.1 p.2)⟩
  let I := hW.itoIntegral H
  let S (ω : Ω) : ℝ := sSup ((fun s ↦ |I s ω|) '' Icc 0 t)
  have hS_pow (m : ℕ) : MemLp (fun ω ↦ S ω ^ m) 2 P :=
    hW.memLp_sSup_abs_itoIntegral_pow_of_bdd hc hH_pred hHb' t m
  have hS_2k : MemLp S (2 * k : ℕ) P := by
    have hS_nn : 0 ≤ᵐ[P] S := (hW.ae_continuous_itoIntegral hc hH_bi).mono fun ω hcI ↦
      (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcI.abs).bddAbove
        ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    exact memLp_two_mul_of_pow_memLp_two hk
      (hW.memLp_sSup_abs_itoIntegral hc hH_bi t).aestronglyMeasurable hS_nn (hS_pow k)
  have hI_memLp (u : ℝ≥0) (hu : u ∈ Icc 0 t) : MemLp (I u) (2 * k : ℕ) P := by
    refine hS_2k.mono (((hW.martingale_itoIntegral hc hH_bi).stronglyAdapted u).mono
      (ℱ.le u)).aestronglyMeasurable ?_
    filter_upwards [hW.ae_continuous_itoIntegral hc hH_bi] with ω hcI
    rw [Real.norm_eq_abs]
    exact (le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨u, hu, rfl⟩).trans (le_abs_self _)
  refine ⟨hI_memLp t ⟨zero_le, le_rfl⟩, ?_⟩
  let normFn (u : ℝ≥0) : ℝ := (eLpNorm (I u) (2 * k : ℕ) P).toReal
  let M : ℝ := sSup (normFn '' Icc 0 t)
  have hnorm_bdd : BddAbove (normFn '' Icc 0 t) := by
    refine ⟨(eLpNorm S (2 * k : ℕ) P).toReal, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    refine ENNReal.toReal_mono hS_2k.eLpNorm_ne_top (eLpNorm_mono_ae
      (hI_memLp u hu).aestronglyMeasurable ?_)
    filter_upwards [hW.ae_continuous_itoIntegral hc hH_bi] with ω hcI
    rw [Real.norm_eq_abs]
    exact (le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨u, hu, rfl⟩).trans (le_abs_self _)
  have hM_nn : 0 ≤ M :=
    ENNReal.toReal_nonneg.trans (le_csSup hnorm_bdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  let J : ℝ := ∫ s in Ioc 0 t, (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2 ∂nnvolume
  have hJ_nn : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
  have hJ_int := integrableOn_eLpNorm_sq_of_bdd (P := P) hH_pred hK0 hHb' hk t
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k1 : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
  have hcoeff_nn : 0 ≤ (k : ℝ) * (2 * k - 1 : ℝ) := by positivity
  have hholder (u : ℝ≥0) (hu : u ∈ Icc 0 t) :
      normFn u ^ (2 * k) ≤ (k : ℝ) * (2 * k - 1 : ℝ) * M ^ (2 * k - 2) * J := by
    rw [show normFn u ^ (2 * k) = ∫ ω, (I u ω) ^ (2 * k) ∂P from
        eLpNorm_two_mul_pow_eq_integral hk (hI_memLp u hu),
      integral_pow_two_mul_itoIntegral_of_bdd hW hc hH_pred hHb' hk hu.2 (hS_pow (2 * k - 2))]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.reduceMul, Nat.sub_self, pow_zero, one_mul, Nat.cast_one]
      have hsec (s : ℝ≥0) : ∫ ω, (H s ω) ^ 2 ∂P = (eLpNorm (H s) 2 P).toReal ^ 2 := by
        simpa using (eLpNorm_two_mul_pow_eq_integral le_rfl
          (memLp_section_of_bdd hH_pred hHb' (2 * 1) s)).symm
      simp_rw [hsec]; norm_num
      exact setIntegral_mono_set hJ_int (.of_forall fun _ ↦ sq_nonneg _)
        (.of_subset (Ioc_subset_Ioc_right hu.2))
    · have hint_lhs : IntegrableOn (fun s ↦ ∫ ω, (I s ω) ^ (2 * k - 2) * (H s ω) ^ 2 ∂P)
          (Ioc 0 u) nnvolume := by
        have hprod := integrable_pow_sub_two_mul_sq (P := P) hu.2
          (hW.isStronglyPredictable_itoIntegral hc hH_bi) hH_pred
          (hW.ae_continuous_itoIntegral hc hH_bi) hHb' (hS_pow (2 * k - 2)) (fun _ ↦ rfl)
        simpa only [IntegrableOn, timeMeasure_def, nnvolume_def] using hprod.integral_prod_left
      have hsec (s : ℝ≥0) (hs : s ∈ Ioc 0 u) :
          ∫ ω, (I s ω) ^ (2 * k - 2) * (H s ω) ^ 2 ∂P ≤
            M ^ (2 * k - 2) * (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2 := by
        have hs_t : s ∈ Icc 0 t := ⟨zero_le, hs.2.trans hu.2⟩
        have hhol := integral_pow_two_mul_sub_two_mul_sq_le hk2 (hI_memLp s hs_t)
          (memLp_section_of_bdd hH_pred hHb' (2 * k) s)
        exact hhol.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg
          (le_csSup hnorm_bdd ⟨s, hs_t, rfl⟩) _) (sq_nonneg _))
      calc (k : ℝ) * (2 * k - 1 : ℝ) *
            ∫ s in Ioc 0 u, (∫ ω, (I s ω) ^ (2 * k - 2) * (H s ω) ^ 2 ∂P) ∂nnvolume
          ≤ (k : ℝ) * (2 * k - 1 : ℝ) *
              ∫ s in Ioc 0 u, M ^ (2 * k - 2) * (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2
                ∂nnvolume :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_lhs
              ((hJ_int.mono_set (Ioc_subset_Ioc_right hu.2)).const_mul _) measurableSet_Ioc hsec)
              hcoeff_nn
        _ = (k : ℝ) * (2 * k - 1 : ℝ) * M ^ (2 * k - 2) *
              ∫ s in Ioc 0 u, (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2 ∂nnvolume := by
            rw [integral_const_mul]; ring
        _ ≤ (k : ℝ) * (2 * k - 1 : ℝ) * M ^ (2 * k - 2) * J :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hJ_int (.of_forall fun _ ↦ sq_nonneg _)
              (.of_subset (Ioc_subset_Ioc_right hu.2)))
              (mul_nonneg hcoeff_nn (pow_nonneg hM_nn _))
  have hM_pow : M ^ (2 * k) ≤ (k : ℝ) * (2 * k - 1 : ℝ) * M ^ (2 * k - 2) * J := by
    let R : ℝ := (k : ℝ) * (2 * k - 1 : ℝ) * M ^ (2 * k - 2) * J
    have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg hcoeff_nn (pow_nonneg hM_nn _)) hJ_nn
    have hM_le_root : M ≤ R ^ (1 / ((2 * k : ℕ) : ℝ)) := by
      refine csSup_le ⟨normFn 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      calc normFn u = (normFn u ^ (2 * k)) ^ (1 / ((2 * k : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast (normFn u), ← Real.rpow_mul ENNReal.toReal_nonneg,
              mul_one_div_cancel (by positivity), Real.rpow_one]
        _ ≤ R ^ (1 / ((2 * k : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (pow_nonneg ENNReal.toReal_nonneg _) (hholder u hu) (by positivity)
    calc M ^ (2 * k) = M ^ ((2 * k : ℕ) : ℝ) := (Real.rpow_natCast M (2 * k)).symm
      _ ≤ (R ^ (1 / ((2 * k : ℕ) : ℝ))) ^ ((2 * k : ℕ) : ℝ) :=
          Real.rpow_le_rpow hM_nn hM_le_root (by positivity)
      _ = R := by
          rw [← Real.rpow_mul hR_nn, one_div_mul_cancel (by positivity), Real.rpow_one]
  have hnorm_t_le_M : normFn t ≤ M := le_csSup hnorm_bdd ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · calc normFn t ≤ M := hnorm_t_le_M
      _ = 0 := hM0.symm
      _ ≤ Real.sqrt ((k : ℝ) * (2 * k - 1 : ℝ)) * Real.sqrt J := by positivity
  · have hM_sq_le : M ^ 2 ≤ (k : ℝ) * (2 * k - 1 : ℝ) * J := by
      have hpos : 0 < M ^ (2 * k - 2) := pow_pos hMpos _
      refine le_of_mul_le_mul_right ?_ hpos
      calc M ^ 2 * M ^ (2 * k - 2) = M ^ (2 * k) := by
            rw [← pow_add, show 2 + (2 * k - 2) = 2 * k by omega]
        _ ≤ (k : ℝ) * (2 * k - 1 : ℝ) * M ^ (2 * k - 2) * J := hM_pow
        _ = (k : ℝ) * (2 * k - 1 : ℝ) * J * M ^ (2 * k - 2) := by ring
    calc normFn t ≤ M := hnorm_t_le_M
      _ = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM_nn).symm
      _ ≤ Real.sqrt ((k : ℝ) * (2 * k - 1 : ℝ) * J) := Real.sqrt_le_sqrt hM_sq_le
      _ = Real.sqrt ((k : ℝ) * (2 * k - 1 : ℝ)) * Real.sqrt J := Real.sqrt_mul hcoeff_nn J

end BoundedMoments

/-! ### 3. General `L^{2k}` and `L^p` moment inequalities for Itô integrals -/

section GeneralMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}

private lemma itoIntegral_two_mul_of_le_aux (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0}
    (hH : BrownianIntegrable ℱ P H) (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * k : ℕ) P)
    {B : ℝ≥0 → ℝ} (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (H s) (2 * k : ℕ) P).toReal ≤ B s)
    (hB_int : IntegrableOn (fun s ↦ (B s) ^ 2) (Ioc 0 t) nnvolume) :
    MemLp (hW.itoIntegral H t) (2 * k : ℕ) P ∧
      (eLpNorm (hW.itoIntegral H t) (2 * k : ℕ) P).toReal ≤
        Real.sqrt (k * (2 * k - 1)) * Real.sqrt (∫ s in Ioc 0 t, (B s) ^ 2 ∂nnvolume) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Hn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := max (-(n : ℝ)) (min (n : ℝ) (H s ω))
  have hHn_pred (n : ℕ) : IsStronglyPredictable ℱ (Hn n) :=
    (measurable_const.sup
      (measurable_const.inf hH.isStronglyPredictable.measurable)).stronglyMeasurable
  have hHn_abs (n : ℕ) (s : ℝ≥0) (ω : Ω) : |Hn n s ω| ≤ (n : ℝ) ∧ |Hn n s ω| ≤ |H s ω| := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have ha0 := abs_nonneg (H s ω)
    exact ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith) (neg_abs_le _)),
        max_le (by linarith) ((min_le_right _ _).trans (le_abs_self _))⟩⟩
  have hHn_bi (n : ℕ) : BrownianIntegrable ℱ P (Hn n) := ⟨hHn_pred n, fun T ↦
    MemLp.of_bound ((hHn_pred n).mono ℱ.predictable_le_prod).aestronglyMeasurable (n : ℝ)
      (.of_forall fun p ↦ by
        simpa [Real.norm_eq_abs, Function.uncurry] using (hHn_abs n p.1 p.2).1)⟩
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure t).prod P
  have hsq_lim : Tendsto (fun n ↦ ∫ p, (Hn n p.1 p.2 - H p.1 p.2) ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (ℝ≥0 × Ω) ℝ]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ 4 * (H p.1 p.2) ^ 2)
      (fun n ↦ (((hHn_bi n).memLp_timeMeasure t).sub
        (hH.memLp_timeMeasure t)).aestronglyMeasurable.pow 2)
      ((hH.memLp_timeMeasure t).integrable_sq.const_mul 4)
      (fun n ↦ .of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |Hn n p.1 p.2 - H p.1 p.2| ≤ 2 * |H p.1 p.2| := by
          linarith [abs_sub (Hn n p.1 p.2) (H p.1 p.2), (hHn_abs n p.1 p.2).2]
        calc (Hn n p.1 p.2 - H p.1 p.2) ^ 2 = |Hn n p.1 p.2 - H p.1 p.2| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * |H p.1 p.2|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = 4 * (H p.1 p.2) ^ 2 := by rw [mul_pow, sq_abs]; ring)
      (.of_forall fun p ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge |H p.1 p.2|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hle := abs_le.mp (hN.trans (Nat.cast_le.mpr hn))
    have hEq : Hn n p.1 p.2 = H p.1 p.2 := by
      dsimp only [Hn]; rw [min_eq_right hle.2, max_eq_right hle.1]
    simp [hEq]
  have hL2_lim : Tendsto (fun n ↦ eLpNorm (hW.itoIntegral (Hn n) t - hW.itoIntegral H t) 2 P)
      atTop (𝓝 0) := by
    have heq (n : ℕ) : eLpNorm (hW.itoIntegral (Hn n) t - hW.itoIntegral H t) 2 P =
        eLpNorm (Function.uncurry (Hn n - H)) 2 μ := by
      rw [← hW.eLpNorm_itoIntegral_eq hc ((hHn_bi n).sub hH) t]
      exact eLpNorm_congr_ae ((hW.itoIntegral_sub_indist hc (hHn_bi n) hH).ae_eq_eval t).symm
    exact (tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
      (fun n ↦ ((hHn_bi n).sub hH).memLp_timeMeasure t) hsq_lim).congr fun n ↦ (heq n).symm
  obtain ⟨subseq, _, hae_lim⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hL2_lim).exists_seq_tendsto_ae
  let R : ℝ := Real.sqrt (k * (2 * k - 1)) * Real.sqrt (∫ s in Ioc 0 t, (B s) ^ 2 ∂nnvolume)
  have hR_nn : 0 ≤ R := by positivity
  have hHn_bd (n : ℕ) : (eLpNorm (hW.itoIntegral (Hn n) t) (2 * k : ℕ) P).toReal ≤ R := by
    have hbd := (itoIntegral_two_mul_le_of_bdd hW hc (hHn_pred n)
      (fun s ω ↦ (hHn_abs n s ω).1) hk t).2
    refine hbd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    refine setIntegral_mono_on
      (integrableOn_eLpNorm_sq_of_bdd (hHn_pred n) (Nat.cast_nonneg n)
        (fun s ω ↦ (hHn_abs n s ω).1) hk t)
      hB_int measurableSet_Ioc fun s hs ↦ ?_
    have hHn_s_meas : AEStronglyMeasurable (Hn n s) P :=
      (((hHn_pred n).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hle1 : (eLpNorm (Hn n s) (2 * k : ℕ) P).toReal ≤ (eLpNorm (H s) (2 * k : ℕ) P).toReal :=
      ENNReal.toReal_mono (hH_lp s hs).eLpNorm_ne_top
        (eLpNorm_mono_ae hHn_s_meas (.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using (hHn_abs n s ω).2))
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hle1.trans (hB_le s hs)) 2
  have hHn_lint (n : ℕ) :
      ∫⁻ ω, ‖hW.itoIntegral (Hn n) t ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P ≤
        ENNReal.ofReal (R ^ (2 * k)) := by
    have hmem := (itoIntegral_two_mul_le_of_bdd hW hc (hHn_pred n)
      (fun s ω ↦ (hHn_abs n s ω).1) hk t).1
    have h1 : (∫⁻ ω, ‖hW.itoIntegral (Hn n) t ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P) =
        eLpNorm (hW.itoIntegral (Hn n) t) (2 * k : ℕ) P ^ ((2 * k : ℕ) : ℝ) := by
      have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top (2 * k)) hmem.aestronglyMeasurable
      rw [ENNReal.toReal_natCast, one_div] at he
      rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by positivity), ENNReal.rpow_one]
    rw [h1, ← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ENNReal.toReal_nonneg (hHn_bd n) (2 * k))
  have hI_lint :
      ∫⁻ ω, ‖hW.itoIntegral H t ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P ≤ ENNReal.ofReal (R ^ (2 * k)) := by
    have hae_lim_rpow : ∀ᵐ ω ∂P,
        Tendsto (fun m ↦ ‖hW.itoIntegral (Hn (subseq m)) t ω‖ₑ ^ ((2 * k : ℕ) : ℝ)) atTop
          (𝓝 (‖hW.itoIntegral H t ω‖ₑ ^ ((2 * k : ℕ) : ℝ))) :=
      hae_lim.mono fun ω hω ↦ (ENNReal.continuous_rpow_const.tendsto _).comp hω.eNorm
    calc ∫⁻ ω, ‖hW.itoIntegral H t ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P
        = ∫⁻ ω, liminf (fun m ↦ ‖hW.itoIntegral (Hn (subseq m)) t ω‖ₑ ^ ((2 * k : ℕ) : ℝ))
            atTop ∂P :=
          lintegral_congr_ae (hae_lim_rpow.mono fun ω hω ↦ hω.liminf_eq.symm)
      _ ≤ liminf (fun m ↦ ∫⁻ ω, ‖hW.itoIntegral (Hn (subseq m)) t ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P)
            atTop :=
          lintegral_liminf_le' fun m ↦
            ((hW.memLp_itoIntegral hc (hHn_bi (subseq m)) t).aestronglyMeasurable.eNorm.pow_const _)
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal (R ^ (2 * k))) atTop :=
          liminf_le_liminf (.of_forall fun m ↦ hHn_lint (subseq m))
      _ = ENNReal.ofReal (R ^ (2 * k)) := liminf_const _
  have hI_meas : AEStronglyMeasurable (hW.itoIntegral H t) P :=
    (hW.memLp_itoIntegral hc hH t).aestronglyMeasurable
  have heLp_le : eLpNorm (hW.itoIntegral H t) (2 * k : ℕ) P ≤ ENNReal.ofReal R := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top (2 * k)) hI_meas, ENNReal.toReal_natCast, one_div]
    calc (∫⁻ ω, ‖hW.itoIntegral H t ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P) ^ (((2 * k : ℕ) : ℝ)⁻¹)
        ≤ (ENNReal.ofReal (R ^ (2 * k))) ^ (((2 * k : ℕ) : ℝ)⁻¹) :=
          ENNReal.rpow_le_rpow hI_lint (by positivity)
      _ = ENNReal.ofReal R := by
          rw [← Real.rpow_natCast, ← ENNReal.ofReal_rpow_of_nonneg hR_nn (Nat.cast_nonneg _),
            ← ENNReal.rpow_mul, mul_inv_cancel₀ (by positivity), ENNReal.rpow_one]
  exact ⟨memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (heLp_le.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal hR_nn heLp_le⟩

/-- **Dominated even-integer $L^{2k}$ integrability for `itoIntegral`**: for `k ≥ 1`,
`H ∈ BrownianIntegrable ℱ P` with `H s ∈ L^{2k}(P)` on `Ioc 0 t` dominated by `B s` having
`B^2 ∈ L¹(Ioc 0 t)`, the Itô integral `hW.itoIntegral H t` belongs to `L^{2k}(P)`. -/
theorem memLp_itoIntegral_two_mul_of_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0}
    (hH : BrownianIntegrable ℱ P H) (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * k : ℕ) P)
    {B : ℝ≥0 → ℝ} (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (H s) (2 * k : ℕ) P).toReal ≤ B s)
    (hB_int : IntegrableOn (fun s ↦ (B s) ^ 2) (Ioc 0 t) nnvolume) :
    MemLp (hW.itoIntegral H t) (2 * k : ℕ) P :=
  (itoIntegral_two_mul_of_le_aux hW hc hk hH hH_lp hB_le hB_int).1

/-- **Dominated even-integer $L^{2k}$ BDG moment bound for `itoIntegral`**: for `k ≥ 1`,
`(eLpNorm (hW.itoIntegral H t) (2 * k : ℕ) P).toReal` is bounded by
`Real.sqrt (k * (2 * k - 1)) * Real.sqrt (∫ s in Ioc 0 t, (B s) ^ 2 ∂nnvolume)`. -/
theorem eLpNorm_itoIntegral_two_mul_le_of_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0}
    (hH : BrownianIntegrable ℱ P H) (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * k : ℕ) P)
    {B : ℝ≥0 → ℝ} (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (H s) (2 * k : ℕ) P).toReal ≤ B s)
    (hB_int : IntegrableOn (fun s ↦ (B s) ^ 2) (Ioc 0 t) nnvolume) :
    (eLpNorm (hW.itoIntegral H t) (2 * k : ℕ) P).toReal ≤
      Real.sqrt (k * (2 * k - 1)) * Real.sqrt (∫ s in Ioc 0 t, (B s) ^ 2 ∂nnvolume) :=
  (itoIntegral_two_mul_of_le_aux hW hc hk hH hH_lp hB_le hB_int).2

/-- **Direct even-integer $L^{2k}$ integrability for `itoIntegral`**. -/
theorem memLp_itoIntegral_two_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0}
    (hH : BrownianIntegrable ℱ P H) (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * k : ℕ) P)
    (hH_int : IntegrableOn (fun s ↦ (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2)
      (Ioc 0 t) nnvolume) :
    MemLp (hW.itoIntegral H t) (2 * k : ℕ) P :=
  hW.memLp_itoIntegral_two_mul_of_le hc hk hH hH_lp (fun _ _ ↦ le_rfl) hH_int

/-- **Direct even-integer $L^{2k}$ moment inequality for `itoIntegral`**. -/
theorem eLpNorm_itoIntegral_two_mul_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0}
    (hH : BrownianIntegrable ℱ P H) (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * k : ℕ) P)
    (hH_int : IntegrableOn (fun s ↦ (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2)
      (Ioc 0 t) nnvolume) :
    (eLpNorm (hW.itoIntegral H t) (2 * k : ℕ) P).toReal ≤
      Real.sqrt (k * (2 * k - 1)) *
        Real.sqrt (∫ s in Ioc 0 t, (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2 ∂nnvolume) :=
  hW.eLpNorm_itoIntegral_two_mul_le_of_le hc hk hH hH_lp (fun _ _ ↦ le_rfl) hH_int

private lemma localItoIntegral_two_mul_of_le_aux (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0}
    (hH : LocallyBrownianIntegrable ℱ P H) (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * k : ℕ) P)
    {B : ℝ≥0 → ℝ} (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (H s) (2 * k : ℕ) P).toReal ≤ B s)
    (hB_int : IntegrableOn (fun s ↦ (B s) ^ 2) (Ioc 0 t) nnvolume) :
    MemLp (hW.localItoIntegral H t) (2 * k : ℕ) P ∧
      (eLpNorm (hW.localItoIntegral H t) (2 * k : ℕ) P).toReal ≤
        Real.sqrt (k * (2 * k - 1)) * Real.sqrt (∫ s in Ioc 0 t, (B s) ^ 2 ∂nnvolume) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H_cut : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ t then H s ω else 0
  have hH_cut_pred : IsStronglyPredictable ℱ H_cut := (hH.ite_le_const t).isStronglyPredictable
  have hH_cut_bi : BrownianIntegrable ℱ P H_cut := by
    refine ⟨hH_cut_pred, fun T ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
    have haesm := (hH_cut_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (μ := (nnvolume.restrict (Ioc 0 T)).prod P)
    refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    change (∫⁻ p, ‖(Function.uncurry H_cut ^ 2) p‖ₑ ∂(nnvolume.restrict (Ioc 0 T)).prod P) < ∞
    rw [lintegral_prod _ (haesm.pow 2).eNorm]
    have hinner : ∀ s ∈ Ioc 0 T,
        (∫⁻ ω, ‖(Function.uncurry H_cut ^ 2) (s, ω)‖ₑ ∂P) ≤
          if s ≤ t then ‖(B s) ^ 2‖ₑ else 0 := by
      intro s hs
      by_cases hst : s ≤ t
      · rw [ite_eq_left hst]
        have hs_mem : s ∈ Ioc 0 t := ⟨hs.1, hst⟩
        have hHs_2k := hH_lp s hs_mem
        have h2k_ge : (2 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
        have hle2 : eLpNorm (H s) 2 P ≤ ENNReal.ofReal (B s) :=
          (eLpNorm_le_eLpNorm_of_exponent_le h2k_ge).trans
            (le_of_eq_of_le (ENNReal.ofReal_toReal hHs_2k.eLpNorm_ne_top).symm
              (ENNReal.ofReal_le_ofReal (hB_le s hs_mem)))
        have hL2_sq : ∫⁻ ω, ‖H s ω‖ₑ ^ (2 : ℝ) ∂P = eLpNorm (H s) 2 P ^ (2 : ℝ) := by
          have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
            ENNReal.ofNat_ne_top hHs_2k.aestronglyMeasurable
          rw [ENNReal.toReal_ofNat, one_div] at he
          rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
        have hB_nn : 0 ≤ B s := ENNReal.toReal_nonneg.trans (hB_le s hs_mem)
        calc ∫⁻ ω, ‖(Function.uncurry H_cut ^ 2) (s, ω)‖ₑ ∂P
            = ∫⁻ ω, ‖H s ω‖ₑ ^ (2 : ℝ) ∂P := lintegral_congr fun ω ↦ by
              simp only [Pi.pow_apply, Function.uncurry_apply_pair, H_cut, ite_eq_left hst,
                eNorm_pow, ENNReal.rpow_two]
          _ = eLpNorm (H s) 2 P ^ (2 : ℝ) := hL2_sq
          _ ≤ (ENNReal.ofReal (B s)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle2 (by norm_num)
          _ = ‖(B s) ^ 2‖ₑ := by
              rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hB_nn 2,
                Real.eNorm_eq_ofReal (sq_nonneg _)]
      · rw [ite_eq_right hst]
        simp only [Pi.pow_apply, Function.uncurry_apply_pair, H_cut, ite_eq_right hst,
          zero_pow two_ne_zero, eNorm_zero, lintegral_zero, le_refl]
    calc ∫⁻ s in Ioc 0 T, (∫⁻ ω, ‖(Function.uncurry H_cut ^ 2) (s, ω)‖ₑ ∂P) ∂nnvolume
        ≤ ∫⁻ s in Ioc 0 T, (if s ≤ t then ‖(B s) ^ 2‖ₑ else 0) ∂nnvolume :=
          setLIntegral_mono' measurableSet_Ioc hinner
      _ ≤ ∫⁻ s in Ioc 0 t, ‖(B s) ^ 2‖ₑ ∂nnvolume := by
          rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_mono fun s ↦ ?_
          by_cases hT : s ∈ Ioc 0 T
          · by_cases hst : s ≤ t
            · rw [Set.indicator_of_mem hT, ite_eq_left hst,
                Set.indicator_of_mem (⟨hT.1, hst⟩ : s ∈ Ioc 0 t)]
            · rw [Set.indicator_of_mem hT, ite_eq_right hst]; exact bot_le
          · rw [Set.indicator_of_notMem hT]; exact bot_le
      _ < ∞ := hasFiniteIntegral_iff_eNorm.mp hB_int.2
  have hcut_eq_loc : hW.localItoIntegral H t =ᵐ[P] hW.itoIntegral H_cut t :=
    (hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hH hH_cut_bi t).mono fun _ hω ↦
      hω fun _ hs ↦ (ite_eq_left hs.2).symm
  have hcut_lp : ∀ s ∈ Ioc 0 t, MemLp (H_cut s) (2 * k : ℕ) P := fun s hs ↦ by
    simpa only [H_cut, ite_eq_left hs.2] using hH_lp s hs
  have hcut_B : ∀ s ∈ Ioc 0 t, (eLpNorm (H_cut s) (2 * k : ℕ) P).toReal ≤ B s := fun s hs ↦ by
    simpa only [H_cut, ite_eq_left hs.2] using hB_le s hs
  obtain ⟨hmem, hbd⟩ := itoIntegral_two_mul_of_le_aux hW hc hk hH_cut_bi hcut_lp hcut_B hB_int
  exact ⟨hmem.ae_eq hcut_eq_loc.symm, by rwa [eLpNorm_congr_ae hcut_eq_loc]⟩

/-- **Dominated even-integer $L^{2k}$ integrability for `localItoIntegral`**: requires only
`LocallyBrownianIntegrable ℱ P H`. -/
theorem memLp_localItoIntegral_two_mul_of_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0}
    (hH : LocallyBrownianIntegrable ℱ P H) (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * k : ℕ) P)
    {B : ℝ≥0 → ℝ} (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (H s) (2 * k : ℕ) P).toReal ≤ B s)
    (hB_int : IntegrableOn (fun s ↦ (B s) ^ 2) (Ioc 0 t) nnvolume) :
    MemLp (hW.localItoIntegral H t) (2 * k : ℕ) P :=
  (localItoIntegral_two_mul_of_le_aux hW hc hk hH hH_lp hB_le hB_int).1

/-- **Dominated even-integer $L^{2k}$ moment inequality for `localItoIntegral`**. -/
theorem eLpNorm_localItoIntegral_two_mul_le_of_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0}
    (hH : LocallyBrownianIntegrable ℱ P H) (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * k : ℕ) P)
    {B : ℝ≥0 → ℝ} (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (H s) (2 * k : ℕ) P).toReal ≤ B s)
    (hB_int : IntegrableOn (fun s ↦ (B s) ^ 2) (Ioc 0 t) nnvolume) :
    (eLpNorm (hW.localItoIntegral H t) (2 * k : ℕ) P).toReal ≤
      Real.sqrt (k * (2 * k - 1)) * Real.sqrt (∫ s in Ioc 0 t, (B s) ^ 2 ∂nnvolume) :=
  (localItoIntegral_two_mul_of_le_aux hW hc hk hH hH_lp hB_le hB_int).2

/-- **Direct even-integer $L^{2k}$ integrability for `localItoIntegral`**. -/
theorem memLp_localItoIntegral_two_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0}
    (hH : LocallyBrownianIntegrable ℱ P H) (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * k : ℕ) P)
    (hH_int : IntegrableOn (fun s ↦ (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2)
      (Ioc 0 t) nnvolume) :
    MemLp (hW.localItoIntegral H t) (2 * k : ℕ) P :=
  hW.memLp_localItoIntegral_two_mul_of_le hc hk hH hH_lp (fun _ _ ↦ le_rfl) hH_int

/-- **Direct even-integer $L^{2k}$ moment inequality for `localItoIntegral`**. -/
theorem eLpNorm_localItoIntegral_two_mul_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0}
    (hH : LocallyBrownianIntegrable ℱ P H) (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * k : ℕ) P)
    (hH_int : IntegrableOn (fun s ↦ (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2)
      (Ioc 0 t) nnvolume) :
    (eLpNorm (hW.localItoIntegral H t) (2 * k : ℕ) P).toReal ≤
      Real.sqrt (k * (2 * k - 1)) *
        Real.sqrt (∫ s in Ioc 0 t, (eLpNorm (H s) (2 * k : ℕ) P).toReal ^ 2 ∂nnvolume) :=
  hW.eLpNorm_localItoIntegral_two_mul_le_of_le hc hk hH hH_lp (fun _ _ ↦ le_rfl) hH_int

/-- **General $L^p$ (`1 ≤ p`) integrability for `itoIntegral`** via `k = ⌈p / 2⌉₊` and
monotonicity of $L^p$ norms on probability spaces. -/
theorem memLp_itoIntegral_of_rpow_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : ℝ} (hp : 1 ≤ p) {t : ℝ≥0}
    (hH : BrownianIntegrable ℱ P H)
    (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * Nat.ceil (p / 2) : ℕ) P)
    {B : ℝ≥0 → ℝ}
    (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (H s) (2 * Nat.ceil (p / 2) : ℕ) P).toReal ≤ B s)
    (hB_int : IntegrableOn (fun s ↦ (B s) ^ 2) (Ioc 0 t) nnvolume) :
    MemLp (hW.itoIntegral H t) (ENNReal.ofReal p) P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hk, hpk⟩ := rpow_le_two_mul_ceil hp
  exact (hW.memLp_itoIntegral_two_mul_of_le hc hk hH hH_lp hB_le hB_int).mono_exponent hpk

/-- **General $L^p$ (`1 ≤ p`) moment bound for `itoIntegral`** via `k = ⌈p / 2⌉₊`. -/
theorem eLpNorm_itoIntegral_le_of_rpow_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : ℝ} (hp : 1 ≤ p) {t : ℝ≥0}
    (hH : BrownianIntegrable ℱ P H)
    (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * Nat.ceil (p / 2) : ℕ) P)
    {B : ℝ≥0 → ℝ}
    (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (H s) (2 * Nat.ceil (p / 2) : ℕ) P).toReal ≤ B s)
    (hB_int : IntegrableOn (fun s ↦ (B s) ^ 2) (Ioc 0 t) nnvolume) :
    (eLpNorm (hW.itoIntegral H t) (ENNReal.ofReal p) P).toReal ≤
      Real.sqrt (Nat.ceil (p / 2) * (2 * Nat.ceil (p / 2) - 1)) *
        Real.sqrt (∫ s in Ioc 0 t, (B s) ^ 2 ∂nnvolume) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hk, hpk⟩ := rpow_le_two_mul_ceil hp
  have h2k_mem := hW.memLp_itoIntegral_two_mul_of_le hc hk hH hH_lp hB_le hB_int
  have hle : (eLpNorm (hW.itoIntegral H t) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm (hW.itoIntegral H t) (2 * Nat.ceil (p / 2) : ℕ) P).toReal :=
    ENNReal.toReal_mono h2k_mem.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpk)
  exact hle.trans (hW.eLpNorm_itoIntegral_two_mul_le_of_le hc hk hH hH_lp hB_le hB_int)

/-- **General $L^p$ (`1 ≤ p`) integrability for `localItoIntegral`** via `k = ⌈p / 2⌉₊` and
monotonicity of $L^p$ norms on probability spaces. -/
theorem memLp_localItoIntegral_of_rpow_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : ℝ} (hp : 1 ≤ p) {t : ℝ≥0}
    (hH : LocallyBrownianIntegrable ℱ P H)
    (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * Nat.ceil (p / 2) : ℕ) P)
    {B : ℝ≥0 → ℝ}
    (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (H s) (2 * Nat.ceil (p / 2) : ℕ) P).toReal ≤ B s)
    (hB_int : IntegrableOn (fun s ↦ (B s) ^ 2) (Ioc 0 t) nnvolume) :
    MemLp (hW.localItoIntegral H t) (ENNReal.ofReal p) P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hk, hpk⟩ := rpow_le_two_mul_ceil hp
  exact (hW.memLp_localItoIntegral_two_mul_of_le hc hk hH hH_lp hB_le hB_int).mono_exponent hpk

/-- **General $L^p$ (`1 ≤ p`) moment inequality for `localItoIntegral`** via `k = ⌈p / 2⌉₊`. -/
theorem eLpNorm_localItoIntegral_le_of_rpow_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : ℝ} (hp : 1 ≤ p) {t : ℝ≥0}
    (hH : LocallyBrownianIntegrable ℱ P H)
    (hH_lp : ∀ s ∈ Ioc 0 t, MemLp (H s) (2 * Nat.ceil (p / 2) : ℕ) P)
    {B : ℝ≥0 → ℝ}
    (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (H s) (2 * Nat.ceil (p / 2) : ℕ) P).toReal ≤ B s)
    (hB_int : IntegrableOn (fun s ↦ (B s) ^ 2) (Ioc 0 t) nnvolume) :
    (eLpNorm (hW.localItoIntegral H t) (ENNReal.ofReal p) P).toReal ≤
      Real.sqrt (Nat.ceil (p / 2) * (2 * Nat.ceil (p / 2) - 1)) *
        Real.sqrt (∫ s in Ioc 0 t, (B s) ^ 2 ∂nnvolume) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hk, hpk⟩ := rpow_le_two_mul_ceil hp
  have h2k_mem := hW.memLp_localItoIntegral_two_mul_of_le hc hk hH hH_lp hB_le hB_int
  have hle : (eLpNorm (hW.localItoIntegral H t) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm (hW.localItoIntegral H t) (2 * Nat.ceil (p / 2) : ℕ) P).toReal :=
    ENNReal.toReal_mono h2k_mem.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpk)
  exact hle.trans (hW.eLpNorm_localItoIntegral_two_mul_le_of_le hc hk hH hH_lp hB_le hB_int)

end GeneralMoments

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### 4. Domain-authentic `[Nontrivial]` Wiener-space witness -/

namespace ProbabilityTheory

/-- **Domain-authentic `[Nontrivial]` Wiener-space witness**: on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with `gluedWienerProcess`:
- `H = gluedWienerProcess` satisfies the $L^{2k}$ moment inequality for every `k ≥ 1` and `t ≥ 0`
  with exact rate `O(t^{2k})` on `∫ (I_t(W))^{2k}` (and `O(t)` on `‖I_t(W)‖_{2k}`), and
- `H = 1` recovers exact Gaussian moments `∫ (I_t(1))^{2k} = (2k - 1)‼ · t^k`, saturating the
  bound at `k = 1` and exhibiting strict gap `3 < 36` at `k = 2, t = 1`. -/
theorem exists_gluedWiener_itoIntegral_moments_witness :
    ∃ (mΩ : MeasurableSpace (ℕ → C(unitInterval, ℝ)))
      (P : Measure (ℕ → C(unitInterval, ℝ))) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      BrownianIntegrable ℱ P W ∧
      (∀ k : ℕ, 1 ≤ k → ∀ t : ℝ≥0,
        MemLp (hW.itoIntegral W t) (2 * k : ℕ) P ∧
        (eLpNorm (hW.itoIntegral W t) (2 * k : ℕ) P).toReal ≤
          Real.sqrt (k * (2 * k - 1)) *
            Real.sqrt (((2 * k - 1 : ℕ)‼ : ℝ) ^ ((1 : ℝ) / k) * ((t : ℝ) ^ 2 / 2)) ∧
        ∫ ω, (hW.itoIntegral W t ω) ^ (2 * k) ∂P ≤
          ((k * (2 * k - 1) : ℝ) / 2) ^ k * ((2 * k - 1 : ℕ)‼ : ℝ) * (t : ℝ) ^ (2 * k)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ t : ℝ≥0,
        ∫ ω, (hW.itoIntegral (1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) t ω) ^ (2 * k) ∂P =
          ((2 * k - 1 : ℕ)‼ : ℝ) * (t : ℝ) ^ k ∧
        (eLpNorm (hW.itoIntegral (1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) t)
            (2 * k : ℕ) P).toReal ≤
          Real.sqrt (k * (2 * k - 1)) * Real.sqrt t) ∧
      (∀ t : ℝ≥0,
        (eLpNorm (hW.itoIntegral (1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) t) 2 P).toReal =
          Real.sqrt t) ∧
      (∫ ω, (hW.itoIntegral (1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) 1 ω) ^ 4 ∂P = 3 ∧
        (3 : ℝ) < (2 * (2 * 2 - 1) : ℕ) ^ 2) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hm := fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hm
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW : ∀ ω, Continuous (fun t ↦ W t ω) := continuous_gluedWienerProcess
  have hWp : IsStronglyPredictable ℱ W :=
    (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous hcW
  have hW_bi : BrownianIntegrable ℱ P W := hW.brownianIntegrable_self hWp
  have h1_bi : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hW_lp (k : ℕ) (hk : 1 ≤ k) (s : ℝ≥0) :
      MemLp (W s) (2 * k : ℕ) P ∧
      (eLpNorm (W s) (2 * k : ℕ) P).toReal ^ 2 =
        ((2 * k - 1 : ℕ)‼ : ℝ) ^ ((1 : ℝ) / k) * (s : ℝ) := by
    have hlaw := hW.hasLaw_eval s
    have hmem : MemLp (W s) (2 * k : ℕ) P := MemLp.comp_of_map (g := id)
      (hlaw.map_eq.symm ▸ memLp_id_gaussianReal' (μ := 0) (v := s) (2 * k : ℕ)
        (ENNReal.natCast_ne_top _)) hlaw.aemeasurable
    refine ⟨hmem, ?_⟩
    have hpow := eLpNorm_two_mul_pow_eq_integral hk hmem
    rw [gaussian_pow_two_mul_moment hlaw k] at hpow
    have hnorm_eq : (eLpNorm (W s) (2 * k : ℕ) P).toReal =
        (((2 * k - 1 : ℕ)‼ : ℝ) * (s : ℝ) ^ k) ^ (1 / ((2 * k : ℕ) : ℝ)) := by
      calc (eLpNorm (W s) (2 * k : ℕ) P).toReal
          = ((eLpNorm (W s) (2 * k : ℕ) P).toReal ^ (2 * k)) ^ (1 / ((2 * k : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
              mul_one_div_cancel (by positivity), Real.rpow_one]
        _ = (((2 * k - 1 : ℕ)‼ : ℝ) * (s : ℝ) ^ k) ^ (1 / ((2 * k : ℕ) : ℝ)) := by rw [hpow]
    rw [hnorm_eq, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg s.coe_nonneg _),
      ← Real.rpow_natCast (s : ℝ) k, ← Real.rpow_mul s.coe_nonneg]
    have hexp1 : 1 / ((2 * k : ℕ) : ℝ) * 2 = (1 : ℝ) / k := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp
    rw [hexp1, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hint_id (t : ℝ≥0) : ∫ s in Ioc 0 t, (s : ℝ) ∂nnvolume = (t : ℝ) ^ 2 / 2 := by
    have hmap : ∫ s in Ioc 0 t, (s : ℝ) ∂nnvolume = ∫ x in Ioc (0 : ℝ) t, x := by
      rw [nnvolume_def, ← timeMeasure_def, ← map_coe_timeMeasure t,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
    rw [hmap, ← intervalIntegral.integral_of_le t.coe_nonneg, integral_id]; ring
  have hint_one (t : ℝ≥0) : ∫ _ in Ioc 0 t, (1 : ℝ) ∂nnvolume = (t : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal]
  refine ⟨inferInstance, P, inferInstance, ℱ, W, hW, inferInstance, hcW, hW_bi, ?_, ?_, ?_, ?_⟩
  · intro k hk t
    have hInt : ∫ s in Ioc 0 t, (eLpNorm (W s) (2 * k : ℕ) P).toReal ^ 2 ∂nnvolume =
        ((2 * k - 1 : ℕ)‼ : ℝ) ^ ((1 : ℝ) / k) * ((t : ℝ) ^ 2 / 2) := by
      simp_rw [fun s ↦ (hW_lp k hk s).2]; rw [integral_const_mul, hint_id]
    have hInt_on : IntegrableOn (fun s ↦ (eLpNorm (W s) (2 * k : ℕ) P).toReal ^ 2)
        (Ioc 0 t) nnvolume := by
      simp_rw [fun s ↦ (hW_lp k hk s).2]
      exact ((continuous_const.mul NNReal.continuous_coe).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hmem := hW.memLp_itoIntegral_two_mul (.of_forall hcW) hk hW_bi
      (fun s _ ↦ (hW_lp k hk s).1) hInt_on
    have hbd := hW.eLpNorm_itoIntegral_two_mul_le (.of_forall hcW) hk hW_bi
      (fun s _ ↦ (hW_lp k hk s).1) hInt_on
    rw [hInt] at hbd
    refine ⟨hmem, hbd, ?_⟩
    rw [← eLpNorm_two_mul_pow_eq_integral hk hmem]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2k1 : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
    have hA : (0 : ℝ) ≤ (k : ℝ) * (2 * k - 1 : ℝ) := by positivity
    have hB : 0 ≤ ((2 * k - 1 : ℕ)‼ : ℝ) ^ ((1 : ℝ) / k) * ((t : ℝ) ^ 2 / 2) := by positivity
    refine (pow_le_pow_left₀ ENNReal.toReal_nonneg hbd (2 * k)).trans_eq ?_
    rw [mul_pow, pow_mul, pow_mul, Real.sq_sqrt hA, Real.sq_sqrt hB, mul_pow, mul_pow, div_pow,
      ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel (by positivity), Real.rpow_one, div_pow, mul_pow, ← pow_mul,
      mul_comm 2 k]; ring
  · intro k hk t
    have h1_eq : hW.itoIntegral (1 : ℝ≥0 → Ω → ℝ) t =ᵐ[P] W t :=
      (hW.itoIntegral_one_indist (.of_forall hcW)).ae_eq_eval t
    have hmom1 : ∫ ω, (hW.itoIntegral (1 : ℝ≥0 → Ω → ℝ) t ω) ^ (2 * k) ∂P =
        ((2 * k - 1 : ℕ)‼ : ℝ) * (t : ℝ) ^ k := by
      rw [integral_congr_ae (h1_eq.mono fun _ hω ↦ congrArg (· ^ (2 * k)) hω)]
      exact gaussian_pow_two_mul_moment (hW.hasLaw_eval t) k
    have h1_sec (s : ℝ≥0) : (eLpNorm ((1 : ℝ≥0 → Ω → ℝ) s) (2 * k : ℕ) P).toReal = 1 := by
      have h1_m : AEStronglyMeasurable (fun _ : Ω ↦ (1 : ℝ)) P := aestronglyMeasurable_const
      change (eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (2 * k : ℕ) P).toReal = 1
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top _) h1_m, ENNReal.toReal_natCast, eNorm_one, ENNReal.one_rpow,
        lintegral_const, one_mul, measure_univ, ENNReal.one_rpow, ENNReal.toReal_one]
    have h1_int : IntegrableOn
        (fun s ↦ (eLpNorm ((1 : ℝ≥0 → Ω → ℝ) s) (2 * k : ℕ) P).toReal ^ 2)
        (Ioc 0 t) nnvolume := by
      simp_rw [h1_sec, one_pow]
      exact integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    have hbd := hW.eLpNorm_itoIntegral_two_mul_le (.of_forall hcW) hk h1_bi
      (fun _ _ ↦ memLp_const (1 : ℝ)) h1_int
    simp_rw [h1_sec, one_pow] at hbd; rw [hint_one] at hbd
    exact ⟨hmom1, hbd⟩
  · intro t
    rw [eLpNorm_congr_ae ((hW.itoIntegral_one_indist (.of_forall hcW)).ae_eq_eval t)]
    have hsq := (hW_lp 1 le_rfl t).2
    have hdf : (2 * 1 - 1 : ℕ)‼ = 1 := by norm_num [Nat.doubleFactorial]
    simp only [hdf, Nat.cast_one, div_one, Real.rpow_one, one_mul] at hsq
    calc (eLpNorm (W t) 2 P).toReal = Real.sqrt ((eLpNorm (W t) (2 * 1 : ℕ) P).toReal ^ 2) :=
          (Real.sqrt_sq ENNReal.toReal_nonneg).symm
      _ = Real.sqrt t := by rw [hsq]
  · have h1_eq : hW.itoIntegral (1 : ℝ≥0 → Ω → ℝ) 1 =ᵐ[P] W 1 :=
      (hW.itoIntegral_one_indist (.of_forall hcW)).ae_eq_eval 1
    have hmom4 : ∫ ω, (hW.itoIntegral (1 : ℝ≥0 → Ω → ℝ) 1 ω) ^ 4 ∂P = 3 := by
      rw [integral_congr_ae (h1_eq.mono fun _ hω ↦ congrArg (· ^ 4) hω),
        gaussian_pow_two_mul_moment (hW.hasLaw_eval 1) 2]; norm_num [Nat.doubleFactorial]
    exact ⟨hmom4, by norm_num⟩

end ProbabilityTheory

end
