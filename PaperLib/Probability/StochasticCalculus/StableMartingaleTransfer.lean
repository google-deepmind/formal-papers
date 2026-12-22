module

public import PaperLib.Probability.CentralLimitTheorem.StableConvergence
public import PaperLib.Probability.FiltrationEnlargement.Basic
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.StableSlutsky
import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.HypoellipticDiffusion.CrossOrthogonality
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Associativity
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.ItoMoments
import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.StableMartingaleCLT
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Process.Filtration.Natural

/-!
# Stable Martingale Transfer, Filtration Enlargement, and Conditional Gaussian Laws

This module builds the multidimensional stable convergence, independent filtration enlargement,
predictable interval factor extraction, and conditional multivariate Gaussian characterization tools
for continuous Brownian local martingales over `PaperLib.Probability.StochasticCalculus`:

1. **Independent filtration enlargement and filtration monotonicity**:
   enlarging a filtered Brownian motion `hW : IsFilteredPreBrownianReal ℱ W P` by an independent
   sub-$\sigma$-algebra `mG` (`enlarge_sup_left`) or an independent filtration `𝒢`
   (`enlarge_join₂_left`), invariance of `itoIntegral` and `localItoIntegral` under passing to a
   finer Brownian filtration (`itoIntegral_mono_filtration_indist`,
   `localItoIntegral_mono_filtration_indist`), and extraction of arbitrary (possibly unbounded)
   $\mathcal{F}_a$-measurable factors over `(a, b]` (`localItoIntegral_mul_indicator_Ioc_indist`).
2. **Multidimensional $\mathcal{F}^W_T$-stable martingale CLT**:
   vector local and $L^2$ Brownian Itô integrals whose bracket covariation matrix converges in
   `P`-probability to an $\mathcal{F}^W_T$-measurable positive-semidefinite limit `S_lim` and whose
   covariations with `W` vanish in probability converge $\mathcal{F}^W_T$-stably to
   `ω ↦ multivariateGaussian 0 (S_lim ω)`, and kernel-to-random-variable stable transfer when a
   random element matches the conditional limit kernel (`tendstoStably_of_cond_map_eq_bind`).
3. **Conditional multivariate Gaussian law from $\mathcal{H}_0$-measurable covariation**:
   via $\mathcal{H}_0$-partitioning and `MultiExponentialCLT`, any vector of continuous Brownian
   local integrals wrt `hB : IsFilteredPreBrownianReal ℋ B P` whose bracket matrix agrees a.e.
   with an $\mathcal{H}_0$-measurable positive-semidefinite matrix `S` has conditional law
   `(P[|F]).bind (fun ω ↦ multivariateGaussian 0 (S ω))` given every `F ∈ mG ≤ ℋ 0`.
4. **Non-vacuity witness on product Wiener space**:
   `ProbabilityTheory.exists_vec_localItoIntegral_enlarged_gaussian_witness`.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal.enlarge_sup_left`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.enlarge_join₂_left`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_mono_filtration_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral_mono_filtration_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral_mul_indicator_Ioc_indist`
* `ProbabilityTheory.tendstoStablyKernel_vec_localItoIntegral_of_covariation_tendsto`,
  `ProbabilityTheory.tendstoStablyKernel_vec_itoIntegral_of_covariation_tendsto`,
  `MeasureTheory.TendstoStablyKernel.tendstoStably_of_cond_map_eq_bind`
* `ProbabilityTheory.integral_indicator_cexp_vec_localItoIntegral_eq_multivariateGaussian`,
  `ProbabilityTheory.map_cond_vec_localItoIntegral_eq_bind_multivariateGaussian`,
  `ProbabilityTheory.map_vec_localItoIntegral_eq_bind_multivariateGaussian`
* `ProbabilityTheory.exists_vec_localItoIntegral_enlarged_gaussian_witness`

## References

* David Nualart, Bhargobjyoti Saikia, *Error Distribution Of The Euler Approximation Scheme For
  Stochastic Volterra Integral Equations*, arXiv:2203.02460 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology RealInnerProductSpace

/-! ### 1. Independent filtration enlargement and interval factor extraction -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section EnlargementAndFactors

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ 𝒢 : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}

/-- Enlarging a Brownian filtration `ℱ` by a fixed sub-$\sigma$-algebra `mG ≤ mΩ` independent of
`⨆ s, ℱ s` preserves `IsFilteredPreBrownianReal`. -/
theorem enlarge_sup_left (hW : IsFilteredPreBrownianReal ℱ W P)
    {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) (hInd : Indep (⨆ s, ℱ s) mG P) :
    IsFilteredPreBrownianReal
      ⟨fun t ↦ ℱ t ⊔ mG, fun _ _ hst ↦ sup_le_sup_right (ℱ.mono hst) mG,
        fun t ↦ sup_le (ℱ.le t) hmG⟩ W P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW.toIsPreBrownianReal, fun t ↦ (hW.adapted t).mono le_sup_left le_rfl,
    fun s t hst ↦ ?_⟩
  have hm_le_t : MeasurableSpace.comap (W t - W s) inferInstance ≤ ℱ t :=
    ((hW.adapted t).sub ((hW.adapted s).mono (ℱ.mono hst) le_rfl)).comap_le
  have hm_le_sup : MeasurableSpace.comap (W t - W s) inferInstance ≤ ⨆ u, ℱ u :=
    hm_le_t.trans (le_iSup (fun u ↦ ℱ u) t)
  have hsup_le : ℱ s ⊔ MeasurableSpace.comap (W t - W s) inferInstance ≤ ⨆ u, ℱ u :=
    sup_le (le_iSup (fun u ↦ ℱ u) s) hm_le_sup
  have h1 : Indep (ℱ s) (MeasurableSpace.comap (W t - W s) inferInstance) P :=
    (hW.indep_sub hst).symm
  have h2 : Indep mG (ℱ s ⊔ MeasurableSpace.comap (W t - W s) inferInstance) P :=
    indep_of_indep_of_le_right hInd.symm hsup_le
  exact (Indep.sup_left h1 h2 (ℱ.le s) hmG (hm_le_t.trans (ℱ.le t))).symm

/-- Enlarging a Brownian filtration `ℱ` by an entire independent filtration `𝒢` via `ℱ ⊔ 𝒢`
preserves `IsFilteredPreBrownianReal`. -/
theorem enlarge_join₂_left (hW : IsFilteredPreBrownianReal ℱ W P)
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, 𝒢 s) P) :
    IsFilteredPreBrownianReal (ℱ ⊔ 𝒢) W P := by
  have hmG : ⨆ s, 𝒢 s ≤ mΩ := iSup_le 𝒢.le
  have hsup := hW.enlarge_sup_left hmG hInd
  refine ⟨hW.toIsPreBrownianReal,
    fun t ↦ (hW.adapted t).mono (le_sup_left (a := ℱ) (b := 𝒢) t) le_rfl, fun s t hst ↦ ?_⟩
  refine indep_of_indep_of_le_right (hsup.indep_sub hst) ?_
  exact sup_le_sup_left (le_iSup (fun u ↦ 𝒢 u) s) (ℱ s)

/-- Passing to a finer Brownian filtration leaves `itoIntegral` unchanged up to
`P`-indistinguishability. -/
theorem itoIntegral_mono_filtration_indist
    (hWℱ : IsFilteredPreBrownianReal ℱ W P) (hW𝒢 : IsFilteredPreBrownianReal 𝒢 W P)
    (hle : ℱ ≤ 𝒢) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    hW𝒢.itoIntegral H ≡ᵐ[P] hWℱ.itoIntegral H := by
  have := (hWℱ.hasLaw_eval 0).isProbabilityMeasure
  have hH' := brownianIntegrable_mono hle hH
  rw [indist_iff_forall_ae_eq (hW𝒢.ae_continuous_itoIntegral hc hH')
    (hWℱ.ae_continuous_itoIntegral hc hH)]
  intro t
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
      (.of_forall (hb m j hj))
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hWℱ.memLp_simpleGains (hτ m).monotoneOn (ha m) (ha₂ m) t)
    (hW𝒢.memLp_itoIntegral hc hH' t) (hWℱ.memLp_itoIntegral hc hH t)
    ((hW𝒢.isBrownianItoIntegral_itoIntegral hc hH').tendsto_simpleGains t n τ a
      (fun m ↦ (hτ m).monotoneOn) (fun m j hj ↦ (ha m j hj).mono (hle _)) ha₂ (herr t))
    ((hWℱ.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t
      n τ a (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t))

/-- Passing to a finer Brownian filtration leaves `localItoIntegral` unchanged up to
`P`-indistinguishability. -/
theorem localItoIntegral_mono_filtration_indist
    (hWℱ : IsFilteredPreBrownianReal ℱ W P) (hW𝒢 : IsFilteredPreBrownianReal 𝒢 W P)
    (hle : ℱ ≤ 𝒢) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) :
    hW𝒢.localItoIntegral H ≡ᵐ[P] hWℱ.localItoIntegral H := by
  classical
  have := (hWℱ.hasLaw_eval 0).isProbabilityMeasure
  have hH' := locallyBrownianIntegrable_mono hle hH
  rw [indist_iff_forall_ae_eq (hW𝒢.ae_continuous_localItoIntegral hc hH')
    (hWℱ.ae_continuous_localItoIntegral hc hH)]
  intro t
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  filter_upwards [hτ_loc.tendsto_top,
    ae_all_iff.mpr fun n ↦ (hW𝒢.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH'
      (fun s ↦ hle s _ (hτ_loc.isStoppingTime n s))
      (brownianIntegrable_mono hle (hτ_bi n))).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦
      (itoIntegral_mono_filtration_indist hWℱ hW𝒢 hle hc (hτ_bi n)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ (hWℱ.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH
      (hτ_loc.isStoppingTime n) (hτ_bi n)).ae_eq_eval t] with ω htop h1 h2 h3
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  have hs1 := h1 n; have hs3 := h3 n
  rw [stoppedProcess_eq_of_le hn.le] at hs1 hs3
  exact hs1.trans ((h2 n).trans hs3.symm)

private lemma isStronglyPredictable_indicator_Ioc_mul (a b : ℝ≥0) {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[ℱ a] ξ) (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω * H u ω else 0) := by
  have hξ_pred : IsStronglyPredictable ℱ (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω else 0) := by
    have heq : (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω else 0) =
        simpleHolding (fun j ↦ if j = 0 then a else b) 1 (fun _ ↦ ξ) := by
      ext u ω; simp [simpleHolding_def, Set.indicator, Set.mem_Ioc]
    rw [heq]
    exact isStronglyPredictable_simpleHolding fun j hj ↦ by
      obtain rfl := Nat.lt_one_iff.mp hj; simpa using hξ
  have heq : (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω * H u ω else 0) =
      fun u ω ↦ (if a < u ∧ u ≤ b then ξ ω else 0) * H u ω := by
    ext u ω; split_ifs <;> simp
  rw [heq]; exact hξ_pred.mul hH

private lemma brownianIntegrable_indicator_Ioc_mul
    (hH : BrownianIntegrable ℱ P H) (a b : ℝ≥0) {ξ : Ω → ℝ} {M : ℝ}
    (hξ : StronglyMeasurable[ℱ a] ξ) (hξ_b : ∀ ω, |ξ ω| ≤ M) :
    BrownianIntegrable ℱ P (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω * H u ω else 0) := by
  have hpred := isStronglyPredictable_indicator_Ioc_mul a b hξ hH.isStronglyPredictable
  refine ⟨hpred, fun T ↦ ?_⟩
  have hM0 : 0 ≤ max 0 M := le_max_left _ _
  refine ((hH.memLp T).const_mul (max 0 M)).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨u, ω⟩ ↦ ?_)
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
  split_ifs
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hξ_b ω).trans (le_max_right _ _)) (abs_nonneg _)
  · rw [abs_zero]; positivity

private lemma locallyBrownianIntegrable_indicator_Ioc_mul
    (hH : LocallyBrownianIntegrable ℱ P H) (a b : ℝ≥0) {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[ℱ a] ξ) :
    LocallyBrownianIntegrable ℱ P (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω * H u ω else 0) := by
  refine ⟨isStronglyPredictable_indicator_Ioc_mul a b hξ hH.isStronglyPredictable, ?_⟩
  filter_upwards [hH.ae_memLp] with ω hω T
  refine ((hω T).const_mul (ξ ω)).mono ?_ (.of_forall fun u ↦ ?_)
  · exact (((isStronglyPredictable_indicator_Ioc_mul a b hξ hH.isStronglyPredictable).mono
      ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
      ).aestronglyMeasurable
  · split_ifs
    · simp [Real.norm_eq_abs]
    · simp only [norm_zero, norm_mul]; positivity

/-- **Process-level unbounded $\mathcal{F}_a$-measurable factor extraction over `(a, b]`**:
for `a ≤ b`, any (possibly unbounded) `ℱ a`-measurable `ξ : Ω → ℝ`, and
`H ∈ LocallyBrownianIntegrable ℱ P`,
`hW.localItoIntegral (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω * H u ω else 0)` is
`P`-indistinguishable from
`fun t ω ↦ ξ ω * (hW.localItoIntegral H (min t b) ω - hW.localItoIntegral H (min t a) ω)`. -/
theorem localItoIntegral_mul_indicator_Ioc_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {a b : ℝ≥0} (hab : a ≤ b) {ξ : Ω → ℝ} (hξ_m : StronglyMeasurable[ℱ a] ξ) :
    hW.localItoIntegral (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω * H u ω else 0) ≡ᵐ[P]
      fun t ω ↦ ξ ω * (hW.localItoIntegral H (min t b) ω - hW.localItoIntegral H (min t a) ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let ξH (u : ℝ≥0) (ω : Ω) : ℝ := if a < u ∧ u ≤ b then ξ ω * H u ω else 0
  have hξH_loc : LocallyBrownianIntegrable ℱ P ξH :=
    locallyBrownianIntegrable_indicator_Ioc_mul hH a b hξ_m
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦
      ξ ω * (hW.localItoIntegral H (min t b) ω - hW.localItoIntegral H (min t a) ω)) := by
    filter_upwards [hW.ae_continuous_localItoIntegral hc hH] with ω hω
    exact continuous_const.mul
      ((hω.comp (continuous_id.min continuous_const)).sub
        (hω.comp (continuous_id.min continuous_const)))
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_localItoIntegral hc hξH_loc) hcr]
  intro t
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let ξn (n : ℕ) (ω : Ω) : ℝ := {ω' | |ξ ω'| ≤ (n : ℝ)}.indicator ξ ω
  have hξn_m (n : ℕ) : StronglyMeasurable[ℱ a] (ξn n) :=
    hξ_m.indicator (measurableSet_le hξ_m.norm.measurable measurable_const)
  have hξn_b (n : ℕ) : ∀ ω, |ξn n ω| ≤ (n : ℝ) := fun ω ↦ by
    dsimp only [ξn]; by_cases h : |ξ ω| ≤ (n : ℝ)
    · rwa [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, abs_zero]; positivity
  let Hτ (m : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ m ω then H s ω else 0
  let ξnHτ (n m : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
    if a < u ∧ u ≤ b then ξn n ω * Hτ m u ω else 0
  have hξnHτ_bi (n m : ℕ) : BrownianIntegrable ℱ P (ξnHτ n m) :=
    brownianIntegrable_indicator_Ioc_mul (hτ_bi m) a b (hξn_m n) (hξn_b n)
  filter_upwards [hτ_loc.tendsto_top,
    ae_all_iff.mpr fun m ↦ hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hH (hτ_bi m)
      (min t b),
    ae_all_iff.mpr fun m ↦ hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hH (hτ_bi m)
      (min t a),
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦
      hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hξH_loc (hξnHτ_bi n m) t,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦
      (hW.itoIntegral_mul_indicator_Ioc_indist hc (hτ_bi m) hab (hξn_m n) (hξn_b n)).ae_eq_eval t]
    with ω htop hHb hHa hξev hmul
  obtain ⟨n, hn⟩ := exists_nat_ge |ξ ω|
  obtain ⟨m, hm⟩ := (htop.eventually (eventually_ge_nhds (WithTop.coe_lt_top t))).exists
  have hξ_eq : ξn n ω = ξ ω := Set.indicator_of_mem hn _
  have hH_le_t {s : ℝ≥0} (hs : s ≤ t) : H s ω = Hτ m s ω :=
    (ite_eq_left ((WithTop.coe_le_coe.mpr hs).trans hm)).symm
  have hL : hW.localItoIntegral ξH t ω = hW.itoIntegral (ξnHτ n m) t ω :=
    hξev n m fun u hu ↦ by dsimp only [ξH, ξnHτ]; rw [hξ_eq, hH_le_t hu.2]
  have hIb : hW.localItoIntegral H (min t b) ω = hW.itoIntegral (Hτ m) (min t b) ω :=
    hHb m fun s hs ↦ hH_le_t (hs.2.trans (min_le_left _ _))
  have hIa : hW.localItoIntegral H (min t a) ω = hW.itoIntegral (Hτ m) (min t a) ω :=
    hHa m fun s hs ↦ hH_le_t (hs.2.trans (min_le_left _ _))
  have hmul' : hW.itoIntegral (ξnHτ n m) t ω =
      ξn n ω * (hW.itoIntegral (Hτ m) (min t b) ω - hW.itoIntegral (Hτ m) (min t a) ω) := by
    simpa only [Set.mem_Ioc] using hmul n m
  rw [hL, hmul', hξ_eq, hIb, hIa]

end EnlargementAndFactors

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### 2. Multidimensional stable martingale CLT and kernel-to-RV transfer -/

section VectorStableCLT

private lemma measurable_natural_matrix_eval {Ω ι : Type*}
    {mN : MeasurableSpace Ω} {S : Ω → Matrix ι ι ℝ} (hS : Measurable[mN] S) (i j : ι) :
    Measurable[mN] (fun ω ↦ S ω i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hS)

private lemma measurable_matrix_of_eval {Ω ι : Type*}
    {mN : MeasurableSpace Ω} {S : Ω → Matrix ι ι ℝ}
    (h : ∀ i j, Measurable[mN] (fun ω ↦ S ω i j)) : Measurable[mN] S :=
  .of_eval fun i ↦ .of_eval fun j ↦ h i j

private lemma measurable_natural_dot_mulVec {Ω ι : Type*} [Fintype ι]
    {mN : MeasurableSpace Ω} {S : Ω → Matrix ι ι ℝ} (hS : Measurable[mN] S)
    (u : EuclideanSpace ℝ ι) :
    Measurable[mN] (fun ω ↦ u.ofLp ⬝ᵥ (S ω).mulVec u.ofLp) := by
  have heq : (fun ω ↦ u.ofLp ⬝ᵥ (S ω).mulVec u.ofLp) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, u.ofLp i * (S ω i j * u.ofLp j) := by
    ext ω; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul ((measurable_natural_matrix_eval hS i j).mul measurable_const)

private lemma locallyBrownianIntegrable_finset_sum_vec {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ)
    (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ (0 : ℝ))).mpr
        stronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

private lemma localItoIntegral_finset_sum_vec {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ)
    (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    hW.localItoIntegral (fun t ω ↦ ∑ i ∈ s, H i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, hW.localItoIntegral (H i) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Pi.zero_def] using hW.localItoIntegral_zero_indist hc
  | insert a s ha ih =>
    have ha_loc := hH a (Finset.mem_insert_self a s)
    have hs_loc :=
      locallyBrownianIntegrable_finset_sum_vec s H fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    have hadd := hW.localItoIntegral_add_indist hc ha_loc hs_loc
    filter_upwards [hadd, ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)] with ω haddω hihω t
    simp only [Finset.sum_insert ha]
    exact (haddω t).trans (by dsimp only [Pi.add_apply]; rw [hihω t])

private lemma itoCovariation_finset_sum_left_vec {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ)
    (K : ℝ≥0 → Ω → ℝ) (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i))
    (hK : LocallyBrownianIntegrable ℱ P K) :
    itoCovariation (fun t ω ↦ ∑ i ∈ s, H i t ω) K ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, itoCovariation (H i) K t ω := by
  classical
  have hprod : ∀ᵐ ω ∂P, ∀ i ∈ s, ∀ t : ℝ≥0,
      IntegrableOn (fun u ↦ H i u ω * K u ω) (Set.Ioc 0 t) nnvolume := by
    have hall : ∀ᵐ ω ∂P, ∀ i : s, ∀ t : ℝ≥0,
        IntegrableOn (fun u ↦ H i.val u ω * K u ω) (Set.Ioc 0 t) nnvolume :=
      ae_all_iff.mpr fun i ↦ (hH i.val i.property).ae_integrableOn_mul hK
    exact hall.mono fun ω hω i hi t ↦ hω ⟨i, hi⟩ t
  refine hprod.mono fun ω hω t ↦ ?_
  simp only [itoCovariation_apply, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ hω i hi t

private lemma tendstoInMeasure_const_mul_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : ℝ) {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun n ω ↦ c * f n ω) atTop (fun ω ↦ c * g ω) := by
  by_cases hc : c = 0
  · subst hc
    rw [tendstoInMeasure_iff_norm]; intro ε hε
    exact tendsto_const_nhds.congr fun _ ↦
      (measure_eq_zero_iff_ae_notMem.mpr (.of_forall fun _ ↦ by simp [hε.not_ge])).symm
  · rw [tendstoInMeasure_iff_norm] at hf ⊢; intro ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine (hf (ε / |c|) (div_pos hε hc_pos)).congr fun n ↦ congrArg P ?_
    ext ω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, ← mul_sub, abs_mul]
    rw [div_le_iff₀ hc_pos, mul_comm]

private lemma integrableOn_finset_sum_vec {α E ι' : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {s : Set α} {t : Finset ι'}
    {f : ι' → α → E} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma itoQuadVar_linearComb_ae_eq {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (H : ι → ℝ≥0 → Ω → ℝ)
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (c : ι → ℝ) (t : ℝ≥0) :
    itoQuadVar (fun s ω ↦ ∑ i : ι, c i * H i s ω) t =ᵐ[P]
      fun ω ↦ ∑ i : ι, ∑ j : ι, c i * c j * itoCovariation (H i) (H j) t ω := by
  have hall : ∀ᵐ ω ∂P, ∀ i j : ι,
      IntegrableOn (fun s ↦ (c i * H i s ω) * (c j * H j s ω)) (Set.Ioc 0 t) nnvolume := by
    have h1 : ∀ᵐ ω ∂P, ∀ p : ι × ι,
        IntegrableOn (fun s ↦ (c p.1 * H p.1 s ω) * (c p.2 * H p.2 s ω))
          (Set.Ioc 0 t) nnvolume :=
      ae_all_iff.mpr fun p ↦ (((hH p.1).const_mul (c p.1)).ae_integrableOn_mul
        ((hH p.2).const_mul (c p.2))).mono fun ω hω ↦ hω t
    exact h1.mono fun ω hω i j ↦ hω (i, j)
  filter_upwards [hall] with ω hω
  rw [itoQuadVar_apply]
  have hsq : (fun s ↦ (∑ i : ι, c i * H i s ω) ^ 2) =
      fun s ↦ ∑ i : ι, ∑ j : ι, (c i * H i s ω) * (c j * H j s ω) := by
    ext s; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hsq, integral_finsetSum Finset.univ fun i _ ↦
      integrableOn_finset_sum_vec fun j _ ↦ hω i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hω i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun s ↦ (c i * H i s ω) * (c j * H j s ω)) =
      fun s ↦ (c i * c j) * (H i s ω * H j s ω) by ext s; ring,
    integral_const_mul, itoCovariation_apply]

private lemma localItoIntegral_linearComb_ae_eq {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (H : ι → ℝ≥0 → Ω → ℝ) (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (u : EuclideanSpace ℝ ι) (T : ℝ≥0) :
    hW.localItoIntegral (fun t ω ↦ ∑ i : ι, u.ofLp i * H i t ω) T =ᵐ[P]
      fun ω ↦ ⟪WithLp.toLp 2 fun i ↦ hW.localItoIntegral (H i) T ω, u⟫ := by
  have hsum := localItoIntegral_finset_sum_vec hW hc Finset.univ (fun i t ω ↦ u.ofLp i * H i t ω)
    (fun i _ ↦ (hH i).const_mul (u.ofLp i))
  have hmul : ∀ᵐ ω ∂P, ∀ i : ι,
      hW.localItoIntegral (fun t ω' ↦ u.ofLp i * H i t ω') T ω =
        u.ofLp i * hW.localItoIntegral (H i) T ω :=
    ae_all_iff.mpr fun i ↦ (hW.localItoIntegral_const_mul_indist hc (u.ofLp i) (hH i)).ae_eq_eval T
  filter_upwards [hsum.ae_eq_eval T, hmul] with ω hs hm
  rw [hs, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hm i, RCLike.inner_apply, conj_trivial]

namespace ProbabilityTheory

/-- **Multidimensional $\mathcal{F}^W_T$-stable martingale CLT for Brownian local integrals**:
if `H n i` are locally Brownian integrable wrt `ℱ` (`hW : IsFilteredPreBrownianReal ℱ W P`),
each bracket `itoCovariation (H n i) (H n j) T` converges in `P`-probability to `S_lim · i j`
(with `S_lim` `Filtration.natural W ... T`-measurable and everywhere `PosSemidef`), and each
`itoCovariation (H n i) 1 t` converges to `0` in probability for all `t ≤ T`, then the vector
`ω ↦ WithLp.toLp 2 fun i ↦ hW.localItoIntegral (H n i) T ω` converges
`Filtration.natural W ... T`-stably to `ω ↦ multivariateGaussian 0 (S_lim ω)`. -/
theorem tendstoStablyKernel_vec_localItoIntegral_of_covariation_tendsto
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℕ → ι → ℝ≥0 → Ω → ℝ} (hH : ∀ n i, LocallyBrownianIntegrable ℱ P (H n i))
    (T : ℝ≥0) {S_lim : Ω → Matrix ι ι ℝ}
    (hS_m : Measurable[Filtration.natural W
      (fun t ↦ ((hW.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable) T] S_lim)
    (hS_psd : ∀ ω, (S_lim ω).PosSemidef)
    (hcov : ∀ i j : ι, TendstoInMeasure P
      (fun n ω ↦ itoCovariation (H n i) (H n j) T ω) atTop (fun ω ↦ S_lim ω i j))
    (hcovW : ∀ (i : ι), ∀ t ≤ T,
      TendstoInMeasure P (fun n ω ↦ itoCovariation (H n i) 1 t ω) atTop 0) :
    TendstoStablyKernel
      (fun n ω ↦ WithLp.toLp 2 fun i ↦ hW.localItoIntegral (H n i) T ω) atTop
      (fun ω ↦ multivariateGaussian 0 (S_lim ω))
      (Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable) T) P := by
  let hW_sm : ∀ t, StronglyMeasurable (W t) :=
    fun t ↦ ((hW.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable
  have hmN_le : Filtration.natural W hW_sm T ≤ mΩ := (Filtration.natural W hW_sm).le T
  have hX_aem (n : ℕ) :
      AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i ↦ hW.localItoIntegral (H n i) T ω) P :=
    ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦
      (((hW.isStronglyPredictable_localItoIntegral (H n i)).stronglyAdapted T).mono
        (ℱ.le T)).measurable)).aemeasurable
  refine (tendstoStablyKernel_multivariateGaussian_iff (m := 0) (S := S_lim) (m₀ := mΩ)
    measurable_const hS_m hS_psd).mpr ⟨hmN_le, hX_aem, fun u ↦ ?_⟩
  let H_u (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := ∑ i : ι, u.ofLp i * H n i t ω
  have hHu_loc (n : ℕ) : LocallyBrownianIntegrable ℱ P (H_u n) :=
    locallyBrownianIntegrable_finset_sum_vec Finset.univ (fun i t ω ↦ u.ofLp i * H n i t ω)
      fun i _ ↦ (hH n i).const_mul (u.ofLp i)
  let V_u (ω : Ω) : ℝ := u.ofLp ⬝ᵥ (S_lim ω).mulVec u.ofLp
  have hVu_m : Measurable[Filtration.natural W hW_sm T] V_u :=
    measurable_natural_dot_mulVec hS_m u
  have hVu_nn : ∀ ω, 0 ≤ V_u ω := fun ω ↦ (hS_psd ω).dotProduct_mulVec_nonneg u.ofLp
  have hQ_sum : TendstoInMeasure P
      (fun n ω ↦ ∑ i : ι, ∑ j : ι, u.ofLp i * u.ofLp j * itoCovariation (H n i) (H n j) T ω)
      atTop V_u := by
    have heq_Vu : V_u = fun ω ↦ ∑ i : ι, ∑ j : ι, u.ofLp i * u.ofLp j * S_lim ω i j := by
      ext ω; simp only [V_u, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [heq_Vu]
    refine tendstoInMeasure_finset_sum_real Finset.univ fun i _ ↦
      tendstoInMeasure_finset_sum_real Finset.univ fun j _ ↦
        tendstoInMeasure_const_mul_real (u.ofLp i * u.ofLp j) (hcov i j)
  have hQ : TendstoInMeasure P (fun n ↦ itoQuadVar (H_u n) T) atTop V_u :=
    hQ_sum.congr (fun n ↦ (itoQuadVar_linearComb_ae_eq (H n) (hH n) u.ofLp T).symm)
      EventuallyEq.rfl
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ (1 : ℝ))).mpr
      stronglyMeasurable_const
  have hcov_u : ∀ t ≤ T, TendstoInMeasure P (fun n ↦ itoCovariation (H_u n) 1 t) atTop 0 := by
    intro t ht
    have hsum_t : TendstoInMeasure P
        (fun n ω ↦ ∑ i : ι, itoCovariation (fun s ω' ↦ u.ofLp i * H n i s ω') 1 t ω)
        atTop 0 := by
      have h0 : (0 : Ω → ℝ) = fun _ ↦ ∑ _ : ι, (0 : ℝ) := by ext; simp
      rw [h0]
      refine tendstoInMeasure_finset_sum_real Finset.univ fun i _ ↦ ?_
      simpa only [itoCovariation_const_mul_left, mul_zero, Pi.zero_apply] using
        tendstoInMeasure_const_mul_real (u.ofLp i) (hcovW i t ht)
    refine hsum_t.congr (fun n ↦ ?_) EventuallyEq.rfl
    have hleft := itoCovariation_finset_sum_left_vec Finset.univ
      (fun i s ω ↦ u.ofLp i * H n i s ω) 1
      (fun i _ ↦ (hH n i).const_mul (u.ofLp i)) h1_loc
    exact (hleft.ae_eq_eval t).symm
  have hst := tendstoStablyKernel_localItoIntegral_of_quadVar_covariation_tendsto hW hc
    hHu_loc T hVu_m hVu_nn hQ hcov_u
  have hzero_inner : (fun ω ↦ gaussianReal ⟪(0 : Ω → EuclideanSpace ℝ ι) ω, u⟫
      (NNReal.mk (u.ofLp ⬝ᵥ (S_lim ω).mulVec u.ofLp)
        ((hS_psd ω).dotProduct_mulVec_nonneg u.ofLp))) =
      fun ω ↦ gaussianReal 0 (NNReal.mk (V_u ω) (hVu_nn ω)) := by
    ext ω; rw [Pi.zero_apply, inner_zero_left]
  rw [hzero_inner]
  exact hst.congr fun n ↦ localItoIntegral_linearComb_ae_eq hW hc (H n) (hH n) u T

/-- **Multidimensional $\mathcal{F}^W_T$-stable martingale CLT for global $L^2$ Itô integrals**. -/
theorem tendstoStablyKernel_vec_itoIntegral_of_covariation_tendsto
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℕ → ι → ℝ≥0 → Ω → ℝ} (hH : ∀ n i, BrownianIntegrable ℱ P (H n i))
    (T : ℝ≥0) {S_lim : Ω → Matrix ι ι ℝ}
    (hS_m : Measurable[Filtration.natural W
      (fun t ↦ ((hW.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable) T] S_lim)
    (hS_psd : ∀ ω, (S_lim ω).PosSemidef)
    (hcov : ∀ i j : ι, TendstoInMeasure P
      (fun n ω ↦ itoCovariation (H n i) (H n j) T ω) atTop (fun ω ↦ S_lim ω i j))
    (hcovW : ∀ (i : ι), ∀ t ≤ T,
      TendstoInMeasure P (fun n ω ↦ itoCovariation (H n i) 1 t ω) atTop 0) :
    TendstoStablyKernel
      (fun n ω ↦ WithLp.toLp 2 fun i ↦ hW.itoIntegral (H n i) T ω) atTop
      (fun ω ↦ multivariateGaussian 0 (S_lim ω))
      (Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable) T) P := by
  refine (tendstoStablyKernel_vec_localItoIntegral_of_covariation_tendsto hW hc
    (fun n i ↦ (hH n i).locallyBrownianIntegrable) T hS_m hS_psd hcov hcovW).congr fun n ↦ ?_
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hW.localItoIntegral_eq_itoIntegral_indist hc (hH n i)).ae_eq_eval T] with ω hω
  ext i; exact hω i

end ProbabilityTheory

namespace MeasureTheory

/-- **Kernel-to-random-variable stable convergence transfer**: if `X → κ` `mG`-stably along `l`
and a random variable `Y` satisfies `(P[|F]).map Y = (P[|F]).bind κ` for every `F ∈ mG` with
`P F ≠ 0`, then `X → Y` `mG`-stably along `l`. -/
theorem TendstoStablyKernel.tendstoStably_of_cond_map_eq_bind {ι Ω E : Type*}
    [TopologicalSpace E] [mE : MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ι → Ω → E} {l : Filter ι} {κ : Ω → Measure E} {Y : Ω → E}
    {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : TendstoStablyKernel X l κ mG P) (hY : AEMeasurable Y P)
    (hcond : ∀ F : Set Ω, MeasurableSet[mG] F → P F ≠ 0 → (P[|F]).map Y = (P[|F]).bind κ) :
    TendstoStably X l Y mG P := by
  obtain ⟨hm, hX_aem, hκp, hκm, hc⟩ := tendstoStablyKernel_iff_forall_cond.mp hX
  rw [tendstoStably_iff_forall_cond]
  refine ⟨hm, hX_aem, hY, fun F hF hFP ↦ ?_⟩
  let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
  have hF_t := hc F hF hFP
  have hprob_eq :
      (@Measure.toProbabilityMeasure E mE ((P[|F]).bind κ) (by
        exact isProbabilityMeasure_bind
          ((@Measure.measurable_of_measurable_coe E Ω mE mG κ hκm).mono hm le_rfl).aemeasurable
          (ae_of_all _ hκp))) =
      @Measure.toProbabilityMeasure E mE ((P[|F]).map Y) inferInstance :=
    ProbabilityMeasure.toMeasure_injective (hcond F hF hFP).symm
  exact hF_t.trans_eq (congrArg 𝓝 hprob_eq)

end MeasureTheory

end VectorStableCLT

/-! ### 3. Conditional multivariate Gaussian law for $\mathcal{H}_0$-measurable covariations -/

namespace ProbabilityTheory

section ConditionalGaussianLaw

private lemma isFilteredIndepPreBrownian_unit_tr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℋ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℋ B P) :
    IsFilteredIndepPreBrownian ℋ (fun _ : Unit ↦ B) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨this, fun _ ↦ hB.toIsPreBrownianReal, fun _ ↦ hB.adapted, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · exact iIndepFun.of_subsingleton
  · refine indep_of_indep_of_le_left (hB.indep_sub hst) ?_
    rw [show (fun ω (_ : Unit) ↦ B t ω - B s ω) = (fun r (_ : Unit) ↦ r) ∘ (B t - B s) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_eval fun _ ↦ measurable_id).comap_le

/-- **Conditional exponential martingale identity for vector local integrals with
`ℋ 0`-measurable covariation**: for every `F ∈ ℋ 0` and every `u : EuclideanSpace ℝ ι`,
`∫_F exp(i ⟪vec, u⟫) ∂P = ∫_F exp(-⟨u, S u⟩ / 2) ∂P`. -/
theorem integral_indicator_cexp_vec_localItoIntegral_eq_multivariateGaussian
    {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℋ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℋ P (H i))
    (T : ℝ≥0) {S : Ω → Matrix ι ι ℝ}
    (hS_m : Measurable[ℋ 0] S) (hS_psd : ∀ ω, (S ω).PosSemidef)
    (hQ : ∀ i j : ι, (fun ω ↦ itoCovariation (H i) (H j) T ω) =ᵐ[P] fun ω ↦ S ω i j)
    {F : Set Ω} (hF : MeasurableSet[ℋ 0] F) (u : EuclideanSpace ℝ ι) :
    ∫ ω in F, Complex.exp ((inner ℝ (WithLp.toLp 2 fun i ↦ hB.localItoIntegral (H i) T ω) u : ℂ) *
        Complex.I) ∂P =
      ∫ ω in F, Complex.exp (-((u.ofLp ⬝ᵥ (S ω).mulVec u.ofLp : ℝ) : ℂ) / 2) ∂P := by
  let X (ω : Ω) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ hB.localItoIntegral (H i) T ω
  let H_u (s : ℝ≥0) (ω : Ω) : ℝ := ∑ i : ι, u.ofLp i * H i s ω
  have hHu_loc : LocallyBrownianIntegrable ℋ P H_u :=
    locallyBrownianIntegrable_finset_sum_vec Finset.univ (fun i s ω ↦ u.ofLp i * H i s ω)
      fun i _ ↦ (hH i).const_mul (u.ofLp i)
  let M_u (ω : Ω) : ℝ := hB.localItoIntegral H_u T ω
  have hMu_eq : M_u =ᵐ[P] fun ω ↦ ⟪X ω, u⟫ := localItoIntegral_linearComb_ae_eq hB hc H hH u T
  let v (ω : Ω) : ℝ := u.ofLp ⬝ᵥ (S ω).mulVec u.ofLp
  have hv_m : Measurable[ℋ 0] v := measurable_natural_dot_mulVec hS_m u
  have hv_amb : Measurable v := hv_m.mono (ℋ.le 0) le_rfl
  have hv_nn : ∀ ω, 0 ≤ v ω := fun ω ↦ (hS_psd ω).dotProduct_mulVec_nonneg u.ofLp
  have hQu_eq : itoQuadVar H_u T =ᵐ[P] v := by
    have hall : ∀ᵐ ω ∂P, ∀ i j : ι, itoCovariation (H i) (H j) T ω = S ω i j := by
      have hp : ∀ᵐ ω ∂P, ∀ p : ι × ι, itoCovariation (H p.1) (H p.2) T ω = S ω p.1 p.2 :=
        ae_all_iff.mpr fun p ↦ hQ p.1 p.2
      exact hp.mono fun ω hω i j ↦ hω (i, j)
    filter_upwards [itoQuadVar_linearComb_ae_eq H hH u.ofLp T, hall] with ω hlin hcov
    rw [hlin]
    simp_rw [hcov]
    dsimp only [v]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hF_amb : MeasurableSet F := ℋ.le 0 _ hF
  have hX_meas : Measurable X :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦
      (((hB.isStronglyPredictable_localItoIntegral (H i)).stronglyAdapted T).mono
        (ℋ.le T)).measurable)
  let fL (ω : Ω) : ℂ := Complex.exp ((inner ℝ (X ω) u : ℂ) * Complex.I)
  let fR (ω : Ω) : ℂ := Complex.exp (-((v ω : ℂ) / 2))
  have hfL_int : Integrable fL P :=
    Integrable.of_bound
      ((Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          ((continuous_id.inner continuous_const).measurable.comp hX_meas)).mul
          measurable_const)).aestronglyMeasurable)
      1 (.of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hfR_int : Integrable fR P :=
    Integrable.of_bound
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp hv_amb).div_const 2).neg).aestronglyMeasurable
      1 (.of_forall fun ω ↦ by
        dsimp only [fR]
        rw [Complex.norm_exp, Real.exp_le_one_iff,
          show (-((v ω : ℂ) / 2)).re = -(v ω / 2) by norm_cast]
        exact neg_nonpos.mpr (by linarith [hv_nn ω]))
  rw [show (fun ω ↦ Complex.exp (-((u.ofLp ⬝ᵥ (S ω).mulVec u.ofLp : ℝ) : ℂ) / 2)) = fR by
    ext ω; simp [fR, v, neg_div]]
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hcont_diff : ContinuousAt (fun d : ℝ ↦ Real.exp (d / 2) - Real.exp (-(d / 2))) 0 := by
    fun_prop
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousAt_iff.mp hcont_diff ε hε
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_lt : Real.exp (δ / 2) - Real.exp (-(δ / 2)) < ε := by
    have hb := hδ₀_ball (x := δ) (by
      dsimp only [δ]
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact half_lt_self hδ₀_pos)
    rw [Real.dist_eq, show Real.exp ((0 : ℝ) / 2) - Real.exp (-(0 / 2)) = 0 by simp, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))] at hb
    exact hb
  let A (k : ℕ) : Set Ω := F ∩ {ω | (k : ℝ) * δ ≤ v ω ∧ v ω < ((k : ℝ) + 1) * δ}
  have hA_m0 (k : ℕ) : MeasurableSet[ℋ 0] (A k) :=
    hF.inter ((measurableSet_le measurable_const hv_m).inter
      (measurableSet_lt hv_m measurable_const))
  have hA_m (k : ℕ) : MeasurableSet (A k) := ℋ.le 0 _ (hA_m0 k)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω ⟨_, hi⟩ ⟨_, hj⟩
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hk : ((i : ℝ) + 1) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : ((i : ℝ) + 1) * δ ≤ (j : ℝ) * δ := mul_le_mul_of_nonneg_right hk hδ_pos.le
      linarith [hi.2, hj.1]
    · have hk : ((j : ℝ) + 1) ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : ((j : ℝ) + 1) * δ ≤ (i : ℝ) * δ := mul_le_mul_of_nonneg_right hk hδ_pos.le
      linarith [hj.2, hi.1]
  have hA_union : ⋃ k : ℕ, A k = F := by
    ext ω; simp only [Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, h⟩ ↦ h.1, fun hFω ↦ ?_⟩
    let k : ℕ := Nat.floor (v ω / δ)
    have hnn : 0 ≤ v ω / δ := div_nonneg (hv_nn ω) hδ_pos.le
    refine ⟨k, hFω, (le_div_iff₀ hδ_pos).mp (Nat.floor_le hnn), ?_⟩
    have := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (v ω / δ))
    exact_mod_cast this
  have hpiece (k : ℕ) :
      ‖(∫ ω in A k, fL ω ∂P) - ∫ ω in A k, fR ω ∂P‖ ≤
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) * P.real (A k) := by
    let Zk (ω : Ω) : ℝ := (A k).indicator (fun _ ↦ (1 : ℝ)) ω
    have hZk_sm : StronglyMeasurable[ℋ 0] Zk :=
      (stronglyMeasurable_const (b := (1 : ℝ))).indicator (hA_m0 k)
    let Hk (s : ℝ≥0) (ω : Ω) : ℝ := Zk ω * H_u s ω
    have hHk_loc : LocallyBrownianIntegrable ℋ P Hk :=
      hHu_loc.mul_of_stronglyMeasurable_zero hZk_sm
    have hMk_ae : hB.localItoIntegral Hk T =ᵐ[P] fun ω ↦ Zk ω * M_u ω :=
      (hB.localItoIntegral_mul_of_stronglyMeasurable_zero hc hHu_loc hZk_sm).ae_eq_eval T
    have hQk_ae : itoQuadVar Hk T =ᵐ[P] fun ω ↦ Zk ω * v ω := by
      filter_upwards [hQu_eq] with ω hQω
      rw [itoQuadVar_apply, show (fun s ↦ (Hk s ω) ^ 2) = fun s ↦ Zk ω ^ 2 * (H_u s ω) ^ 2 by
          ext s; dsimp only [Hk]; ring,
        integral_const_mul, ← itoQuadVar_apply, hQω]
      by_cases hω : ω ∈ A k <;> simp [Zk, hω]
    have hQk_le : ∀ᵐ ω ∂P, itoQuadVar Hk T ω ≤ ((k : ℝ) + 1) * δ := by
      filter_upwards [hQk_ae] with ω hQω
      rw [hQω]
      by_cases hω : ω ∈ A k
      · rw [show Zk ω = 1 from Set.indicator_of_mem hω _, one_mul]
        exact hω.2.2.le
      · rw [show Zk ω = 0 from Set.indicator_of_notMem hω _, zero_mul]
        positivity
    have hmart := (isFilteredIndepPreBrownian_unit_tr hB)
      |>.integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one
      (fun _ ↦ hc) (fun _ : Unit ↦ hHk_loc) T (M := ((k : ℝ) + 1) * δ)
      (hQk_le.mono fun ω hω ↦ by simpa only [multiItoQuadVar_apply, Fintype.sum_unique] using hω) 1
    let g_mart (ω : Ω) : ℂ := Complex.exp
      (Complex.I * ((1 : ℝ) : ℂ) * (hB.localItoIntegral Hk T ω : ℂ) +
        (((1 : ℝ) : ℂ) ^ 2 / 2) * (itoQuadVar Hk T ω : ℂ))
    have hgm_int : Integrable g_mart P := by
      simpa only [g_mart, multiLocalItoIntegral_apply, multiItoQuadVar_apply,
        Fintype.sum_unique] using hmart.1
    have hgm_val : ∫ ω, g_mart ω ∂P = 1 := by
      simpa only [g_mart, multiLocalItoIntegral_apply, multiItoQuadVar_apply,
        Fintype.sum_unique] using hmart.2
    have hsplit : (∫ ω in A k, g_mart ω ∂P) + ∫ ω in (A k)ᶜ, g_mart ω ∂P = 1 := by
      have hi := integral_add_compl (hA_m k) hgm_int
      rwa [hgm_val] at hi
    have hcompl : ∫ ω in (A k)ᶜ, g_mart ω ∂P = (P.real (A k)ᶜ : ℂ) := by
      have hae_1 : ∀ᵐ ω ∂P.restrict (A k)ᶜ, g_mart ω = 1 := by
        filter_upwards [ae_restrict_mem (hA_m k).compl,
          ae_restrict_of_ae hMk_ae, ae_restrict_of_ae hQk_ae] with ω hωc hMω hQω
        dsimp only [g_mart]
        rw [hMω, hQω, show Zk ω = 0 from Set.indicator_of_notMem hωc _]
        simp
      rw [integral_congr_ae hae_1, setIntegral_const, Complex.real_smul, mul_one]
    have hAk_real : 1 - (P.real (A k)ᶜ : ℂ) = (P.real (A k) : ℂ) := by
      have hp := probReal_compl_eq_one_sub (μ := P) (hA_m k)
      push_cast [hp]; ring
    have hAk_int : ∫ ω in A k, Complex.exp
        (Complex.I * (inner ℝ (X ω) u : ℂ) + ((v ω : ℂ) / 2)) ∂P = (P.real (A k) : ℂ) := by
      have hsub : ∫ ω in A k, g_mart ω ∂P = (P.real (A k) : ℂ) := by
        rw [hcompl] at hsplit
        rw [← hAk_real]
        exact eq_sub_of_add_eq hsplit
      rw [← hsub]
      refine setIntegral_congr_ae (hA_m k) ?_
      filter_upwards [hMk_ae, hQk_ae, hMu_eq] with ω hMω hQω hXω hω
      dsimp only [g_mart]
      rw [hMω, hQω, show Zk ω = 1 from Set.indicator_of_mem hω _, one_mul, one_mul, hXω]
      simp [div_eq_mul_inv, mul_comm]
    let c_k : ℂ := Complex.exp (-(((k : ℝ) * δ : ℝ) : ℂ) / 2)
    let fLs (ω : Ω) : ℂ := fL ω * Complex.exp (((v ω - (k : ℝ) * δ : ℝ) : ℂ) / 2)
    let fC (_ : Ω) : ℂ := c_k
    have hmul_k : ∫ ω in A k, fLs ω ∂P = ∫ ω in A k, fC ω ∂P := by
      have h1 : ∫ ω in A k, fLs ω ∂P =
          c_k * ∫ ω in A k, Complex.exp
            (Complex.I * (inner ℝ (X ω) u : ℂ) + ((v ω : ℂ) / 2)) ∂P := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (hA_m k) fun ω _ ↦ ?_
        dsimp only [fLs, fL, c_k]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [h1, hAk_int, setIntegral_const, Complex.real_smul, Measure.real_def]
      ring
    have hfLs_int : IntegrableOn fLs (A k) P := by
      refine Integrable.of_bound (μ := P.restrict (A k)) ?_ (Real.exp (δ / 2)) ?_
      · exact (hfL_int.aestronglyMeasurable.restrict.mul
          ((Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              (hv_amb.sub_const _)).div_const 2)).aestronglyMeasurable.restrict))
      · filter_upwards [ae_restrict_mem (hA_m k)] with ω hω
        dsimp only [fLs, fL]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp,
          show (((v ω - (k : ℝ) * δ : ℝ) : ℂ) / 2).re = (v ω - (k : ℝ) * δ) / 2 by norm_cast]
        exact Real.exp_le_exp.mpr (by linarith [hω.2.2])
    have hfC_int : IntegrableOn fC (A k) P := integrableOn_const (measure_ne_top P _)
    have hnorm1 : ‖(∫ ω in A k, fL ω ∂P) - ∫ ω in A k, fLs ω ∂P‖ ≤
        (Real.exp (δ / 2) - 1) * P.real (A k) := by
      rw [← integral_sub hfL_int.integrableOn hfLs_int]
      refine (norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top P (A k))
        (C := Real.exp (δ / 2) - 1) ?_).trans_eq (by rw [mul_comm])
      filter_upwards [ae_restrict_mem (hA_m k)] with ω hω
      have hsub_eq : fL ω - fLs ω =
          fL ω * (1 - Complex.exp (((v ω - (k : ℝ) * δ : ℝ) : ℂ) / 2)) := by
        dsimp only [fLs]; ring
      rw [hsub_eq, norm_mul, show ‖fL ω‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul,
        show ((v ω - (k : ℝ) * δ : ℝ) : ℂ) / 2 = (((v ω - (k : ℝ) * δ) / 2 : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have hge1 : 1 ≤ Real.exp ((v ω - (k : ℝ) * δ) / 2) :=
        Real.one_le_exp (by linarith [hω.2.1])
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge1)]
      exact sub_le_sub_right (Real.exp_le_exp.mpr (by linarith [hω.2.2])) 1
    have hnorm2 : ‖(∫ ω in A k, fC ω ∂P) - ∫ ω in A k, fR ω ∂P‖ ≤
        (1 - Real.exp (-(δ / 2))) * P.real (A k) := by
      rw [← integral_sub hfC_int hfR_int.integrableOn]
      refine (norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top P (A k))
        (C := 1 - Real.exp (-(δ / 2))) ?_).trans_eq (by rw [mul_comm])
      filter_upwards [ae_restrict_mem (hA_m k)] with ω hω
      dsimp only [fC, c_k, fR]
      rw [show -(((k : ℝ) * δ : ℝ) : ℂ) / 2 = (((-( (k : ℝ) * δ / 2) : ℝ) : ℂ)) by push_cast; ring,
        show -((v ω : ℂ) / 2) = (((-(v ω / 2) : ℝ) : ℂ)) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have hle : Real.exp (-(v ω / 2)) ≤ Real.exp (-((k : ℝ) * δ / 2)) :=
        Real.exp_le_exp.mpr (by linarith [hω.2.1])
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have hfac : Real.exp (-((k : ℝ) * δ / 2)) - Real.exp (-(v ω / 2)) =
          Real.exp (-((k : ℝ) * δ / 2)) * (1 - Real.exp (-((v ω - (k : ℝ) * δ) / 2))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [hfac]
      have h1 : Real.exp (-((k : ℝ) * δ / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have h2 : 1 - Real.exp (-((v ω - (k : ℝ) * δ) / 2)) ≤ 1 - Real.exp (-(δ / 2)) :=
        sub_le_sub_left (Real.exp_le_exp.mpr (by linarith [hω.2.2])) 1
      have h3 : 0 ≤ 1 - Real.exp (-((v ω - (k : ℝ) * δ) / 2)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by linarith [hω.2.1])))
      calc Real.exp (-((k : ℝ) * δ / 2)) * (1 - Real.exp (-((v ω - (k : ℝ) * δ) / 2)))
          ≤ 1 * (1 - Real.exp (-((v ω - (k : ℝ) * δ) / 2))) := mul_le_mul_of_nonneg_right h1 h3
        _ ≤ 1 - Real.exp (-(δ / 2)) := by linarith
    have htri : ‖(∫ ω in A k, fL ω ∂P) - ∫ ω in A k, fR ω ∂P‖ ≤
        (Real.exp (δ / 2) - 1) * P.real (A k) +
          (1 - Real.exp (-(δ / 2))) * P.real (A k) := by
      calc ‖(∫ ω in A k, fL ω ∂P) - ∫ ω in A k, fR ω ∂P‖
          = ‖((∫ ω in A k, fL ω ∂P) - ∫ ω in A k, fLs ω ∂P) +
              ((∫ ω in A k, fC ω ∂P) - ∫ ω in A k, fR ω ∂P)‖ := by
            rw [hmul_k]; ring_nf
        _ ≤ ‖(∫ ω in A k, fL ω ∂P) - ∫ ω in A k, fLs ω ∂P‖ +
              ‖(∫ ω in A k, fC ω ∂P) - ∫ ω in A k, fR ω ∂P‖ := norm_add_le _ _
        _ ≤ _ := add_le_add hnorm1 hnorm2
    refine htri.trans_eq ?_
    ring
  have hsumL := hasSum_integral_iUnion hA_m hA_disj
    (hfL_int.integrableOn.mono_set (by rw [hA_union]))
  have hsumR := hasSum_integral_iUnion hA_m hA_disj
    (hfR_int.integrableOn.mono_set (by rw [hA_union]))
  rw [hA_union] at hsumL hsumR
  have hsum_sub : HasSum (fun k ↦ (∫ ω in A k, fL ω ∂P) - ∫ ω in A k, fR ω ∂P)
      ((∫ ω in F, fL ω ∂P) - ∫ ω in F, fR ω ∂P) := hsumL.sub hsumR
  have hsum_P : HasSum (fun k ↦ P.real (A k)) (P.real F) := by
    have hmeas : P F = ∑' k : ℕ, P (A k) := by rw [← hA_union, measure_iUnion hA_disj hA_m]
    have hsum_enn : HasSum (fun k : ℕ ↦ P (A k)) (P F) :=
      hmeas ▸ CompleteLattice.summable.hasSum
    have h_toReal := (ENNReal.tendsto_toReal (measure_ne_top P F)).comp hsum_enn.tendsto_sum_nat
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ measureReal_nonneg) (P.real F)).mpr
      (h_toReal.congr fun N ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_sum fun k _ ↦ measure_ne_top P (A k)]
    rfl
  have hle_sum (N : ℕ) :
      ‖∑ k ∈ Finset.range N, ((∫ ω in A k, fL ω ∂P) - ∫ ω in A k, fR ω ∂P)‖ ≤
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) * ∑ k ∈ Finset.range N, P.real (A k) := by
    calc ‖∑ k ∈ Finset.range N, ((∫ ω in A k, fL ω ∂P) - ∫ ω in A k, fR ω ∂P)‖
        ≤ ∑ k ∈ Finset.range N, ‖(∫ ω in A k, fL ω ∂P) - ∫ ω in A k, fR ω ∂P‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (Real.exp (δ / 2) - Real.exp (-(δ / 2))) * P.real (A k) :=
          Finset.sum_le_sum fun k _ ↦ hpiece k
      _ = (Real.exp (δ / 2) - Real.exp (-(δ / 2))) * ∑ k ∈ Finset.range N, P.real (A k) := by
          rw [← Finset.mul_sum]
  have hdist_le : dist (∫ ω in F, fL ω ∂P) (∫ ω in F, fR ω ∂P) ≤
      (Real.exp (δ / 2) - Real.exp (-(δ / 2))) * P.real F := by
    rw [dist_eq_norm]
    exact le_of_tendsto_of_tendsto hsum_sub.tendsto_sum_nat.norm
      (hsum_P.tendsto_sum_nat.const_mul _) (.of_forall hle_sum)
  refine hdist_le.trans ((mul_le_of_le_one_right
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) measureReal_le_one).trans hδ_lt.le)

/-- **Conditional multivariate Gaussian law for Brownian local integrals with
`ℋ 0`-measurable covariation**: for every `mG ≤ ℋ 0` and `F ∈ mG` with `P F ≠ 0`,
`(P[|F]).map (fun ω ↦ WithLp.toLp 2 fun i ↦ hB.localItoIntegral (H i) T ω)` equals
`(P[|F]).bind (fun ω ↦ multivariateGaussian 0 (S ω))`. -/
theorem map_cond_vec_localItoIntegral_eq_bind_multivariateGaussian
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mG : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℋ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℋ P (H i))
    (T : ℝ≥0) (hmG : mG ≤ ℋ 0) {S : Ω → Matrix ι ι ℝ}
    (hS_m : Measurable[mG] S) (hS_psd : ∀ ω, (S ω).PosSemidef)
    (hQ : ∀ i j : ι, (fun ω ↦ itoCovariation (H i) (H j) T ω) =ᵐ[P] fun ω ↦ S ω i j)
    {F : Set Ω} (hF : MeasurableSet[mG] F) (hFP : P F ≠ 0) :
    (P[|F]).map (fun ω ↦ WithLp.toLp 2 fun i ↦ hB.localItoIntegral (H i) T ω) =
      (P[|F]).bind (fun ω ↦ multivariateGaussian 0 (S ω)) := by
  let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
  let X (ω : Ω) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ hB.localItoIntegral (H i) T ω
  have hX_meas : Measurable X :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦
      (((hB.isStronglyPredictable_localItoIntegral (H i)).stronglyAdapted T).mono
        (ℋ.le T)).measurable)
  have hS_m0 : Measurable[ℋ 0] S := hS_m.mono hmG le_rfl
  have hS_amb : Measurable S := hS_m0.mono (ℋ.le 0) le_rfl
  let κ : Ω → Measure (EuclideanSpace ℝ ι) := fun ω ↦ multivariateGaussian 0 (S ω)
  have hκ_meas : Measurable κ :=
    measurable_multivariateGaussian.comp (measurable_const.prodMk hS_amb)
  let _ : IsProbabilityMeasure ((P[|F]).bind κ) :=
    isProbabilityMeasure_bind hκ_meas.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hcont : Continuous (fun y : EuclideanSpace ℝ ι ↦
      Complex.exp ((inner ℝ y u : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  have hF_amb : MeasurableSet F := ℋ.le 0 _ (hmG _ hF)
  have hL : charFun ((P[|F]).map X) u =
      ((P.real F : ℂ)⁻¹) * ∫ ω in F, Complex.exp ((inner ℝ (X ω) u : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply, integral_map (hX_meas.aemeasurable (μ := P[|F]))
      hcont.aestronglyMeasurable]
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, Complex.real_smul,
      Complex.ofReal_inv]
  have hR : charFun ((P[|F]).bind κ) u =
      ((P.real F : ℂ)⁻¹) *
        ∫ ω in F, Complex.exp (-((u.ofLp ⬝ᵥ (S ω).mulVec u.ofLp : ℝ) : ℂ) / 2) ∂P := by
    have hint : Integrable (fun y : EuclideanSpace ℝ ι ↦
        Complex.exp ((inner ℝ y u : ℂ) * Complex.I)) ((P[|F]).bind κ) :=
      Integrable.of_bound hcont.aestronglyMeasurable 1
        (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    rw [charFun_apply, Measure.integral_bind hκ_meas.aemeasurable hint]
    have hinner (ω : Ω) : (∫ y : EuclideanSpace ℝ ι,
        Complex.exp ((inner ℝ y u : ℂ) * Complex.I) ∂κ ω) =
        Complex.exp (-((u.ofLp ⬝ᵥ (S ω).mulVec u.ofLp : ℝ) : ℂ) / 2) := by
      rw [← charFun_apply, charFun_multivariateGaussian (hS_psd ω) u]
      simp [neg_div]
    simp_rw [hinner]
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, Complex.real_smul,
      Complex.ofReal_inv]
  rw [hL, hR, integral_indicator_cexp_vec_localItoIntegral_eq_multivariateGaussian hB hc hH T
    hS_m0 hS_psd hQ (hmG _ hF) u]

/-- **Unconditional multivariate Gaussian mixture law for Brownian local integrals with
`ℋ 0`-measurable covariation**. -/
theorem map_vec_localItoIntegral_eq_bind_multivariateGaussian
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℋ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℋ P (H i))
    (T : ℝ≥0) {S : Ω → Matrix ι ι ℝ}
    (hS_m : Measurable[ℋ 0] S) (hS_psd : ∀ ω, (S ω).PosSemidef)
    (hQ : ∀ i j : ι, (fun ω ↦ itoCovariation (H i) (H j) T ω) =ᵐ[P] fun ω ↦ S ω i j) :
    P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ hB.localItoIntegral (H i) T ω) =
      P.bind (fun ω ↦ multivariateGaussian 0 (S ω)) := by
  have h := map_cond_vec_localItoIntegral_eq_bind_multivariateGaussian hB hc hH T
    (le_rfl : ℋ 0 ≤ ℋ 0) hS_m hS_psd hQ MeasurableSet.univ (by simp)
  simpa only [cond_univ] using h

end ConditionalGaussianLaw

end ProbabilityTheory

/-! ### 4. Non-vacuity witness on product Wiener space -/

namespace ProbabilityTheory

section Witness

private lemma isPreBrownianReal_comp_measurePreserving {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω → Ω'} (hf : MeasurePreserving f P P') {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsPreBrownianReal W P') :
    IsPreBrownianReal (fun t ω ↦ W t (f ω)) P where
  hasLaw I := (hW.hasLaw I).comp hf.hasLaw

/-- **Non-vacuity witness for enlarged conditional multivariate Gaussian law and stable transfer**:
on the product Wiener space `((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)),
stdWienerInfinitePi ⊗ stdWienerInfinitePi)` carrying independent Brownian motions `W` and `B`,
enlarging the filtration of `B` by `ℱ^W_1` produces a genuinely random `ℱ^W_1`-measurable
covariation matrix `S ω = !![1, W 1 ω; W 1 ω, (W 1 ω)^2]` with `S ω₀ ≠ S ω₁` whose vector
local integral wrt `B` has conditional law `multivariateGaussian 0 (S ω)` given `ℱ^W_1` and is
`ℱ^W_1`-stably convergent as a constant sequence. -/
theorem exists_vec_localItoIntegral_enlarged_gaussian_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ ℋ : Filtration ℝ≥0 mΩ) (W B : ℝ≥0 → Ω → ℝ)
      (_ : IsFilteredPreBrownianReal ℱ W P) (hB : IsFilteredPreBrownianReal ℋ B P)
      (H : Fin 2 → ℝ≥0 → Ω → ℝ) (S : Ω → Matrix (Fin 2) (Fin 2) ℝ) (ω₀ ω₁ : Ω),
      Nontrivial Ω ∧ S ω₀ ≠ S ω₁ ∧
      P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ hB.localItoIntegral (H i) 1 ω) =
        P.bind (fun ω ↦ multivariateGaussian 0 (S ω)) ∧
      TendstoStably (fun (_ : ℕ) ω ↦ WithLp.toLp 2 fun i ↦ hB.localItoIntegral (H i) 1 ω)
        atTop (fun ω ↦ WithLp.toLp 2 fun i ↦ hB.localItoIntegral (H i) 1 ω) (ℱ 1) P := by
  let Ω₀ := ℕ → C(unitInterval, ℝ)
  let Ω := Ω₀ × Ω₀
  let mΩ : MeasurableSpace Ω := inferInstance
  let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let P : Measure Ω := P₀.prod P₀
  let W (t : ℝ≥0) (ω : Ω) : ℝ := gluedWienerProcess t ω.1
  let B (t : ℝ≥0) (ω : Ω) : ℝ := gluedWienerProcess t ω.2
  have hmW : ∀ t, StronglyMeasurable (W t) :=
    fun t ↦ ((measurable_gluedWienerProcess t).comp measurable_fst).stronglyMeasurable
  have hmB : ∀ t, StronglyMeasurable (B t) :=
    fun t ↦ ((measurable_gluedWienerProcess t).comp measurable_snd).stronglyMeasurable
  let ℱ := Filtration.natural W hmW
  let ℋ₀ := Filtration.natural B hmB
  have hW_pre : IsPreBrownianReal W P :=
    isPreBrownianReal_comp_measurePreserving measurePreserving_fst
      isPreBrownianReal_gluedWienerProcess
  have hB_pre : IsPreBrownianReal B P :=
    isPreBrownianReal_comp_measurePreserving measurePreserving_snd
      isPreBrownianReal_gluedWienerProcess
  have hW : IsFilteredPreBrownianReal ℱ W P := hW_pre.isFilteredPreBrownianReal_natural hmW
  have hB₀ : IsFilteredPreBrownianReal ℋ₀ B P := hB_pre.isFilteredPreBrownianReal_natural hmB
  have hind_fst_snd : IndepFun (Prod.fst : Ω → Ω₀) Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [P, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
  let ℱ_fst : Filtration ℝ≥0 mΩ :=
    ⟨fun _ ↦ MeasurableSpace.comap Prod.fst inferInstance, fun _ _ _ ↦ le_rfl,
      fun _ ↦ measurable_fst.comap_le⟩
  let ℋ_snd : Filtration ℝ≥0 mΩ :=
    ⟨fun _ ↦ MeasurableSpace.comap Prod.snd inferInstance, fun _ _ _ ↦ le_rfl,
      fun _ ↦ measurable_snd.comap_le⟩
  have hℱ_le : ℱ 1 ≤ MeasurableSpace.comap Prod.fst inferInstance :=
    (Filtration.natural_le_iff W hmW ℱ_fst).mpr
      (fun t ↦ (measurable_gluedWienerProcess t).comp
        (measurable_iff_comap_le.mpr le_rfl)) 1
  have hℋ₀_le : ⨆ t, ℋ₀ t ≤ MeasurableSpace.comap Prod.snd inferInstance :=
    iSup_le fun t ↦ (Filtration.natural_le_iff B hmB ℋ_snd).mpr
      (fun s ↦ (measurable_gluedWienerProcess s).comp
        (measurable_iff_comap_le.mpr le_rfl)) t
  have hInd : Indep (⨆ t, ℋ₀ t) (ℱ 1) P :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left hind_fst_snd.symm hℋ₀_le) hℱ_le
  let ℋ : Filtration ℝ≥0 mΩ :=
    ⟨fun t ↦ ℋ₀ t ⊔ ℱ 1, fun _ _ hst ↦ sup_le_sup_right (ℋ₀.mono hst) _,
      fun t ↦ sup_le (ℋ₀.le t) (ℱ.le 1)⟩
  have hB : IsFilteredPreBrownianReal ℋ B P := hB₀.enlarge_sup_left (ℱ.le 1) hInd
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) :=
    .of_forall fun ω ↦ continuous_gluedWienerProcess ω.2
  let H : Fin 2 → ℝ≥0 → Ω → ℝ := fun i _ ω ↦ if i = 0 then 1 else W 1 ω
  let S (ω : Ω) : Matrix (Fin 2) (Fin 2) ℝ := !![1, W 1 ω; W 1 ω, (W 1 ω) ^ 2]
  have hW1_sm0 : StronglyMeasurable[ℋ 0] (W 1) :=
    (Filtration.stronglyAdapted_natural hmW 1).mono le_sup_right
  have hH_loc (i : Fin 2) : LocallyBrownianIntegrable ℋ P (H i) := by
    fin_cases i
    · simpa [H] using
        (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ (1 : ℝ))).mpr
          stronglyMeasurable_const
    · simpa [H] using (locallyBrownianIntegrable_const_iff (P := P) (ξ := W 1)).mpr hW1_sm0
  have hS_m : Measurable[ℋ 0] S := measurable_matrix_of_eval fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [S]
    · exact measurable_const
    · exact hW1_sm0.measurable
    · exact hW1_sm0.measurable
    · exact hW1_sm0.measurable.pow_const 2
  have hS_psd : ∀ ω, (S ω).PosSemidef := fun ω ↦ by
    rw [show S ω = Matrix.vecMulVec ![1, W 1 ω] (star ![1, W 1 ω]) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.vecMulVec_apply, sq]]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hQ : ∀ i j : Fin 2,
      (fun ω ↦ itoCovariation (H i) (H j) 1 ω) =ᵐ[P] fun ω ↦ S ω i j := fun i j ↦
    .of_forall fun ω ↦ by
      dsimp only
      fin_cases i <;> fin_cases j <;> dsimp only [H, S] <;>
        rw [itoCovariation_apply, setIntegral_const, smul_eq_mul, Measure.real_def,
          nnvolume_Ioc] <;> simp [sq]
  have hmap := map_vec_localItoIntegral_eq_bind_multivariateGaussian hB hcB hH_loc 1
    hS_m hS_psd hQ
  have hX_meas : Measurable (fun ω ↦ WithLp.toLp 2 fun i ↦ hB.localItoIntegral (H i) 1 ω) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦
      (((hB.isStronglyPredictable_localItoIntegral (H i)).stronglyAdapted 1).mono
        (ℋ.le 1)).measurable)
  have hst : TendstoStably (fun (_ : ℕ) ω ↦ WithLp.toLp 2 fun i ↦ hB.localItoIntegral (H i) 1 ω)
      atTop (fun ω ↦ WithLp.toLp 2 fun i ↦ hB.localItoIntegral (H i) 1 ω) (ℱ 1) P :=
    tendstoStably_iff.mpr ⟨ℱ.le 1, fun _ ↦ hX_meas.aemeasurable, hX_meas.aemeasurable,
      fun _ _ _ ↦ tendsto_const_nhds⟩
  let γ₁ : C(unitInterval, ℝ) := ⟨fun u : unitInterval ↦ (u : ℝ), continuous_subtypeVal⟩
  let ω₀ : Ω := (0, 0)
  let ω₁ : Ω := (fun _ : ℕ ↦ γ₁, 0)
  have hW0 : W 1 ω₀ = 0 := by
    dsimp only [W, ω₀]
    rw [show (1 : ℝ≥0) = ((1 : ℕ) : ℝ≥0) by norm_num, gluedWienerProcess_natCast]
    have h0 : (0 : Ω₀) 0 = (0 : C(unitInterval, ℝ)) := rfl
    simp [h0]
  have hW1 : W 1 ω₁ = 1 := by simp [W, ω₁, γ₁, gluedWienerProcess_const_coe]
  have hS_ne : S ω₀ ≠ S ω₁ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [S, hW0, hW1] at h01
  have hΩ_nt : Nontrivial Ω := ⟨⟨ω₀, ω₁, fun h ↦ hS_ne (congrArg S h)⟩⟩
  exact ⟨Ω, mΩ, P, inferInstance, ℱ, ℋ, W, B, hW, hB, H, S, ω₀, ω₁, hΩ_nt, hS_ne, hmap, hst⟩

end Witness

end ProbabilityTheory

end
end
