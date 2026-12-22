module

public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.Basic
public import PaperLib.Probability.StochasticCalculus.StochasticExponential
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker

import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Multi-Dimensional Quadratic Variation and Novikov Criterion

This module develops the multi-dimensional accumulated quadratic variation API `multiQuadVar` and
establishes the multi-dimensional Novikov criterion on canonical product Wiener space
`MultiWienerSpace κ` (`[Fintype κ]`), extending the multi-dimensional Girsanov martingale and
drift-transformation theorems to all Novikov-integrable drifts:

1. **Multi-dimensional quadratic variation and horizon restriction API**:
   `ProbabilityTheory.multiQuadVar_def`, `ProbabilityTheory.multiQuadVar_nonneg`,
   `ProbabilityTheory.multiQuadVar_zero_time`, `ProbabilityTheory.multiQuadVar_zero`,
   `ProbabilityTheory.multiQuadVar_const_mul`, `ProbabilityTheory.itoQuadVar_le_multiQuadVar`,
   `ProbabilityTheory.isStronglyPredictable_multiQuadVar`,
   `ProbabilityTheory.ae_monotone_multiQuadVar`,
   `ProbabilityTheory.horizonRestrict`,
   `ProbabilityTheory.brownianIntegrable_horizonRestrict_of_integrable`,
   `ProbabilityTheory.tendsto_eLpNorm_clamp_horizonRestrict`,
   `ProbabilityTheory.localItoIntegral_min_ae_eq_itoIntegral_horizonRestrict`.
2. **Multi-dimensional Novikov criterion and Girsanov drift theorem**:
   `ProbabilityTheory.isProbabilityMeasure_multiGirsanovMeasure_of_itoQuadVar_le`,
   `ProbabilityTheory.integral_multiStochasticExp_smul_eq_one_of_novikov`,
   `ProbabilityTheory.integral_multiStochasticExp_eq_one_of_novikov`,
   `ProbabilityTheory.isProbabilityMeasure_multiGirsanovMeasure_of_novikov`,
   `ProbabilityTheory.setIntegral_jointLevyComplexExp_mul_min_of_novikov`,
   `ProbabilityTheory.martingale_multiStochasticExp_min_of_novikov`,
   `ProbabilityTheory.martingale_jointLevyComplexExp_multiGirsanovDrift_of_novikov`,
   `ProbabilityTheory.isFilteredPreBrownianReal_multiGirsanovDrift_of_novikov`.

## Main declarations

* `ProbabilityTheory.multiQuadVar_def`, `ProbabilityTheory.multiQuadVar_nonneg`,
  `ProbabilityTheory.multiQuadVar_zero_time`, `ProbabilityTheory.multiQuadVar_zero`,
  `ProbabilityTheory.multiQuadVar_const_mul`, `ProbabilityTheory.itoQuadVar_le_multiQuadVar`,
  `ProbabilityTheory.isStronglyPredictable_multiQuadVar`,
  `ProbabilityTheory.ae_monotone_multiQuadVar`,
  `ProbabilityTheory.horizonRestrict`,
  `ProbabilityTheory.brownianIntegrable_horizonRestrict_of_integrable`,
  `ProbabilityTheory.tendsto_eLpNorm_clamp_horizonRestrict`,
  `ProbabilityTheory.localItoIntegral_min_ae_eq_itoIntegral_horizonRestrict`.
* `ProbabilityTheory.isProbabilityMeasure_multiGirsanovMeasure_of_itoQuadVar_le`,
  `ProbabilityTheory.integral_multiStochasticExp_smul_eq_one_of_novikov`,
  `ProbabilityTheory.integral_multiStochasticExp_eq_one_of_novikov`,
  `ProbabilityTheory.isProbabilityMeasure_multiGirsanovMeasure_of_novikov`,
  `ProbabilityTheory.setIntegral_jointLevyComplexExp_mul_min_of_novikov`,
  `ProbabilityTheory.martingale_multiStochasticExp_min_of_novikov`,
  `ProbabilityTheory.martingale_jointLevyComplexExp_multiGirsanovDrift_of_novikov`,
  `ProbabilityTheory.isFilteredPreBrownianReal_multiGirsanovDrift_of_novikov`.

## References

* Bo Yuan, Qinsheng Zhang, Yongxin Chen, *An optimal control approach to particle filtering on
  Lie groups*, arXiv:2212.02324 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset InformationTheory MeasureTheory ProbabilityTheory
  Set Topology TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Multi-Dimensional Quadratic Variation API -/

section MultiQuadVarAPI

variable {κ : Type*} [Fintype κ]

/-- Definitional unfolding lemma for `ProbabilityTheory.multiQuadVar`. -/
theorem multiQuadVar_def (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) :
    multiQuadVar H = fun t ω ↦ ∑ k : κ, itoQuadVar (H k) t ω := rfl

/-- Every value of `multiQuadVar H` is nonnegative. -/
theorem multiQuadVar_nonneg (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : 0 ≤ multiQuadVar H t ω :=
  Finset.sum_nonneg fun k _ ↦ itoQuadVar_nonneg (H k) t ω

/-- `multiQuadVar H` vanishes identically at time `0`. -/
@[simp]
theorem multiQuadVar_zero_time (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (ω : MultiWienerSpace κ) : multiQuadVar H 0 ω = 0 := by
  simp [multiQuadVar_apply]

/-- The total quadratic variation of the zero drift family vanishes identically. -/
@[simp]
theorem multiQuadVar_zero (T : ℝ≥0) (ω : MultiWienerSpace κ) :
    multiQuadVar (0 : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) T ω = 0 := by
  simp [multiQuadVar_apply]

/-- Scaling every coordinate drift by `r` scales `multiQuadVar` by `r ^ 2`. -/
@[simp]
theorem multiQuadVar_const_mul (r : ℝ) (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (T : ℝ≥0) (ω : MultiWienerSpace κ) :
    multiQuadVar (fun k s ω' ↦ r * H k s ω') T ω = r ^ 2 * multiQuadVar H T ω := by
  simp [multiQuadVar_apply, mul_pow, integral_const_mul, Finset.mul_sum]

/-- Each coordinate quadratic variation `itoQuadVar (H k) t ω` is bounded above by
`multiQuadVar H t ω`. -/
theorem itoQuadVar_le_multiQuadVar (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (k : κ) (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    itoQuadVar (H k) t ω ≤ multiQuadVar H t ω := by
  rw [multiQuadVar_apply]
  exact Finset.single_le_sum (fun j _ ↦ itoQuadVar_nonneg (H j) t ω) (Finset.mem_univ k)

/-- `multiQuadVar H` is strongly `multiWienerFiltration κ`-predictable whenever every coordinate
`H k` is strongly predictable. -/
theorem isStronglyPredictable_multiQuadVar {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k)) :
    IsStronglyPredictable (multiWienerFiltration κ) (multiQuadVar H) := by
  rw [multiQuadVar_def]
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ isStronglyPredictable_itoQuadVar (hH k)

/-- Almost every sample path of `multiQuadVar H` under `multiWienerMeasure κ` is monotone
nondecreasing on `ℝ≥0` when every `H k` is `LocallyBrownianIntegrable`. -/
theorem ae_monotone_multiQuadVar {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k)) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), Monotone (fun t ↦ multiQuadVar H t ω) := by
  have hall : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ k : κ, Monotone (fun t ↦ itoQuadVar (H k) t ω) :=
    ae_all_iff.mpr fun k ↦ ae_monotone_itoQuadVar (hH k)
  filter_upwards [hall] with ω hω s t hst
  simp only [multiQuadVar_apply]
  exact Finset.sum_le_sum fun k _ ↦ hω k hst

end MultiQuadVarAPI

/-! ### Section 2: Multi-Dimensional Novikov Criterion and Extended Girsanov Theorem -/

section MultiNovikovAndGirsanov

private lemma prod_rpow_le_sum_rpow_card {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (hx : ∀ k, 0 ≤ x k) {r : ℝ} (hr : 0 ≤ r) :
    (∏ k : κ, x k) ^ r ≤ ∑ k : κ, (x k) ^ (r * (Fintype.card κ : ℝ)) := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image (Finset.univ : Finset κ) x Finset.univ_nonempty
  have hprod : ∏ k : κ, x k ≤ (x k₀) ^ (Fintype.card κ) := by
    classical
    have hS (S : Finset κ) : ∏ j ∈ S, x j ≤ (x k₀) ^ S.card := by
      induction S using Finset.induction with
      | empty => simp
      | @insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
        exact mul_le_mul (hk₀ j (Finset.mem_univ j)) ih
          (Finset.prod_nonneg fun i _ ↦ hx i) (hx k₀)
    simpa using hS Finset.univ
  calc (∏ k : κ, x k) ^ r
      ≤ ((x k₀) ^ (Fintype.card κ)) ^ r :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun k _ ↦ hx k) hprod hr
    _ = (x k₀) ^ (r * (Fintype.card κ : ℝ)) := by
        rw [← Real.rpow_natCast (x k₀), ← Real.rpow_mul (hx k₀), mul_comm]
    _ ≤ ∑ k : κ, (x k) ^ (r * (Fintype.card κ : ℝ)) :=
        Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg (hx k) _) (Finset.mem_univ k₀)

/-- Restrict a coordinate drift family `H` to `(0, T]`, setting it to `0` outside `(0, T]`. -/
def horizonRestrict {κ : Type*} (T : ℝ≥0)
    (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) : κ → ℝ≥0 → MultiWienerSpace κ → ℝ :=
  fun k s ω ↦ if s ∈ Set.Ioc 0 T then H k s ω else 0

private lemma isStronglyPredictable_horizonRestrict {κ : Type*} (T : ℝ≥0)
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k)) (k : κ) :
    IsStronglyPredictable (multiWienerFiltration κ) (horizonRestrict T H k) := by
  let indT : ℝ≥0 → MultiWienerSpace κ → ℝ :=
    simpleHolding (fun j ↦ if j = 0 then 0 else T) 1 (fun _ _ ↦ 1)
  have hindT_pred : IsStronglyPredictable (multiWienerFiltration κ) indT :=
    isStronglyPredictable_simpleHolding fun _ _ ↦ stronglyMeasurable_const
  have hindT_eq (r : ℝ≥0) (ω : MultiWienerSpace κ) :
      indT r ω = if r ∈ Set.Ioc 0 T then 1 else 0 := by
    dsimp only [indT]
    by_cases hr : r ∈ Set.Ioc 0 T
    · rw [ite_eq_left hr]
      have hτ : MonotoneOn (fun j : ℕ ↦ if j = 0 then 0 else T) (Set.Iic 1) := by
        intro i _ j _ hij; dsimp only; split_ifs <;> first | exact le_rfl | exact zero_le | omega
      exact simpleHolding_of_mem_Ioc hτ Nat.zero_lt_one (by simpa using hr) ω
    · rw [ite_eq_right hr, simpleHolding_def, Finset.sum_range_one]
      exact Set.indicator_of_notMem (by simpa using hr) _
  have heq : horizonRestrict T H k = fun r ω ↦ indT r ω * H k r ω := by
    ext r ω; simp [horizonRestrict, hindT_eq]
  rw [heq]
  exact hindT_pred.mul (hH k)

private lemma itoQuadVar_horizonRestrict_le {κ : Type*} (T u : ℝ≥0)
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ} (k : κ) (ω : MultiWienerSpace κ)
    (hsq : IntegrableOn (fun s ↦ (H k s ω) ^ 2) (Set.Ioc 0 T) nnvolume) :
    itoQuadVar (horizonRestrict T H k) u ω ≤ itoQuadVar (H k) T ω := by
  rw [itoQuadVar_apply, itoQuadVar_apply]
  have heq : (fun s : ℝ≥0 ↦ (horizonRestrict T H k s ω) ^ 2) =
      (Set.Ioc 0 T).indicator (fun s ↦ (H k s ω) ^ 2) := by
    ext s; dsimp only [horizonRestrict]; split_ifs with hs
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, sq, mul_zero]
  rw [heq, setIntegral_indicator measurableSet_Ioc]
  exact setIntegral_mono_set hsq (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun _ h ↦ h.2)

/-- Horizon restriction `horizonRestrict T H k` is globally `BrownianIntegrable` under any finite
measure `μ` whenever `multiQuadVar H T` is `μ`-integrable. -/
theorem brownianIntegrable_horizonRestrict_of_integrable {κ : Type*} [Fintype κ]
    {μ : Measure (MultiWienerSpace κ)} [IsFiniteMeasure μ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) μ (H k))
    {T : ℝ≥0} (hInt : Integrable (multiQuadVar H T) μ) (k : κ) :
    BrownianIntegrable (multiWienerFiltration κ) μ (horizonRestrict T H k) := by
  let ℱ := multiWienerFiltration κ
  have hpred := isStronglyPredictable_horizonRestrict T (fun j ↦ (hH j).isStronglyPredictable) k
  refine ⟨hpred, fun u ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have haesm := (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (μ := (nnvolume.restrict (Set.Ioc 0 u)).prod μ)
  refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  change (∫⁻ z, ‖(Function.uncurry (horizonRestrict T H k) ^ 2) z‖ₑ
    ∂(nnvolume.restrict (Set.Ioc 0 u)).prod μ) < ∞
  rw [lintegral_prod_symm _ (haesm.pow 2).eNorm]
  have hbound : ∫⁻ ω, ENNReal.ofReal (multiQuadVar H T ω) ∂μ < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (.of_forall fun ω ↦ multiQuadVar_nonneg H T ω)]
    exact ENNReal.ofReal_lt_top
  refine (lintegral_mono_ae ?_).trans_lt hbound
  filter_upwards [(hH k).ae_integrableOn_sq] with ω hsq
  have hcongr : (∫⁻ s in Set.Ioc 0 u,
      ‖(Function.uncurry (horizonRestrict T H k) ^ 2) (s, ω)‖ₑ ∂nnvolume) =
      ∫⁻ s in Set.Ioc 0 u, ENNReal.ofReal ((horizonRestrict T H k s ω) ^ 2) ∂nnvolume :=
    setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
  have hsq_u : IntegrableOn (fun s ↦ (horizonRestrict T H k s ω) ^ 2) (Set.Ioc 0 u) nnvolume :=
    (hsq u).mono' ((((hpred.pow 2).mono ℱ.predictable_le_prod).measurable.comp
      ((measurable_id (α := ℝ≥0)).prodMk (measurable_const (a := ω)))).aestronglyMeasurable)
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [Function.comp_apply, Function.uncurry, Pi.pow_apply, id_eq, horizonRestrict]
        split_ifs <;> simp [sq_nonneg])
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hsq_u (.of_forall fun _ ↦ sq_nonneg _),
    ← itoQuadVar_apply]
  exact ENNReal.ofReal_le_ofReal
    ((itoQuadVar_horizonRestrict_le T u k ω (hsq T)).trans (itoQuadVar_le_multiQuadVar H k T ω))

/-- `L²` convergence of symmetric truncations of `horizonRestrict T H k` on `(0, u]`. -/
theorem tendsto_eLpNorm_clamp_horizonRestrict {κ : Type*}
    {μ : Measure (MultiWienerSpace κ)} [IsFiniteMeasure μ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ} (T u : ℝ≥0) (k : κ)
    (hbi : BrownianIntegrable (multiWienerFiltration κ) μ (horizonRestrict T H k)) :
    let Hc : ℕ → ℝ≥0 → MultiWienerSpace κ → ℝ :=
      fun n s ω ↦ max (-(n : ℝ)) (min (n : ℝ) (horizonRestrict T H k s ω))
    Tendsto (fun n ↦ eLpNorm
      (Function.uncurry (Hc n) - Function.uncurry (horizonRestrict T H k)) 2
        ((timeMeasure u).prod μ)) atTop (𝓝 0) := by
  intro Hc
  let ℱ := multiWienerFiltration κ
  have hHc_pred (n : ℕ) : IsStronglyPredictable ℱ (Hc n) :=
    (measurable_const.sup
      (measurable_const.inf hbi.isStronglyPredictable.measurable)).stronglyMeasurable
  have hHc_abs (n : ℕ) (s : ℝ≥0) (ω : MultiWienerSpace κ) :
      |Hc n s ω| ≤ (n : ℝ) ∧ |Hc n s ω| ≤ |horizonRestrict T H k s ω| := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have ha0 := abs_nonneg (horizonRestrict T H k s ω)
    exact ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith) (neg_abs_le _)),
        max_le (by linarith) ((min_le_right _ _).trans (le_abs_self _))⟩⟩
  have hHc_bi (n : ℕ) : BrownianIntegrable ℱ μ (Hc n) :=
    brownianIntegrable_of_bound (hHc_pred n) fun s ω ↦ (hHc_abs n s ω).1
  let ν : Measure (ℝ≥0 × MultiWienerSpace κ) := (timeMeasure u).prod μ
  have hsq_lim : Tendsto
      (fun n ↦ ∫ p, (Hc n p.1 p.2 - horizonRestrict T H k p.1 p.2) ^ 2 ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero (ℝ≥0 × MultiWienerSpace κ) ℝ]
    refine tendsto_integral_of_dominated_convergence
      (fun p ↦ 4 * (horizonRestrict T H k p.1 p.2) ^ 2)
      (fun n ↦ (((hHc_bi n).memLp_timeMeasure u).sub
        (hbi.memLp_timeMeasure u)).aestronglyMeasurable.pow 2)
      ((hbi.memLp_timeMeasure u).integrable_sq.const_mul 4)
      (fun n ↦ .of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |Hc n p.1 p.2 - horizonRestrict T H k p.1 p.2| ≤
            2 * |horizonRestrict T H k p.1 p.2| := by
          linarith [abs_sub (Hc n p.1 p.2) (horizonRestrict T H k p.1 p.2),
            (hHc_abs n p.1 p.2).2]
        calc (Hc n p.1 p.2 - horizonRestrict T H k p.1 p.2) ^ 2
            = |Hc n p.1 p.2 - horizonRestrict T H k p.1 p.2| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * |horizonRestrict T H k p.1 p.2|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = 4 * (horizonRestrict T H k p.1 p.2) ^ 2 := by rw [mul_pow, sq_abs]; ring)
      (.of_forall fun p ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge |horizonRestrict T H k p.1 p.2|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hle := abs_le.mp (hN.trans (Nat.cast_le.mpr hn))
    have hEq : Hc n p.1 p.2 = horizonRestrict T H k p.1 p.2 := by
      dsimp only [Hc]; rw [min_eq_right hle.2, max_eq_right hle.1]
    simp [hEq]
  have hrew (n : ℕ) : eLpNorm
      (Function.uncurry (Hc n) - Function.uncurry (horizonRestrict T H k)) 2 ν =
      (ENNReal.ofReal (∫ p, (Hc n p.1 p.2 - horizonRestrict T H k p.1 p.2) ^ 2 ∂ν)) ^
        (1 / (2 : ℝ)) := by
    have hdiff := ((hHc_bi n).memLp_timeMeasure u).sub (hbi.memLp_timeMeasure u)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
      hdiff.aestronglyMeasurable, ENNReal.toReal_ofNat]
    congr 1
    change (∫⁻ x, ‖(Function.uncurry (Hc n) - Function.uncurry (horizonRestrict T H k)) x‖ₑ ^
        (2 : ℝ) ∂ν) =
      ENNReal.ofReal (∫ p, ((Function.uncurry (Hc n) -
        Function.uncurry (horizonRestrict T H k)) p) ^ 2 ∂ν)
    rw [ofReal_integral_eq_lintegral_ofReal hdiff.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ⟨s, ω⟩ ↦ ?_
    change ‖Hc n s ω - horizonRestrict T H k s ω‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((Hc n s ω - horizonRestrict T H k s ω) ^ 2)
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  change Tendsto (fun n ↦ eLpNorm
    (Function.uncurry (Hc n) - Function.uncurry (horizonRestrict T H k)) 2 ν) atTop (𝓝 0)
  simp_rw [hrew]
  simpa only [Function.comp_def,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp
      (ENNReal.ofReal_zero ▸ ((ENNReal.continuous_ofReal.tendsto 0).comp hsq_lim))

private lemma horizonRestrict_ae_eq_ite_le {κ : Type*}
    {μ : Measure (MultiWienerSpace κ)} [SFinite μ] (T v : ℝ≥0)
    (G : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (k : κ) :
    Function.uncurry (horizonRestrict T G k) =ᵐ[(timeMeasure v).prod μ]
      Function.uncurry (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ T then G k s ω else 0) := by
  have hnull : ((timeMeasure v).prod μ)
      ((Set.Ioc 0 v)ᶜ ×ˢ (Set.univ : Set (MultiWienerSpace κ))) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
  have hpIoc : p.1 ∈ Set.Ioc 0 v := by simpa using hp
  dsimp only [Function.uncurry, horizonRestrict]
  by_cases hpT : p.1 ≤ T
  · rw [ite_eq_left ⟨hpIoc.1, hpT⟩, ite_eq_left (WithTop.coe_le_coe.mpr hpT)]
  · rw [ite_eq_right (fun h ↦ hpT h.2), ite_eq_right (fun h ↦ hpT (WithTop.coe_le_coe.mp h))]

/-- Identification of the stopped local Itô integral at `min u T` with the `L²` Itô integral
of `horizonRestrict T H k` at `u`. -/
theorem localItoIntegral_min_ae_eq_itoIntegral_horizonRestrict {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} (k : κ) (hbi : BrownianIntegrable (multiWienerFiltration κ)
      (multiWienerMeasure κ) (horizonRestrict T H k)) (u : ℝ≥0) :
    (fun ω ↦ (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral (H k) (min u T) ω)
      =ᵐ[multiWienerMeasure κ]
      (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral (horizonRestrict T H k) u := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ multiWienerCoord k r ω) :=
    .of_forall (continuous_multiWienerCoord k)
  let H_le : ℝ≥0 → MultiWienerSpace κ → ℝ :=
    fun r ω ↦ if (r : WithTop ℝ≥0) ≤ T then H k r ω else 0
  have hH_le_loc : LocallyBrownianIntegrable ℱ P H_le :=
    (hH k).ite_le (isStoppingTime_const ℱ T)
  have hH_le_bi : BrownianIntegrable ℱ P H_le :=
    hbi.congr hH_le_loc.isStronglyPredictable fun v ↦ by
      rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
      exact horizonRestrict_ae_eq_ite_le (μ := P) T v H k
  have hstop := (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc (hH k)
    (isStoppingTime_const ℱ T) hH_le_bi).ae_eq_eval u
  have hcongr := (hW.itoIntegral_congr_indist hc hH_le_bi hbi.isStronglyPredictable
    (fun v ↦ (horizonRestrict_ae_eq_ite_le (μ := P) T v H k).symm)).ae_eq_eval u
  filter_upwards [hstop, hcongr] with ω hs hcg
  have hmin_eq : stoppedProcess (hW.localItoIntegral (H k))
      (fun _ ↦ (T : WithTop ℝ≥0)) u ω = hW.localItoIntegral (H k) (min u T) ω := by
    by_cases hu : u ≤ T
    · rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
        (WithTop.coe_le_coe.mpr hu), min_eq_left hu]
    · have hTu : T ≤ u := (lt_of_not_ge hu).le
      rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (T : WithTop ℝ≥0))
        (WithTop.coe_le_coe.mpr hTu), min_eq_right hTu]; rfl
  exact hmin_eq.symm.trans (hs.trans hcg)

private lemma itoQuadVar_min_eq_itoQuadVar_horizonRestrict {κ : Type*} (T u : ℝ≥0)
    (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (k : κ) (ω : MultiWienerSpace κ) :
    itoQuadVar (H k) (min u T) ω = itoQuadVar (horizonRestrict T H k) u ω := by
  rw [itoQuadVar_apply, itoQuadVar_apply, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  congr 1; ext s
  simp only [horizonRestrict, Set.indicator_apply, Set.mem_Ioc]
  split_ifs <;> simp_all

private lemma multiStochasticExp_min_ae_eq_horizonRestrict {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} (hbi : ∀ k, BrownianIntegrable (multiWienerFiltration κ)
      (multiWienerMeasure κ) (horizonRestrict T H k)) (u : ℝ≥0) :
    (fun ω ↦ multiStochasticExp H (min u T) ω) =ᵐ[multiWienerMeasure κ]
      multiStochasticExp (horizonRestrict T H) u := by
  have hall : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ k : κ,
      (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral (H k) (min u T) ω =
        (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral (horizonRestrict T H k) u ω :=
    ae_all_iff.mpr fun k ↦ localItoIntegral_min_ae_eq_itoIntegral_horizonRestrict hH k (hbi k) u
  have hall2 : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ k : κ,
      (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral (horizonRestrict T H k) u ω =
        (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral (horizonRestrict T H k) u ω :=
    ae_all_iff.mpr fun k ↦
      ((isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral_eq_itoIntegral_indist
        (.of_forall (continuous_multiWienerCoord k)) (hbi k)).ae_eq_eval u
  filter_upwards [hall, hall2] with ω h1 h2
  simp only [multiStochasticExp_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [(isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp_apply,
    (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp_apply, h1 k, h2 k,
    itoQuadVar_min_eq_itoQuadVar_horizonRestrict]

/-- Almost-surely convergent clamping sequence for `multiStochasticExp`. -/
theorem exists_seq_tendsto_ae_clamp_multiStochasticExp {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} (hMultiQV_int : Integrable (multiQuadVar H T) (multiWienerMeasure κ))
    (S : Finset ℝ≥0) :
    let G : ℕ → κ → ℝ≥0 → MultiWienerSpace κ → ℝ :=
      fun n k r ω ↦ max (-(n : ℝ)) (min (n : ℝ) (H k r ω))
    (∀ n k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (G n k)) ∧
    (∀ n k r ω, |G n k r ω| ≤ (n : ℝ)) ∧
    (∀ k, ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ u : ℝ≥0,
      Tendsto (fun n ↦ multiGirsanovDrift (G n) T k u ω) atTop
        (𝓝 (multiGirsanovDrift H T k u ω))) ∧
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ u ∈ S, ∀ᵐ ω ∂(multiWienerMeasure κ),
      Tendsto (fun j ↦ multiStochasticExp (G (ψ j)) (min u T) ω) atTop
        (𝓝 (multiStochasticExp H (min u T) ω)) := by
  classical
  intro G
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous (fun r ↦ multiWienerCoord k r ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hG_pred (n : ℕ) (k : κ) : IsStronglyPredictable ℱ (G n k) :=
    (measurable_const.sup
      (measurable_const.inf (hH k).isStronglyPredictable.measurable)).stronglyMeasurable
  have hG_abs (n : ℕ) (k : κ) (r : ℝ≥0) (ω : MultiWienerSpace κ) : |G n k r ω| ≤ (n : ℝ) :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hG_abs_H (n : ℕ) (k : κ) (r : ℝ≥0) (ω : MultiWienerSpace κ) :
      |G n k r ω| ≤ |H k r ω| := by
    have habs : 0 ≤ |H k r ω| := abs_nonneg _
    exact abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith) (neg_abs_le _)),
      max_le (by linarith) ((min_le_right _ _).trans (le_abs_self _))⟩
  have hG_loc (n : ℕ) (k : κ) : LocallyBrownianIntegrable ℱ P (G n k) :=
    (brownianIntegrable_of_bound (hG_pred n k) (hG_abs n k)).locallyBrownianIntegrable
  have hdrift_ae (k : κ) : ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      Tendsto (fun n ↦ multiGirsanovDrift (G n) T k u ω) atTop
        (𝓝 (multiGirsanovDrift H T k u ω)) := by
    have h1 : LocallyBrownianIntegrable ℱ P 1 :=
      ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ memLp_const (1 : ℝ)⟩
    filter_upwards [(hH k).ae_integrableOn_mul h1] with ω hInt u
    have hInt_T : IntegrableOn (fun r ↦ H k r ω) (Set.Ioc 0 T) nnvolume := by simpa using hInt T
    have hInt_u : IntegrableOn (fun r ↦ H k r ω) (Set.Ioc 0 (min u T)) nnvolume :=
      hInt_T.mono_set (Set.Ioc_subset_Ioc_right (min_le_right u T))
    simp_rw [multiGirsanovDrift_apply]
    refine tendsto_const_nhds.sub ?_
    simp_rw [← integral_indicator measurableSet_Ioc]
    refine tendsto_integral_of_dominated_convergence
      (fun r ↦ (Set.Ioc 0 (min u T)).indicator (fun s ↦ |H k s ω|) r)
      (fun n ↦ (((((hG_pred n k).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const))).indicator measurableSet_Ioc).aestronglyMeasurable)
      (by rw [integrable_indicator_iff measurableSet_Ioc]; exact hInt_u.norm)
      (fun n ↦ .of_forall fun r ↦ ?_) (.of_forall fun r ↦ ?_)
    · by_cases hr : r ∈ Set.Ioc 0 (min u T)
      · simp only [Set.indicator_of_mem hr, Real.norm_eq_abs]; exact hG_abs_H n k r ω
      · simp [Set.indicator_of_notMem hr]
    · by_cases hr : r ∈ Set.Ioc 0 (min u T)
      · simp only [Set.indicator_of_mem hr]
        obtain ⟨N, hN⟩ := exists_nat_ge |H k r ω|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have hle := abs_le.mp (hN.trans (Nat.cast_le.mpr hn))
        dsimp only [G]; rw [min_eq_right hle.2, max_eq_right hle.1]
      · simp [Set.indicator_of_notMem hr]
  let HT := horizonRestrict T H
  have hHT_bi (k : κ) : BrownianIntegrable ℱ P (HT k) :=
    brownianIntegrable_horizonRestrict_of_integrable hH hMultiQV_int k
  let GT (n : ℕ) := horizonRestrict T (G n)
  have hGT_bi (n : ℕ) (k : κ) : BrownianIntegrable ℱ P (GT n k) :=
    brownianIntegrable_of_bound (isStronglyPredictable_horizonRestrict T (hG_pred n) k) fun r ω ↦ by
      dsimp only [GT, horizonRestrict]; split_ifs
      · exact hG_abs n k r ω
      · simp
  have hGT_eq_clamp (n : ℕ) (k : κ) :
      GT n k = fun r ω ↦ max (-(n : ℝ)) (min (n : ℝ) (HT k r ω)) := by
    ext r ω; dsimp only [GT, HT, horizonRestrict, G]; split_ifs with hr
    · rfl
    · simp
  have hI_meas (k : κ) (u : ℝ≥0) :
      TendstoInMeasure P (fun n ↦ (hW k).itoIntegral (GT n k) u) atTop
        ((hW k).itoIntegral (HT k) u) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2)
      ((tendsto_eLpNorm_clamp_horizonRestrict (μ := P) T u k (hHT_bi k)).congr fun n ↦ ?_)
    have hfun : (fun s ω ↦ max (-(n : ℝ)) (min (n : ℝ) (HT k s ω))) = GT n k :=
      (hGT_eq_clamp n k).symm
    change eLpNorm (Function.uncurry (fun s ω ↦ max (-(n : ℝ)) (min (n : ℝ) (HT k s ω))) -
      Function.uncurry (HT k)) 2 _ = _
    rw [hfun]
    change eLpNorm (Function.uncurry (GT n k - HT k)) 2 _ = _
    rw [← (hW k).eLpNorm_itoIntegral_eq (hc k) ((hGT_bi n k).sub (hHT_bi k)) u]
    exact eLpNorm_congr_ae
      (((hW k).itoIntegral_sub_indist (hc k) (hGT_bi n k) (hHT_bi k)).ae_eq_eval u)
  have hI_pi : TendstoInMeasure P
      (fun n ω (p : κ × S) ↦ (hW p.1).itoIntegral (GT n p.1) p.2.val ω) atTop
      (fun ω (p : κ × S) ↦ (hW p.1).itoIntegral (HT p.1) p.2.val ω) := by
    intro ε hε
    have hsub (n : ℕ) :
        {ω | ε ≤ edist (fun p : κ × S ↦ (hW p.1).itoIntegral (GT n p.1) p.2.val ω)
          (fun p : κ × S ↦ (hW p.1).itoIntegral (HT p.1) p.2.val ω)} ⊆
        ⋃ p : κ × S, {ω | ε ≤ edist ((hW p.1).itoIntegral (GT n p.1) p.2.val ω)
          ((hW p.1).itoIntegral (HT p.1) p.2.val ω)} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, edist_pi_def, Finset.le_sup_iff hε.bot_lt] at hω
      obtain ⟨p, _, hp⟩ := hω
      exact Set.mem_iUnion.mpr ⟨p, hp⟩
    have hsum_lim : Tendsto (fun n ↦ ∑ p : κ × S,
        P {ω | ε ≤ edist ((hW p.1).itoIntegral (GT n p.1) p.2.val ω)
          ((hW p.1).itoIntegral (HT p.1) p.2.val ω)}) atTop (𝓝 0) := by
      have hS (T' : Finset (κ × S)) : Tendsto (fun n ↦ ∑ p ∈ T',
          P {ω | ε ≤ edist ((hW p.1).itoIntegral (GT n p.1) p.2.val ω)
            ((hW p.1).itoIntegral (HT p.1) p.2.val ω)}) atTop (𝓝 0) := by
        induction T' using Finset.induction with
        | empty => simp
        | @insert a T' ha ih =>
          simp_rw [Finset.sum_insert ha]
          simpa only [zero_add] using (hI_meas a.1 a.2.val ε hε).add ih
      exact hS Finset.univ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ zero_le) fun n ↦ (measure_mono (hsub n)).trans (measure_iUnion_fintype_le P _)
  obtain ⟨ψ, hψ, hI_ae⟩ := hI_pi.exists_seq_tendsto_ae
  refine ⟨hG_loc, hG_abs, hdrift_ae, ψ, hψ, fun u hu ↦ ?_⟩
  have hQ_ae (k : κ) : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ itoQuadVar (GT n k) u ω) atTop (𝓝 (itoQuadVar (HT k) u ω)) := by
    filter_upwards [(hH k).ae_integrableOn_sq] with ω hsq
    have hHT_sq : IntegrableOn (fun r ↦ (HT k r ω) ^ 2) (Set.Ioc 0 u) nnvolume :=
      (hsq u).mono' ((((hHT_bi k).isStronglyPredictable.pow 2).mono
        ℱ.predictable_le_prod).measurable.comp
        ((measurable_id (α := ℝ≥0)).prodMk (measurable_const (a := ω)))).aestronglyMeasurable
        (.of_forall fun r ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          dsimp only [Function.comp_apply, Function.uncurry, Pi.pow_apply, id_eq, HT,
            horizonRestrict]
          split_ifs <;> simp [sq_nonneg])
    simp_rw [itoQuadVar_apply]
    refine tendsto_integral_of_dominated_convergence (fun r ↦ (HT k r ω) ^ 2)
      (fun n ↦ ((((hGT_bi n k).isStronglyPredictable.pow 2).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable)
      hHT_sq (fun n ↦ .of_forall fun r ↦ ?_) (.of_forall fun r ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (HT k r ω)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by dsimp only [GT, HT, horizonRestrict]; split_ifs <;> simp [hG_abs_H]) 2
    · obtain ⟨N, hN⟩ := exists_nat_ge |HT k r ω|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hle := abs_le.mp (hN.trans (Nat.cast_le.mpr hn))
      dsimp only; rw [hGT_eq_clamp]; dsimp only; rw [min_eq_right hle.2, max_eq_right hle.1]
  have hall_Zeq : ∀ᵐ ω ∂P, ∀ j : ℕ,
      multiStochasticExp (G (ψ j)) (min u T) ω = multiStochasticExp (GT (ψ j)) u ω :=
    ae_all_iff.mpr fun j ↦
      multiStochasticExp_min_ae_eq_horizonRestrict (hG_loc (ψ j)) (hGT_bi (ψ j)) u
  have hall_L2 : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ k : κ,
      (hW k).localItoIntegral (GT (ψ j) k) u ω = (hW k).itoIntegral (GT (ψ j) k) u ω :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦
      ((hW k).localItoIntegral_eq_itoIntegral_indist (hc k) (hGT_bi (ψ j) k)).ae_eq_eval u
  have hHT_eq : (fun ω ↦ multiStochasticExp H (min u T) ω) =ᵐ[P] multiStochasticExp HT u :=
    multiStochasticExp_min_ae_eq_horizonRestrict hH hHT_bi u
  have hHT_L2 : ∀ᵐ ω ∂P, ∀ k : κ,
      (hW k).localItoIntegral (HT k) u ω = (hW k).itoIntegral (HT k) u ω :=
    ae_all_iff.mpr fun k ↦
      ((hW k).localItoIntegral_eq_itoIntegral_indist (hc k) (hHT_bi k)).ae_eq_eval u
  filter_upwards [hall_Zeq, hall_L2, hI_ae, ae_all_iff.mpr hQ_ae, hHT_eq, hHT_L2]
    with ω hZeq hL2 hIω hQω hHeq hHL2
  rw [hHeq]
  have hfac (k : κ) : Tendsto (fun j ↦ (hW k).stochasticExp (GT (ψ j) k) u ω) atTop
      (𝓝 ((hW k).stochasticExp (HT k) u ω)) := by
    rw [(hW k).stochasticExp_apply, hHL2 k]
    refine ((Real.continuous_exp.tendsto _).comp
      (((tendsto_pi_nhds.mp hIω (k, ⟨u, hu⟩)).sub
        (tendsto_const_nhds.mul ((hQω k).comp hψ.tendsto_atTop))))).congr fun j ↦ ?_
    rw [(hW k).stochasticExp_apply, hL2 j k]; rfl
  have hprod : Tendsto (fun j ↦ multiStochasticExp (GT (ψ j)) u ω) atTop
      (𝓝 (multiStochasticExp HT u ω)) := by
    simp only [multiStochasticExp_apply]
    have hS (T' : Finset κ) : Tendsto (fun j ↦ ∏ k ∈ T', (hW k).stochasticExp (GT (ψ j) k) u ω)
        atTop (𝓝 (∏ k ∈ T', (hW k).stochasticExp (HT k) u ω)) := by
      induction T' using Finset.induction with
      | empty => simp
      | @insert a T' ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hfac a).mul ih
    exact hS Finset.univ
  exact hprod.congr fun j ↦ (hZeq j).symm

/-- **Probability-measure normalization under bounded coordinatewise quadratic variation**:
if each `H k` is `LocallyBrownianIntegrable` and `itoQuadVar (H k) T ≤ M` almost surely under
`multiWienerMeasure κ`, then `∫ ω, multiStochasticExp H T ω ∂(multiWienerMeasure κ) = 1` and
`multiGirsanovMeasure H T` is a probability measure. -/
theorem isProbabilityMeasure_multiGirsanovMeasure_of_itoQuadVar_le {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {M : ℝ} (hQM : ∀ k, ∀ᵐ ω ∂(multiWienerMeasure κ), itoQuadVar (H k) T ω ≤ M) :
    (∫ ω, multiStochasticExp H T ω ∂(multiWienerMeasure κ) = 1) ∧
      IsProbabilityMeasure (multiGirsanovMeasure H T) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  let hc (k : κ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    Filter.Eventually.of_forall (continuous_multiWienerCoord k)
  rcases isEmpty_or_nonempty κ with h_empty | h_nonempty
  · have h1 : multiStochasticExp H T = fun _ ↦ 1 := by ext ω; simp [multiStochasticExp_apply]
    have hint : Integrable (multiStochasticExp H T) P := by rw [h1]; exact integrable_const 1
    have hone : ∫ ω, multiStochasticExp H T ω ∂P = 1 := by rw [h1]; simp
    exact ⟨hone, isProbabilityMeasure_multiGirsanovMeasure_of_integral_eq_one hint hone⟩
  · have hMultiQV_int : Integrable (multiQuadVar H T) P := by
      refine (integrable_const ((Fintype.card κ : ℝ) * M)).mono'
        (((isStronglyPredictable_multiQuadVar
          (fun k ↦ (hH k).isStronglyPredictable)).stronglyAdapted
          T).mono (ℱ.le T)).aestronglyMeasurable ?_
      filter_upwards [ae_all_iff.mpr hQM] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (multiQuadVar_nonneg H T ω), multiQuadVar_apply]
      calc ∑ k : κ, itoQuadVar (H k) T ω
          ≤ ∑ _ : κ, M := Finset.sum_le_sum fun k _ ↦ hω k
        _ = (Fintype.card κ : ℝ) * M := by simp [nsmul_eq_mul]
    obtain ⟨hG_loc, hG_abs, _, ψ, _, hZ_ae⟩ :=
      exists_seq_tendsto_ae_clamp_multiStochasticExp hH hMultiQV_int {T}
    let G : ℕ → κ → ℝ≥0 → MultiWienerSpace κ → ℝ :=
      fun n k s ω ↦ max (-(n : ℝ)) (min (n : ℝ) (H k s ω))
    have hG_abs_H (n : ℕ) (k : κ) (s : ℝ≥0) (ω : MultiWienerSpace κ) :
        |G n k s ω| ≤ |H k s ω| := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have habs : 0 ≤ |H k s ω| := abs_nonneg _
      exact abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith) (neg_abs_le _)),
        max_le (by linarith) ((min_le_right _ _).trans (le_abs_self _))⟩
    have hG_one (n : ℕ) : ∫ ω, multiStochasticExp (G n) T ω ∂P = 1 :=
      (martingale_multiStochasticExp_of_bdd_on_Ioc (hG_loc n) T
        fun k s _ ω ↦ hG_abs n k s ω).2
    let d : ℕ := Fintype.card κ
    have h2d1 : 1 ≤ 2 * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
      linarith
    have hG_L2 (n : ℕ) :
        ∫⁻ ω, ‖multiStochasticExp (G n) T ω‖ₑ ^ (2 : ℝ) ∂P ≤
          ENNReal.ofReal ((d : ℝ) *
            Real.exp (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / 2 * M)) := by
      have hqv_n (k : κ) : ∀ᵐ ω ∂P, itoQuadVar (G n k) T ω ≤ M := by
        filter_upwards [(hH k).ae_integrableOn_sq, hQM k] with ω hsq hle
        rw [itoQuadVar_apply] at hle ⊢
        exact le_trans (setIntegral_mono_on
          ((hsq T).mono' ((((hG_loc n k).isStronglyPredictable.pow 2).mono
            ℱ.predictable_le_prod).measurable.comp
            ((measurable_id (α := ℝ≥0)).prodMk (measurable_const (a := ω)))).aestronglyMeasurable
            (.of_forall fun s ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact sq_le_sq.mpr (hG_abs_H n k s ω)))
          (hsq T) measurableSet_Ioc fun s _ ↦ sq_le_sq.mpr (hG_abs_H n k s ω)) hle
      have hmem (k : κ) := (hW k).memLp_stochasticExp_of_itoQuadVar_le (hc k)
        (hG_loc n k) (hqv_n k) h2d1
      have hterm_int (k : κ) :
          Integrable (fun ω ↦ ((hW k).stochasticExp (G n k) T ω) ^ (2 * (d : ℝ))) P := by
        have hnorm := (hmem k).1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal (by positivity)] at hnorm
        exact hnorm.congr (.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg ((hW k).stochasticExp_nonneg _ _ _)])
      have hsum_int : Integrable (fun ω ↦ ∑ k : κ,
          ((hW k).stochasticExp (G n k) T ω) ^ (2 * (d : ℝ))) P :=
        integrable_finsetSum _ fun k _ ↦ hterm_int k
      have hsm : AEStronglyMeasurable (multiStochasticExp (G n) T) P :=
        ((stronglyAdapted_multiStochasticExp (fun k ↦ (hG_loc n k).isStronglyPredictable) T).mono
          (ℱ.le T)).aestronglyMeasurable
      have hZ_sq_int : Integrable (fun ω ↦ (multiStochasticExp (G n) T ω) ^ (2 : ℝ)) P :=
        hsum_int.mono' ((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable hsm)
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs,
              abs_of_nonneg (Real.rpow_nonneg (multiStochasticExp_nonneg _ _ _) _)]
            exact prod_rpow_le_sum_rpow_card _ (fun k ↦ (hW k).stochasticExp_nonneg _ _ _)
              (by norm_num))
      rw [lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal (multiStochasticExp_nonneg _ _ _),
          ENNReal.ofReal_rpow_of_pos (multiStochasticExp_pos _ _ _)],
        ← ofReal_integral_eq_lintegral_ofReal hZ_sq_int
          (.of_forall fun _ ↦ Real.rpow_nonneg (multiStochasticExp_nonneg _ _ _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∫ ω, (multiStochasticExp (G n) T ω) ^ (2 : ℝ) ∂P
          ≤ ∫ ω, ∑ k : κ, ((hW k).stochasticExp (G n k) T ω) ^ (2 * (d : ℝ)) ∂P :=
            integral_mono hZ_sq_int hsum_int fun ω ↦
              prod_rpow_le_sum_rpow_card _ (fun k ↦ (hW k).stochasticExp_nonneg _ _ _)
                (by norm_num)
        _ = ∑ k : κ, ∫ ω, ((hW k).stochasticExp (G n k) T ω) ^ (2 * (d : ℝ)) ∂P :=
            integral_finsetSum _ fun k _ ↦ hterm_int k
        _ ≤ ∑ _ : κ, Real.exp (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / 2 * M) :=
            Finset.sum_le_sum fun k _ ↦ (hmem k).2
        _ = (d : ℝ) * Real.exp (2 * (d : ℝ) * (2 * (d : ℝ) - 1) / 2 * M) := by
            simp [d, nsmul_eq_mul]
    obtain ⟨hZ_int, _, hset⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
      (E := ℝ) one_lt_two ENNReal.ofReal_ne_top
      (fun j ↦ ((stronglyAdapted_multiStochasticExp
        (fun k ↦ (hG_loc (ψ j) k).isStronglyPredictable) T).mono (ℱ.le T)).aestronglyMeasurable)
      (fun j ↦ hG_L2 (ψ j)) (by simpa only [min_self] using hZ_ae T (Finset.mem_singleton_self T))
    have hone : ∫ ω, multiStochasticExp H T ω ∂P = 1 :=
      tendsto_nhds_unique (by simpa only [setIntegral_univ] using hset univ)
        (tendsto_const_nhds.congr fun j ↦ (hG_one (ψ j)).symm)
    exact ⟨hone, isProbabilityMeasure_multiGirsanovMeasure_of_integral_eq_one hZ_int hone⟩

/-- Common localizing stopping sequence reducing every coordinate quadratic variation. -/
theorem exists_stopping_tendsto_top_itoQuadVar_le {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    (T : ℝ≥0) :
    ∃ σ : ℕ → MultiWienerSpace κ → WithTop ℝ≥0,
      (∀ n, IsStoppingTime (multiWienerFiltration κ) (σ n)) ∧
      (∀ᵐ ω ∂(multiWienerMeasure κ), Tendsto (fun n ↦ σ n ω) atTop (𝓝 ⊤)) ∧
      (∀ n k, ∀ᵐ ω ∂(multiWienerMeasure κ),
        itoQuadVar (fun s ω' ↦ if (s : WithTop ℝ≥0) ≤ σ n ω' then H k s ω' else 0) T ω ≤
          (n + 1 : ℝ)) := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  choose τ hτ_loc _ _ hτ_qv using fun k : κ ↦ exists_isLocalizingSequence_itoQuadVar_le (hH k)
  let σ (n : ℕ) (ω : MultiWienerSpace κ) : WithTop ℝ≥0 := Finset.univ.inf (fun k ↦ τ k n ω)
  have hσ_stop (n : ℕ) : IsStoppingTime ℱ (σ n) := by
    have hS (S : Finset κ) : IsStoppingTime ℱ (fun ω ↦ S.inf (fun k ↦ τ k n ω)) := by
      induction S using Finset.induction with
      | empty =>
        intro t
        have hemp : {ω | (∅ : Finset κ).inf (fun k ↦ τ k n ω) ≤ (t : WithTop ℝ≥0)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Finset.inf_empty, Set.mem_empty_iff_false, iff_false]
          exact fun h ↦ absurd (top_unique h) (WithTop.coe_ne_top)
        rw [hemp]; exact @MeasurableSet.empty _ (ℱ t)
      | @insert k S _ ih =>
        simpa only [Finset.inf_insert] using (hτ_loc k).isStoppingTime n |>.min ih
    exact hS Finset.univ
  refine ⟨σ, hσ_stop, ?_, fun n k ↦ ?_⟩
  · filter_upwards [ae_all_iff.mpr fun k ↦ (hτ_loc k).tendsto_top] with ω hω
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ absurd ha not_top_lt⟩
    exact (eventually_all.mpr fun k ↦ (tendsto_order.mp (hω k)).1 a ha).mono
      fun n hn ↦ (Finset.lt_inf_iff ha).mpr fun k _ ↦ hn k
  · filter_upwards [(hH k).ae_integrableOn_sq, hτ_qv k n] with ω hsq hle
    have hτ_pred : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ τ k n ω' then H k s ω' else 0) :=
      ((hH k).ite_le ((hτ_loc k).isStoppingTime n)).isStronglyPredictable
    have hτ_cut : IntegrableOn
        (fun (s : ℝ≥0) ↦ (if (s : WithTop ℝ≥0) ≤ τ k n ω then H k s ω else 0) ^ 2)
        (Set.Ioc 0 T) nnvolume :=
      (hsq T).mono' (((hτ_pred.pow 2).mono ℱ.predictable_le_prod).measurable.comp
        ((measurable_id (α := ℝ≥0)).prodMk (measurable_const (a := ω)))).aestronglyMeasurable
        (.of_forall fun (s : ℝ≥0) ↦ by
          split_ifs <;> simp [sq_nonneg])
    have hσ_pred : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ σ n ω' then H k s ω' else 0) :=
      ((hH k).ite_le (hσ_stop n)).isStronglyPredictable
    have hσ_cut : IntegrableOn
        (fun (s : ℝ≥0) ↦ (if (s : WithTop ℝ≥0) ≤ σ n ω then H k s ω else 0) ^ 2)
        (Set.Ioc 0 T) nnvolume :=
      (hsq T).mono' (((hσ_pred.pow 2).mono ℱ.predictable_le_prod).measurable.comp
        ((measurable_id (α := ℝ≥0)).prodMk (measurable_const (a := ω)))).aestronglyMeasurable
        (.of_forall fun (s : ℝ≥0) ↦ by
          split_ifs <;> simp [sq_nonneg])
    have hleT := hle T
    rw [itoQuadVar_apply] at hleT ⊢
    refine le_trans (setIntegral_mono_on hσ_cut hτ_cut measurableSet_Ioc fun s _ ↦ ?_) hleT
    by_cases hsσ : (s : WithTop ℝ≥0) ≤ σ n ω
    · rw [ite_eq_left hsσ, ite_eq_left (hsσ.trans (Finset.inf_le (Finset.mem_univ k)))]
    · rw [ite_eq_right hsσ, sq, mul_zero]; exact sq_nonneg _

private lemma enorm_multiStochasticExp_smul_rpow_le {κ : Type*} [Fintype κ]
    {F : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hF : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (F k))
    {T : ℝ≥0} {r p u v : ℝ}
    (halg : ∀ s q : ℝ, 0 ≤ q →
      (r * s - (1 / 2) * r ^ 2 * q) * p ≤ (s - (1 / 2) * q) * u⁻¹ + (1 / 2) * q * v⁻¹) :
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      ‖multiStochasticExp (fun k t ω' ↦ r * F k t ω') T ω‖ₑ ^ p ≤
        (‖multiStochasticExp F T ω‖ₑ ^ u⁻¹) *
          (ENNReal.ofReal (Real.exp ((1 / 2) * multiQuadVar F T ω))) ^ v⁻¹ := by
  let P := multiWienerMeasure κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hall_mul : ∀ᵐ ω ∂P, ∀ k : κ,
      (hW k).localItoIntegral (fun t ω' ↦ r * F k t ω') T ω =
        r * (hW k).localItoIntegral (F k) T ω :=
    ae_all_iff.mpr fun k ↦ ((hW k).localItoIntegral_const_mul_indist (hc k) r (hF k)).ae_eq_eval T
  filter_upwards [hall_mul] with ω hmul
  rw [Real.eNorm_eq_ofReal (multiStochasticExp_nonneg _ _ _),
    Real.eNorm_eq_ofReal (multiStochasticExp_nonneg _ _ _),
    ENNReal.ofReal_rpow_of_pos (multiStochasticExp_pos _ _ _),
    ENNReal.ofReal_rpow_of_pos (multiStochasticExp_pos _ _ _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (multiStochasticExp_nonneg _ _ _) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hZ_eq (G : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) :
      multiStochasticExp G T ω = Real.exp
        ((∑ k : κ, (hW k).localItoIntegral (G k) T ω) - (1 / 2) * multiQuadVar G T ω) := by
    rw [multiStochasticExp_apply]
    have hprod : (∏ k : κ, (hW k).stochasticExp (G k) T ω) =
        ∏ k : κ, Real.exp ((hW k).localItoIntegral (G k) T ω - (1 / 2) * itoQuadVar (G k) T ω) :=
      Finset.prod_congr rfl fun k _ ↦ (hW k).stochasticExp_apply (G k) T ω
    rw [hprod, ← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, multiQuadVar_apply]
  rw [hZ_eq (fun k t ω' ↦ r * F k t ω'), hZ_eq F, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add]
  have hsum_mul : (∑ k : κ, (hW k).localItoIntegral (fun t ω' ↦ r * F k t ω') T ω) =
      r * ∑ k : κ, (hW k).localItoIntegral (F k) T ω := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hmul k
  rw [hsum_mul, multiQuadVar_const_mul, ← mul_assoc]
  exact Real.exp_le_exp.mpr
    (halg (∑ k : κ, (hW k).localItoIntegral (F k) T ω) (multiQuadVar F T ω)
      (multiQuadVar_nonneg F T ω))

private lemma ae_tendsto_multiStochasticExp_stopped {κ : Type*} [Fintype κ]
    {F : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hF : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (F k))
    {σ : ℕ → MultiWienerSpace κ → WithTop ℝ≥0}
    (hσ_stop : ∀ n, IsStoppingTime (multiWienerFiltration κ) (σ n))
    (hσ_top : ∀ᵐ ω ∂(multiWienerMeasure κ), Tendsto (fun n ↦ σ n ω) atTop (𝓝 ⊤))
    (T : ℝ≥0) :
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      Tendsto (fun n ↦ multiStochasticExp
        (fun k t ω' ↦ if (t : WithTop ℝ≥0) ≤ σ n ω' then F k t ω' else 0) T ω) atTop
        (𝓝 (multiStochasticExp F T ω)) := by
  let P := multiWienerMeasure κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hall_stop : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ k : κ,
      stoppedProcess ((hW k).stochasticExp (F k)) (σ n) T ω =
        (hW k).stochasticExp (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ σ n ω' then F k t ω' else 0) T ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦
      ((hW k).stoppedProcess_stochasticExp_indist (hc k) (hF k) (hσ_stop n)).ae_eq_eval T
  filter_upwards [hσ_top, hall_stop] with ω htop hstop
  refine tendsto_const_nhds.congr' <|
    (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))).mono fun n hn ↦ ?_
  simp only [multiStochasticExp_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hs := hstop n k
  rwa [stoppedProcess_eq_of_le hn.le] at hs

/-- **Sub-critical scaling step for the multi-dimensional Novikov criterion**: if
`Integrable (fun ω ↦ exp ((1 / 2) * multiQuadVar H T ω)) (multiWienerMeasure κ)`, then for
every `r ∈ (0, 1)`, `∫ ω, multiStochasticExp (fun k s ω' ↦ r * H k s ω') T ω ∂P = 1`. -/
theorem integral_multiStochasticExp_smul_eq_one_of_novikov {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ω, multiStochasticExp (fun k s ω' ↦ r * H k s ω') T ω ∂(multiWienerMeasure κ) = 1 := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  rcases isEmpty_or_nonempty κ with h_empty | h_nonempty
  · have h1 : multiStochasticExp (fun k s ω' ↦ r * H k s ω') T = fun _ ↦ 1 := by
      ext ω; simp [multiStochasticExp_apply]
    rw [h1]; simp
  · obtain ⟨σ, hσ_stop, hσ_top, hσ_qv⟩ := exists_stopping_tendsto_top_itoQuadVar_le hH T
    let Hn : ℕ → κ → ℝ≥0 → MultiWienerSpace κ → ℝ :=
      fun n k t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then H k t ω else 0
    let rHn : ℕ → κ → ℝ≥0 → MultiWienerSpace κ → ℝ := fun n k t ω ↦ r * Hn n k t ω
    have hHn_loc (n : ℕ) (k : κ) : LocallyBrownianIntegrable ℱ P (Hn n k) :=
      (hH k).ite_le (hσ_stop n)
    have hrHn_loc (n : ℕ) (k : κ) : LocallyBrownianIntegrable ℱ P (rHn n k) :=
      (hHn_loc n k).const_mul r
    have hrHn_qv (n : ℕ) (k : κ) :
        ∀ᵐ ω ∂P, itoQuadVar (rHn n k) T ω ≤ r ^ 2 * (n + 1 : ℝ) := by
      filter_upwards [hσ_qv n k] with ω hω
      rw [show rHn n k = fun s ω' ↦ r * Hn n k s ω' from rfl, itoQuadVar_const_mul]
      exact mul_le_mul_of_nonneg_left hω (sq_nonneg r)
    have hHn_one (n : ℕ) :=
      isProbabilityMeasure_multiGirsanovMeasure_of_itoQuadVar_le (hHn_loc n) (hσ_qv n)
    have hrHn_one (n : ℕ) :=
      isProbabilityMeasure_multiGirsanovMeasure_of_itoQuadVar_le (hrHn_loc n) (hrHn_qv n)
    let p : ℝ := (r * (2 - r))⁻¹
    let u : ℝ := 2 - r
    let v : ℝ := (2 - r) / (1 - r)
    have hr2 : 0 < 2 - r := by linarith
    have h1r : 0 < 1 - r := by linarith
    have hp_gt : 1 < p := one_lt_inv_iff₀.mpr ⟨mul_pos hr0 hr2, by nlinarith⟩
    have hu_gt : 1 < u := by linarith
    have huv : u.HolderConjugate v := by
      rw [Real.holderConjugate_iff]; refine ⟨hu_gt, ?_⟩; dsimp only [u, v]; field_simp; ring
    have hp_bound (n : ℕ) :
        ∫⁻ ω, ‖multiStochasticExp (rHn n) T ω‖ₑ ^ p ∂P ≤
          (ENNReal.ofReal (∫ ω, Real.exp ((1 / 2) * multiQuadVar H T ω) ∂P)) ^ v⁻¹ := by
      have hfactor_n := enorm_multiStochasticExp_smul_rpow_le (hHn_loc n) (T := T)
        (u := u) (v := v) (p := p) (r := r) fun s q _ ↦ le_of_eq <| by
          dsimp only [p, u, v]; field_simp; ring
      have hall_qstop : ∀ᵐ ω ∂P, ∀ k : κ,
          stoppedProcess (itoQuadVar (H k)) (σ n) T ω = itoQuadVar (Hn n k) T ω :=
        ae_all_iff.mpr fun k ↦
          (TauCeti.Probability.IsFilteredPreBrownianReal.stoppedProcess_itoQuadVar_indist
            (τ := σ n) (hH k)).ae_eq_eval T
      have hall_qmono : ∀ᵐ ω ∂P, ∀ k : κ, Monotone (fun t ↦ itoQuadVar (H k) t ω) :=
        ae_all_iff.mpr fun k ↦ ae_monotone_itoQuadVar (hH k)
      have hfactor : ∀ᵐ ω ∂P, ‖multiStochasticExp (rHn n) T ω‖ₑ ^ p ≤
          (‖multiStochasticExp (Hn n) T ω‖ₑ ^ u⁻¹) *
            (ENNReal.ofReal (Real.exp ((1 / 2) * multiQuadVar H T ω))) ^ v⁻¹ := by
        filter_upwards [hfactor_n, hall_qstop, hall_qmono] with ω hfn hqstop hqmono
        refine hfn.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num)))) (by positivity))
          bot_le)
        simp only [multiQuadVar_apply]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← hqstop k]
        by_cases hT : (T : WithTop ℝ≥0) ≤ σ n ω
        · rw [stoppedProcess_eq_of_le hT]
        · have hlt := lt_of_not_ge hT
          cases hσ : σ n ω with
          | top => exact absurd (hσ ▸ le_top) hT
          | coe s =>
            rw [stoppedProcess_eq_of_ge hlt.le, show (σ n ω).untopA = s by rw [hσ]; rfl]
            exact hqmono k (WithTop.coe_le_coe.mp (hσ ▸ hlt.le))
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq P huv
        ((((stronglyAdapted_multiStochasticExp (fun k ↦ (hHn_loc n k).isStronglyPredictable)
          T).mono (ℱ.le T)).aestronglyMeasurable.eNorm).pow_const u⁻¹)
        ((hNov.aemeasurable.ennreal_ofReal).pow_const v⁻¹)
      have hHn_int : Integrable (multiStochasticExp (Hn n) T) P := by
        have hlt : ∫⁻ ω, ENNReal.ofReal (multiStochasticExp (Hn n) T ω) ∂P < ∞ := by
          rw [← setLIntegral_univ, ← multiGirsanovMeasure_apply (Hn n) T MeasurableSet.univ,
            @measure_univ _ _ _ (hHn_one n).2]
          exact ENNReal.one_lt_top
        exact (lintegral_ofReal_ne_top_iff_integrable
          (((stronglyAdapted_multiStochasticExp (fun k ↦ (hHn_loc n k).isStronglyPredictable)
            T).mono (ℱ.le T)).aestronglyMeasurable)
          (.of_forall fun ω ↦ multiStochasticExp_nonneg (Hn n) T ω)).mp hlt.ne
      have hrew1 : (∫⁻ ω, (‖multiStochasticExp (Hn n) T ω‖ₑ ^ u⁻¹) ^ u ∂P) ^ u⁻¹ ≤ 1 := by
        rw [lintegral_congr fun ω ↦ by
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (zero_lt_one.trans hu_gt).ne', ENNReal.rpow_one,
            Real.eNorm_eq_ofReal (multiStochasticExp_nonneg _ _ _)],
          ← ofReal_integral_eq_lintegral_ofReal hHn_int
            (.of_forall fun _ ↦ multiStochasticExp_nonneg _ _ _),
          (hHn_one n).1, ENNReal.ofReal_one, ENNReal.one_rpow]
      have hrew2 :
          (∫⁻ ω, ((ENNReal.ofReal (Real.exp ((1 / 2) * multiQuadVar H T ω))) ^ v⁻¹) ^ v ∂P) ^
            v⁻¹ =
          (ENNReal.ofReal (∫ ω, Real.exp ((1 / 2) * multiQuadVar H T ω) ∂P)) ^ v⁻¹ := by
        rw [lintegral_congr fun ω ↦ by
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (div_pos hr2 h1r).ne', ENNReal.rpow_one],
          ← ofReal_integral_eq_lintegral_ofReal hNov (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      calc ∫⁻ ω, ‖multiStochasticExp (rHn n) T ω‖ₑ ^ p ∂P
          ≤ _ := lintegral_mono_ae hfactor
        _ ≤ (∫⁻ ω, (‖multiStochasticExp (Hn n) T ω‖ₑ ^ u⁻¹) ^ u ∂P) ^ u⁻¹ *
              (∫⁻ ω, ((ENNReal.ofReal (Real.exp ((1 / 2) * multiQuadVar H T ω))) ^ v⁻¹) ^ v ∂P) ^
                v⁻¹ := by simpa only [one_div, Pi.mul_apply] using hhol
        _ ≤ 1 * (ENNReal.ofReal (∫ ω, Real.exp ((1 / 2) * multiQuadVar H T ω) ∂P)) ^ v⁻¹ := by
            rw [hrew2]; gcongr
        _ = _ := one_mul _
    have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ multiStochasticExp (rHn n) T ω) atTop
        (𝓝 (multiStochasticExp (fun k s ω' ↦ r * H k s ω') T ω)) := by
      have hcongr (n : ℕ) :
          (fun k (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then r * H k t ω else 0) =
            rHn n := by
        ext k t ω; dsimp only [rHn, Hn]; split_ifs <;> ring
      simpa only [hcongr] using
        ae_tendsto_multiStochasticExp_stopped (fun k ↦ (hH k).const_mul r) hσ_stop hσ_top T
    obtain ⟨_, _, hset⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le hp_gt
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr (div_nonneg hr2.le h1r.le))
        ENNReal.ofReal_ne_top)
      (fun n ↦ ((stronglyAdapted_multiStochasticExp
        (fun k ↦ (hrHn_loc n k).isStronglyPredictable) T).mono (ℱ.le T)).aestronglyMeasurable)
      hp_bound hlim_ae
    exact tendsto_nhds_unique (by simpa only [setIntegral_univ] using hset univ)
      (tendsto_const_nhds.congr fun n ↦ (hrHn_one n).1.symm)

/-- Integrability and unit supermartingale upper bound for `multiStochasticExp`. -/
theorem integrable_and_integral_le_one_multiStochasticExp {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    (T : ℝ≥0) :
    Integrable (multiStochasticExp H T) (multiWienerMeasure κ) ∧
      ∫ ω, multiStochasticExp H T ω ∂(multiWienerMeasure κ) ≤ 1 := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  rcases isEmpty_or_nonempty κ with h_empty | h_nonempty
  · have h1 : multiStochasticExp H T = fun _ ↦ 1 := by ext ω; simp [multiStochasticExp_apply]
    exact ⟨by rw [h1]; exact integrable_const 1, by rw [h1]; simp⟩
  · obtain ⟨σ, hσ_stop, hσ_top, hσ_qv⟩ := exists_stopping_tendsto_top_itoQuadVar_le hH T
    let Hn : ℕ → κ → ℝ≥0 → MultiWienerSpace κ → ℝ :=
      fun n k t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then H k t ω else 0
    have hHn_loc (n : ℕ) (k : κ) : LocallyBrownianIntegrable ℱ P (Hn n k) :=
      (hH k).ite_le (hσ_stop n)
    have hHn_one (n : ℕ) :=
      isProbabilityMeasure_multiGirsanovMeasure_of_itoQuadVar_le (hHn_loc n) (hσ_qv n)
    have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ multiStochasticExp (Hn n) T ω) atTop
        (𝓝 (multiStochasticExp H T ω)) :=
      ae_tendsto_multiStochasticExp_stopped hH hσ_stop hσ_top T
    have hfatou : ∫⁻ ω, ENNReal.ofReal (multiStochasticExp H T ω) ∂P ≤ 1 := by
      have hlim_enn : ∀ᵐ ω ∂P,
          ENNReal.ofReal (multiStochasticExp H T ω) =
            liminf (fun n ↦ ENNReal.ofReal (multiStochasticExp (Hn n) T ω)) atTop := by
        filter_upwards [hlim_ae] with ω hω
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
      rw [lintegral_congr_ae hlim_enn]
      refine (lintegral_liminf_le fun n ↦
        (((stronglyAdapted_multiStochasticExp (fun k ↦ (hHn_loc n k).isStronglyPredictable)
          T).mono (ℱ.le T)).measurable.ennreal_ofReal)).trans ?_
      have hterm (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (multiStochasticExp (Hn n) T ω) ∂P = 1 := by
        rw [← setLIntegral_univ, ← multiGirsanovMeasure_apply (Hn n) T MeasurableSet.univ,
          @measure_univ _ _ _ (hHn_one n).2]
      simp_rw [hterm]
      exact (liminf_const (f := atTop) (b := (1 : ℝ≥0∞))).le
    have hZ_int : Integrable (multiStochasticExp H T) P :=
      (lintegral_ofReal_ne_top_iff_integrable
        (((stronglyAdapted_multiStochasticExp (fun k ↦ (hH k).isStronglyPredictable)
          T).mono (ℱ.le T)).aestronglyMeasurable)
        (.of_forall fun ω ↦ multiStochasticExp_nonneg H T ω)).mp
        (lt_of_le_of_lt hfatou ENNReal.one_lt_top).ne
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_int
      (.of_forall fun ω ↦ multiStochasticExp_nonneg H T ω), ← ENNReal.ofReal_one] at hfatou
    exact ⟨hZ_int, (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hfatou⟩

/-- **Multi-dimensional Novikov criterion (unit terminal expectation)**: if each `H k` is
`LocallyBrownianIntegrable` and
`Integrable (fun ω ↦ exp ((1 / 2) * multiQuadVar H T ω)) (multiWienerMeasure κ)`, then
`∫ ω, multiStochasticExp H T ω ∂(multiWienerMeasure κ) = 1`. -/
theorem integral_multiStochasticExp_eq_one_of_novikov {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ)) :
    ∫ ω, multiStochasticExp H T ω ∂(multiWienerMeasure κ) = 1 := by
  let P := multiWienerMeasure κ
  obtain ⟨hZ_int, hle_one⟩ := integrable_and_integral_le_one_multiStochasticExp hH T
  let E : ℝ := ∫ ω, multiStochasticExp H T ω ∂P
  let C : ℝ := ∫ ω, Real.exp ((1 / 2) * multiQuadVar H T ω) ∂P
  have hE_nonneg : 0 ≤ E := integral_nonneg fun _ ↦ multiStochasticExp_nonneg H T _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one <| by
    have h1 := integral_mono (integrable_const (1 : ℝ)) hNov fun ω ↦
      Real.one_le_exp (mul_nonneg (by norm_num) (multiQuadVar_nonneg H T ω))
    dsimp only [C]; simpa using h1
  have hr_ineq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 1 ≤ E ^ r * C ^ (1 - r) := by
    have hconj : r⁻¹.HolderConjugate (1 - r)⁻¹ := by
      rw [Real.holderConjugate_iff]
      refine ⟨one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩, ?_⟩; rw [inv_inv, inv_inv]; ring
    have h1 := integral_multiStochasticExp_smul_eq_one_of_novikov hH hNov hr0 hr1
    have hZ_r_int : Integrable (multiStochasticExp (fun k s ω' ↦ r * H k s ω') T) P :=
      (integrable_and_integral_le_one_multiStochasticExp (fun k ↦ (hH k).const_mul r) T).1
    have hfactor := enorm_multiStochasticExp_smul_rpow_le hH (T := T)
      (u := r⁻¹) (v := (1 - r)⁻¹) (p := 1) (r := r) fun s q hq ↦ by
        rw [inv_inv, inv_inv, mul_one]
        have hnn : 0 ≤ (1 / 2) * (1 - r) ^ 2 * q :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hq
        linarith
    simp_rw [inv_inv] at hfactor
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj
      ((hZ_int.aemeasurable.ennreal_ofReal).pow_const r)
      ((hNov.aemeasurable.ennreal_ofReal).pow_const (1 - r))
    have hlint1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal E ^ r * ENNReal.ofReal C ^ (1 - r) := by
      have hlhs : (1 : ℝ≥0∞) =
          ∫⁻ ω, ENNReal.ofReal (multiStochasticExp (fun k s ω' ↦ r * H k s ω') T ω) ∂P := by
        rw [← ofReal_integral_eq_lintegral_ofReal hZ_r_int
          (.of_forall fun _ ↦ multiStochasticExp_nonneg _ _ _), h1, ENNReal.ofReal_one]
      have hrewE : (∫⁻ ω, ((ENNReal.ofReal (multiStochasticExp H T ω)) ^ r) ^ r⁻¹ ∂P) ^
            (1 / r⁻¹) = ENNReal.ofReal E ^ r := by
        rw [one_div, inv_inv, lintegral_congr fun ω ↦ by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one],
          ← ofReal_integral_eq_lintegral_ofReal hZ_int
            (.of_forall fun _ ↦ multiStochasticExp_nonneg _ _ _)]
      have hrewC : (∫⁻ ω, ((ENNReal.ofReal (Real.exp ((1 / 2) * multiQuadVar H T ω))) ^
            (1 - r)) ^ (1 - r)⁻¹ ∂P) ^ (1 / (1 - r)⁻¹) = ENNReal.ofReal C ^ (1 - r) := by
        rw [show (1 : ℝ) / (1 - r)⁻¹ = 1 - r by rw [one_div, inv_inv], lintegral_congr fun ω ↦ by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (sub_pos.mpr hr1).ne', ENNReal.rpow_one],
          ← ofReal_integral_eq_lintegral_ofReal hNov (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      calc (1 : ℝ≥0∞) = _ := hlhs
        _ ≤ _ := lintegral_mono_ae (hfactor.mono fun ω hω ↦ by
            simpa only [ENNReal.rpow_one, Real.eNorm_eq_ofReal (multiStochasticExp_nonneg _ _ _)]
              using hω)
        _ ≤ _ := by simpa only [Pi.mul_apply] using hhol
        _ = ENNReal.ofReal E ^ r * ENNReal.ofReal C ^ (1 - r) := by rw [hrewE, hrewC]
    rw [ENNReal.ofReal_rpow_of_nonneg hE_nonneg hr0.le,
      ENNReal.ofReal_rpow_of_nonneg hC_pos.le (sub_pos.mpr hr1).le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hE_nonneg _), ← ENNReal.ofReal_one] at hlint1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hE_nonneg _)
      (Real.rpow_nonneg hC_pos.le _))).mp hlint1
  have hE_pos : 0 < E := by
    by_contra hE0
    have hhalf := hr_ineq (r := 1 / 2) (by norm_num) (by norm_num)
    rw [le_antisymm (le_of_not_gt hE0) hE_nonneg, Real.zero_rpow (by norm_num), zero_mul] at hhalf
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ E ^ (1 - (n + 2 : ℝ)⁻¹) * C ^ (1 - (1 - (n + 2 : ℝ)⁻¹)))
      atTop (𝓝 E) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (n + 2 : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun n : ℕ ↦ 1 - (1 - (n + 2 : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_zero, mul_one] using
      ((Real.continuousAt_const_rpow hE_pos.ne').tendsto.comp h1).mul
        ((Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp h2)
  exact le_antisymm hle_one <| ge_of_tendsto hlim (.of_forall fun n ↦ by
    have hn : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    exact hr_ineq (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))
      (sub_lt_self 1 (inv_pos.mpr hn)))

/-- **Multi-dimensional Novikov criterion (probability measure)**: under Novikov's condition at
horizon `T`, `multiGirsanovMeasure H T` is a probability measure on `MultiWienerSpace κ`. -/
theorem isProbabilityMeasure_multiGirsanovMeasure_of_novikov {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ)) :
    IsProbabilityMeasure (multiGirsanovMeasure H T) :=
  isProbabilityMeasure_multiGirsanovMeasure_of_integral_eq_one
    (integrable_and_integral_le_one_multiStochasticExp hH T).1
    (integral_multiStochasticExp_eq_one_of_novikov hH hNov)

private lemma novikov_of_le {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T S : ℝ≥0} (hST : S ≤ T)
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ)) :
    Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H S ω)) (multiWienerMeasure κ) := by
  refine hNov.mono'
    ((Real.continuous_exp.comp_stronglyMeasurable
      ((((isStronglyPredictable_multiQuadVar (fun k ↦ (hH k).isStronglyPredictable)).stronglyAdapted
        S).mono ((multiWienerFiltration κ).le S)).const_mul (1 / 2 : ℝ))).aestronglyMeasurable) ?_
  filter_upwards [ae_monotone_multiQuadVar hH] with ω hmono
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmono hST) (by norm_num))

/-- Integrability of `multiQuadVar H T` under Novikov's exponential integrability condition. -/
theorem integrable_multiQuadVar_of_novikov {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ)) :
    Integrable (multiQuadVar H T) (multiWienerMeasure κ) := by
  refine (hNov.const_mul 2).mono'
    (((isStronglyPredictable_multiQuadVar (fun k ↦ (hH k).isStronglyPredictable)).stronglyAdapted
      T).mono ((multiWienerFiltration κ).le T)).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (multiQuadVar_nonneg H T ω)]
  have hexp := Real.add_one_le_exp ((1 / 2 : ℝ) * multiQuadVar H T ω)
  linarith [show multiQuadVar H T ω ≤ 2 * ((1 / 2 : ℝ) * multiQuadVar H T ω + 1) by linarith]

/-- Generalized dominated convergence for set integrals with convergent equal-integral majorants. -/
theorem tendsto_setIntegral_of_ae_tendsto_of_norm_le_eq_integral {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {f : ℕ → Ω → E} {g : Ω → E} {u : ℕ → Ω → ℝ} {v : Ω → ℝ}
    (hf_sm : ∀ n, AEStronglyMeasurable (f n) P) (hg_sm : AEStronglyMeasurable g P)
    (hu_int : ∀ n, Integrable (u n) P) (hv_int : Integrable v P)
    (hu_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ u n ω) (hv_nn : ∀ᵐ ω ∂P, 0 ≤ v ω)
    (hf_le : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ u n ω) (hg_le : ∀ᵐ ω ∂P, ‖g ω‖ ≤ v ω)
    (hf_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    (hu_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (v ω)))
    (hu_eq : ∀ n, ∫ ω, u n ω ∂P = ∫ ω, v ω ∂P) (A : Set Ω) :
    Tendsto (fun n ↦ ∫ ω in A, f n ω ∂P) atTop (𝓝 (∫ ω in A, g ω ∂P)) := by
  have hf_int (n : ℕ) : Integrable (f n) P := (hu_int n).mono' (hf_sm n) (hf_le n)
  have hg_int : Integrable g P := hv_int.mono' hg_sm hg_le
  have hdiff_int (n : ℕ) : Integrable (fun ω ↦ ‖f n ω - g ω‖) P := ((hf_int n).sub hg_int).norm
  have hdom_nn (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ u n ω + v ω - ‖f n ω - g ω‖ := by
    filter_upwards [hf_le n, hg_le] with ω h1 h2
    linarith [norm_sub_le (f n ω) (g ω)]
  have hfatou : ∫⁻ ω, ENNReal.ofReal (2 * v ω) ∂P ≤
      liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖) ∂P) atTop := by
    calc ∫⁻ ω, ENNReal.ofReal (2 * v ω) ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hf_ae, hu_ae] with ω hfω huω
          have h1 : Tendsto (fun n ↦ u n ω + v ω - ‖f n ω - g ω‖) atTop (𝓝 (2 * v ω)) := by
            have h2 := (huω.add (tendsto_const_nhds (x := v ω))).sub
              ((hfω.sub (tendsto_const_nhds (x := g ω))).norm)
            simpa only [sub_self, norm_zero, sub_zero, two_mul] using h2
          exact ((ENNReal.continuous_ofReal.tendsto _).comp h1).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦
            ENNReal.measurable_ofReal.comp_aemeasurable
              (((hu_int n).aestronglyMeasurable.add hv_int.aestronglyMeasurable).sub
                (hdiff_int n).aestronglyMeasurable).aemeasurable
  have hreal_liminf : ∀ n, ∫⁻ ω, ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖) ∂P =
      ENNReal.ofReal (2 * ∫ ω, v ω ∂P - ∫ ω, ‖f n ω - g ω‖ ∂P) := fun n ↦ by
    have huv : Integrable (fun ω ↦ u n ω + v ω) P := (hu_int n).add hv_int
    have hdom : Integrable (fun ω ↦ u n ω + v ω - ‖f n ω - g ω‖) P := huv.sub (hdiff_int n)
    rw [← ofReal_integral_eq_lintegral_ofReal hdom (hdom_nn n),
      integral_sub huv (hdiff_int n), integral_add (hu_int n) hv_int, hu_eq n, two_mul]
  have hL1_zero : Tendsto (fun n ↦ ∫ ω, ‖f n ω - g ω‖ ∂P) atTop (𝓝 0) := by
    have hv0 : 0 ≤ ∫ ω, v ω ∂P := integral_nonneg_of_ae hv_nn
    rcases eq_or_lt_of_le hv0 with h0 | hpos
    · have hv_zero : v =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hv_nn hv_int).mp h0.symm
      have hu_zero (n : ℕ) : u n =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hu_nn n) (hu_int n)).mp ((hu_eq n).trans h0.symm)
      refine tendsto_const_nhds.congr fun n ↦ (integral_eq_zero_of_ae ?_).symm
      filter_upwards [hv_zero, hu_zero n, hf_le n, hg_le] with ω hvz huz hfn hgn
      rw [Pi.zero_apply] at hvz huz
      have h1 : f n ω = 0 := norm_le_zero_iff.mp (huz ▸ hfn)
      have h2 : g ω = 0 := norm_le_zero_iff.mp (hvz ▸ hgn)
      simp [h1, h2]
    rw [Metric.tendsto_nhds]; intro ε hε
    have hlt : ENNReal.ofReal (2 * ∫ ω, v ω ∂P - ε) < ENNReal.ofReal (2 * ∫ ω, v ω ∂P) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have h2v_eq : ∫⁻ ω, ENNReal.ofReal (2 * v ω) ∂P = ENNReal.ofReal (2 * ∫ ω, v ω ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hv_int.const_mul 2)
        (hv_nn.mono fun ω h ↦ show (0 : ℝ) ≤ 2 * v ω by linarith), integral_const_mul]
    rw [h2v_eq] at hfatou
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hfatou)] with n hn
    rw [hreal_liminf n] at hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_contra hge; push Not at hge
    exact hn.not_ge (ENNReal.ofReal_le_ofReal (by linarith))
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hL1_zero.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm, ← integral_sub (hf_int n).integrableOn hg_int.integrableOn]
  calc ‖∫ ω in A, (f n ω - g ω) ∂P‖
      ≤ ∫ ω in A, ‖f n ω - g ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖f n ω - g ω‖ ∂P :=
        setIntegral_le_integral (hdiff_int n) (.of_forall fun _ ↦ norm_nonneg _)
    _ < ε := hn

/-- Set-integral martingale identity under `multiWienerMeasure κ` for
`jointLevyComplexExp θ (multiGirsanovDrift H T) u * multiStochasticExp H (min u T)` under
Novikov's condition at horizon `T`. -/
theorem setIntegral_jointLevyComplexExp_mul_min_of_novikov {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    (θ : κ → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set (MultiWienerSpace κ)} (hA : MeasurableSet[multiWienerFiltration κ s] A) :
    ∫ ω in A, jointLevyComplexExp θ (multiGirsanovDrift H T) t ω *
        (multiStochasticExp H (min t T) ω : ℂ) ∂(multiWienerMeasure κ) =
      ∫ ω in A, jointLevyComplexExp θ (multiGirsanovDrift H T) s ω *
          (multiStochasticExp H (min s T) ω : ℂ) ∂(multiWienerMeasure κ) := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let G : ℕ → κ → ℝ≥0 → MultiWienerSpace κ → ℝ :=
    fun n k r ω ↦ max (-(n : ℝ)) (min (n : ℝ) (H k r ω))
  obtain ⟨hG_loc, hG_abs, hdrift_ae, ψ, hψ, hZ_ae⟩ :=
    exists_seq_tendsto_ae_clamp_multiStochasticExp hH
      (integrable_multiQuadVar_of_novikov hH hNov) {s, t}
  let f (F : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : ℂ :=
    jointLevyComplexExp θ (multiGirsanovDrift F T) u ω * (multiStochasticExp F (min u T) ω : ℂ)
  have htend_u (u : ℝ≥0) (hu : u ∈ ({s, t} : Finset ℝ≥0)) :
      Tendsto (fun j ↦ ∫ ω in A, f (G (ψ j)) u ω ∂P) atTop (𝓝 (∫ ω in A, f H u ω ∂P)) := by
    let C_u : ℝ := Real.exp ((∑ k : κ, (θ k) ^ 2) * (u : ℝ) / 2)
    let u_seq (j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
      C_u * multiStochasticExp (G (ψ j)) (min u T) ω
    let u_lim (ω : MultiWienerSpace κ) : ℝ := C_u * multiStochasticExp H (min u T) ω
    have hnorm_seq (j : ℕ) (ω : MultiWienerSpace κ) : ‖f (G (ψ j)) u ω‖ ≤ u_seq j ω := by
      dsimp only [f, u_seq]
      rw [norm_mul, norm_jointLevyComplexExp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (multiStochasticExp_nonneg _ _ _)]
    have hnorm_lim (ω : MultiWienerSpace κ) : ‖f H u ω‖ ≤ u_lim ω := by
      dsimp only [f, u_lim]
      rw [norm_mul, norm_jointLevyComplexExp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (multiStochasticExp_nonneg _ _ _)]
    have hf_meas (j : ℕ) : AEStronglyMeasurable (f (G (ψ j)) u) P := by
      have hadp (k : κ) : Adapted ℱ (multiGirsanovDrift (G (ψ j)) T k) := fun r ↦
        (stronglyAdapted_multiGirsanovDrift (fun m ↦ (hG_loc (ψ j) m).isStronglyPredictable)
          T k r).measurable
      exact (((stronglyAdapted_jointLevyComplexExp hadp θ u).mono (ℱ.le u)).mul
        (Complex.continuous_ofReal.comp_stronglyMeasurable
          (((stronglyAdapted_multiStochasticExp (fun m ↦ (hG_loc (ψ j) m).isStronglyPredictable)
            (min u T)).mono (ℱ.le (min u T)))))).aestronglyMeasurable
    have hflim_meas : AEStronglyMeasurable (f H u) P := by
      have hadp (k : κ) : Adapted ℱ (multiGirsanovDrift H T k) := fun r ↦
        (stronglyAdapted_multiGirsanovDrift (fun m ↦ (hH m).isStronglyPredictable) T k r).measurable
      exact (((stronglyAdapted_jointLevyComplexExp hadp θ u).mono (ℱ.le u)).mul
        (Complex.continuous_ofReal.comp_stronglyMeasurable
          (((stronglyAdapted_multiStochasticExp (fun m ↦ (hH m).isStronglyPredictable)
            (min u T)).mono (ℱ.le (min u T)))))).aestronglyMeasurable
    have hu_int (j : ℕ) : Integrable (u_seq j) P := by
      simpa only [min_self] using ((martingale_multiStochasticExp_of_bdd_on_Ioc (hG_loc (ψ j))
        (min u T) fun k r _ ω ↦ hG_abs (ψ j) k r ω).1.integrable (min u T)).const_mul C_u
    have hulim_int : Integrable u_lim P :=
      (integrable_and_integral_le_one_multiStochasticExp hH (min u T)).1.const_mul C_u
    have hint_eq (j : ℕ) : ∫ ω, u_seq j ω ∂P = ∫ ω, u_lim ω ∂P := by
      dsimp only [u_seq, u_lim]
      rw [integral_const_mul, integral_const_mul,
        (martingale_multiStochasticExp_of_bdd_on_Ioc (hG_loc (ψ j)) (min u T)
          fun k r _ ω ↦ hG_abs (ψ j) k r ω).2,
        integral_multiStochasticExp_eq_one_of_novikov hH (novikov_of_le hH (min_le_right u T) hNov)]
    have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun j ↦ f (G (ψ j)) u ω) atTop (𝓝 (f H u ω)) := by
      have hall_drift : ∀ᵐ ω ∂P, ∀ k : κ,
          Tendsto (fun n ↦ multiGirsanovDrift (G n) T k u ω) atTop
            (𝓝 (multiGirsanovDrift H T k u ω)) :=
        ae_all_iff.mpr fun k ↦ (hdrift_ae k).mono fun _ h ↦ h u
      filter_upwards [hall_drift, hZ_ae u hu] with ω hd_k hZ_tend
      have hE_tend : Tendsto (fun j ↦ jointLevyComplexExp θ (multiGirsanovDrift (G (ψ j)) T) u ω)
          atTop (𝓝 (jointLevyComplexExp θ (multiGirsanovDrift H T) u ω)) := by
        simp_rw [jointLevyComplexExp_eq_exp]
        refine (Complex.continuous_exp.tendsto _).comp ((tendsto_const_nhds.mul ?_).add
          tendsto_const_nhds)
        have hS (T' : Finset κ) : Tendsto (fun j ↦ ∑ k ∈ T', (θ k : ℂ) *
            ((multiGirsanovDrift (G (ψ j)) T k u ω : ℝ) : ℂ)) atTop
            (𝓝 (∑ k ∈ T', (θ k : ℂ) * ((multiGirsanovDrift H T k u ω : ℝ) : ℂ))) := by
          induction T' using Finset.induction with
          | empty => simp
          | @insert a T' ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (tendsto_const_nhds.mul
              ((Complex.continuous_ofReal.tendsto _).comp ((hd_k a).comp hψ.tendsto_atTop))).add ih
        exact hS Finset.univ
      exact hE_tend.mul ((Complex.continuous_ofReal.tendsto _).comp hZ_tend)
    have hau_lim : ∀ᵐ ω ∂P, Tendsto (fun j ↦ u_seq j ω) atTop (𝓝 (u_lim ω)) := by
      filter_upwards [hZ_ae u hu] with ω hZ_tend
      exact tendsto_const_nhds.mul hZ_tend
    exact tendsto_setIntegral_of_ae_tendsto_of_norm_le_eq_integral hf_meas hflim_meas
      hu_int hulim_int
      (fun j ↦ .of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (multiStochasticExp_nonneg _ _ _))
      (.of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (multiStochasticExp_nonneg _ _ _))
      (fun j ↦ .of_forall (hnorm_seq j)) (.of_forall hnorm_lim) hae_lim hau_lim hint_eq A
  refine tendsto_nhds_unique (htend_u t (Finset.mem_insert_of_mem (Finset.mem_singleton_self t)))
    ((htend_u s (Finset.mem_insert_self s _)).congr fun j ↦ ?_)
  exact (setIntegral_jointLevyComplexExp_mul_min_of_bdd_on_Ioc (hG_loc (ψ j))
    (fun k r _ ω ↦ hG_abs (ψ j) k r ω) θ hst hA).symm

/-- **Martingale property of `t ↦ multiStochasticExp H (min t T)` under Novikov's condition**. -/
theorem martingale_multiStochasticExp_min_of_novikov {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ)) :
    Martingale (fun t ↦ multiStochasticExp H (min t T))
      (multiWienerFiltration κ) (multiWienerMeasure κ) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  have hadp : StronglyAdapted ℱ (fun t ↦ multiStochasticExp H (min t T)) := fun t ↦
    (stronglyAdapted_multiStochasticExp (fun k ↦ (hH k).isStronglyPredictable) (min t T)).mono
      (ℱ.mono (min_le_left t T))
  have hint (t : ℝ≥0) : Integrable (multiStochasticExp H (min t T)) P :=
    (integrable_and_integral_le_one_multiStochasticExp hH (min t T)).1
  refine ⟨hadp, fun {s t} hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun A _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ ?_)
    (hadp s).aestronglyMeasurable).symm
  have hC := setIntegral_jointLevyComplexExp_mul_min_of_novikov hH hNov 0 hst hA
  have hsimp (u : ℝ≥0) : (fun ω ↦ jointLevyComplexExp (0 : κ → ℝ) (multiGirsanovDrift H T) u ω *
      (multiStochasticExp H (min u T) ω : ℂ)) = fun ω ↦ (multiStochasticExp H (min u T) ω : ℂ) :=
    funext fun _ ↦ by simp
  simp_rw [hsimp] at hC
  simpa only [integral_complex_ofReal, Complex.ofReal_re] using (congrArg Complex.re hC).symm

/-- **Joint complex Lévy exponential martingale under `multiGirsanovMeasure H T` (Novikov)**:
for every `θ : κ → ℝ`, `jointLevyComplexExp θ (multiGirsanovDrift H T)` is a complex
`(multiWienerFiltration κ, multiGirsanovMeasure H T)`-martingale. -/
theorem martingale_jointLevyComplexExp_multiGirsanovDrift_of_novikov {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    (θ : κ → ℝ) :
    Martingale (jointLevyComplexExp θ (multiGirsanovDrift H T))
      (multiWienerFiltration κ) (multiGirsanovMeasure H T) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let Q := multiGirsanovMeasure H T
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  have hmart := martingale_multiStochasticExp_min_of_novikov hH hNov
  have hZT_int : Integrable (multiStochasticExp H T) P := by
    simpa only [min_self] using hmart.integrable T
  have hadp (k : κ) : Adapted ℱ (multiGirsanovDrift H T k) := fun t ↦
    (stronglyAdapted_multiGirsanovDrift (fun j ↦ (hH j).isStronglyPredictable) T k t).measurable
  have hlevy_sm : StronglyAdapted ℱ (jointLevyComplexExp θ (multiGirsanovDrift H T)) :=
    stronglyAdapted_jointLevyComplexExp hadp θ
  have hlevy_int_Q (u : ℝ≥0) :
      Integrable (jointLevyComplexExp θ (multiGirsanovDrift H T) u) Q :=
    integrable_jointLevyComplexExp hadp θ u
  have hbayes (u : ℝ≥0) {A : Set (MultiWienerSpace κ)} (hA : MeasurableSet[ℱ u] A) :
      ∫ ω in A, jointLevyComplexExp θ (multiGirsanovDrift H T) u ω ∂Q =
        ∫ ω in A, jointLevyComplexExp θ (multiGirsanovDrift H T) u ω *
          (multiStochasticExp H (min u T) ω : ℂ) ∂P := by
    rw [setIntegral_multiGirsanovMeasure_eq (fun k ↦ (hH k).isStronglyPredictable) T
      (ℱ.le u A hA)]
    let B : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
    have hpull := condExp_stronglyMeasurable_bilin_of_bound B (ℱ.le u) (hlevy_sm u) hZT_int
      (Real.exp ((∑ k : κ, (θ k) ^ 2) * (u : ℝ) / 2))
      (.of_forall fun ω ↦ le_of_eq (norm_jointLevyComplexExp θ (multiGirsanovDrift H T) u ω))
    have hcond_Z : P[multiStochasticExp H T | ℱ u] =ᵐ[P] multiStochasticExp H (min u T) := by
      have hmax : min (max u T) T = T := min_eq_right (le_max_right u T)
      simpa only [hmax] using hmart.condExp_ae_eq (le_max_left u T)
    have hint_prod : Integrable (fun ω ↦ multiStochasticExp H T ω •
        jointLevyComplexExp θ (multiGirsanovDrift H T) u ω) P :=
      (hZT_int.const_mul (Real.exp ((∑ k : κ, (θ k) ^ 2) * (u : ℝ) / 2))).mono'
        (hZT_int.aestronglyMeasurable.smul
          ((hlevy_sm u).mono (ℱ.le u)).aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (multiStochasticExp_nonneg H T ω),
            norm_jointLevyComplexExp θ (multiGirsanovDrift H T) u ω, mul_comm])
    rw [← setIntegral_condExp (ℱ.le u) hint_prod hA]
    refine setIntegral_congr_ae (ℱ.le u A hA) ?_
    filter_upwards [hpull, hcond_Z] with ω hp hcZ _
    dsimp only [B, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at hp
    rw [hp, hcZ, Complex.real_smul, mul_comm]
  refine ⟨hlevy_sm, fun {s t} hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hlevy_int_Q t)
    (fun A _ _ ↦ (hlevy_int_Q s).integrableOn) (fun A hA _ ↦ ?_)
    (hlevy_sm s).aestronglyMeasurable).symm
  rw [hbayes s hA, hbayes t (ℱ.mono hst A hA)]
  exact (setIntegral_jointLevyComplexExp_mul_min_of_novikov hH hNov θ hst hA).symm

/-- **Multi-dimensional Girsanov Theorem under Novikov's condition**: under
`multiGirsanovMeasure H T`, each coordinate `multiGirsanovDrift H T k` is a filtered pre-Brownian
motion relative to `multiWienerFiltration κ` and a continuous-path Brownian motion
(`IsBrownianReal`). -/
theorem isFilteredPreBrownianReal_multiGirsanovDrift_of_novikov {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    (k : κ) :
    IsFilteredPreBrownianReal (multiWienerFiltration κ) (multiGirsanovDrift H T k)
        (multiGirsanovMeasure H T) ∧
      IsBrownianReal (multiGirsanovDrift H T k) (multiGirsanovMeasure H T) := by
  classical
  let Q := multiGirsanovMeasure H T
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  have hadp : Adapted (multiWienerFiltration κ) (multiGirsanovDrift H T k) := fun t ↦
    (stronglyAdapted_multiGirsanovDrift (fun j ↦ (hH j).isStronglyPredictable) T k t).measurable
  have h0 : multiGirsanovDrift H T k 0 =ᵐ[Q] 0 := .of_forall (multiGirsanovDrift_zero H T k)
  have hfilt :
      IsFilteredPreBrownianReal (multiWienerFiltration κ) (multiGirsanovDrift H T k) Q := by
    refine (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp hadp h0).mpr fun r ↦ ?_
    have hm := martingale_jointLevyComplexExp_multiGirsanovDrift_of_novikov hH hNov
      (Function.update 0 k r)
    have heq : jointLevyComplexExp (Function.update 0 k r) (multiGirsanovDrift H T) =
        levyComplexExp r (multiGirsanovDrift H T k) := by
      ext t ω
      rw [jointLevyComplexExp_apply, Finset.prod_eq_single k
        (fun j _ hjk ↦ by
          rw [Function.update_of_ne hjk, Pi.zero_apply, levyComplexExp_zero_left]; rfl)
        (fun h ↦ absurd (Finset.mem_univ k) h), Function.update_self]
    rwa [heq] at hm
  exact ⟨hfilt, ⟨hfilt.toIsPreBrownianReal,
    (multiGirsanovMeasure_absolutelyContinuous H T) (ae_continuous_multiGirsanovDrift hH T k)⟩⟩


end MultiNovikovAndGirsanov

end ProbabilityTheory
