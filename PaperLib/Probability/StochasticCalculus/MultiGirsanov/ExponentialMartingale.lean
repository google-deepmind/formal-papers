module

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.StochasticCalculus.LevyCharacterization.ExponentialMartingale

import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Conditional.Exponential
import TauCeti.Probability.Independence.CondExp

/-!
# Multi-Dimensional Doléans–Dade Exponential and Martingale Moment Bounds

This submodule develops `ProbabilityTheory.multiStochasticExp`,
`ProbabilityTheory.multiGirsanovDrift`, `ProbabilityTheory.multiGirsanovMeasure`, and
`ProbabilityTheory.jointLevyComplexExp` on `MultiWienerSpace κ` (`[Fintype κ]`):

1. **Definitions and core API**: `@[simp]`/`_def` unfolding lemmas, strict positivity,
   `multiWienerFiltration κ`-adaptedness and predictability, everywhere sample-path continuity of
   `multiGirsanovDrift H T k` under boundedness on `(0, T] × Ω`, mutual absolute continuity, and
   set-integral change of variables.
2. **Finite `Lᵖ` moments and true martingale property**: for `LocallyBrownianIntegrable` drifts
   uniformly bounded on `(0, T] × Ω`, `multiStochasticExp H T ∈ L^p(multiWienerMeasure κ)` for every
   `p : ℝ≥0`, and `t ↦ multiStochasticExp H (min t T)` is a true `(multiWienerFiltration κ, P)`-
   martingale with `∫ multiStochasticExp H T = 1`, obtained by passing common-grid simple-holding
   joint complex exponential martingales through a uniform `L²` bound.

## Main declarations

* `ProbabilityTheory.multiStochasticExp`, `ProbabilityTheory.multiGirsanovDrift`,
  `ProbabilityTheory.multiGirsanovMeasure`, `ProbabilityTheory.jointLevyComplexExp`.
* `ProbabilityTheory.memLp_multiStochasticExp_min_of_bdd`,
  `ProbabilityTheory.memLp_multiStochasticExp_of_bdd`,
  `ProbabilityTheory.setIntegral_jointLevyComplexExp_mul_min_of_bdd_on_Ioc`,
  `ProbabilityTheory.martingale_multiStochasticExp_of_bdd_on_Ioc`,
  `ProbabilityTheory.isProbabilityMeasure_multiGirsanovMeasure`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Section 1: Multi-Dimensional Exponential, Drifted Process, and Tilted Measure API -/

section BasicAPI

variable {κ : Type*}

/-- Multi-dimensional Doléans–Dade stochastic exponential
$\prod_{k \in \kappa} \mathcal{E}(H^{(k)} \bullet W^{(k)})_t$ on `MultiWienerSpace κ`. -/
def multiStochasticExp [Fintype κ] (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
  ∏ k : κ, (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k) t ω

/-- Definitional unfolding lemma for `ProbabilityTheory.multiStochasticExp`. -/
theorem multiStochasticExp_def [Fintype κ] (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) :
    multiStochasticExp H = fun t ω ↦
      ∏ k : κ, (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k) t ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.multiStochasticExp`. -/
@[simp, grind =]
theorem multiStochasticExp_apply [Fintype κ] (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    multiStochasticExp H t ω =
      ∏ k : κ, (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k) t ω := rfl

/-- `multiStochasticExp H t ω` is everywhere strictly positive. -/
theorem multiStochasticExp_pos [Fintype κ] (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : 0 < multiStochasticExp H t ω :=
  Finset.prod_pos fun k _ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp_pos (H k) t ω

/-- `multiStochasticExp H t ω` is everywhere nonnegative. -/
theorem multiStochasticExp_nonneg [Fintype κ] (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : 0 ≤ multiStochasticExp H t ω :=
  (multiStochasticExp_pos H t ω).le

/-- At time `0`, `multiStochasticExp H 0` equals `1` almost surely under `multiWienerMeasure κ`
whenever each `H k` is `LocallyBrownianIntegrable`. -/
theorem multiStochasticExp_zero_time_ae_eq [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k)) :
    multiStochasticExp H 0 =ᵐ[multiWienerMeasure κ] 1 := by
  have hall : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ k : κ,
      (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k) 0 ω = 1 :=
    ae_all_iff.mpr fun k ↦
      (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp_zero_time_ae_eq
        (.of_forall (continuous_multiWienerCoord k)) (hH k)
  filter_upwards [hall] with ω hω
  rw [multiStochasticExp_apply, Pi.one_apply]
  exact Finset.prod_eq_one fun k _ ↦ hω k

/-- For zero drift, `multiStochasticExp 0` is indistinguishable from `1`. -/
theorem multiStochasticExp_zero_indist [Fintype κ] :
    multiStochasticExp (0 : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) ≡ᵐ[multiWienerMeasure κ] 1 := by
  have hall : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ (k : κ) (t : ℝ≥0),
      (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp 0 t ω = 1 :=
    ae_all_iff.mpr fun k ↦
      (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp_zero_indist
        (.of_forall (continuous_multiWienerCoord k))
  filter_upwards [hall] with ω hω t
  rw [multiStochasticExp_apply, Pi.one_apply, Pi.one_apply]
  exact Finset.prod_eq_one fun k _ ↦ hω k t

/-- Strong `multiWienerFiltration κ`-adaptedness of `multiStochasticExp H` when every `H k` is
strongly predictable. -/
theorem stronglyAdapted_multiStochasticExp [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k)) :
    StronglyAdapted (multiWienerFiltration κ) (multiStochasticExp H) := fun t ↦
  Finset.stronglyMeasurable_fun_prod _ fun k _ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).stronglyAdapted_stochasticExp (hH k) t

/-- Strong predictability of `multiStochasticExp H` when every `H k` is strongly predictable. -/
theorem isStronglyPredictable_multiStochasticExp [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k)) :
    IsStronglyPredictable (multiWienerFiltration κ) (multiStochasticExp H) :=
  Finset.stronglyMeasurable_fun_prod _ fun k _ ↦
    (isFilteredPreBrownianReal_multiWienerCoord k).isStronglyPredictable_stochasticExp (hH k)

/-- Almost-sure sample-path continuity of `multiStochasticExp H` under `multiWienerMeasure κ`. -/
theorem ae_continuous_multiStochasticExp [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k)) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t ↦ multiStochasticExp H t ω) := by
  have hall : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ k : κ,
      Continuous (fun t ↦
        (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k) t ω) :=
    ae_all_iff.mpr fun k ↦
      (isFilteredPreBrownianReal_multiWienerCoord k).ae_continuous_stochasticExp
        (.of_forall (continuous_multiWienerCoord k)) (hH k)
  filter_upwards [hall] with ω hω
  dsimp only [multiStochasticExp]
  fun_prop

/-- Coordinatewise drift-compensated process
$W^{H, k}_t(\omega) = W^{(k)}_t(\omega) - \int_0^{t \wedge T} H^{(k)}_s(\omega)\,\mathrm{d}s$
on `MultiWienerSpace κ`. -/
def multiGirsanovDrift (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (T : ℝ≥0) (k : κ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
  girsanovDrift (multiWienerCoord k) (H k) T t ω

/-- Definitional unfolding lemma for `ProbabilityTheory.multiGirsanovDrift`. -/
theorem multiGirsanovDrift_def (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (T : ℝ≥0) (k : κ) :
    multiGirsanovDrift H T k = girsanovDrift (multiWienerCoord k) (H k) T := rfl

/-- Pointwise evaluation of `ProbabilityTheory.multiGirsanovDrift`. -/
@[simp, grind =]
theorem multiGirsanovDrift_apply (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (T : ℝ≥0) (k : κ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    multiGirsanovDrift H T k t ω =
      multiWienerCoord k t ω - ∫ s in Set.Ioc 0 (min t T), H k s ω ∂nnvolume := by
  simp [multiGirsanovDrift, girsanovDrift_apply]

/-- At time `0`, `multiGirsanovDrift H T k 0 ω` vanishes everywhere. -/
theorem multiGirsanovDrift_zero (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (T : ℝ≥0) (k : κ)
    (ω : MultiWienerSpace κ) : multiGirsanovDrift H T k 0 ω = 0 := by
  simp [multiGirsanovDrift_apply]

/-- For zero drift, `multiGirsanovDrift 0 T k` equals `multiWienerCoord k`. -/
@[simp]
theorem multiGirsanovDrift_zero_drift (T : ℝ≥0) (k : κ) :
    multiGirsanovDrift (0 : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) T k = multiWienerCoord k := by
  ext t ω; simp [multiGirsanovDrift_apply]

/-- Strong `multiWienerFiltration κ`-adaptedness of `multiGirsanovDrift H T k`. -/
theorem stronglyAdapted_multiGirsanovDrift
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k)) (T : ℝ≥0) (k : κ) :
    StronglyAdapted (multiWienerFiltration κ) (multiGirsanovDrift H T k) :=
  stronglyAdapted_girsanovDrift (fun t ↦ (adapted_multiWienerCoord k t).stronglyMeasurable)
    (hH k) T

/-- Almost-sure sample-path continuity of `multiGirsanovDrift H T k`. -/
theorem ae_continuous_multiGirsanovDrift [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    (T : ℝ≥0) (k : κ) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t ↦ multiGirsanovDrift H T k t ω) :=
  ae_continuous_girsanovDrift (.of_forall (continuous_multiWienerCoord k)) (hH k) T

/-- Everywhere sample-path continuity of `multiGirsanovDrift H T k` whenever `H k` is strongly
predictable and bounded on `(0, T] × Ω`. -/
theorem continuous_multiGirsanovDrift_of_bdd_on_Ioc
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K)
    (k : κ) (ω : MultiWienerSpace κ) :
    Continuous (fun t ↦ multiGirsanovDrift H T k t ω) := by
  let g (s : ℝ≥0) : ℝ := if s ∈ Set.Ioc 0 T then H k s ω else 0
  have hg_meas : Measurable g := by
    have hH_meas : Measurable (fun s : ℝ≥0 ↦ H k s ω) :=
      ((hH k).mono (multiWienerFiltration κ).predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)
    exact hH_meas.ite measurableSet_Ioc measurable_const
  have hg_bdd (s : ℝ≥0) : ‖g s‖ ≤ max K 0 := by
    dsimp only [g]
    split_ifs with hs
    · exact (hbdd k s hs ω).trans (le_max_left K 0)
    · simpa only [norm_zero] using le_max_right K 0
  have hg_int (u : ℝ≥0) : IntegrableOn g (Set.Ioc 0 u) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      hg_meas.aestronglyMeasurable (max K 0) (.of_forall hg_bdd)
  have heq (t : ℝ≥0) :
      ∫ s in Set.Ioc 0 (min t T), H k s ω ∂nnvolume = ∫ s in Set.Ioc 0 t, g s ∂nnvolume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := min t T)) (min_le_left t T),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hg_int t).mono_set (Set.Ioc_subset_Ioc_right (min_le_left t T)))
        ((hg_int t).mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := min t T))))]
    have h1 : ∫ s in Set.Ioc 0 (min t T), g s ∂nnvolume =
        ∫ s in Set.Ioc 0 (min t T), H k s ω ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp [g, hs.1, hs.2.trans (min_le_right t T)]
    have h2 : ∫ s in Set.Ioc (min t T) t, g s ∂nnvolume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        have hnot : s ∉ Set.Ioc 0 T := fun hsT ↦ hs.1.not_ge (le_min hs.2 hsT.2)
        dsimp only [g]; rw [ite_eq_right hnot]
    rw [h1, h2, add_zero]
  simp_rw [multiGirsanovDrift_apply, heq]
  exact (continuous_multiWienerCoord k ω).sub (continuous_integral_Ioc_of_forall_integrable hg_int)

/-- Multi-dimensional Girsanov tilted measure
$\mathrm{d}\mathbb{Q} = \mathcal{E}(H \bullet W)_T\,\mathrm{d}\mathbb{P}$ on
`MultiWienerSpace κ`. -/
def multiGirsanovMeasure [Fintype κ] (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (T : ℝ≥0) :
    Measure (MultiWienerSpace κ) :=
  girsanovMeasure (multiWienerMeasure κ) (multiStochasticExp H) T

/-- Definitional unfolding lemma for `ProbabilityTheory.multiGirsanovMeasure`. -/
theorem multiGirsanovMeasure_def [Fintype κ] (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (T : ℝ≥0) :
    multiGirsanovMeasure H T =
      girsanovMeasure (multiWienerMeasure κ) (multiStochasticExp H) T := rfl

/-- Evaluation of `multiGirsanovMeasure H T` on a measurable set `s`. -/
@[simp, grind =]
theorem multiGirsanovMeasure_apply [Fintype κ] (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (T : ℝ≥0)
    {s : Set (MultiWienerSpace κ)} (hs : MeasurableSet s) :
    multiGirsanovMeasure H T s =
      ∫⁻ ω in s, ENNReal.ofReal (multiStochasticExp H T ω) ∂(multiWienerMeasure κ) :=
  girsanovMeasure_apply (multiWienerMeasure κ) (multiStochasticExp H) T hs

/-- `multiGirsanovMeasure H T` is always absolutely continuous with respect to
`multiWienerMeasure κ`. -/
theorem multiGirsanovMeasure_absolutelyContinuous [Fintype κ]
    (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (T : ℝ≥0) :
    multiGirsanovMeasure H T ≪ multiWienerMeasure κ :=
  girsanovMeasure_absolutelyContinuous _ _ _

/-- `multiWienerMeasure κ` is absolutely continuous with respect to `multiGirsanovMeasure H T`
whenever each `H k` is strongly predictable. -/
theorem absolutelyContinuous_multiGirsanovMeasure [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k)) (T : ℝ≥0) :
    multiWienerMeasure κ ≪ multiGirsanovMeasure H T :=
  absolutelyContinuous_girsanovMeasure
    ((stronglyAdapted_multiStochasticExp hH T).mono
      ((multiWienerFiltration κ).le T)).measurable.aemeasurable
    (.of_forall fun ω ↦ multiStochasticExp_pos H T ω)

/-- `multiGirsanovMeasure H T` is a probability measure whenever `multiStochasticExp H T` is
integrable and has expectation `1`. -/
theorem isProbabilityMeasure_multiGirsanovMeasure_of_integral_eq_one [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ} {T : ℝ≥0}
    (hZ_int : Integrable (multiStochasticExp H T) (multiWienerMeasure κ))
    (hZ_one : ∫ ω, multiStochasticExp H T ω ∂(multiWienerMeasure κ) = 1) :
    IsProbabilityMeasure (multiGirsanovMeasure H T) :=
  isProbabilityMeasure_girsanovMeasure hZ_int
    (.of_forall fun ω ↦ multiStochasticExp_nonneg H T ω) hZ_one

/-- Set-integral change of variables under `multiGirsanovMeasure H T`. -/
theorem setIntegral_multiGirsanovMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype κ] {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k)) (T : ℝ≥0)
    {A : Set (MultiWienerSpace κ)} (hA : MeasurableSet A) (f : MultiWienerSpace κ → E) :
    ∫ ω in A, f ω ∂(multiGirsanovMeasure H T) =
      ∫ ω in A, (multiStochasticExp H T ω) • f ω ∂(multiWienerMeasure κ) :=
  setIntegral_girsanovMeasure_eq
    ((stronglyAdapted_multiStochasticExp hH T).mono
      ((multiWienerFiltration κ).le T)).measurable.aemeasurable
    (.of_forall fun ω ↦ multiStochasticExp_nonneg H T ω) hA f

/-- Joint complex Lévy exponential process
$\prod_{k \in \kappa} \exp(i \theta_k Y^{(k)}_t + \frac{1}{2}\theta_k^2 t)$. -/
def jointLevyComplexExp [Fintype κ] {Ω : Type*} (θ : κ → ℝ) (Y : κ → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℂ :=
  ∏ k : κ, levyComplexExp (θ k) (Y k) t ω

/-- Definitional unfolding lemma for `ProbabilityTheory.jointLevyComplexExp`. -/
theorem jointLevyComplexExp_def [Fintype κ] {Ω : Type*} (θ : κ → ℝ) (Y : κ → ℝ≥0 → Ω → ℝ) :
    jointLevyComplexExp θ Y = fun t ω ↦ ∏ k : κ, levyComplexExp (θ k) (Y k) t ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.jointLevyComplexExp`. -/
@[simp, grind =]
theorem jointLevyComplexExp_apply [Fintype κ] {Ω : Type*} (θ : κ → ℝ) (Y : κ → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    jointLevyComplexExp θ Y t ω = ∏ k : κ, levyComplexExp (θ k) (Y k) t ω := rfl

/-- Exact complex-exponential formula for `jointLevyComplexExp`. -/
theorem jointLevyComplexExp_eq_exp [Fintype κ] {Ω : Type*} (θ : κ → ℝ) (Y : κ → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    jointLevyComplexExp θ Y t ω =
      Complex.exp (Complex.I * ∑ k : κ, (θ k : ℂ) * (Y k t ω : ℂ) +
        (1 / 2 : ℂ) * (∑ k : κ, (θ k : ℂ) ^ 2) * t) := by
  simp only [jointLevyComplexExp_apply, levyComplexExp_apply, ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- Constant modulus of `jointLevyComplexExp θ Y t ω`. -/
theorem norm_jointLevyComplexExp [Fintype κ] {Ω : Type*} (θ : κ → ℝ) (Y : κ → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    ‖jointLevyComplexExp θ Y t ω‖ = Real.exp ((∑ k : κ, (θ k) ^ 2) * (t : ℝ) / 2) := by
  rw [jointLevyComplexExp_apply, norm_prod]
  simp only [norm_levyComplexExp, ← Real.exp_sum, ← Finset.sum_mul, ← Finset.sum_div]

/-- Strong adaptedness of `jointLevyComplexExp θ Y`. -/
theorem stronglyAdapted_jointLevyComplexExp [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Y : κ → ℝ≥0 → Ω → ℝ} (hY : ∀ k, Adapted ℱ (Y k)) (θ : κ → ℝ) :
    StronglyAdapted ℱ (jointLevyComplexExp θ Y) := fun t ↦
  Finset.stronglyMeasurable_fun_prod _ fun k _ ↦ (hY k).stronglyAdapted_levyComplexExp (θ k) t

/-- Integrability of `jointLevyComplexExp θ Y t` under any finite measure. -/
theorem integrable_jointLevyComplexExp [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {Y : κ → ℝ≥0 → Ω → ℝ}
    (hY : ∀ k, Adapted ℱ (Y k)) (θ : κ → ℝ) (t : ℝ≥0) :
    Integrable (jointLevyComplexExp θ Y t) P :=
  Integrable.of_bound
    ((stronglyAdapted_jointLevyComplexExp hY θ t).mono (ℱ.le t)).aestronglyMeasurable
    (Real.exp ((∑ k : κ, (θ k) ^ 2) * (t : ℝ) / 2))
    (.of_forall fun ω ↦ le_of_eq (norm_jointLevyComplexExp θ Y t ω))

end BasicAPI

/-! ### Section 2: `Lᵖ` Moment Bounds and Common-Grid Martingale Theorem -/

section MomentsAndMartingale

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
        exact mul_le_mul (hk₀ j (Finset.mem_univ j)) ih (Finset.prod_nonneg fun i _ ↦ hx i) (hx k₀)
    simpa using hS Finset.univ
  calc (∏ k : κ, x k) ^ r
      ≤ ((x k₀) ^ (Fintype.card κ)) ^ r :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun k _ ↦ hx k) hprod hr
    _ = (x k₀) ^ (r * (Fintype.card κ : ℝ)) := by
        rw [← Real.rpow_natCast (x k₀), ← Real.rpow_mul (hx k₀), mul_comm]
    _ ≤ ∑ k : κ, (x k) ^ (r * (Fintype.card κ : ℝ)) :=
        Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg (hx k) _) (Finset.mem_univ k₀)

/-- **`Lᵖ` integrability of `multiStochasticExp H (min t T)` for every finite `p : ℝ≥0`**:
if each `H k` is `LocallyBrownianIntegrable` and uniformly bounded by `K` on `(0, T] × Ω`, then
`multiStochasticExp H (min t T) ∈ L^p(multiWienerMeasure κ)` for every `t : ℝ≥0` and
`p : ℝ≥0`. -/
theorem memLp_multiStochasticExp_min_of_bdd {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K)
    (t : ℝ≥0) (p : ℝ≥0) :
    MemLp (multiStochasticExp H (min t T)) p (multiWienerMeasure κ) := by
  let P := multiWienerMeasure κ
  have hsm : AEStronglyMeasurable (multiStochasticExp H (min t T)) P :=
    ((stronglyAdapted_multiStochasticExp (fun k ↦ (hH k).isStronglyPredictable) (min t T)).mono
      ((multiWienerFiltration κ).le (min t T))).aestronglyMeasurable
  rcases isEmpty_or_nonempty κ with h_empty | h_nonempty
  · have h1 : multiStochasticExp H (min t T) = fun _ ↦ 1 := by
      ext ω; simp [multiStochasticExp_apply]
    rw [h1]; exact memLp_const 1
  · let r : ℝ := max 1 (p : ℝ)
    have hr1 : 1 ≤ r := le_max_left 1 (p : ℝ)
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hp_le : (p : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_right 1 (p : ℝ))
    let d : ℕ := Fintype.card κ
    have hd_pos : 1 ≤ d := Fintype.card_pos
    have hrd1 : 1 ≤ r * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      nlinarith
    have hterm_int (k : κ) : Integrable (fun ω ↦
        ((isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k)
          (min t T) ω) ^ (r * (d : ℝ))) P := by
      have hbdd_min : ∀ s ∈ Set.Ioc 0 (min t T), ∀ ω, |H k s ω| ≤ K := fun s hs ω ↦
        hbdd k s ⟨hs.1, hs.2.trans (min_le_right t T)⟩ ω
      have hW_k := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
      have hmem := (hW_k.martingale_stochasticExp_of_bdd_on_Ioc
        (.of_forall (continuous_multiWienerCoord k)) (hH k) (min t T) hbdd_min).1
        (r * (d : ℝ)) hrd1 |>.1
      have hnorm := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by positivity)] at hnorm
      refine hnorm.congr (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (hW_k.stochasticExp_nonneg _ _ _)]
    have hsum_int : Integrable (fun ω ↦ ∑ k : κ,
        ((isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k)
          (min t T) ω) ^ (r * (d : ℝ))) P :=
      integrable_finsetSum _ fun k _ ↦ hterm_int k
    have hZ_r_int : Integrable (fun ω ↦ ‖multiStochasticExp H (min t T) ω‖ ^ r) P :=
      hsum_int.mono'
        ((Real.continuous_rpow_const hr_pos.le).comp_aestronglyMeasurable hsm.norm)
        (.of_forall fun ω ↦ by
          have hnn : 0 ≤ multiStochasticExp H (min t T) ω := multiStochasticExp_nonneg H (min t T) ω
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            Real.norm_eq_abs, abs_of_nonneg hnn]
          exact prod_rpow_le_sum_rpow_card _ (fun k ↦
            (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp_nonneg _ _ _) hr_pos.le)
    have hmem_r : MemLp (multiStochasticExp H (min t T)) (ENNReal.ofReal r) P := by
      rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hr_pos),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
        ENNReal.ofReal_ne_top hsm, ENNReal.toReal_ofReal hr_pos.le]
      refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr_pos.le) (ne_of_lt ?_)
      rw [lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal (multiStochasticExp_nonneg _ _ _),
          ENNReal.ofReal_rpow_of_pos (multiStochasticExp_pos _ _ _)],
        ← ofReal_integral_eq_lintegral_ofReal
          (hZ_r_int.congr (.of_forall fun ω ↦ by
            dsimp only
            rw [Real.norm_eq_abs, abs_of_nonneg (multiStochasticExp_nonneg _ _ _)]))
          (.of_forall fun _ ↦ Real.rpow_nonneg (multiStochasticExp_nonneg _ _ _) _)]
      exact ENNReal.ofReal_lt_top
    exact hmem_r.mono_exponent hp_le

/-- **`Lᵖ` integrability of `multiStochasticExp H T` for every finite `p : ℝ≥0`**:
under `LocallyBrownianIntegrable` drifts uniformly bounded on `(0, T] × Ω`,
`multiStochasticExp H T ∈ L^p(multiWienerMeasure κ)` for every `p : ℝ≥0`. -/
theorem memLp_multiStochasticExp_of_bdd {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K) (p : ℝ≥0) :
    MemLp (multiStochasticExp H T) p (multiWienerMeasure κ) := by
  simpa only [min_self] using memLp_multiStochasticExp_min_of_bdd hH hbdd T p

section PrivateHelpers

/-- Auxiliary complex exponential process `exp (i θ (W_t - ∫_0^t H_s ds) + θ² t / 2) * Z_t`. -/
private def girsanovComplexExp {Ω : Type*} (W H Z : ℝ≥0 → Ω → ℝ) (θ : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * θ * ((W t ω - ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume : ℝ) : ℂ) +
    (1 / 2 : ℂ) * θ ^ 2 * t) * (Z t ω : ℂ)

private lemma norm_girsanovComplexExp {Ω : Type*} {W H Z : ℝ≥0 → Ω → ℝ} {θ : ℝ} {t : ℝ≥0}
    {ω : Ω} (hZ : 0 ≤ Z t ω) :
    ‖girsanovComplexExp W H Z θ t ω‖ = Real.exp ((1 / 2) * θ ^ 2 * (t : ℝ)) * Z t ω := by
  rw [girsanovComplexExp, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hZ]
  congr 2
  simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, pow_two]

private def jointGirsanovComplexExp {κ : Type*} [Fintype κ]
    (H Z : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (θ : κ → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : ℂ :=
  ∏ k : κ, girsanovComplexExp (multiWienerCoord k) (H k) (Z k) (θ k) t ω

private lemma norm_jointGirsanovComplexExp {κ : Type*} [Fintype κ]
    {H Z : κ → ℝ≥0 → MultiWienerSpace κ → ℝ} {θ : κ → ℝ} {t : ℝ≥0}
    {ω : MultiWienerSpace κ} (hZ : ∀ k, 0 ≤ Z k t ω) :
    ‖jointGirsanovComplexExp H Z θ t ω‖ =
      Real.exp ((1 / 2) * (∑ k : κ, (θ k) ^ 2) * (t : ℝ)) * ∏ k : κ, Z k t ω := by
  rw [jointGirsanovComplexExp, norm_prod]
  simp_rw [fun k ↦ norm_girsanovComplexExp (W := multiWienerCoord k) (H := H k) (Z := Z k) (hZ k)]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 1
  simp [← Finset.mul_sum, ← Finset.sum_mul]

private lemma isStronglyPredictable_const_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} :
    IsStronglyPredictable ℱ (1 : ℝ≥0 → Ω → ℝ) :=
  show StronglyMeasurable[ℱ.predictable] (Function.uncurry (1 : ℝ≥0 → Ω → ℝ)) from
    stronglyMeasurable_const

private lemma girsanovComplexExp_stronglyAdapted {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k)) (θ : κ → ℝ)
    (k : κ) (u : ℝ≥0) :
    StronglyMeasurable[multiWienerFiltration κ u]
      (girsanovComplexExp (multiWienerCoord k) (H k)
        ((isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k)) (θ k) u) := by
  have hI : StronglyMeasurable[multiWienerFiltration κ u]
      (fun ω ↦ ∫ s in Set.Ioc 0 u, H k s ω ∂nnvolume) := by
    have heq : (fun ω ↦ ∫ s in Set.Ioc 0 u, H k s ω ∂nnvolume) =
        itoCovariation (H k) (1 : ℝ≥0 → MultiWienerSpace κ → ℝ) u := by
      ext ω; simp [itoCovariation_apply]
    rw [heq]
    exact (isStronglyPredictable_itoCovariation (hH k)
      isStronglyPredictable_const_one).stronglyAdapted u
  have hW_sm : StronglyMeasurable[multiWienerFiltration κ u] (multiWienerCoord k u) :=
    (adapted_multiWienerCoord k u).stronglyMeasurable
  have hZ_sm : StronglyMeasurable[multiWienerFiltration κ u]
      ((isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k) u) :=
    (isFilteredPreBrownianReal_multiWienerCoord k).stronglyAdapted_stochasticExp (hH k) u
  have harg : StronglyMeasurable[multiWienerFiltration κ u] (fun ω ↦ Complex.I * (θ k : ℂ) *
      ((multiWienerCoord k u ω - ∫ s in Set.Ioc 0 u, H k s ω ∂nnvolume : ℝ) : ℂ) +
      (1 / 2 : ℂ) * (θ k : ℂ) ^ 2 * u) :=
    ((Complex.continuous_ofReal.comp_stronglyMeasurable (hW_sm.sub hI)).const_mul _).add
      stronglyMeasurable_const
  exact (Complex.continuous_exp.comp_stronglyMeasurable harg).mul
    (Complex.continuous_ofReal.comp_stronglyMeasurable hZ_sm)

private lemma jointGirsanovComplexExp_aestronglyMeasurable {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k)) (θ : κ → ℝ) (u : ℝ≥0) :
    AEStronglyMeasurable (jointGirsanovComplexExp H
      (fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k)) θ u)
      (multiWienerMeasure κ) :=
  ((Finset.stronglyMeasurable_fun_prod Finset.univ fun k _ ↦
    girsanovComplexExp_stronglyAdapted hH θ k u).mono
    ((multiWienerFiltration κ).le u)).aestronglyMeasurable

private lemma lintegral_sq_norm_jointGirsanovComplexExp_le {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {u : ℝ≥0} {B : ℝ}
    (hQB : ∀ k, ∀ᵐ ω ∂(multiWienerMeasure κ), itoQuadVar (H k) u ω ≤ B)
    (θ : κ → ℝ) :
    ∫⁻ ω, ‖jointGirsanovComplexExp H
        (fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k)) θ u ω‖ₑ ^
        (2 : ℝ) ∂(multiWienerMeasure κ) ≤
      ENNReal.ofReal (Real.exp ((∑ k : κ, (θ k) ^ 2) * (u : ℝ)) *
        max 1 ((Fintype.card κ : ℝ) *
          Real.exp ((2 * (Fintype.card κ : ℝ) * (2 * (Fintype.card κ : ℝ) - 1) / 2) * B))) := by
  let P := multiWienerMeasure κ
  let Z (k : κ) := (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k)
  rcases isEmpty_or_nonempty κ with h_empty | h_nonempty
  · have heq : jointGirsanovComplexExp H Z θ u = fun _ ↦ 1 := by
      ext ω; simp [jointGirsanovComplexExp]
    rw [heq]
    simp only [eNorm_one, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one,
      Finset.univ_eq_empty, Finset.sum_empty, zero_mul, Real.exp_zero, one_mul,
      Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_div]
    exact le_trans (by norm_num) (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · let d : ℕ := Fintype.card κ
    have hd : 1 ≤ d := Fintype.card_pos
    have hp : 1 ≤ (2 * (d : ℝ)) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hZ_mem (k : κ) :=
      (isFilteredPreBrownianReal_multiWienerCoord k).memLp_stochasticExp_of_itoQuadVar_le
        (.of_forall (continuous_multiWienerCoord k)) (hH k) (hQB k) hp
    have hZ_pow_int (k : κ) : Integrable (fun ω ↦ (Z k u ω) ^ (2 * (d : ℝ))) P := by
      have hnorm := (hZ_mem k).1.integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by positivity)] at hnorm
      exact hnorm.congr (.of_forall fun ω ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg
          ((isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp_nonneg _ _ _)])
    have hsum_int : Integrable (fun ω ↦ ∑ k : κ, (Z k u ω) ^ (2 * (d : ℝ))) P :=
      integrable_finsetSum _ fun k _ ↦ hZ_pow_int k
    let C : ℝ := Real.exp ((∑ k : κ, (θ k) ^ 2) * (u : ℝ))
    have hC0 : 0 ≤ C := (Real.exp_pos _).le
    have hpt_le (ω : MultiWienerSpace κ) :
        ‖jointGirsanovComplexExp H Z θ u ω‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (C * ∑ k : κ, (Z k u ω) ^ (2 * (d : ℝ))) := by
      have hZnn (k : κ) : 0 ≤ Z k u ω :=
        (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp_nonneg _ _ _
      rw [ENNReal.rpow_two, ← eNorm_pow, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
        coe_nnNorm, norm_pow, norm_jointGirsanovComplexExp hZnn, mul_pow, ← Real.exp_natCast_mul]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (sq_nonneg _) hC0)
      · exact le_of_eq (congrArg Real.exp (by push_cast; ring))
      · rw [← Real.rpow_natCast _ 2]
        exact prod_rpow_le_sum_rpow_card (fun k ↦ Z k u ω) hZnn (by norm_num)
    have hsum_le : ∫ ω, ∑ k : κ, (Z k u ω) ^ (2 * (d : ℝ)) ∂P ≤
        (d : ℝ) * Real.exp ((2 * (d : ℝ) * (2 * (d : ℝ) - 1) / 2) * B) := by
      rw [integral_finsetSum _ fun k _ ↦ hZ_pow_int k]
      calc ∑ k : κ, ∫ ω, (Z k u ω) ^ (2 * (d : ℝ)) ∂P
          ≤ ∑ _ : κ, Real.exp ((2 * (d : ℝ)) * (2 * (d : ℝ) - 1) / 2 * B) :=
            Finset.sum_le_sum fun k _ ↦ (hZ_mem k).2
        _ = (d : ℝ) * Real.exp ((2 * (d : ℝ) * (2 * (d : ℝ) - 1) / 2) * B) := by simp [d]
    calc ∫⁻ ω, ‖jointGirsanovComplexExp H Z θ u ω‖ₑ ^ (2 : ℝ) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (C * ∑ k : κ, (Z k u ω) ^ (2 * (d : ℝ))) ∂P :=
          lintegral_mono hpt_le
      _ = ENNReal.ofReal (∫ ω, C * ∑ k : κ, (Z k u ω) ^ (2 * (d : ℝ)) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal (hsum_int.const_mul C)
            (.of_forall fun ω ↦ mul_nonneg hC0
              (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg
                ((isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp_nonneg
                  _ _ _) _))).symm
      _ ≤ ENNReal.ofReal (C * ((d : ℝ) *
            Real.exp ((2 * (d : ℝ) * (2 * (d : ℝ) - 1) / 2) * B))) := by
          rw [integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_le hC0)
      _ ≤ ENNReal.ofReal (C * max 1 ((d : ℝ) *
            Real.exp ((2 * (d : ℝ) * (2 * (d : ℝ) - 1) / 2) * B))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_right _ _) hC0)

private lemma tendstoInMeasure_integral_Ioc_of_tendsto_eLpNorm {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {Hm : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hHm_bi : ∀ m, BrownianIntegrable ℱ P (Hm m)) (hH_bi : BrownianIntegrable ℱ P H)
    (hL2 : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun m ω ↦ ∫ s in Set.Ioc 0 t, Hm m s ω ∂nnvolume) atTop
      (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) := by
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ S ↦ by
      rw [show (0 : ℝ) = (0 : ℝ≥0).toReal from rfl,
        Measure.comap_coe_nnreal_restrict_Ioc _ 0 S, ← timeMeasure_def]; exact memLp_const 1⟩
  have hL1_prod : Tendsto (fun m ↦ eLpNorm (Function.uncurry (Hm m) - Function.uncurry H) 1
      ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hfin : ((timeMeasure t).prod P) univ ≠ ∞ := measure_ne_top _ _
    have hupper : Tendsto (fun m ↦
        eLpNorm (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure t).prod P) *
          ((timeMeasure t).prod P univ) ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (ENNReal.Tendsto.mul_const hL2 (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
      fun m ↦ ?_
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (timeMeasure t).prod P) (p := 1)
      (q := 2) (by norm_num) (((hHm_bi m).memLp_timeMeasure t).sub
        (hH_bi.memLp_timeMeasure t)).aestronglyMeasurable
    simpa only [ENNReal.toReal_one, ENNReal.toReal_ofNat] using hle
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1_prod (fun _ ↦ bot_le)
      fun m ↦ ?_)
  have hd := ((hHm_bi m).memLp_timeMeasure t).sub (hH_bi.memLp_timeMeasure t)
  have hsm_I (G : ℝ≥0 → Ω → ℝ) (hG : IsStronglyPredictable ℱ G) :
      AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 t, G s ω ∂nnvolume) P := by
    have heq : (fun ω ↦ ∫ s in Set.Ioc 0 t, G s ω ∂nnvolume) =
        itoCovariation G (1 : ℝ≥0 → Ω → ℝ) t := by ext ω; simp [itoCovariation_apply]
    rw [heq]
    exact (((isStronglyPredictable_itoCovariation hG
      isStronglyPredictable_const_one).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm ((hsm_I (Hm m) (hHm_bi m).isStronglyPredictable).sub
      (hsm_I H hH_bi.isStronglyPredictable)),
    eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable,
    lintegral_prod_symm _ hd.aestronglyMeasurable.eNorm]
  refine lintegral_mono_ae ?_
  filter_upwards [(hHm_bi m).locallyBrownianIntegrable.ae_integrableOn_mul h1_loc,
    hH_bi.locallyBrownianIntegrable.ae_integrableOn_mul h1_loc] with ω h1 h2
  have h1' : IntegrableOn (fun s ↦ Hm m s ω) (Set.Ioc 0 t) nnvolume := by
    simpa only [Pi.one_apply, mul_one] using h1 t
  have h2' : IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 t) nnvolume := by
    simpa only [Pi.one_apply, mul_one] using h2 t
  rw [Pi.sub_apply, ← integral_sub h1' h2', timeMeasure_def, ← nnvolume_def]
  exact eNorm_integral_le_lintegral_eNorm _

private lemma refined_grid_subinterval_le {n : ℕ} {τ : ℕ → ℝ≥0} {s t : ℝ≥0}
    {k : ℕ} (hkn : k < n)
    (hlt : (if k ≤ n then min (max (τ k) s) t else t) <
      (if k + 1 ≤ n then min (max (τ (k + 1)) s) t else t)) :
    τ k ≤ (if k ≤ n then min (max (τ k) s) t else t) ∧
      (if k + 1 ≤ n then min (max (τ (k + 1)) s) t else t) ≤ τ (k + 1) := by
  have hk1 : k + 1 ≤ n := Nat.succ_le_of_lt hkn
  rw [ite_eq_left hkn.le, ite_eq_left hk1] at hlt ⊢
  have hηk_lt : min (max (τ k) s) t < t := hlt.trans_le (min_le_right _ _)
  have hηk_eq : min (max (τ k) s) t = max (τ k) s :=
    min_eq_left ((min_lt_iff.mp hηk_lt).resolve_right (lt_irrefl t)).le
  refine ⟨by rw [hηk_eq]; exact le_max_left _ _, min_le_of_left_le (max_le le_rfl ?_)⟩
  have hlt' : max (τ k) s < max (τ (k + 1)) s :=
    lt_of_not_ge fun hge ↦ hlt.not_ge (min_le_min_right t hge)
  exact le_of_not_ge fun hge ↦
    hlt'.not_ge (max_le (hge.trans (le_max_right _ _)) (le_max_right _ _))

private lemma girsanovComplexExp_simpleHolding_step_factor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {K : ℝ} {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (hτ_mono : MonotoneOn τ (Set.Iic n)) (hH_pred : IsStronglyPredictable ℱ (simpleHolding τ n a))
    (hH_bdd : ∀ r ω, |simpleHolding τ n a r ω| ≤ K) (θ : ℝ) {s t : ℝ≥0}
    (k : ℕ) (hk : k < n + 1) (ω : Ω) :
    let H := simpleHolding τ n a
    let Z₀ (u : ℝ≥0) (ω' : Ω) : ℝ :=
      Real.exp (simpleGains τ n a W u ω' - (1 / 2) * itoQuadVar H u ω')
    let η (j : ℕ) : ℝ≥0 := if j ≤ n then min (max (τ j) s) t else t
    let c (j : ℕ) (ω' : Ω) : ℝ := if j < n ∧ τ j ≤ η j then a j ω' else 0
    girsanovComplexExp W H Z₀ θ (η (k + 1)) ω = girsanovComplexExp W H Z₀ θ (η k) ω *
      Complex.exp (((c k ω : ℂ) + Complex.I * θ) * (W (η (k + 1)) ω - W (η k) ω : ℝ) -
        (1 / 2 : ℂ) * ((c k ω : ℂ) + Complex.I * θ) ^ 2 *
          (((η (k + 1) : ℝ) - (η k : ℝ) : ℝ) : ℂ)) := by
  intro H Z₀ η c
  have hη_mono : MonotoneOn η (Set.Iic (n + 1)) := fun i hi j hj hij ↦ by
    dsimp only [η]
    split_ifs with hi' hj'
    · exact min_le_min_right t (max_le_max_right s (hτ_mono hi' hj' hij))
    · exact min_le_right _ _
    · omega
    · exact le_rfl
  have hle : η k ≤ η (k + 1) := hη_mono (Nat.le_of_lt hk) hk (Nat.le_succ k)
  rcases eq_or_lt_of_le hle with heq | hlt
  · simp [heq]
  have hH_on (r : ℝ≥0) (hr : r ∈ Set.Ioc (η k) (η (k + 1))) : H r ω = c k ω := by
    by_cases hkn : k < n
    · obtain ⟨hτk_le, hηk1_le⟩ := refined_grid_subinterval_le hkn hlt
      have hr_mem : r ∈ Set.Ioc (τ k) (τ (k + 1)) := ⟨hτk_le.trans_lt hr.1, hr.2.trans hηk1_le⟩
      have hck : c k ω = a k ω := by dsimp only [c]; exact ite_eq_left ⟨hkn, hτk_le⟩
      rw [hck]; dsimp only [H]; exact simpleHolding_of_mem_Ioc hτ_mono hkn hr_mem ω
    · have hkn_eq : k = n := by omega
      have hck : c k ω = 0 := by simp [c, hkn]
      have hτn_lt : τ n < r := by
        have h1 := hr.1; dsimp only [η] at h1
        rw [hkn_eq, ite_eq_left le_rfl, min_lt_iff] at h1
        have h2 := hr.2; dsimp only [η] at h2; rw [hkn_eq, ite_eq_right (by omega)] at h2
        exact (le_max_left _ _).trans_lt (h1.resolve_right (not_lt_of_ge h2))
      rw [hck]; dsimp only [H]; rw [simpleHolding_def]
      exact sum_eq_zero fun j hj ↦ indicator_of_notMem (fun (hrj : r ∈ Set.Ioc (τ j) (τ (j + 1))) ↦
        not_lt_of_ge (hrj.2.trans (hτ_mono (mem_range.mp hj) (Set.mem_Iic.mpr le_rfl)
          (mem_range.mp hj))) hτn_lt) _
  have hH_int (u : ℝ≥0) : IntegrableOn (fun r ↦ H r ω) (Set.Ioc 0 u) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      ((((hH_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)) K
      (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact hH_bdd r ω)
  have hH_sq_int (u : ℝ≥0) : IntegrableOn (fun r ↦ (H r ω) ^ 2) (Set.Ioc 0 u) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      (((((hH_pred.pow 2).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)) (K ^ 2)
      (.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd r ω) 2)
  have hdrift : (∫ r in Set.Ioc 0 (η (k + 1)), H r ω ∂nnvolume) -
      (∫ r in Set.Ioc 0 (η k), H r ω ∂nnvolume) = c k ω * ((η (k + 1) : ℝ) - (η k : ℝ)) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := η k)) hle,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hH_int (η k))
        ((hH_int (η (k + 1))).mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := η k)))),
      add_sub_cancel_left, setIntegral_congr_fun measurableSet_Ioc hH_on, setIntegral_const,
      smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hle, mul_comm]
  have hqv : itoQuadVar H (η (k + 1)) ω - itoQuadVar H (η k) ω =
      (c k ω) ^ 2 * ((η (k + 1) : ℝ) - (η k : ℝ)) := by
    rw [itoQuadVar_apply, itoQuadVar_apply,
      ← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := η k)) hle,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hH_sq_int (η k))
        ((hH_sq_int (η (k + 1))).mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := η k)))),
      add_sub_cancel_left,
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [hH_on r hr],
      setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub hle, mul_comm]
  have hsg : simpleGains τ n a W (η (k + 1)) ω - simpleGains τ n a W (η k) ω =
      c k ω * (W (η (k + 1)) ω - W (η k) ω) := by
    rw [simpleGains_def, simpleGains_def, ← sum_sub_distrib]
    by_cases hkn : k < n
    · obtain ⟨hτk_le, hηk1_le⟩ := refined_grid_subinterval_le hkn hlt
      rw [sum_eq_single k (fun j hj hjk ↦ ?_) (fun h ↦ absurd (mem_range.mpr hkn) h)]
      · have hck : c k ω = a k ω := by dsimp only [c]; exact ite_eq_left ⟨hkn, hτk_le⟩
        rw [hck, min_eq_right hηk1_le, min_eq_left (hτk_le.trans hle),
          min_eq_right (hle.trans hηk1_le), min_eq_left hτk_le]; ring
      · have hj_lt : j < n := mem_range.mp hj
        rcases lt_or_gt_of_ne hjk with hlt' | hgt'
        · have hj1 : τ (j + 1) ≤ η k := (hτ_mono hj_lt (Nat.le_of_lt hkn) hlt').trans hτk_le
          have hj0 : τ j ≤ η k := (hτ_mono (Nat.le_of_lt hj_lt) hj_lt (Nat.le_succ j)).trans hj1
          rw [min_eq_left (hj1.trans hle), min_eq_left (hj0.trans hle),
            min_eq_left hj1, min_eq_left hj0, sub_self]
        · have hj0 : η (k + 1) ≤ τ j := hηk1_le.trans (hτ_mono hkn (Nat.le_of_lt hj_lt) hgt')
          have hj1 : η (k + 1) ≤ τ (j + 1) :=
            hj0.trans (hτ_mono (Nat.le_of_lt hj_lt) hj_lt (Nat.le_succ j))
          rw [min_eq_right hj1, min_eq_right hj0, min_eq_right (hle.trans hj1),
            min_eq_right (hle.trans hj0), sub_self, sub_self, mul_zero, sub_self]
    · have hkn_eq : k = n := by omega
      have hck : c k ω = 0 := by simp [c, hkn]
      have hτn_le : τ n ≤ η k := by
        have h1 := hlt; dsimp only [η] at h1
        rw [hkn_eq, ite_eq_left le_rfl, ite_eq_right (by omega), min_lt_iff] at h1
        have h2 := h1.resolve_right (lt_irrefl t)
        dsimp only [η]; rw [hkn_eq, ite_eq_left le_rfl, min_eq_left h2.le]
        exact le_max_left _ _
      rw [hck, zero_mul]
      refine sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < n := mem_range.mp hj
      have hj1 : τ (j + 1) ≤ η k :=
        (hτ_mono hj_lt (Set.mem_Iic.mpr le_rfl) hj_lt).trans hτn_le
      have hj0 : τ j ≤ η k := (hτ_mono (Nat.le_of_lt hj_lt) hj_lt (Nat.le_succ j)).trans hj1
      rw [min_eq_left (hj1.trans hle), min_eq_left (hj0.trans hle),
        min_eq_left hj1, min_eq_left hj0, sub_self]
  dsimp only [girsanovComplexExp, Z₀]
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    mul_assoc, ← Complex.exp_add]
  congr 1
  have hdrift_c : ((∫ r in Set.Ioc 0 (η (k + 1)), H r ω ∂nnvolume : ℝ) : ℂ) =
      (∫ r in Set.Ioc 0 (η k), H r ω ∂nnvolume : ℝ) +
        (c k ω : ℂ) * (((η (k + 1) : ℝ) - (η k : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast eq_add_of_sub_eq' hdrift
  have hqv_c : (itoQuadVar H (η (k + 1)) ω : ℂ) =
      (itoQuadVar H (η k) ω : ℂ) +
        (c k ω : ℂ) ^ 2 * (((η (k + 1) : ℝ) - (η k : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast eq_add_of_sub_eq' hqv
  have hsg_c : (simpleGains τ n a W (η (k + 1)) ω : ℂ) =
      (simpleGains τ n a W (η k) ω : ℂ) +
        (c k ω : ℂ) * ((W (η (k + 1)) ω - W (η k) ω : ℝ) : ℂ) := by
    exact_mod_cast eq_add_of_sub_eq' hsg
  push_cast
  rw [hdrift_c, hqv_c, hsg_c]
  push_cast
  linear_combination (1 / 2 : ℂ) * (θ : ℂ) ^ 2 * ((η (k + 1) : ℝ) - (η k : ℝ)) * Complex.I_sq

private lemma stronglyMeasurable_girsanovComplexExp_simpleGains {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {n : ℕ} {τ : ℕ → ℝ≥0}
    {a : ℕ → Ω → ℝ} (hW_sm : StronglyAdapted ℱ W) (hτ_mono : MonotoneOn τ (Set.Iic n))
    (ha_sm : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hH_pred : IsStronglyPredictable ℱ (simpleHolding τ n a)) (θ : ℝ) (u : ℝ≥0) :
    StronglyMeasurable[ℱ u] (girsanovComplexExp W (simpleHolding τ n a)
      (fun r ω ↦ Real.exp (simpleGains τ n a W r ω -
        (1 / 2) * itoQuadVar (simpleHolding τ n a) r ω)) θ u) := by
  let H := simpleHolding τ n a
  have hI : StronglyMeasurable[ℱ u] (fun ω ↦ ∫ r in Set.Ioc 0 u, H r ω ∂nnvolume) := by
    have heq : (fun ω ↦ ∫ r in Set.Ioc 0 u, H r ω ∂nnvolume) =
        itoCovariation H (1 : ℝ≥0 → Ω → ℝ) u := by ext ω; simp [itoCovariation_apply]
    rw [heq]
    exact (isStronglyPredictable_itoCovariation hH_pred
      isStronglyPredictable_const_one).stronglyAdapted u
  have hsg : StronglyMeasurable[ℱ u] (simpleGains τ n a W u) := by
    have heq : simpleGains τ n a W u = fun ω ↦ ∑ j ∈ range n,
        a j ω * (W (min (τ (j + 1)) u) ω - W (min (τ j) u) ω) := by
      ext ω; exact simpleGains_def τ n a W u ω
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_
    have hj_lt : j < n := mem_range.mp hj
    by_cases hle : τ j ≤ u
    · exact ((ha_sm j hj_lt).mono (ℱ.mono hle)).mul
        (((hW_sm _).mono (ℱ.mono (min_le_right _ _))).sub
          ((hW_sm _).mono (ℱ.mono (min_le_right _ _))))
    · have hgt : u ≤ τ j := (lt_of_not_ge hle).le
      have hgt1 : u ≤ τ (j + 1) :=
        hgt.trans (hτ_mono (Nat.le_of_lt hj_lt) hj_lt (Nat.le_succ j))
      have h0 : (fun ω ↦ a j ω * (W (min (τ (j + 1)) u) ω - W (min (τ j) u) ω)) = 0 := by
        ext ω; rw [min_eq_right hgt1, min_eq_right hgt, sub_self, mul_zero]; rfl
      rw [h0]; exact stronglyMeasurable_const
  have hZ₀ : StronglyMeasurable[ℱ u]
      (fun ω ↦ Real.exp (simpleGains τ n a W u ω - (1 / 2) * itoQuadVar H u ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (hsg.sub (((isStronglyPredictable_itoQuadVar hH_pred).stronglyAdapted u).const_mul _))
  have harg : StronglyMeasurable[ℱ u] (fun ω ↦ Complex.I * θ *
      ((W u ω - ∫ r in Set.Ioc 0 u, H r ω ∂nnvolume : ℝ) : ℂ) + (1 / 2 : ℂ) * θ ^ 2 * u) :=
    ((Complex.continuous_ofReal.comp_stronglyMeasurable ((hW_sm u).sub hI)).const_mul _).add
      stronglyMeasurable_const
  exact (Complex.continuous_exp.comp_stronglyMeasurable harg).mul
    (Complex.continuous_ofReal.comp_stronglyMeasurable hZ₀)

private lemma setIntegral_jointGirsanovComplexExp_commonGrid {κ : Type*} [Fintype κ]
    {K : ℝ} (hK : 0 ≤ K) {n : ℕ} {ρ : ℕ → ℝ≥0} (hρ0 : ρ 0 = 0)
    (hρ_mono : Monotone ρ) {b : κ → ℕ → MultiWienerSpace κ → ℝ}
    (hb_sm : ∀ k j, j < n → StronglyMeasurable[multiWienerFiltration κ (ρ j)] (b k j))
    (hb_bdd : ∀ k j ω, j < n → |b k j ω| ≤ K) (θ : κ → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set (MultiWienerSpace κ)} (hA : MeasurableSet[multiWienerFiltration κ s] A) :
    let Hm (k : κ) := simpleHolding ρ n (b k)
    ∫ ω in A, jointGirsanovComplexExp Hm
        (fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (Hm k)) θ t ω
        ∂(multiWienerMeasure κ) =
      ∫ ω in A, jointGirsanovComplexExp Hm
          (fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (Hm k)) θ s ω
          ∂(multiWienerMeasure κ) := by
  classical
  intro Hm
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  have hb_L2 (k : κ) (j : ℕ) (hj : j < n) : MemLp (b k j) 2 P :=
    MemLp.of_bound ((hb_sm k j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hb_bdd k j ω hj)
  have hHm_bi (k : κ) : BrownianIntegrable ℱ P (Hm k) :=
    brownianIntegrable_simpleHolding (hb_sm k) (hb_L2 k)
  have hHm_bdd (k : κ) (r : ℝ≥0) (ω : MultiWienerSpace κ) : |Hm k r ω| ≤ K := by
    by_cases hex : ∃ j ∈ range n, r ∈ Set.Ioc (ρ j) (ρ (j + 1))
    · obtain ⟨j, hj, hrj⟩ := hex
      dsimp only [Hm]
      rw [simpleHolding_of_mem_Ioc (hρ_mono.monotoneOn _) (mem_range.mp hj) hrj ω]
      exact hb_bdd k j ω (mem_range.mp hj)
    · rw [show Hm k r ω = 0 by
        dsimp only [Hm]; rw [simpleHolding_def]
        exact sum_eq_zero fun j hj ↦ indicator_of_notMem (fun hrj ↦ hex ⟨j, hj, hrj⟩) _,
        abs_zero]; exact hK
  let Zm (k : κ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    Real.exp (simpleGains ρ n (b k) (multiWienerCoord k) u ω - (1 / 2) * itoQuadVar (Hm k) u ω)
  let M₀ (u : ℝ≥0) (ω : MultiWienerSpace κ) : ℂ := jointGirsanovComplexExp Hm Zm θ u ω
  have hZ_eq : ∀ᵐ ω ∂P, ∀ (k : κ) (u : ℝ≥0),
      (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (Hm k) u ω = Zm k u ω := by
    rw [ae_all_iff]; intro k; let hWk := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
    have h1 := (hWk.localItoIntegral_eq_itoIntegral_indist
      (.of_forall (continuous_multiWienerCoord k)) (hHm_bi k)).trans
      (hWk.itoIntegral_simpleHolding_indist
        (.of_forall (continuous_multiWienerCoord k)) (hρ_mono.monotoneOn _) (hb_sm k) (hb_L2 k))
    filter_upwards [h1] with ω hω u; dsimp only [Zm]; rw [hWk.stochasticExp_apply, hω u]
  have hM_congr (u : ℝ≥0) :
      ∫ ω in A, jointGirsanovComplexExp Hm
          (fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (Hm k)) θ u ω ∂P =
        ∫ ω in A, M₀ u ω ∂P :=
    setIntegral_congr_ae (ℱ.le s A hA) (hZ_eq.mono fun ω hω _ ↦ by
      dsimp only [M₀, jointGirsanovComplexExp]
      exact Finset.prod_congr rfl fun k _ ↦ by dsimp only [girsanovComplexExp]; rw [hω k u])
  change ∫ ω in A, jointGirsanovComplexExp Hm
      (fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (Hm k)) θ t ω ∂P =
    ∫ ω in A, jointGirsanovComplexExp Hm
      (fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (Hm k)) θ s ω ∂P
  rw [hM_congr t, hM_congr s]
  let η (j : ℕ) : ℝ≥0 := if j ≤ n then min (max (ρ j) s) t else t
  have hη_zero : η 0 = s := by simp [η, hρ0, hst]
  have hη_last : η (n + 1) = t := by simp [η]
  have hη_mono : MonotoneOn η (Set.Iic (n + 1)) := fun i hi j hj hij ↦ by
    dsimp only [η]
    split_ifs with hi' hj'
    · exact min_le_min_right t (max_le_max_right s (hρ_mono hij))
    · exact min_le_right _ _
    · omega
    · exact le_rfl
  let c (k : κ) (j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    if j < n ∧ ρ j ≤ η j then b k j ω else 0
  have hc_sm (k : κ) (j : ℕ) : StronglyMeasurable[ℱ (η j)] (c k j) := by
    by_cases hj : j < n ∧ ρ j ≤ η j
    · have : c k j = b k j := by ext ω; simp [c, hj]
      rw [this]; exact (hb_sm k j hj.1).mono (ℱ.mono hj.2)
    · have : c k j = 0 := by ext ω; simp [c, hj]
      rw [this]; exact stronglyMeasurable_const
  have hc_bdd (k : κ) (j : ℕ) (ω : MultiWienerSpace κ) : |c k j ω| ≤ K := by
    dsimp only [c]; split_ifs with hj
    · exact hb_bdd k j ω hj.1
    · simpa only [abs_zero] using hK
  have hM₀_sm (u : ℝ≥0) : StronglyMeasurable[ℱ u] (M₀ u) :=
    Finset.stronglyMeasurable_fun_prod _ fun k _ ↦
      stronglyMeasurable_girsanovComplexExp_simpleGains
        (fun r ↦ (adapted_multiWienerCoord k r).stronglyMeasurable)
        (hρ_mono.monotoneOn _) (hb_sm k) (hHm_bi k).isStronglyPredictable (θ k) u
  have hM₀_int (u : ℝ≥0) : Integrable (M₀ u) P := by
    have hqv (k : κ) : ∀ᵐ ω ∂P, itoQuadVar (Hm k) u ω ≤ K ^ 2 * (u : ℝ) := .of_forall fun ω ↦ by
      rw [itoQuadVar_apply]
      calc ∫ r in Set.Ioc 0 u, (Hm k r ω) ^ 2 ∂nnvolume
          ≤ ∫ _ in Set.Ioc 0 u, K ^ 2 ∂nnvolume :=
            setIntegral_mono_on
              (IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
                ((((((hHm_bi k).isStronglyPredictable.pow 2).mono
                  ℱ.predictable_le_prod).measurable.comp
                  (measurable_id.prodMk measurable_const)).aestronglyMeasurable)) (K ^ 2)
                (.of_forall fun r ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hHm_bdd k r ω) 2))
              (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
              measurableSet_Ioc fun r _ ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHm_bdd k r ω) 2
        _ = K ^ 2 * (u : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
              tsub_zero, ENNReal.coe_toReal, mul_comm]
    have hL2 := lintegral_sq_norm_jointGirsanovComplexExp_le
      (fun k ↦ (hHm_bi k).locallyBrownianIntegrable) hqv θ
    have hmem : MemLp (jointGirsanovComplexExp Hm
        (fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (Hm k)) θ u) 2 P := by
      rw [memLp_iff_eLpNorm_of_ne_zero (OfNat.ofNat_ne_zero 2),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
        ENNReal.ofNat_ne_top
        (jointGirsanovComplexExp_aestronglyMeasurable
          (fun k ↦ (hHm_bi k).isStronglyPredictable) θ u),
        ENNReal.toReal_ofNat]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (lt_of_le_of_lt hL2 ENNReal.ofReal_lt_top).ne
    exact (hmem.integrable one_le_two).congr (hZ_eq.mono fun ω hω ↦ by
      dsimp only [M₀, jointGirsanovComplexExp]
      exact Finset.prod_congr rfl fun k _ ↦ by dsimp only [girsanovComplexExp]; rw [hω k u])
  have hstep (j : ℕ) (hj : j < n + 1) :
      ∫ ω in A, M₀ (η (j + 1)) ω ∂P = ∫ ω in A, M₀ (η j) ω ∂P := by
    have hle : η j ≤ η (j + 1) := hη_mono (Nat.le_of_lt hj) hj (Nat.le_succ j)
    have hA_j : MeasurableSet[ℱ (η j)] A :=
      ℱ.mono (hη_zero ▸ hη_mono (Nat.zero_le _) (Nat.le_of_lt hj) (Nat.zero_le j)) A hA
    let Δt : ℝ≥0 := η (j + 1) - η j
    let expFac (k : κ) (ω : MultiWienerSpace κ) : ℂ :=
      Complex.exp (((c k j ω : ℂ) + Complex.I * θ k) *
          (multiWienerCoord k (η (j + 1)) ω - multiWienerCoord k (η j) ω : ℝ) -
        (1 / 2 : ℂ) * ((c k j ω : ℂ) + Complex.I * θ k) ^ 2 * (Δt : ℂ))
    have hM_step (ω : MultiWienerSpace κ) :
        M₀ (η (j + 1)) ω = M₀ (η j) ω * ∏ k : κ, expFac k ω := by
      dsimp only [M₀, jointGirsanovComplexExp]
      have hfac (k : κ) :
          girsanovComplexExp (multiWienerCoord k) (Hm k) (Zm k) (θ k) (η (j + 1)) ω =
            girsanovComplexExp (multiWienerCoord k) (Hm k) (Zm k) (θ k) (η j) ω * expFac k ω := by
        simpa only [expFac, Δt, NNReal.coe_sub hle] using
          girsanovComplexExp_simpleHolding_step_factor (W := multiWienerCoord k)
            (hρ_mono.monotoneOn _) (hHm_bi k).isStronglyPredictable (hHm_bdd k) (θ k) j hj ω
      simp_rw [hfac, Finset.prod_mul_distrib]
    let X₀ (ω : MultiWienerSpace κ) : ℂ := A.indicator (M₀ (η j)) ω
    have hX₀_sm : StronglyMeasurable[ℱ (η j)] X₀ := (hM₀_sm (η j)).indicator hA_j
    have hX₀_int : Integrable X₀ P := (hM₀_int (η j)).indicator (ℱ.le _ A hA_j)
    have hcoord_ind (S : Finset κ) :
        Integrable (fun ω ↦ X₀ ω * ∏ k ∈ S, expFac k ω) P ∧
          ∫ ω, X₀ ω * ∏ k ∈ S, expFac k ω ∂P = ∫ ω, X₀ ω ∂P := by
      induction S using Finset.induction with
      | empty => exact ⟨by simpa using hX₀_int, by simp⟩
      | @insert k S hk ih =>
        let mS : MeasurableSpace (MultiWienerSpace κ) :=
          ℱ (η j) ⊔ ⨆ i ∈ S, MeasurableSpace.comap
            (multiWienerCoord i (η (j + 1)) - multiWienerCoord i (η j)) inferInstance
        have hmS_le : mS ≤ MeasurableSpace.pi := sup_le (ℱ.le _) <|
          iSup₂_le fun i _ ↦ by
            have h1 : Measurable[MeasurableSpace.pi] (multiWienerCoord i (η (j + 1))) :=
              (adapted_multiWienerCoord i (η (j + 1))).mono (ℱ.le _) le_rfl
            have h0 : Measurable[MeasurableSpace.pi] (multiWienerCoord i (η j)) :=
              (adapted_multiWienerCoord i (η j)).mono (ℱ.le _) le_rfl
            exact (h1.sub h0).comap_le
        let Y_S (ω : MultiWienerSpace κ) : ℂ := X₀ ω * ∏ i ∈ S, expFac i ω
        have hexpFac_m (i : κ) (hi : i ∈ S) : Measurable[mS] (expFac i) := by
          have hci : Measurable[mS] (c i j) := (hc_sm i j).measurable.mono le_sup_left le_rfl
          have hΔi : Measurable[mS]
              (fun ω ↦ multiWienerCoord i (η (j + 1)) ω - multiWienerCoord i (η j) ω) :=
            (comap_measurable _).mono (le_sup_of_le_right (le_iSup₂ (f := fun i (_ : i ∈ S) ↦
              MeasurableSpace.comap (multiWienerCoord i (η (j + 1)) - multiWienerCoord i (η j))
                inferInstance) i hi)) le_rfl
          refine Complex.continuous_exp.measurable.comp ?_
          have hci_c : Measurable[mS] (fun ω ↦ (c i j ω : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp hci
          have hΔi_c : Measurable[mS] (fun ω ↦
              ((multiWienerCoord i (η (j + 1)) ω - multiWienerCoord i (η j) ω : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp hΔi
          exact (((hci_c.add_const _).mul hΔi_c)).sub
            ((((hci_c.add_const _).pow_const 2).const_mul _).mul_const _)
        have hYS_sm : StronglyMeasurable[mS] Y_S :=
          ((hX₀_sm.mono le_sup_left).measurable.mul
            (Finset.measurable_prod S hexpFac_m)).stronglyMeasurable
        have hck_m : Measurable[mS] (c k j) := (hc_sm k j).measurable.mono le_sup_left le_rfl
        have hΔk_m : Measurable[MeasurableSpace.pi]
            (multiWienerCoord k (η (j + 1)) - multiWienerCoord k (η j)) := by
          have h1 : Measurable[MeasurableSpace.pi] (multiWienerCoord k (η (j + 1))) :=
            (adapted_multiWienerCoord k (η (j + 1))).mono (ℱ.le _) le_rfl
          have h0 : Measurable[MeasurableSpace.pi] (multiWienerCoord k (η j)) :=
            (adapted_multiWienerCoord k (η j)).mono (ℱ.le _) le_rfl
          exact h1.sub h0
        have hind := indep_comap_sub_multiWienerCoord_sup hle hk
        have hlaw := hasLaw_sub_multiWienerCoord k hle
        have hmul_prod : (fun ω ↦ X₀ ω * ∏ i ∈ insert k S, expFac i ω) =
            fun ω ↦ Y_S ω * expFac k ω := by
          ext ω; rw [Finset.prod_insert hk]; dsimp only [Y_S]; ring
        let f : (ℂ × ℝ) × ℝ → ℂ := fun ((y, cval), dW) ↦
          y * Complex.exp (((cval : ℂ) + Complex.I * θ k) * (dW : ℂ) -
            (1 / 2 : ℂ) * ((cval : ℂ) + Complex.I * θ k) ^ 2 * (Δt : ℂ))
        have hf_cont : Continuous f := by unfold f; fun_prop
        have hXY_comp : (fun ω ↦ f ((Y_S ω, c k j ω),
            (multiWienerCoord k (η (j + 1)) - multiWienerCoord k (η j)) ω)) =
            fun ω ↦ Y_S ω * expFac k ω := rfl
        have hint_new : Integrable (fun ω ↦ Y_S ω * expFac k ω) P := by
          have hi : Integrable (fun ω ↦ ‖Y_S ω‖ *
              Real.exp (0 * c k j ω + (Δt : ℝ) * c k j ω ^ 2 / 2)) P :=
            (ih.1.norm.mul_const (Real.exp ((Δt : ℝ) * K ^ 2 / 2))).mono'
              ((hYS_sm.norm.mono hmS_le).aestronglyMeasurable.mul
                (((Real.continuous_exp.comp (by fun_prop : Continuous fun x : ℝ ↦
                  0 * x + (Δt : ℝ) * x ^ 2 / 2)).comp_stronglyMeasurable (hc_sm k j)).mono
                  (ℱ.le (η j))).aestronglyMeasurable)
              (.of_forall fun ω ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),
                  zero_mul, zero_add]
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (sq_le_sq.mpr ((hc_bdd k j ω).trans (le_abs_self K))) Δt.coe_nonneg)
                    (by norm_num))) (norm_nonneg _))
          have hdom := (integrable_mul_exp_of_indep_gaussian hmS_le hYS_sm.measurable.norm hck_m
            hΔk_m hind hlaw hi).mul_const (Real.exp ((1 / 2) * (θ k) ^ 2 * (Δt : ℝ)))
          have haesm : @AEStronglyMeasurable _ _ _ MeasurableSpace.pi _
              (fun ω ↦ Y_S ω * expFac k ω) P := by
            rw [← hXY_comp]
            exact (hf_cont.measurable.comp
              ((((hYS_sm.measurable.mono hmS_le le_rfl).prodMk
                (hck_m.mono hmS_le le_rfl))).prodMk hΔk_m)).aestronglyMeasurable
          refine hdom.mono' haesm (.of_forall fun ω ↦ ?_)
          rw [norm_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          dsimp only [expFac]
          rw [Complex.norm_exp, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          simp only [Pi.sub_apply, pow_two, Complex.sub_re, Complex.mul_re, Complex.add_re,
            Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, zero_mul, sub_zero, mul_zero, add_zero, zero_add, one_mul,
            Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im, zero_div]
          linarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
            (mul_self_nonneg (c k j ω))) Δt.coe_nonneg]
        have hcond := condExp_comp_prodMk_ae_eq_integral_of_indep hmS_le
          (hYS_sm.measurable.prodMk hck_m) hΔk_m hind hf_cont.stronglyMeasurable
          (hXY_comp ▸ hint_new)
        have hcond_eq : P[fun ω ↦ Y_S ω * expFac k ω | mS] =ᵐ[P] Y_S := by
          refine hcond.trans (.of_forall fun ω ↦ ?_)
          dsimp only; rw [hlaw.map_eq]; dsimp only [f]
          let z : ℂ := (c k j ω : ℂ) + Complex.I * θ k
          have hpull : (fun dW : ℝ ↦ Y_S ω * Complex.exp (z * (dW : ℂ) -
              (1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ))) =
              fun dW : ℝ ↦ (Y_S ω * Complex.exp (-(1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ))) *
                Complex.exp (z * (dW : ℂ)) := by
            ext dW; rw [mul_assoc (Y_S ω), ← Complex.exp_add]; congr 2; ring
          rw [hpull, integral_const_mul]
          have hmgf : ∫ dW : ℝ, Complex.exp (z * (dW : ℂ)) ∂gaussianReal 0 (η (j + 1) - η j) =
              Complex.exp ((1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ)) := by
            have h := complexMGF_id_gaussianReal (μ := 0) (v := η (j + 1) - η j) z
            simp only [complexMGF, id_eq, Complex.ofReal_zero, mul_zero, zero_add] at h
            rw [h]; congr 1; simp only [Δt]; ring
          rw [hmgf, mul_assoc, ← Complex.exp_add, show -(1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ) +
            (1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
        rw [hmul_prod]
        refine ⟨hint_new, ?_⟩
        calc ∫ ω, Y_S ω * expFac k ω ∂P
            = ∫ ω, P[fun ω' ↦ Y_S ω' * expFac k ω' | mS] ω ∂P :=
              (integral_condExp hmS_le).symm
          _ = ∫ ω, Y_S ω ∂P := integral_congr_ae hcond_eq
          _ = ∫ ω, X₀ ω ∂P := ih.2
    have hA_fin : (fun ω ↦ A.indicator (M₀ (η (j + 1))) ω) =
        fun ω ↦ X₀ ω * ∏ k : κ, expFac k ω := by
      ext ω; by_cases hω : ω ∈ A <;> simp [X₀, hω, hM_step]
    rw [← integral_indicator (ℱ.le _ A hA_j), ← integral_indicator (ℱ.le s A hA), hA_fin]
    exact (hcoord_ind Finset.univ).2
  have hind (m : ℕ) (hm : m ≤ n + 1) : ∫ ω in A, M₀ (η m) ω ∂P = ∫ ω in A, M₀ s ω ∂P := by
    induction m with
    | zero => rw [hη_zero]
    | succ m ih => rw [hstep m hm, ih (Nat.le_of_succ_le hm)]
  simpa only [hη_last] using hind (n + 1) le_rfl

private lemma exists_seq_tendsto_ae_commonGrid {κ : Type*} [Finite κ]
    {P : Measure (MultiWienerSpace κ)}
    {I Q D : κ → ℝ≥0 → ℕ → MultiWienerSpace κ → ℝ}
    {Ilim Qlim Dlim : κ → ℝ≥0 → MultiWienerSpace κ → ℝ} {s t : ℝ≥0}
    (hI : ∀ k, ∀ u ∈ ({s, t} : Finset ℝ≥0), TendstoInMeasure P (fun m ↦ I k u m) atTop (Ilim k u))
    (hQ : ∀ k, ∀ u ∈ ({s, t} : Finset ℝ≥0), TendstoInMeasure P (fun m ↦ Q k u m) atTop (Qlim k u))
    (hD : ∀ k, ∀ u ∈ ({s, t} : Finset ℝ≥0), TendstoInMeasure P (fun m ↦ D k u m) atTop (Dlim k u)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ k, ∀ u ∈ ({s, t} : Finset ℝ≥0),
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ I k u (ψ n) ω) atTop (𝓝 (Ilim k u ω))) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ Q k u (ψ n) ω) atTop (𝓝 (Qlim k u ω))) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ D k u (ψ n) ω) atTop (𝓝 (Dlim k u ω)))) := by
  classical
  cases nonempty_fintype κ
  have hfin (S : Finset (κ × ℝ≥0)) (hS : ∀ p ∈ S, p.2 ∈ ({s, t} : Finset ℝ≥0)) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ p ∈ S,
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ I p.1 p.2 (ψ n) ω) atTop (𝓝 (Ilim p.1 p.2 ω))) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ Q p.1 p.2 (ψ n) ω) atTop (𝓝 (Qlim p.1 p.2 ω))) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ D p.1 p.2 (ψ n) ω) atTop (𝓝 (Dlim p.1 p.2 ω))) := by
    induction S using Finset.induction with
    | empty => exact ⟨id, strictMono_id, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert p S hp ih =>
      obtain ⟨ψ₀, hψ₀, hS₀⟩ := ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
      have hp2 : p.2 ∈ ({s, t} : Finset ℝ≥0) := hS p (Finset.mem_insert_self p S)
      obtain ⟨φ₁, hφ₁, hI'⟩ := ((hI p.1 p.2 hp2).comp hψ₀.tendsto_atTop).exists_seq_tendsto_ae
      obtain ⟨φ₂, hφ₂, hQ'⟩ :=
        (((hQ p.1 p.2 hp2).comp hψ₀.tendsto_atTop).comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
      obtain ⟨φ₃, hφ₃, hD'⟩ :=
        ((((hD p.1 p.2 hp2).comp hψ₀.tendsto_atTop).comp hφ₁.tendsto_atTop).comp
          hφ₂.tendsto_atTop).exists_seq_tendsto_ae
      let φ := φ₁ ∘ φ₂ ∘ φ₃
      have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
      refine ⟨ψ₀ ∘ φ, hψ₀.comp hφ, fun q hq ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · refine ⟨hI'.mono fun _ h ↦ h.comp (hφ₂.comp hφ₃).tendsto_atTop,
          hQ'.mono fun _ h ↦ h.comp hφ₃.tendsto_atTop, hD'⟩
      · obtain ⟨h1, h2, h3⟩ := hS₀ q hqS
        exact ⟨h1.mono fun _ h ↦ h.comp hφ.tendsto_atTop,
          h2.mono fun _ h ↦ h.comp hφ.tendsto_atTop,
          h3.mono fun _ h ↦ h.comp hφ.tendsto_atTop⟩
  obtain ⟨ψ, hψ, hres⟩ :=
    hfin ((Finset.univ : Finset κ).product ({s, t} : Finset ℝ≥0)) fun p hp ↦
      (Finset.mem_product.mp hp).2
  exact ⟨ψ, hψ, fun k u hu ↦ hres (k, u) (Finset.mem_product.mpr ⟨Finset.mem_univ k, hu⟩)⟩

private lemma setIntegral_jointGirsanovComplexExp_of_bdd {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hpred : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k))
    {K : ℝ} (hK : 0 ≤ K) (hbdd : ∀ k u ω, |H k u ω| ≤ K)
    (θ : κ → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set (MultiWienerSpace κ)} (hA : MeasurableSet[multiWienerFiltration κ s] A) :
    ∫ ω in A, jointGirsanovComplexExp H
        (fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k)) θ t ω
        ∂(multiWienerMeasure κ) =
      ∫ ω in A, jointGirsanovComplexExp H
          (fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (H k)) θ s ω
          ∂(multiWienerMeasure κ) := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous (fun r ↦ multiWienerCoord k r ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hH_bi (k : κ) : BrownianIntegrable ℱ P (H k) :=
    brownianIntegrable_of_bound (hpred k) (hbdd k)
  obtain ⟨N, ρ, b, hρ_mono, hρ0, _, hb_meas, hb_bdd, herr_t⟩ :=
    exists_commonGrid_simpleHolding_bound H hK hpred hbdd t
  let Hm (m : ℕ) (k : κ) : ℝ≥0 → MultiWienerSpace κ → ℝ := simpleHolding (ρ m) (N m) (b m k)
  have hHm_bi (m : ℕ) (k : κ) : BrownianIntegrable ℱ P (Hm m k) :=
    brownianIntegrable_simpleHolding (hb_meas m k) fun j hj ↦
      MemLp.of_bound ((hb_meas m k j hj).mono (ℱ.le _)).aestronglyMeasurable K
        (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hb_bdd m k j ω hj)
  have herr_u (u : ℝ≥0) (hut : u ≤ t) (k : κ) :
      Tendsto (fun m ↦ eLpNorm
        (Function.uncurry (Hm m k) - Function.uncurry (H k)) 2 ((timeMeasure u).prod P))
        atTop (𝓝 0) := by
    have htm_le : (timeMeasure u).prod P ≤ (timeMeasure t).prod P :=
      Measure.prod_mono (by
        rw [timeMeasure_def, timeMeasure_def]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hut) le_rfl) le_rfl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr_t k)
      (fun _ ↦ bot_le) fun m ↦ eLpNorm_mono_measure _ htm_le
  have hle_t {u : ℝ≥0} (hu : u ∈ ({s, t} : Finset ℝ≥0)) : u ≤ t := by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hst
    · rw [Finset.mem_singleton.mp hu']
  have hI_meas (k : κ) (u : ℝ≥0) (hu : u ∈ ({s, t} : Finset ℝ≥0)) :
      TendstoInMeasure P (fun m ↦ (hW k).itoIntegral (Hm m k) u) atTop
        ((hW k).itoIntegral (H k) u) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2)
      ((herr_u u (hle_t hu) k).congr fun m ↦ ?_)
    change eLpNorm (Function.uncurry (Hm m k - H k)) 2 _ = _
    rw [← (hW k).eLpNorm_itoIntegral_eq (hc k) ((hHm_bi m k).sub (hH_bi k)) u]
    exact eLpNorm_congr_ae
      (((hW k).itoIntegral_sub_indist (hc k) (hHm_bi m k) (hH_bi k)).ae_eq_eval u)
  have hQ_meas (k : κ) (u : ℝ≥0) (hu : u ∈ ({s, t} : Finset ℝ≥0)) :
      TendstoInMeasure P (fun m ω ↦ itoQuadVar (Hm m k) u ω) atTop
        (fun ω ↦ itoQuadVar (H k) u ω) :=
    tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
      (fun m ↦ (hHm_bi m k).memLp_timeMeasure u) ((hH_bi k).memLp_timeMeasure u)
      (herr_u u (hle_t hu) k)
  have hD_meas (k : κ) (u : ℝ≥0) (hu : u ∈ ({s, t} : Finset ℝ≥0)) :
      TendstoInMeasure P (fun m ω ↦ ∫ r in Set.Ioc 0 u, Hm m k r ω ∂nnvolume) atTop
        (fun ω ↦ ∫ r in Set.Ioc 0 u, H k r ω ∂nnvolume) :=
    tendstoInMeasure_integral_Ioc_of_tendsto_eLpNorm
      (fun m ↦ hHm_bi m k) (hH_bi k) (herr_u u (hle_t hu) k)
  obtain ⟨ψ, hψ, hconv⟩ := exists_seq_tendsto_ae_commonGrid hI_meas hQ_meas hD_meas
  have hM_tend (u : ℝ≥0) (hu : u ∈ ({s, t} : Finset ℝ≥0)) :
      Tendsto (fun n ↦ ∫ ω in A, jointGirsanovComplexExp (Hm (ψ n))
          (fun k ↦ (hW k).stochasticExp (Hm (ψ n) k)) θ u ω ∂P) atTop
        (𝓝 (∫ ω in A, jointGirsanovComplexExp H
          (fun k ↦ (hW k).stochasticExp (H k)) θ u ω ∂P)) := by
    have hqv_u (n : ℕ) (k : κ) : ∀ᵐ ω ∂P, itoQuadVar (Hm (ψ n) k) u ω ≤ K ^ 2 * (u : ℝ) :=
      .of_forall fun ω ↦ by
        rw [itoQuadVar_apply]
        have hHm_bdd (r : ℝ≥0) : |Hm (ψ n) k r ω| ≤ K := by
          by_cases hex : ∃ j ∈ range (N (ψ n)), r ∈ Set.Ioc (ρ (ψ n) j) (ρ (ψ n) (j + 1))
          · obtain ⟨j, hj, hrj⟩ := hex
            dsimp only [Hm]
            rw [simpleHolding_of_mem_Ioc ((hρ_mono _).monotoneOn _) (mem_range.mp hj) hrj ω]
            exact hb_bdd (ψ n) k j ω (mem_range.mp hj)
          · rw [show Hm (ψ n) k r ω = 0 by
              dsimp only [Hm]; rw [simpleHolding_def]
              exact sum_eq_zero fun j hj ↦ indicator_of_notMem (fun hrj ↦ hex ⟨j, hj, hrj⟩) _,
              abs_zero]; exact hK
        calc ∫ r in Set.Ioc 0 u, (Hm (ψ n) k r ω) ^ 2 ∂nnvolume
            ≤ ∫ _ in Set.Ioc 0 u, K ^ 2 ∂nnvolume :=
              setIntegral_mono_on
                (IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
                  ((((((hHm_bi (ψ n) k).isStronglyPredictable.pow 2).mono
                    ℱ.predictable_le_prod).measurable.comp
                    (measurable_id.prodMk measurable_const)).aestronglyMeasurable)) (K ^ 2)
                  (.of_forall fun r ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hHm_bdd r) 2))
                (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                measurableSet_Ioc fun r _ ↦ by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHm_bdd r) 2
          _ = K ^ 2 * (u : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
                tsub_zero, ENNReal.coe_toReal, mul_comm]
    have hM_ae : ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ jointGirsanovComplexExp (Hm (ψ n))
          (fun k ↦ (hW k).stochasticExp (Hm (ψ n) k)) θ u ω) atTop
        (𝓝 (jointGirsanovComplexExp H (fun k ↦ (hW k).stochasticExp (H k)) θ u ω)) := by
      have hall : ∀ᵐ ω ∂P, ∀ k : κ,
          Tendsto (fun n ↦ (hW k).itoIntegral (Hm (ψ n) k) u ω) atTop
            (𝓝 ((hW k).itoIntegral (H k) u ω)) ∧
          Tendsto (fun n ↦ itoQuadVar (Hm (ψ n) k) u ω) atTop (𝓝 (itoQuadVar (H k) u ω)) ∧
          Tendsto (fun n ↦ ∫ r in Set.Ioc 0 u, Hm (ψ n) k r ω ∂nnvolume) atTop
            (𝓝 (∫ r in Set.Ioc 0 u, H k r ω ∂nnvolume)) ∧
          (hW k).localItoIntegral (H k) u ω = (hW k).itoIntegral (H k) u ω ∧
          ∀ n, (hW k).localItoIntegral (Hm (ψ n) k) u ω = (hW k).itoIntegral (Hm (ψ n) k) u ω := by
        rw [ae_all_iff]; intro k
        obtain ⟨hIk, hQk, hDk⟩ := hconv k u hu
        filter_upwards [hIk, hQk, hDk,
          ((hW k).localItoIntegral_eq_itoIntegral_indist (hc k) (hH_bi k)).ae_eq_eval u,
          ae_all_iff.mpr fun n ↦ ((hW k).localItoIntegral_eq_itoIntegral_indist
            (hc k) (hHm_bi (ψ n) k)).ae_eq_eval u] with ω h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      filter_upwards [hall] with ω hω
      have hfac (k : κ) : Tendsto (fun n ↦ girsanovComplexExp (multiWienerCoord k) (Hm (ψ n) k)
            ((hW k).stochasticExp (Hm (ψ n) k)) (θ k) u ω) atTop
          (𝓝 (girsanovComplexExp (multiWienerCoord k) (H k)
            ((hW k).stochasticExp (H k)) (θ k) u ω)) := by
        obtain ⟨hIk, hQk, hDk, hHk, hHmk⟩ := hω k
        have hZ_tend : Tendsto (fun n ↦ (hW k).stochasticExp (Hm (ψ n) k) u ω) atTop
            (𝓝 ((hW k).stochasticExp (H k) u ω)) := by
          rw [(hW k).stochasticExp_apply, hHk]
          refine ((Real.continuous_exp.tendsto _).comp
            (hIk.sub (tendsto_const_nhds.mul hQk))).congr fun n ↦ ?_
          rw [(hW k).stochasticExp_apply, hHmk n]; rfl
        have hE_tend : Tendsto (fun n ↦ Complex.exp (Complex.I * θ k *
            ((multiWienerCoord k u ω - ∫ r in Set.Ioc 0 u, Hm (ψ n) k r ω ∂nnvolume : ℝ) : ℂ) +
            (1 / 2 : ℂ) * (θ k) ^ 2 * u)) atTop
            (𝓝 (Complex.exp (Complex.I * θ k *
              ((multiWienerCoord k u ω - ∫ r in Set.Ioc 0 u, H k r ω ∂nnvolume : ℝ) : ℂ) +
              (1 / 2 : ℂ) * (θ k) ^ 2 * u))) :=
          (Complex.continuous_exp.tendsto _).comp
            (((tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
              (tendsto_const_nhds.sub hDk)))).add tendsto_const_nhds)
        exact hE_tend.mul ((Complex.continuous_ofReal.tendsto _).comp hZ_tend)
      dsimp only [jointGirsanovComplexExp]
      have hprod_tend (S : Finset κ) : Tendsto (fun n ↦ ∏ k ∈ S,
          girsanovComplexExp (multiWienerCoord k) (Hm (ψ n) k)
            ((hW k).stochasticExp (Hm (ψ n) k)) (θ k) u ω) atTop
          (𝓝 (∏ k ∈ S, girsanovComplexExp (multiWienerCoord k) (H k)
            ((hW k).stochasticExp (H k)) (θ k) u ω)) := by
        induction S using Finset.induction with
        | empty => simp
        | @insert k S hk ih =>
          simp_rw [Finset.prod_insert hk]
          exact (hfac k).mul ih
      exact hprod_tend Finset.univ
    exact (tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le (E := ℂ) one_lt_two
      ENNReal.ofReal_ne_top
      (fun n ↦ jointGirsanovComplexExp_aestronglyMeasurable
        (fun k ↦ (hHm_bi (ψ n) k).isStronglyPredictable) θ u)
      (fun n ↦ lintegral_sq_norm_jointGirsanovComplexExp_le
        (fun k ↦ (hHm_bi (ψ n) k).locallyBrownianIntegrable) (hqv_u n) θ)
      hM_ae).2.2 A
  refine tendsto_nhds_unique (hM_tend t (Finset.mem_insert_of_mem (Finset.mem_singleton_self t)))
    ((hM_tend s (Finset.mem_insert_self s _)).congr fun n ↦ ?_)
  exact (setIntegral_jointGirsanovComplexExp_commonGrid hK (hρ0 (ψ n)) (hρ_mono (ψ n))
    (fun k j hj ↦ hb_meas (ψ n) k j hj) (fun k j ω hj ↦ hb_bdd (ψ n) k j ω hj)
    θ hst hA).symm

end PrivateHelpers

/-- Set-integral martingale identity under `multiWienerMeasure κ` for
`jointLevyComplexExp θ (multiGirsanovDrift H T) u * multiStochasticExp H (min u T)` when `H` is
`LocallyBrownianIntegrable` and uniformly bounded on `(0, T] × Ω`. -/
theorem setIntegral_jointLevyComplexExp_mul_min_of_bdd_on_Ioc {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K)
    (θ : κ → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set (MultiWienerSpace κ)} (hA : MeasurableSet[multiWienerFiltration κ s] A) :
    ∫ ω in A, jointLevyComplexExp θ (multiGirsanovDrift H T) t ω *
        (multiStochasticExp H (min t T) ω : ℂ) ∂(multiWienerMeasure κ) =
      ∫ ω in A, jointLevyComplexExp θ (multiGirsanovDrift H T) s ω *
          (multiStochasticExp H (min s T) ω : ℂ) ∂(multiWienerMeasure κ) := by
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous (multiWienerCoord k · ω) :=
    .of_forall (continuous_multiWienerCoord k)
  let indT : ℝ≥0 → MultiWienerSpace κ → ℝ :=
    simpleHolding (fun j ↦ if j = 0 then 0 else T) 1 (fun _ _ ↦ 1)
  have hindT_pred : IsStronglyPredictable ℱ indT :=
    isStronglyPredictable_simpleHolding fun _ _ ↦ stronglyMeasurable_const
  have hindT_eq (r : ℝ≥0) (ω : MultiWienerSpace κ) :
      indT r ω = if r ∈ Set.Ioc 0 T then 1 else 0 := by
    dsimp only [indT]
    by_cases hr : r ∈ Set.Ioc 0 T
    · rw [ite_eq_left hr]
      have hτ : MonotoneOn (fun j : ℕ ↦ if j = 0 then 0 else T) (Set.Iic 1) :=
        fun i _ j _ hij ↦ by dsimp only; split_ifs <;> first | exact le_rfl | exact zero_le | omega
      exact simpleHolding_of_mem_Ioc hτ Nat.zero_lt_one (by simpa using hr) ω
    · rw [ite_eq_right hr, simpleHolding_def, Finset.sum_range_one]
      exact Set.indicator_of_notMem (by simpa using hr) _
  let H_T (k : κ) (r : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    if r ∈ Set.Ioc 0 T then H k r ω else 0
  have hH_T_pred (k : κ) : IsStronglyPredictable ℱ (H_T k) := by
    have : H_T k = fun r ω ↦ indT r ω * H k r ω := by ext r ω; simp [H_T, hindT_eq]
    rw [this]; exact hindT_pred.mul (hH k).isStronglyPredictable
  have hH_T_bdd (k : κ) (r : ℝ≥0) (ω : MultiWienerSpace κ) : |H_T k r ω| ≤ max K 0 := by
    dsimp only [H_T]; split_ifs with hr
    · exact (hbdd k r hr ω).trans (le_max_left K 0)
    · simpa only [abs_zero] using le_max_right K 0
  let H_le (k : κ) (r : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    if (r : WithTop ℝ≥0) ≤ T then H k r ω else 0
  have hH_le_loc (k : κ) : LocallyBrownianIntegrable ℱ P (H_le k) :=
    (hH k).ite_le (isStoppingTime_const ℱ T)
  have hH_T_bi (k : κ) : BrownianIntegrable ℱ P (H_T k) :=
    brownianIntegrable_of_bound (hH_T_pred k) (hH_T_bdd k)
  have hae_HT_Hle (k : κ) (v : ℝ≥0) :
      Function.uncurry (H_T k) =ᵐ[(timeMeasure v).prod P] Function.uncurry (H_le k) := by
    have hnull : ((timeMeasure v).prod P)
        ((Set.Ioc 0 v)ᶜ ×ˢ (Set.univ : Set (MultiWienerSpace κ))) = 0 := by
      rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        Set.compl_inter_self, measure_empty, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
    have hpIoc : p.1 ∈ Set.Ioc 0 v := by simpa using hp
    dsimp only [Function.uncurry, H_T, H_le]
    by_cases hpT : p.1 ≤ T
    · rw [ite_eq_left ⟨hpIoc.1, hpT⟩, ite_eq_left (WithTop.coe_le_coe.mpr hpT)]
    · rw [ite_eq_right (fun h ↦ hpT h.2), ite_eq_right (fun h ↦ hpT (WithTop.coe_le_coe.mp h))]
  have hH_le_bi (k : κ) : BrownianIntegrable ℱ P (H_le k) :=
    (hH_T_bi k).congr (hH_le_loc k).isStronglyPredictable fun v ↦ by
      simpa only [show (0 : ℝ) = (0 : ℝ≥0).toReal from rfl,
        Measure.comap_coe_nnreal_restrict_Ioc _ 0 v, ← timeMeasure_def] using hae_HT_Hle k v
  have h_ae_Z (k : κ) (u : ℝ≥0) :
      (hW k).stochasticExp (H_T k) u =ᵐ[P] fun ω ↦ (hW k).stochasticExp (H k) (min u T) ω := by
    have hI_congr := (hW k).itoIntegral_congr_indist (hc k) (hH_T_bi k)
      (hH_le_loc k).isStronglyPredictable (hae_HT_Hle k)
    have hL_congr : (hW k).localItoIntegral (H_T k) ≡ᵐ[P] (hW k).localItoIntegral (H_le k) :=
      ((hW k).localItoIntegral_eq_itoIntegral_indist (hc k) (hH_T_bi k)).trans
        (hI_congr.trans ((hW k).localItoIntegral_eq_itoIntegral_indist (hc k) (hH_le_bi k)).symm)
    have hstop :=
      (hW k).stoppedProcess_stochasticExp_indist (hc k) (hH k) (isStoppingTime_const ℱ T)
    filter_upwards [hL_congr.ae_eq_eval u, hstop.ae_eq_eval u] with ω hL hS
    have hqv : itoQuadVar (H_T k) u ω = itoQuadVar (H_le k) u ω := by
      rw [itoQuadVar_apply, itoQuadVar_apply]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      dsimp only [H_T, H_le]
      by_cases hrT : r ≤ T
      · rw [ite_eq_left ⟨hr.1, hrT⟩, ite_eq_left (WithTop.coe_le_coe.mpr hrT)]
      · rw [ite_eq_right (fun h ↦ hrT h.2), ite_eq_right (fun h ↦ hrT (WithTop.coe_le_coe.mp h))]
    have hmin_eq : stoppedProcess ((hW k).stochasticExp (H k)) (fun _ ↦ (T : WithTop ℝ≥0)) u ω =
        (hW k).stochasticExp (H k) (min u T) ω := by
      by_cases hu : u ≤ T
      · rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
          (WithTop.coe_le_coe.mpr hu), min_eq_left hu]
      · have hTu : T ≤ u := (lt_of_not_ge hu).le
        rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (T : WithTop ℝ≥0))
          (WithTop.coe_le_coe.mpr hTu), min_eq_right hTu]; rfl
    rw [← hmin_eq, hS]
    change _ = (hW k).stochasticExp (H_le k) u ω
    rw [(hW k).stochasticExp_apply, (hW k).stochasticExp_apply, hL, hqv]
  have h_drift (k : κ) (u : ℝ≥0) (ω : MultiWienerSpace κ) :
      ∫ r in Set.Ioc 0 u, H_T k r ω ∂nnvolume =
        ∫ r in Set.Ioc 0 (min u T), H k r ω ∂nnvolume := by
    have hH_T_int : IntegrableOn (fun r ↦ H_T k r ω) (Set.Ioc 0 u) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        ((((hH_T_pred k).mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (max K 0)
        (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact hH_T_bdd k r ω)
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := min u T)) (min_le_left u T),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hH_T_int.mono_set (Set.Ioc_subset_Ioc_right (min_le_left u T)))
        (hH_T_int.mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := min u T))))]
    have h1 : ∫ r in Set.Ioc 0 (min u T), H_T k r ω ∂nnvolume =
        ∫ r in Set.Ioc 0 (min u T), H k r ω ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        simp [H_T, hr.1, hr.2.trans (min_le_right u T)]
    have h2 : ∫ r in Set.Ioc (min u T) u, H_T k r ω ∂nnvolume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        have hnot : r ∉ Set.Ioc 0 T := fun hrT ↦ hr.1.not_ge (le_min hr.2 hrT.2)
        dsimp only [H_T]; rw [ite_eq_right hnot]
    rw [h1, h2, add_zero]
  have hM_eq (u : ℝ≥0) :
      jointGirsanovComplexExp H_T (fun k ↦ (hW k).stochasticExp (H_T k)) θ u =ᵐ[P]
        fun ω ↦ jointLevyComplexExp θ (multiGirsanovDrift H T) u ω *
          (multiStochasticExp H (min u T) ω : ℂ) := by
    have hall : ∀ᵐ ω ∂P, ∀ k : κ,
        (hW k).stochasticExp (H_T k) u ω = (hW k).stochasticExp (H k) (min u T) ω :=
      ae_all_iff.mpr fun k ↦ h_ae_Z k u
    filter_upwards [hall] with ω hω
    dsimp only [jointGirsanovComplexExp, jointLevyComplexExp, multiStochasticExp]
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only [girsanovComplexExp]
    rw [levyComplexExp_apply, multiGirsanovDrift_apply, h_drift k u ω, hω k]
  rw [← setIntegral_congr_ae (ℱ.le s A hA) ((hM_eq t).mono fun _ h _ ↦ h),
    ← setIntegral_congr_ae (ℱ.le s A hA) ((hM_eq s).mono fun _ h _ ↦ h)]
  exact setIntegral_jointGirsanovComplexExp_of_bdd hH_T_pred (le_max_right K 0) hH_T_bdd θ hst hA

/-- **True martingale property and unit terminal expectation of `multiStochasticExp`**:
if each `H k` is `LocallyBrownianIntegrable` and uniformly bounded on `(0, T] × Ω`, then
`t ↦ multiStochasticExp H (min t T)` is a true `(multiWienerFiltration κ, multiWienerMeasure κ)`-
martingale and `∫ ω, multiStochasticExp H T ω ∂(multiWienerMeasure κ) = 1`. -/
theorem martingale_multiStochasticExp_of_bdd_on_Ioc {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    (T : ℝ≥0) {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K) :
    Martingale (fun t ↦ multiStochasticExp H (min t T))
        (multiWienerFiltration κ) (multiWienerMeasure κ) ∧
      ∫ ω, multiStochasticExp H T ω ∂(multiWienerMeasure κ) = 1 := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  have hadp : StronglyAdapted ℱ (fun t ↦ multiStochasticExp H (min t T)) := fun t ↦
    (stronglyAdapted_multiStochasticExp (fun k ↦ (hH k).isStronglyPredictable) (min t T)).mono
      (ℱ.mono (min_le_left t T))
  have hint (t : ℝ≥0) : Integrable (multiStochasticExp H (min t T)) P :=
    (memLp_multiStochasticExp_min_of_bdd hH hbdd t 1).integrable le_rfl
  have hmart : Martingale (fun t ↦ multiStochasticExp H (min t T)) ℱ P := by
    refine ⟨hadp, fun {s t} hst ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
      (fun A _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ ?_)
      (hadp s).aestronglyMeasurable).symm
    have hC := setIntegral_jointLevyComplexExp_mul_min_of_bdd_on_Ioc hH hbdd 0 hst hA
    have hsimp (u : ℝ≥0) : (fun ω ↦ jointLevyComplexExp (0 : κ → ℝ) (multiGirsanovDrift H T) u ω *
        (multiStochasticExp H (min u T) ω : ℂ)) = fun ω ↦ (multiStochasticExp H (min u T) ω : ℂ) :=
      funext fun _ ↦ by simp
    simp_rw [hsimp] at hC
    simpa only [integral_complex_ofReal, Complex.ofReal_re] using (congrArg Complex.re hC).symm
  have h1 := hmart.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
  simp only [setIntegral_univ, min_self, min_eq_left (zero_le (a := T))] at h1
  refine ⟨hmart, ?_⟩
  change ∫ ω, multiStochasticExp H T ω ∂P = 1
  rw [← h1, integral_congr_ae (multiStochasticExp_zero_time_ae_eq hH)]; simp

/-- Under boundedness on `(0, T] × Ω`, `multiGirsanovMeasure H T` is a probability measure on
`MultiWienerSpace κ`. -/
theorem isProbabilityMeasure_multiGirsanovMeasure {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K) :
    IsProbabilityMeasure (multiGirsanovMeasure H T) :=
  isProbabilityMeasure_multiGirsanovMeasure_of_integral_eq_one
    ((memLp_multiStochasticExp_of_bdd hH hbdd 1).integrable le_rfl)
    (martingale_multiStochasticExp_of_bdd_on_Ioc hH T hbdd).2

end MomentsAndMartingale

end ProbabilityTheory

end
