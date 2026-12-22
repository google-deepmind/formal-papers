module

public import PaperLib.Probability.Concentration.HeavyOnLeft
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Martingale.OptionalStopping

import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import PaperLib.Statistics.Sequential.Ville
import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Method of Mixtures and Time-Uniform Self-Normalized Supermartingale Concentration

This module develops the Robbins–Siegmund / de la Peña–Klass–Lai method of mixtures for
parameter-indexed nonnegative supermartingales together with the Gaussian-mixture Laplace process
and de la Peña–Lai–Shao time-uniform self-normalized concentration inequalities:

1. **Shifted filtrations and parameter-integrated mixture processes**:
   `MeasureTheory.Filtration.shift` (`(ℱ.shift k) n = ℱ (n + k)`) and
   `MeasureTheory.mixtureProcess` (`∫ θ, M n ω θ ∂h`), with adaptation, fixed-time Fubini
   expectation bounds (allowing time-varying mixing laws `h n`), supermartingale and martingale
   preservation for fixed mixing laws `h`, Fatou optional stopping bounds at arbitrary stopping
   times (`t ≥ 0` and `t ≥ 1`), and `MeasureTheory.exists_time_varying_mixture_stoppedValue_gt_one`
   showing stopped expectations can equal `2 > 1` when `h n` varies with `n`.
2. **Gaussian-mixture e-processes and time-uniform self-normalized concentration**:
   `ProbabilityTheory.selfNormMixture` and `ProbabilityTheory.selfNormBoundary`, exact Gaussian
   Laplace integral identities, threshold duality `selfNormBoundary δ L b ≤ |a| ↔ 1 / δ ≤
   selfNormMixture L a b`, supermartingale preservation, anytime bounds for all `0 < L` and `0 < δ`
   (`t ≥ 0` and `t ≥ 1`), fixed-time `HasCanonicalSelfNormalizedMGF` bounds, and
   `ProbabilityTheory.exists_time_varying_L_violates_anytime_selfNorm` showing `L_t = t` forces
   anytime coverage to `0 < 1 - δ` for every `δ ∈ (0, 1)`.

## Main declarations

* `MeasureTheory.Filtration.shift`, `MeasureTheory.Filtration.shift_apply`,
  `MeasureTheory.mixtureProcess`, `MeasureTheory.mixtureProcess_def`,
  `MeasureTheory.mixtureProcess_apply`
* `MeasureTheory.integrable_uncurry_of_integral_le_one`,
  `MeasureTheory.integrable_mixtureProcess_of_integral_le_one`,
  `MeasureTheory.integral_mixtureProcess_le_one`,
  `MeasureTheory.integral_mixtureProcess_le_one_of_supermartingale`,
  `MeasureTheory.integral_mixtureProcess_le_one_of_supermartingale_shift_one`
* `MeasureTheory.stronglyMeasurable_mixtureProcess`, `MeasureTheory.stronglyAdapted_mixtureProcess`,
  `MeasureTheory.supermartingale_mixtureProcess`, `MeasureTheory.martingale_mixtureProcess`,
  `MeasureTheory.integral_mixtureProcess_zero_le_one`,
  `MeasureTheory.integral_mixtureProcess_zero_eq_one`
* `MeasureTheory.integrable_stoppedValue_slice_indicator`,
  `MeasureTheory.integral_stoppedValue_slice_indicator_le_one`,
  `MeasureTheory.integrable_stoppedValue_mixtureProcess_indicator`,
  `MeasureTheory.integral_stoppedValue_mixtureProcess_indicator_le_one`,
  `MeasureTheory.integral_stoppedValue_mixtureProcess_le_one_of_ae_ne_top`,
  `MeasureTheory.supermartingale_mixtureProcess_shift_one`,
  `MeasureTheory.integrable_stoppedValue_slice_indicator_of_one_le`,
  `MeasureTheory.integral_stoppedValue_slice_indicator_le_one_of_one_le`,
  `MeasureTheory.integrable_stoppedValue_mixtureProcess_indicator_of_one_le`,
  `MeasureTheory.integral_stoppedValue_mixtureProcess_indicator_le_one_of_one_le`,
  `MeasureTheory.exists_time_varying_mixture_stoppedValue_gt_one`
* `ProbabilityTheory.selfNormMixture`, `ProbabilityTheory.selfNormMixture_def`,
  `ProbabilityTheory.selfNormBoundary`, `ProbabilityTheory.selfNormBoundary_def`,
  `ProbabilityTheory.integrable_exp_mul_gaussianDensity`,
  `ProbabilityTheory.integral_exp_mul_gaussianDensity_eq_selfNormMixture`,
  `ProbabilityTheory.integral_exp_gaussianReal_eq_selfNormMixture`,
  `ProbabilityTheory.selfNormBoundary_le_abs_iff`, `ProbabilityTheory.selfNormBoundary_lt_abs_iff`
* `ProbabilityTheory.supermartingale_selfNormMixture`,
  `ProbabilityTheory.integral_selfNormMixture_zero_le_one`,
  `ProbabilityTheory.measureReal_exists_selfNormBoundary_le_abs_le`,
  `ProbabilityTheory.measureReal_exists_selfNormBoundary_lt_abs_le`,
  `ProbabilityTheory.one_sub_le_measureReal_forall_abs_le_selfNormBoundary`,
  `ProbabilityTheory.measureReal_exists_one_le_selfNormBoundary_le_abs_le`,
  `ProbabilityTheory.measureReal_exists_one_le_selfNormBoundary_lt_abs_le`,
  `ProbabilityTheory.one_sub_le_measureReal_forall_one_le_abs_le_selfNormBoundary`,
  `ProbabilityTheory.HasCanonicalSelfNormalizedMGF.integrable_and_integral_selfNormMixture_le_one`,
  `ProbabilityTheory.HasCanonicalSelfNormalizedMGF.measureReal_selfNormBoundary_le_abs_le`,
  `ProbabilityTheory.HasCanonicalSelfNormalizedMGF.measureReal_selfNormBoundary_lt_abs_le`,
  `ProbabilityTheory.HasCanonicalSelfNormalizedMGF.one_sub_le_measureReal_abs_le_selfNormBoundary`,
  `ProbabilityTheory.exists_time_varying_L_violates_anytime_selfNorm`

## References

* Yingru Li, *Probability Tools for Sequential Random Projection*, arXiv:2402.14026 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### 1. Shifted filtrations and parameter-integrated mixture processes -/

section ShiftedFiltration

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- Forward-shifted discrete filtration `(ℱ.shift k) n = ℱ (n + k)`. -/
def Filtration.shift (ℱ : Filtration ℕ m₀) (k : ℕ) : Filtration ℕ m₀ where
  seq n := ℱ (n + k)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_right hij k)
  le' n := ℱ.le (n + k)

/-- Definitional coercion formula for `MeasureTheory.Filtration.shift`. -/
theorem Filtration.coeFn_shift (ℱ : Filtration ℕ m₀) (k : ℕ) :
    ⇑(ℱ.shift k) = fun n ↦ ℱ (n + k) := rfl

@[simp, grind =]
theorem Filtration.shift_apply (ℱ : Filtration ℕ m₀) (k n : ℕ) :
    ℱ.shift k n = ℱ (n + k) := rfl

@[simp, grind =]
theorem Filtration.shift_zero (ℱ : Filtration ℕ m₀) : ℱ.shift 0 = ℱ :=
  Filtration.ext (funext fun n ↦ by simp)

/-- Shifting a σ-finite filtration preserves σ-finiteness. -/
instance Filtration.sigmaFiniteFiltration_shift {P : Measure Ω} {ℱ : Filtration ℕ m₀}
    [SigmaFiniteFiltration P ℱ] (k : ℕ) : SigmaFiniteFiltration P (ℱ.shift k) :=
  ⟨fun n ↦ SigmaFiniteFiltration.SigmaFinite (n + k)⟩

private def shiftStoppingTime (k : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) : WithTop ℕ :=
  WithTop.recTopCoe ⊤ (fun m : ℕ ↦ WithTop.some (m - k)) (τ ω)

private lemma isStoppingTime_shiftStoppingTime {ℱ : Filtration ℕ m₀} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (k : ℕ) :
    IsStoppingTime (ℱ.shift k) (shiftStoppingTime k τ) := by
  intro n
  have hset : {ω | shiftStoppingTime k τ ω ≤ (n : WithTop ℕ)} =
      {ω | τ ω ≤ ((n + k : ℕ) : WithTop ℕ)} := by
    ext ω
    dsimp only [Set.mem_ofPred_eq, shiftStoppingTime]
    cases τ ω using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      change WithTop.some (m - k) ≤ (n : WithTop ℕ) ↔ WithTop.some m ≤ ((n + k : ℕ) : WithTop ℕ)
      simp
  change MeasurableSet[ℱ (n + k)] {ω | shiftStoppingTime k τ ω ≤ (n : WithTop ℕ)}
  exact hset ▸ hτ (n + k)

private lemma shiftStoppingTime_ne_top_iff {k : ℕ} {τ : Ω → WithTop ℕ} {ω : Ω} :
    shiftStoppingTime k τ ω ≠ ⊤ ↔ τ ω ≠ ⊤ := by
  dsimp [shiftStoppingTime]
  cases τ ω using WithTop.recTopCoe with
  | top => simp
  | coe m => exact iff_of_true WithTop.coe_ne_top WithTop.coe_ne_top

private lemma stoppedValue_shiftStoppingTime {β : Type*} (u : ℕ → Ω → β)
    {τ : Ω → WithTop ℕ} {k : ℕ} (hle : ∀ ω, (k : WithTop ℕ) ≤ τ ω) {ω : Ω} (hfin : τ ω ≠ ⊤) :
    stoppedValue (fun n ω' ↦ u (n + k) ω') (shiftStoppingTime k τ) ω =
      stoppedValue u τ ω := by
  have hω := hle ω
  lift τ ω to ℕ using hfin with m hm
  have hkm : k ≤ m := by simpa using hω
  have hmap : shiftStoppingTime k τ ω = WithTop.some (m - k) := by
    rw [shiftStoppingTime, ← hm]; rfl
  change u ((shiftStoppingTime k τ ω).untopA + k) ω = u (τ ω).untopA ω
  rw [hmap, ← hm, show (WithTop.some (m - k)).untopA = m - k from rfl,
    show (WithTop.some m).untopA = m from rfl, Nat.sub_add_cancel hkm]

private lemma indicator_stoppedValue_shiftStoppingTime {β : Type*} [Zero β] (u : ℕ → Ω → β)
    {τ : Ω → WithTop ℕ} {k : ℕ} (hle : ∀ ω, (k : WithTop ℕ) ≤ τ ω) :
    {ω | shiftStoppingTime k τ ω ≠ ⊤}.indicator
        (stoppedValue (fun n ω' ↦ u (n + k) ω') (shiftStoppingTime k τ)) =
      {ω | τ ω ≠ ⊤}.indicator (stoppedValue u τ) := by
  ext ω
  by_cases hfin : τ ω = ⊤
  · have hfin' : shiftStoppingTime k τ ω = ⊤ := by
      simpa [not_not] using shiftStoppingTime_ne_top_iff.not.mpr (not_not.mpr hfin)
    simp [hfin, hfin']
  · rw [Set.indicator_of_mem (shiftStoppingTime_ne_top_iff.mpr hfin), Set.indicator_of_mem hfin,
      stoppedValue_shiftStoppingTime u hle hfin]

private lemma sigmaFinite_measure_of_filtration (P : Measure Ω) (ℱ : Filtration ℕ m₀)
    [SigmaFiniteFiltration P ℱ] : SigmaFinite P := by
  have hm := ℱ.le 0
  have _ : SigmaFinite (P.trim hm) := SigmaFiniteFiltration.SigmaFinite 0
  exact ⟨⟨{
    set := spanningSets (P.trim hm)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ (trim_measurableSet_eq hm
      (measurableSet_spanningSets (P.trim hm) n)).symm ▸ measure_spanningSets_lt_top (P.trim hm) n
    spanning := iUnion_spanningSets (P.trim hm) }⟩⟩

end ShiftedFiltration

section MixtureProcessDefs

variable {Ω Θ : Type*} [MeasurableSpace Θ]

/-- The parameter-integrated **mixture process** `mixtureProcess M h n ω = ∫ θ, M n ω θ ∂h`
associated with a family `M : ℕ → Ω → Θ → ℝ` and a mixing measure `h : Measure Θ`. -/
noncomputable def mixtureProcess (M : ℕ → Ω → Θ → ℝ) (h : Measure Θ) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ θ, M n ω θ ∂h

/-- Definitional unfolding of `MeasureTheory.mixtureProcess`. -/
theorem mixtureProcess_def (M : ℕ → Ω → Θ → ℝ) (h : Measure Θ) :
    mixtureProcess M h = fun n ω ↦ ∫ θ, M n ω θ ∂h := rfl

@[simp, grind =]
theorem mixtureProcess_apply (M : ℕ → Ω → Θ → ℝ) (h : Measure Θ) (n : ℕ) (ω : Ω) :
    mixtureProcess M h n ω = ∫ θ, M n ω θ ∂h := rfl

@[grind =]
theorem mixtureProcess_zero_measure (M : ℕ → Ω → Θ → ℝ) (n : ℕ) (ω : Ω) :
    mixtureProcess M (0 : Measure Θ) n ω = 0 := by simp

@[grind =]
theorem mixtureProcess_dirac [MeasurableSingletonClass Θ] (M : ℕ → Ω → Θ → ℝ) (θ₀ : Θ) (n : ℕ)
    (ω : Ω) : mixtureProcess M (Measure.dirac θ₀) n ω = M n ω θ₀ := by simp

/-- Nonnegativity of `MeasureTheory.mixtureProcess` from pointwise nonnegativity of `M n ω`. -/
theorem mixtureProcess_nonneg {M : ℕ → Ω → Θ → ℝ} (h : Measure Θ) {n : ℕ} {ω : Ω}
    (hnn : ∀ θ, 0 ≤ M n ω θ) : 0 ≤ mixtureProcess M h n ω :=
  integral_nonneg hnn

@[simp, grind =]
theorem stoppedValue_mixtureProcess (M : ℕ → Ω → Θ → ℝ) (h : Measure Θ) (τ : Ω → WithTop ℕ)
    (ω : Ω) :
    stoppedValue (mixtureProcess M h) τ ω =
      ∫ θ, stoppedValue (fun n ω' ↦ M n ω' θ) τ ω ∂h := rfl

/-- If `uncurry (M n)` is `(ℱ n).prod mΘ`-measurable and `h` is s-finite, then
`mixtureProcess M h n` is `ℱ n`-strongly measurable. -/
theorem stronglyMeasurable_mixtureProcess {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
    {M : ℕ → Ω → Θ → ℝ} (h : Measure Θ) [SFinite h] {n : ℕ}
    (hmeas : Measurable[(ℱ n).prod ‹MeasurableSpace Θ›] (uncurry (M n))) :
    StronglyMeasurable[ℱ n] (mixtureProcess M h n) := by
  let _ : MeasurableSpace Ω := ℱ n
  exact hmeas.stronglyMeasurable.integral_prod_right'

/-- Joint `(ℱ n).prod mΘ`-measurability at every time `n` makes `mixtureProcess M h` strongly
adapted to `ℱ`. -/
theorem stronglyAdapted_mixtureProcess {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀}
    {M : ℕ → Ω → Θ → ℝ} (h : Measure Θ) [SFinite h]
    (hmeas : ∀ n, Measurable[(ℱ n).prod ‹MeasurableSpace Θ›] (uncurry (M n))) :
    StronglyAdapted ℱ (mixtureProcess M h) :=
  fun n ↦ stronglyMeasurable_mixtureProcess h (hmeas n)

end MixtureProcessDefs

/-! ### 2. Fixed-time mixture expectation bounds (including time-varying mixing measures) -/

section FixedTimeMixture

variable {Ω Θ : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Θ]

/-- **Tonelli–Fubini product integrability**: if `uncurry (M n)` is `P.prod h`-a.e. strongly
measurable on an s-finite space `P` and probability space `h`, `0 ≤ M n ω θ`, and `ω ↦ M n ω θ`
is `P`-integrable with `∫ ω, M n ω θ ∂P ≤ 1` for `h`-a.e. `θ`, then `uncurry (M n)` is
`P.prod h`-integrable. -/
theorem integrable_uncurry_of_integral_le_one {P : Measure Ω} [SFinite P] {h : Measure Θ}
    [IsProbabilityMeasure h] {M : ℕ → Ω → Θ → ℝ} {n : ℕ}
    (hmeas : AEStronglyMeasurable (uncurry (M n)) (P.prod h)) (hnn : ∀ ω θ, 0 ≤ M n ω θ)
    (hint : ∀ᵐ θ ∂h, Integrable (fun ω ↦ M n ω θ) P)
    (hle : ∀ᵐ θ ∂h, ∫ ω, M n ω θ ∂P ≤ 1) :
    Integrable (uncurry (M n)) (P.prod h) := by
  rw [integrable_prod_iff' hmeas]
  refine ⟨hint, ?_⟩
  rw [show (fun θ ↦ ∫ ω, ‖uncurry (M n) (ω, θ)‖ ∂P) = fun θ ↦ ∫ ω, M n ω θ ∂P by
    ext θ; exact integral_congr_ae (ae_of_all _ fun ω ↦ Real.norm_of_nonneg (hnn ω θ))]
  refine (integrable_const (1 : ℝ)).mono' hmeas.prod_swap.integral_prod_right' ?_
  filter_upwards [hle] with θ hθ
  rwa [Real.norm_of_nonneg (integral_nonneg fun ω ↦ hnn ω θ)]

/-- **Fixed-time integrability of `mixtureProcess`** from bounded slice expectations. -/
theorem integrable_mixtureProcess_of_integral_le_one {P : Measure Ω} [SFinite P] {h : Measure Θ}
    [IsProbabilityMeasure h] {M : ℕ → Ω → Θ → ℝ} {n : ℕ}
    (hmeas : AEStronglyMeasurable (uncurry (M n)) (P.prod h)) (hnn : ∀ ω θ, 0 ≤ M n ω θ)
    (hint : ∀ᵐ θ ∂h, Integrable (fun ω ↦ M n ω θ) P)
    (hle : ∀ᵐ θ ∂h, ∫ ω, M n ω θ ∂P ≤ 1) :
    Integrable (mixtureProcess M h n) P :=
  (integrable_uncurry_of_integral_le_one hmeas hnn hint hle).integral_prod_left

/-- **Fixed-time mixture expectation bound**: for any probability measure `h` on `Θ` (possibly
depending on `n`), if `uncurry (M n)` is `P.prod h`-a.e. strongly measurable, `0 ≤ M n ω θ`, and
`ω ↦ M n ω θ` is `P`-integrable with `∫ ω, M n ω θ ∂P ≤ 1` for `h`-a.e. `θ`, then
`∫ ω, mixtureProcess M h n ω ∂P ≤ 1`. -/
theorem integral_mixtureProcess_le_one {P : Measure Ω} [SFinite P] {h : Measure Θ}
    [IsProbabilityMeasure h] {M : ℕ → Ω → Θ → ℝ} {n : ℕ}
    (hmeas : AEStronglyMeasurable (uncurry (M n)) (P.prod h)) (hnn : ∀ ω θ, 0 ≤ M n ω θ)
    (hint : ∀ᵐ θ ∂h, Integrable (fun ω ↦ M n ω θ) P)
    (hle : ∀ᵐ θ ∂h, ∫ ω, M n ω θ ∂P ≤ 1) :
    ∫ ω, mixtureProcess M h n ω ∂P ≤ 1 := by
  have hprod := integrable_uncurry_of_integral_le_one hmeas hnn hint hle
  rw [mixtureProcess_def, integral_integral_swap hprod]
  exact (integral_mono_ae hprod.integral_prod_right (integrable_const 1) hle).trans_eq (by simp)

/-- **Time-varying mixture expectation bound for nonnegative supermartingales (`t ≥ 0`)**:
for any sequence of probability measures `h : ℕ → Measure Θ` and any `n : ℕ`, if `uncurry (M n)`
is `P.prod (h n)`-a.e. strongly measurable, `0 ≤ M n ω θ`, and `k ↦ M k · θ` is an `(ℱ, P)`-
supermartingale with `∫ ω, M 0 ω θ ∂P ≤ 1` for `(h n)`-a.e. `θ`, then
`Integrable (mixtureProcess M (h n) n) P` and `∫ ω, mixtureProcess M (h n) n ω ∂P ≤ 1`. -/
theorem integral_mixtureProcess_le_one_of_supermartingale {P : Measure Ω} {ℱ : Filtration ℕ m₀}
    [SigmaFiniteFiltration P ℱ] (h : ℕ → Measure Θ) [∀ n, IsProbabilityMeasure (h n)]
    {M : ℕ → Ω → Θ → ℝ} (n : ℕ)
    (hmeas : AEStronglyMeasurable (uncurry (M n)) (P.prod (h n))) (hnn : ∀ ω θ, 0 ≤ M n ω θ)
    (hsm : ∀ᵐ θ ∂h n, Supermartingale (fun k ω ↦ M k ω θ) ℱ P)
    (hinit : ∀ᵐ θ ∂h n, ∫ ω, M 0 ω θ ∂P ≤ 1) :
    Integrable (mixtureProcess M (h n) n) P ∧ ∫ ω, mixtureProcess M (h n) n ω ∂P ≤ 1 := by
  let _ : SigmaFinite P := sigmaFinite_measure_of_filtration P ℱ
  have hint : ∀ᵐ θ ∂h n, Integrable (fun ω ↦ M n ω θ) P := hsm.mono fun _ hθ ↦ hθ.integrable n
  have hle : ∀ᵐ θ ∂h n, ∫ ω, M n ω θ ∂P ≤ 1 := by
    filter_upwards [hsm, hinit] with θ hθ h0
    have hstep := hθ.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at hstep
    exact hstep.trans h0
  exact ⟨integrable_mixtureProcess_of_integral_le_one hmeas hnn hint hle,
    integral_mixtureProcess_le_one hmeas hnn hint hle⟩

/-- **Time-varying mixture expectation bound for index-`1` supermartingales (`t ≥ 1`)**. -/
theorem integral_mixtureProcess_le_one_of_supermartingale_shift_one {P : Measure Ω}
    {ℱ : Filtration ℕ m₀} [SigmaFiniteFiltration P ℱ] (h : ℕ → Measure Θ)
    [∀ n, IsProbabilityMeasure (h n)] {M : ℕ → Ω → Θ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hmeas : AEStronglyMeasurable (uncurry (M t)) (P.prod (h t))) (hnn : ∀ ω θ, 0 ≤ M t ω θ)
    (hsm : ∀ᵐ θ ∂h t, Supermartingale (fun k ω ↦ M (k + 1) ω θ) (ℱ.shift 1) P)
    (hinit : ∀ᵐ θ ∂h t, ∫ ω, M 1 ω θ ∂P ≤ 1) :
    Integrable (mixtureProcess M (h t) t) P ∧ ∫ ω, mixtureProcess M (h t) t ω ∂P ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact integral_mixtureProcess_le_one_of_supermartingale (ℱ := ℱ.shift 1)
    (fun m ↦ h (m + 1)) (M := fun m ω θ ↦ M (m + 1) ω θ) k hmeas hnn hsm hinit

end FixedTimeMixture

/-! ### 3. Supermartingale preservation and Fatou optional stopping for fixed mixtures -/

section FixedMixtureSupermartingale

variable {Ω Θ : Type*} {m₀ : MeasurableSpace Ω} [mΘ : MeasurableSpace Θ]
  {P : Measure Ω} {ℱ : Filtration ℕ m₀} [SigmaFiniteFiltration P ℱ]

private lemma integrable_restrict_prod_left {h : Measure Θ} [SFinite h] [SFinite P]
    {f : Ω × Θ → ℝ} (hf : Integrable f (P.prod h)) (s : Set Ω) :
    Integrable f ((P.restrict s).prod h) := by
  rw [← Measure.restrict_univ (μ := h), Measure.prod_restrict]; exact hf.restrict

private lemma setIntegral_mixtureProcess_eq {h : Measure Θ} [SFinite h] [SFinite P]
    {M : ℕ → Ω → Θ → ℝ} {n : ℕ} (hprod : Integrable (uncurry (M n)) (P.prod h)) (s : Set Ω) :
    ∫ ω in s, mixtureProcess M h n ω ∂P = ∫ θ, (∫ ω in s, M n ω θ ∂P) ∂h :=
  integral_integral_swap (integrable_restrict_prod_left hprod s)

/-- **Method of mixtures (supermartingale preservation)** for a fixed probability measure `h`. -/
theorem supermartingale_mixtureProcess {h : Measure Θ} [IsProbabilityMeasure h]
    {M : ℕ → Ω → Θ → ℝ} (hmeas : ∀ n, Measurable[(ℱ n).prod mΘ] (uncurry (M n)))
    (hnn : ∀ n ω θ, 0 ≤ M n ω θ)
    (hsm : ∀ᵐ θ ∂h, Supermartingale (fun n ω ↦ M n ω θ) ℱ P)
    (hinit : ∀ᵐ θ ∂h, ∫ ω, M 0 ω θ ∂P ≤ 1) :
    Supermartingale (mixtureProcess M h) ℱ P := by
  let _ : SigmaFinite P := sigmaFinite_measure_of_filtration P ℱ
  have hadp : StronglyAdapted ℱ (mixtureProcess M h) := stronglyAdapted_mixtureProcess h hmeas
  have hprod : ∀ n, Integrable (uncurry (M n)) (P.prod h) := fun n ↦ by
    have hm_amb := (hmeas n).mono (MeasurableSpace.prod_mono (ℱ.le n) le_rfl) le_rfl
    have hle_n : ∀ᵐ θ ∂h, ∫ ω, M n ω θ ∂P ≤ 1 := by
      filter_upwards [hsm, hinit] with θ hθ h0
      have hstep := hθ.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at hstep
      exact hstep.trans h0
    exact integrable_uncurry_of_integral_le_one hm_amb.aestronglyMeasurable (hnn n)
      (hsm.mono fun _ hθ ↦ hθ.integrable n) hle_n
  rw [← neg_neg (mixtureProcess M h)]
  refine Submartingale.neg
    (submartingale_of_setIntegral_le hadp.neg (fun n ↦ (hprod n).integral_prod_left.neg) ?_)
  intro i j hij s hs
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
  rw [setIntegral_mixtureProcess_eq (hprod j) s, setIntegral_mixtureProcess_eq (hprod i) s]
  exact integral_mono_ae (integrable_restrict_prod_left (hprod j) s).integral_prod_right
    (integrable_restrict_prod_left (hprod i) s).integral_prod_right
    (hsm.mono fun θ hθ ↦ hθ.setIntegral_le hij hs)

/-- Initial expectation bound `∫ ω, mixtureProcess M h 0 ω ∂P ≤ 1` for a fixed mixing law `h`. -/
theorem integral_mixtureProcess_zero_le_one {h : Measure Θ} [IsProbabilityMeasure h]
    {M : ℕ → Ω → Θ → ℝ} (hmeas₀ : Measurable[(ℱ 0).prod mΘ] (uncurry (M 0)))
    (hnn₀ : ∀ ω θ, 0 ≤ M 0 ω θ) (hint₀ : ∀ᵐ θ ∂h, Integrable (fun ω ↦ M 0 ω θ) P)
    (hinit : ∀ᵐ θ ∂h, ∫ ω, M 0 ω θ ∂P ≤ 1) :
    ∫ ω, mixtureProcess M h 0 ω ∂P ≤ 1 := by
  let _ : SigmaFinite P := sigmaFinite_measure_of_filtration P ℱ
  exact integral_mixtureProcess_le_one
    (hmeas₀.mono (MeasurableSpace.prod_mono (ℱ.le 0) le_rfl) le_rfl).aestronglyMeasurable
    hnn₀ hint₀ hinit

/-- **Method of mixtures (martingale preservation)** for a fixed probability measure `h`. -/
theorem martingale_mixtureProcess {h : Measure Θ} [IsProbabilityMeasure h]
    {M : ℕ → Ω → Θ → ℝ} (hmeas : ∀ n, Measurable[(ℱ n).prod mΘ] (uncurry (M n)))
    (hnn : ∀ n ω θ, 0 ≤ M n ω θ)
    (hmart : ∀ᵐ θ ∂h, Martingale (fun n ω ↦ M n ω θ) ℱ P)
    (hinit : ∀ᵐ θ ∂h, ∫ ω, M 0 ω θ ∂P = 1) :
    Martingale (mixtureProcess M h) ℱ P := by
  let _ : SigmaFinite P := sigmaFinite_measure_of_filtration P ℱ
  have hadp : StronglyAdapted ℱ (mixtureProcess M h) := stronglyAdapted_mixtureProcess h hmeas
  have hprod : ∀ n, Integrable (uncurry (M n)) (P.prod h) := fun n ↦ by
    have hm_amb := (hmeas n).mono (MeasurableSpace.prod_mono (ℱ.le n) le_rfl) le_rfl
    have hle_n : ∀ᵐ θ ∂h, ∫ ω, M n ω θ ∂P ≤ 1 := by
      filter_upwards [hmart, hinit] with θ hθ h0
      have hstep := hθ.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ, h0] at hstep
      exact hstep.symm.le
    exact integrable_uncurry_of_integral_le_one hm_amb.aestronglyMeasurable (hnn n)
      (hmart.mono fun _ hθ ↦ hθ.integrable n) hle_n
  rw [hadp.martingale_iff_setIntegral_eq (fun n ↦ (hprod n).integral_prod_left)]
  intro i j hij s hs
  rw [setIntegral_mixtureProcess_eq (hprod i) s, setIntegral_mixtureProcess_eq (hprod j) s]
  exact integral_congr_ae (hmart.mono fun θ hθ ↦ hθ.setIntegral_eq hij hs)

/-- Unit initial expectation `∫ ω, mixtureProcess M h 0 ω ∂P = 1` when `∫ ω, M 0 ω θ ∂P = 1` a.e. -/
theorem integral_mixtureProcess_zero_eq_one {h : Measure Θ} [IsProbabilityMeasure h]
    {M : ℕ → Ω → Θ → ℝ} (hmeas₀ : Measurable[(ℱ 0).prod mΘ] (uncurry (M 0)))
    (hnn₀ : ∀ ω θ, 0 ≤ M 0 ω θ) (hint₀ : ∀ᵐ θ ∂h, Integrable (fun ω ↦ M 0 ω θ) P)
    (hinit : ∀ᵐ θ ∂h, ∫ ω, M 0 ω θ ∂P = 1) :
    ∫ ω, mixtureProcess M h 0 ω ∂P = 1 := by
  let _ : SigmaFinite P := sigmaFinite_measure_of_filtration P ℱ
  have hm_amb := hmeas₀.mono (MeasurableSpace.prod_mono (ℱ.le 0) le_rfl) le_rfl
  have hprod := integrable_uncurry_of_integral_le_one hm_amb.aestronglyMeasurable hnn₀ hint₀
    (hinit.mono fun _ h0 ↦ h0.le)
  rw [mixtureProcess_def, integral_integral_swap hprod, integral_congr_ae hinit]; simp

/-- **Stopped mixture integrability (`t ≥ 0`)** for a fixed mixing probability measure `h`. -/
theorem integrable_stoppedValue_mixtureProcess_indicator {h : Measure Θ} [IsProbabilityMeasure h]
    {M : ℕ → Ω → Θ → ℝ} (hmeas : ∀ n, Measurable[(ℱ n).prod mΘ] (uncurry (M n)))
    (hnn : ∀ n ω θ, 0 ≤ M n ω θ)
    (hsm : ∀ᵐ θ ∂h, Supermartingale (fun n ω ↦ M n ω θ) ℱ P)
    (hinit : ∀ᵐ θ ∂h, ∫ ω, M 0 ω θ ∂P ≤ 1) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (mixtureProcess M h) τ)) P :=
  (supermartingale_mixtureProcess hmeas hnn hsm hinit).integrable_stoppedValue_indicator
    (fun n ↦ ae_of_all _ fun ω ↦ mixtureProcess_nonneg h (hnn n ω)) hτ

/-- **Stopped mixture expectation bound (`t ≥ 0`)** for a fixed mixing probability measure `h`. -/
theorem integral_stoppedValue_mixtureProcess_indicator_le_one {h : Measure Θ}
    [IsProbabilityMeasure h] {M : ℕ → Ω → Θ → ℝ}
    (hmeas : ∀ n, Measurable[(ℱ n).prod mΘ] (uncurry (M n))) (hnn : ∀ n ω θ, 0 ≤ M n ω θ)
    (hsm : ∀ᵐ θ ∂h, Supermartingale (fun n ω ↦ M n ω θ) ℱ P)
    (hinit : ∀ᵐ θ ∂h, ∫ ω, M 0 ω θ ∂P ≤ 1) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue (mixtureProcess M h) τ) ω ∂P ≤ 1 :=
  ((supermartingale_mixtureProcess hmeas hnn hsm hinit).integral_stoppedValue_indicator_le
    (fun n ↦ ae_of_all _ fun ω ↦ mixtureProcess_nonneg h (hnn n ω)) hτ).trans
    (integral_mixtureProcess_zero_le_one (ℱ := ℱ) (hmeas 0) (hnn 0)
      (hsm.mono fun _ hθ ↦ hθ.integrable 0) hinit)

/-- **Almost-surely finite stopped mixture expectation bound (`t ≥ 0`)**. -/
theorem integral_stoppedValue_mixtureProcess_le_one_of_ae_ne_top {h : Measure Θ}
    [IsProbabilityMeasure h] {M : ℕ → Ω → Θ → ℝ}
    (hmeas : ∀ n, Measurable[(ℱ n).prod mΘ] (uncurry (M n))) (hnn : ∀ n ω θ, 0 ≤ M n ω θ)
    (hsm : ∀ᵐ θ ∂h, Supermartingale (fun n ω ↦ M n ω θ) ℱ P)
    (hinit : ∀ᵐ θ ∂h, ∫ ω, M 0 ω θ ∂P ≤ 1)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    Integrable (stoppedValue (mixtureProcess M h) τ) P ∧
      ∫ ω, stoppedValue (mixtureProcess M h) τ ω ∂P ≤ 1 := by
  have hS := supermartingale_mixtureProcess hmeas hnn hsm hinit
  have hnn' : ∀ n, 0 ≤ᵐ[P] mixtureProcess M h n :=
    fun n ↦ ae_of_all _ fun ω ↦ mixtureProcess_nonneg h (hnn n ω)
  exact ⟨hS.integrable_stoppedValue_of_ae_ne_top hnn' hτ hfin,
    (hS.integral_stoppedValue_le_of_ae_ne_top hnn' hτ hfin).trans
      (integral_mixtureProcess_zero_le_one (ℱ := ℱ) (hmeas 0) (hnn 0)
        (hsm.mono fun _ hθ ↦ hθ.integrable 0) hinit)⟩

/-- **Shifted supermartingale preservation (`t ≥ 1`)** wrt `ℱ.shift 1`. -/
theorem supermartingale_mixtureProcess_shift_one {h : Measure Θ} [IsProbabilityMeasure h]
    {M : ℕ → Ω → Θ → ℝ} (hmeas : ∀ k, Measurable[(ℱ (k + 1)).prod mΘ] (uncurry (M (k + 1))))
    (hnn : ∀ k ω θ, 0 ≤ M (k + 1) ω θ)
    (hsm : ∀ᵐ θ ∂h, Supermartingale (fun k ω ↦ M (k + 1) ω θ) (ℱ.shift 1) P)
    (hinit : ∀ᵐ θ ∂h, ∫ ω, M 1 ω θ ∂P ≤ 1) :
    Supermartingale (fun k ω ↦ mixtureProcess M h (k + 1) ω) (ℱ.shift 1) P ∧
      ∫ ω, mixtureProcess M h 1 ω ∂P ≤ 1 :=
  ⟨supermartingale_mixtureProcess (ℱ := ℱ.shift 1) (M := fun k ω θ ↦ M (k + 1) ω θ)
      hmeas hnn hsm hinit,
    integral_mixtureProcess_zero_le_one (ℱ := ℱ.shift 1) (M := fun k ω θ ↦ M (k + 1) ω θ)
      (hmeas 0) (hnn 0) (hsm.mono fun _ hθ ↦ hθ.integrable 0) hinit⟩

/-- **Stopped mixture integrability (`t ≥ 1`)** for stopping times `τ` with `1 ≤ τ ω`. -/
theorem integrable_stoppedValue_mixtureProcess_indicator_of_one_le {h : Measure Θ}
    [IsProbabilityMeasure h] {M : ℕ → Ω → Θ → ℝ}
    (hmeas : ∀ k, Measurable[(ℱ (k + 1)).prod mΘ] (uncurry (M (k + 1))))
    (hnn : ∀ k ω θ, 0 ≤ M (k + 1) ω θ)
    (hsm : ∀ᵐ θ ∂h, Supermartingale (fun k ω ↦ M (k + 1) ω θ) (ℱ.shift 1) P)
    (hinit : ∀ᵐ θ ∂h, ∫ ω, M 1 ω θ ∂P ≤ 1)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hle : ∀ ω, (1 : WithTop ℕ) ≤ τ ω) :
    Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (mixtureProcess M h) τ)) P := by
  rw [← indicator_stoppedValue_shiftStoppingTime (mixtureProcess M h) hle]
  exact integrable_stoppedValue_mixtureProcess_indicator (ℱ := ℱ.shift 1)
    (M := fun k ω θ ↦ M (k + 1) ω θ) hmeas hnn hsm hinit
    (isStoppingTime_shiftStoppingTime hτ 1)

/-- **Stopped mixture expectation bound (`t ≥ 1`)** for stopping times `τ` with `1 ≤ τ ω`. -/
theorem integral_stoppedValue_mixtureProcess_indicator_le_one_of_one_le {h : Measure Θ}
    [IsProbabilityMeasure h] {M : ℕ → Ω → Θ → ℝ}
    (hmeas : ∀ k, Measurable[(ℱ (k + 1)).prod mΘ] (uncurry (M (k + 1))))
    (hnn : ∀ k ω θ, 0 ≤ M (k + 1) ω θ)
    (hsm : ∀ᵐ θ ∂h, Supermartingale (fun k ω ↦ M (k + 1) ω θ) (ℱ.shift 1) P)
    (hinit : ∀ᵐ θ ∂h, ∫ ω, M 1 ω θ ∂P ≤ 1)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hle : ∀ ω, (1 : WithTop ℕ) ≤ τ ω) :
    ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue (mixtureProcess M h) τ) ω ∂P ≤ 1 := by
  rw [← indicator_stoppedValue_shiftStoppingTime (mixtureProcess M h) hle]
  exact integral_stoppedValue_mixtureProcess_indicator_le_one (ℱ := ℱ.shift 1)
    (M := fun k ω θ ↦ M (k + 1) ω θ) hmeas hnn hsm hinit
    (isStoppingTime_shiftStoppingTime hτ 1)

end FixedMixtureSupermartingale

section StoppedSlice

variable {Ω Θ : Type*} {m₀ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℕ m₀} [SigmaFiniteFiltration P ℱ]

/-- **Stopped slice integrability (`t ≥ 0`)** at an arbitrary `ℱ`-stopping time `τ`. -/
theorem integrable_stoppedValue_slice_indicator {M : ℕ → Ω → Θ → ℝ} {θ : Θ}
    (hsm : Supermartingale (fun n ω ↦ M n ω θ) ℱ P) (hnn : ∀ n, 0 ≤ᵐ[P] fun ω ↦ M n ω θ)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun n ω ↦ M n ω θ) τ)) P :=
  hsm.integrable_stoppedValue_indicator hnn hτ

/-- **Stopped slice expectation bound (`t ≥ 0`)** at an arbitrary `ℱ`-stopping time `τ`. -/
theorem integral_stoppedValue_slice_indicator_le_one {M : ℕ → Ω → Θ → ℝ} {θ : Θ}
    (hsm : Supermartingale (fun n ω ↦ M n ω θ) ℱ P) (hnn : ∀ n, 0 ≤ᵐ[P] fun ω ↦ M n ω θ)
    (hinit : ∫ ω, M 0 ω θ ∂P ≤ 1) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun n ω ↦ M n ω θ) τ) ω ∂P ≤ 1 :=
  (hsm.integral_stoppedValue_indicator_le hnn hτ).trans hinit

/-- **Stopped slice integrability (`t ≥ 1`)** for stopping times `τ` with `1 ≤ τ ω`. -/
theorem integrable_stoppedValue_slice_indicator_of_one_le {M : ℕ → Ω → Θ → ℝ} {θ : Θ}
    (hsm : Supermartingale (fun k ω ↦ M (k + 1) ω θ) (ℱ.shift 1) P)
    (hnn : ∀ k, 0 ≤ᵐ[P] fun ω ↦ M (k + 1) ω θ)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hle : ∀ ω, (1 : WithTop ℕ) ≤ τ ω) :
    Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun n ω ↦ M n ω θ) τ)) P := by
  rw [← indicator_stoppedValue_shiftStoppingTime (fun n ω ↦ M n ω θ) hle]
  exact hsm.integrable_stoppedValue_indicator hnn (isStoppingTime_shiftStoppingTime hτ 1)

/-- **Stopped slice expectation bound (`t ≥ 1`)** for stopping times `τ` with `1 ≤ τ ω`. -/
theorem integral_stoppedValue_slice_indicator_le_one_of_one_le {M : ℕ → Ω → Θ → ℝ} {θ : Θ}
    (hsm : Supermartingale (fun k ω ↦ M (k + 1) ω θ) (ℱ.shift 1) P)
    (hnn : ∀ k, 0 ≤ᵐ[P] fun ω ↦ M (k + 1) ω θ) (hinit : ∫ ω, M 1 ω θ ∂P ≤ 1)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hle : ∀ ω, (1 : WithTop ℕ) ≤ τ ω) :
    ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun n ω ↦ M n ω θ) τ) ω ∂P ≤ 1 := by
  rw [← indicator_stoppedValue_shiftStoppingTime (fun n ω ↦ M n ω θ) hle]
  exact (hsm.integral_stoppedValue_indicator_le hnn
    (isStoppingTime_shiftStoppingTime hτ 1)).trans hinit

end StoppedSlice

/-! ### 4. Sharpness of time-invariance of the mixing measure -/

section TimeVaryingMixtureCounterexample

private noncomputable def fairBoolMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩

private def revealBoolFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by
    cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; exact le_rfl]
  le' i := by cases i <;> [exact bot_le; exact le_rfl]

private def switchMartingale : ℕ → Bool → Bool → ℝ
  | 0, _, _ => 1
  | _ + 1, ω, θ => if ω = θ then 2 else 0

private noncomputable def switchMixingLaw : ℕ → Measure Bool
  | 0 => Measure.dirac true
  | 1 => Measure.dirac true
  | _ + 2 => Measure.dirac false

/-- **Failure of optional stopping for time-varying mixing measures**: there exist a probability
measure `P` on `Bool`, a filtration `ℱ` with `ℱ 0 = ⊥`, a nonnegative family
`M : ℕ → Bool → Bool → ℝ` such that `fun n ω ↦ M n ω θ` is a unit-mean `(ℱ, P)`-martingale for
every `θ : Bool`, a sequence of probability measures `h : ℕ → Measure Bool`, and a bounded
`ℱ`-stopping time `τ : Bool → WithTop ℕ` with `1 ≤ τ ω ≤ 2` such that
`∫ ω, stoppedValue (fun n ω' ↦ mixtureProcess M (h n) n ω') τ ω ∂P = 2`. -/
theorem exists_time_varying_mixture_stoppedValue_gt_one :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → Bool → ℝ) (h : ℕ → Measure Bool) (τ : Bool → WithTop ℕ),
      IsProbabilityMeasure P ∧
      (∀ n, IsProbabilityMeasure (h n)) ∧
      ℱ 0 = ⊥ ∧
      (∀ n ω θ, 0 ≤ M n ω θ) ∧
      (∀ θ, Martingale (fun n ω ↦ M n ω θ) ℱ P) ∧
      (∀ n θ, ∫ ω, M n ω θ ∂P = 1) ∧
      IsStoppingTime ℱ τ ∧
      (∀ ω, (1 : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ 2) ∧
      ∫ ω, stoppedValue (fun n ω' ↦ mixtureProcess M (h n) n ω') τ ω ∂P = 2 := by
  let P : Measure Bool := fairBoolMeasure
  have hP : IsProbabilityMeasure P := by dsimp [P, fairBoolMeasure]; infer_instance
  have hh : ∀ n, IsProbabilityMeasure (switchMixingLaw n) := fun n ↦ by
    rcases n with _ | _ | n <;> dsimp [switchMixingLaw] <;> infer_instance
  let τ : Bool → WithTop ℕ := fun ω ↦ if ω then Nat.cast 1 else Nat.cast 2
  have hM_nn : ∀ n ω θ, 0 ≤ switchMartingale n ω θ := fun n ω θ ↦ by
    cases n <;> cases ω <;> cases θ <;> norm_num [switchMartingale]
  have hM_mean : ∀ n θ, ∫ ω, switchMartingale n ω θ ∂P = 1 := fun n θ ↦ by
    cases n <;> cases θ <;>
      simp [P, fairBoolMeasure, switchMartingale, ProbabilityTheory.integral_bernoulliMeasure]
    norm_num
  have hM_mart : ∀ θ, Martingale (fun n ω ↦ switchMartingale n ω θ) revealBoolFiltration P :=
    fun θ ↦ by
      have hadp : StronglyAdapted revealBoolFiltration (fun n ω ↦ switchMartingale n ω θ) :=
        fun n ↦ by
          cases n with
          | zero => exact stronglyMeasurable_const
          | succ _ => exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
      refine martingale_of_setIntegral_eq_succ hadp (fun _ ↦ Integrable.of_finite) fun i s hs ↦ ?_
      cases i with
      | zero =>
        change MeasurableSet[⊥] s at hs
        rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
        · simp
        · simp only [setIntegral_univ, hM_mean]
      | succ _ => rfl
  have hτ_stop : IsStoppingTime revealBoolFiltration τ := fun k ↦ by
    rcases k with _ | _ | k
    · change MeasurableSet[⊥] {ω : Bool | τ ω ≤ (0 : ℕ)}
      have hempty : {ω : Bool | τ ω ≤ (0 : ℕ)} = ∅ := by ext ω; cases ω <;> simp [τ]
      rw [hempty]; exact @MeasurableSet.empty Bool ⊥
    · trivial
    · trivial
  have hτ_bdd : ∀ ω, (1 : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ 2 := fun ω ↦ by
    cases ω <;> simp [τ]
  have hstop_eq : ∀ ω,
      stoppedValue (fun n ω' ↦ mixtureProcess switchMartingale (switchMixingLaw n) n ω') τ ω = 2 :=
    fun ω ↦ by
      cases ω
      · change mixtureProcess switchMartingale (switchMixingLaw (Nat.cast 2 : WithTop ℕ).untopA)
            (Nat.cast 2 : WithTop ℕ).untopA false = 2
        rw [show (Nat.cast 2 : WithTop ℕ).untopA = 2 from rfl]
        simp [switchMixingLaw, switchMartingale]
      · change mixtureProcess switchMartingale (switchMixingLaw (Nat.cast 1 : WithTop ℕ).untopA)
            (Nat.cast 1 : WithTop ℕ).untopA true = 2
        rw [show (Nat.cast 1 : WithTop ℕ).untopA = 1 from rfl]
        simp [switchMixingLaw, switchMartingale]
  refine ⟨P, revealBoolFiltration, switchMartingale, switchMixingLaw, τ, hP, hh, rfl, hM_nn,
    hM_mart, hM_mean, hτ_stop, hτ_bdd, ?_⟩
  simp_rw [hstop_eq]
  rw [integral_const, probReal_univ, one_smul]

end TimeVaryingMixtureCounterexample

end MeasureTheory

namespace ProbabilityTheory

/-! ### 5. Gaussian-mixture e-process and threshold-duality algebra -/

section SelfNormMixtureDefs

/-- The **Gaussian-mixture self-normalized e-value**
`selfNormMixture L a b = √(L / (L + b ^ 2)) * exp (a ^ 2 / (2 * (L + b ^ 2)))`. -/
noncomputable def selfNormMixture (L a b : ℝ) : ℝ :=
  Real.sqrt (L / (L + b ^ 2)) * Real.exp (a ^ 2 / (2 * (L + b ^ 2)))

/-- Definitional unfolding of `ProbabilityTheory.selfNormMixture`. -/
theorem selfNormMixture_def (L a b : ℝ) :
    selfNormMixture L a b =
      Real.sqrt (L / (L + b ^ 2)) * Real.exp (a ^ 2 / (2 * (L + b ^ 2))) := rfl

@[simp]
theorem selfNormMixture_nonneg (L a b : ℝ) : 0 ≤ selfNormMixture L a b :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)

/-- Strict positivity of `selfNormMixture L a b` for `0 < L`. -/
theorem selfNormMixture_pos {L : ℝ} (hL : 0 < L) (a b : ℝ) : 0 < selfNormMixture L a b :=
  mul_pos (Real.sqrt_pos.mpr (div_pos hL (by positivity))) (Real.exp_pos _)

@[simp, grind =]
theorem selfNormMixture_neg_left (L a b : ℝ) :
    selfNormMixture L (-a) b = selfNormMixture L a b := by simp [selfNormMixture_def]

@[simp, grind =]
theorem selfNormMixture_neg_right (L a b : ℝ) :
    selfNormMixture L a (-b) = selfNormMixture L a b := by simp [selfNormMixture_def]

@[simp, grind =]
theorem selfNormMixture_abs_left (L a b : ℝ) :
    selfNormMixture L |a| b = selfNormMixture L a b := by simp [selfNormMixture_def]

@[simp, grind =]
theorem selfNormMixture_abs_right (L a b : ℝ) :
    selfNormMixture L a |b| = selfNormMixture L a b := by simp [selfNormMixture_def]

@[simp, grind =]
theorem selfNormMixture_zero_left (L b : ℝ) :
    selfNormMixture L 0 b = Real.sqrt (L / (L + b ^ 2)) := by simp [selfNormMixture_def]

/-- At `b = 0` and `L ≠ 0`, `selfNormMixture L a 0 = exp (a ^ 2 / (2 * L))`. -/
@[grind =]
theorem selfNormMixture_zero_right {L : ℝ} (hL : L ≠ 0) (a : ℝ) :
    selfNormMixture L a 0 = Real.exp (a ^ 2 / (2 * L)) := by
  simp [selfNormMixture_def, div_self hL]

/-- The **self-normalized deviation boundary**
`selfNormBoundary δ L b = √(2 * (b ^ 2 + L) * log ((1 / δ) * √(b ^ 2 + L) / √L))`. -/
noncomputable def selfNormBoundary (δ L b : ℝ) : ℝ :=
  Real.sqrt (2 * (b ^ 2 + L) * Real.log ((1 / δ) * Real.sqrt (b ^ 2 + L) / Real.sqrt L))

/-- Definitional unfolding of `ProbabilityTheory.selfNormBoundary`. -/
theorem selfNormBoundary_def (δ L b : ℝ) :
    selfNormBoundary δ L b =
      Real.sqrt (2 * (b ^ 2 + L) * Real.log ((1 / δ) * Real.sqrt (b ^ 2 + L) / Real.sqrt L)) := rfl

@[simp]
theorem selfNormBoundary_nonneg (δ L b : ℝ) : 0 ≤ selfNormBoundary δ L b :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem selfNormBoundary_neg_right (δ L b : ℝ) :
    selfNormBoundary δ L (-b) = selfNormBoundary δ L b := by simp [selfNormBoundary_def]

@[simp, grind =]
theorem selfNormBoundary_abs_right (δ L b : ℝ) :
    selfNormBoundary δ L |b| = selfNormBoundary δ L b := by simp [selfNormBoundary_def]

/-- At `b = 0` and `0 < L`, `selfNormBoundary δ L 0 = √(2 * L * log (1 / δ))`. -/
@[grind =]
theorem selfNormBoundary_zero_right {L : ℝ} (hL : 0 < L) (δ : ℝ) :
    selfNormBoundary δ L 0 = Real.sqrt (2 * L * Real.log (1 / δ)) := by
  rw [selfNormBoundary_def]
  have hsqrt : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  simp [mul_div_cancel_right₀ _ hsqrt]

private lemma gaussianMixture_completing_square {L : ℝ} (hL : 0 < L) (a b lam : ℝ) :
    Real.exp (lam * a - lam ^ 2 / 2 * b ^ 2) *
        (Real.sqrt (L / (2 * Real.pi)) * Real.exp (-(L / 2) * lam ^ 2)) =
      (Real.sqrt (L / (2 * Real.pi)) * Real.exp (a ^ 2 / (2 * (L + b ^ 2)))) *
        Real.exp (-((L + b ^ 2) / 2) * (lam - a / (L + b ^ 2)) ^ 2) := by
  have hs : L + b ^ 2 ≠ 0 := (by positivity : 0 < L + b ^ 2).ne'
  rw [mul_left_comm (Real.exp _), mul_assoc (Real.sqrt _), ← Real.exp_add, ← Real.exp_add]
  congr 2; field_simp [hs]; ring

/-- Lebesgue integrability of the Gaussian-mixture integrand for `0 < L`. -/
theorem integrable_exp_mul_gaussianDensity {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    Integrable fun lam : ℝ ↦
      Real.exp (lam * a - lam ^ 2 / 2 * b ^ 2) *
        (Real.sqrt (L / (2 * Real.pi)) * Real.exp (-(L / 2) * lam ^ 2)) := by
  rw [funext (gaussianMixture_completing_square hL a b)]
  exact ((integrable_exp_neg_mul_sq (by positivity : 0 < (L + b ^ 2) / 2)).comp_sub_right
    (a / (L + b ^ 2))).const_mul _

/-- **Exact Gaussian-mixture Laplace integral identity (Lebesgue density form)**. -/
theorem integral_exp_mul_gaussianDensity_eq_selfNormMixture {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    (∫ lam : ℝ, Real.exp (lam * a - lam ^ 2 / 2 * b ^ 2) *
      (Real.sqrt (L / (2 * Real.pi)) * Real.exp (-(L / 2) * lam ^ 2))) =
      selfNormMixture L a b := by
  set s : ℝ := L + b ^ 2
  have hs_pos : 0 < s := by positivity
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  simp_rw [gaussianMixture_completing_square hL a b]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(s / 2) * u ^ 2)) (a / s),
    integral_gaussian (s / 2),
    show Real.pi / (s / 2) = 2 * Real.pi / s by field_simp [hs_pos.ne'],
    selfNormMixture_def, show L + b ^ 2 = s from rfl,
    mul_right_comm (Real.sqrt (L / (2 * Real.pi))),
    ← Real.sqrt_mul (by positivity : 0 ≤ L / (2 * Real.pi)),
    show (L / (2 * Real.pi)) * (2 * Real.pi / s) = L / s by field_simp [hpi_pos.ne', hs_pos.ne']]

/-- **Exact Gaussian-mixture Laplace integral identity (`gaussianReal` measure form)**. -/
theorem integral_exp_gaussianReal_eq_selfNormMixture {L : ℝ} (hL : 0 < L)
    (hL_nn : 0 ≤ 1 / L := (one_div_pos.mpr hL).le) (a b : ℝ) :
    (∫ lam : ℝ, Real.exp (lam * a - lam ^ 2 / 2 * b ^ 2) ∂gaussianReal 0 ⟨1 / L, hL_nn⟩) =
      selfNormMixture L a b := by
  let v : ℝ≥0 := ⟨1 / L, hL_nn⟩
  have hv : v ≠ 0 := fun h0 ↦ (one_div_pos.mpr hL).ne' (congrArg NNReal.toReal h0)
  change (∫ lam : ℝ, Real.exp (lam * a - lam ^ 2 / 2 * b ^ 2) ∂gaussianReal 0 v) = _
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hpdf : ∀ lam : ℝ,
      gaussianPDFReal 0 v lam • Real.exp (lam * a - lam ^ 2 / 2 * b ^ 2) =
        Real.exp (lam * a - lam ^ 2 / 2 * b ^ 2) *
          (Real.sqrt (L / (2 * Real.pi)) * Real.exp (-(L / 2) * lam ^ 2)) := fun lam ↦ by
    rw [smul_eq_mul, mul_comm, gaussianPDFReal_def, show (v : ℝ) = 1 / L from rfl]
    congr 1
    refine congrArg₂ (· * ·) ?_ (congrArg Real.exp ?_)
    · rw [show 2 * Real.pi * (1 / L) = (2 * Real.pi) / L by ring, ← Real.sqrt_inv, inv_div]
    · field_simp [hL.ne']; ring
  simp_rw [hpdf]
  exact integral_exp_mul_gaussianDensity_eq_selfNormMixture hL a b

private lemma selfNorm_ratio_ge_one {δ L : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL : 0 < L)
    (b : ℝ) :
    1 ≤ (1 / δ) * Real.sqrt (b ^ 2 + L) / Real.sqrt L ∧
      0 ≤ 2 * (b ^ 2 + L) * Real.log ((1 / δ) * Real.sqrt (b ^ 2 + L) / Real.sqrt L) := by
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have h1 : 1 ≤ (1 / δ) * Real.sqrt (b ^ 2 + L) / Real.sqrt L := by
    rw [le_div_iff₀ hsqrtL_pos]
    calc 1 * Real.sqrt L ≤ (1 / δ) * Real.sqrt L :=
          mul_le_mul_of_nonneg_right (one_le_one_div hδ0 hδ1) hsqrtL_pos.le
      _ ≤ (1 / δ) * Real.sqrt (b ^ 2 + L) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [sq_nonneg b])) (by positivity)
  exact ⟨h1, mul_nonneg (by positivity) (Real.log_nonneg h1)⟩

/-- **Algebraic boundary-exceedance duality (`≤` form)**: for `0 < δ ≤ 1`, `0 < L`, and any
`a, b : ℝ`, `selfNormBoundary δ L b ≤ |a| ↔ 1 / δ ≤ selfNormMixture L a b`. -/
theorem selfNormBoundary_le_abs_iff {δ L : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL : 0 < L)
    (a b : ℝ) : selfNormBoundary δ L b ≤ |a| ↔ 1 / δ ≤ selfNormMixture L a b := by
  set s : ℝ := b ^ 2 + L
  have hs_pos : 0 < s := by positivity
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsqrts_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  obtain ⟨hratio_ge, _⟩ := selfNorm_ratio_ge_one hδ0 hδ1 hL b
  have hratio_pos : 0 < (1 / δ) * Real.sqrt s / Real.sqrt L := lt_of_lt_of_le zero_lt_one hratio_ge
  rw [selfNormBoundary_def, selfNormMixture_def, add_comm L (b ^ 2), show b ^ 2 + L = s from rfl,
    Real.sqrt_le_iff]
  simp only [abs_nonneg, true_and, sq_abs]
  rw [show (2 * s * Real.log ((1 / δ) * Real.sqrt s / Real.sqrt L) ≤ a ^ 2) ↔
      Real.log ((1 / δ) * Real.sqrt s / Real.sqrt L) ≤ a ^ 2 / (2 * s) by
    rw [le_div_iff₀ (by positivity : 0 < 2 * s), mul_comm (Real.log _), mul_assoc],
    Real.log_le_iff_le_exp hratio_pos, Real.sqrt_div hL.le s]
  constructor <;> intro h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h (div_nonneg hsqrtL_pos.le hsqrts_pos.le))
    field_simp [hsqrtL_pos.ne', hsqrts_pos.ne']; exact le_rfl
  · rw [div_le_iff₀ hsqrtL_pos]
    refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left h hsqrts_pos.le).trans_eq ?_)
    field_simp [hsqrts_pos.ne']

/-- **Algebraic boundary-exceedance duality (`<` form)**: for `0 < δ ≤ 1`, `0 < L`, and any
`a, b : ℝ`, `selfNormBoundary δ L b < |a| ↔ 1 / δ < selfNormMixture L a b`. -/
theorem selfNormBoundary_lt_abs_iff {δ L : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL : 0 < L)
    (a b : ℝ) : selfNormBoundary δ L b < |a| ↔ 1 / δ < selfNormMixture L a b := by
  set s : ℝ := b ^ 2 + L
  have hs_pos : 0 < s := by positivity
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsqrts_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  obtain ⟨hratio_ge, hrad_nn⟩ := selfNorm_ratio_ge_one hδ0 hδ1 hL b
  have hratio_pos : 0 < (1 / δ) * Real.sqrt s / Real.sqrt L := lt_of_lt_of_le zero_lt_one hratio_ge
  have hsqrt_lt : Real.sqrt (2 * s * Real.log ((1 / δ) * Real.sqrt s / Real.sqrt L)) < |a| ↔
      2 * s * Real.log ((1 / δ) * Real.sqrt s / Real.sqrt L) < a ^ 2 :=
    ⟨fun hlt ↦ by
      have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hrad_nn, sq_abs] at hsq,
     fun hlt ↦ by
      rw [← sq_abs] at hlt
      simpa only [Real.sqrt_sq (abs_nonneg a)] using Real.sqrt_lt_sqrt hrad_nn hlt⟩
  rw [selfNormBoundary_def, selfNormMixture_def, add_comm L (b ^ 2), show b ^ 2 + L = s from rfl,
    hsqrt_lt,
    show (2 * s * Real.log ((1 / δ) * Real.sqrt s / Real.sqrt L) < a ^ 2) ↔
      Real.log ((1 / δ) * Real.sqrt s / Real.sqrt L) < a ^ 2 / (2 * s) by
      rw [lt_div_iff₀ (by positivity : 0 < 2 * s), mul_comm (Real.log _), mul_assoc],
    Real.log_lt_iff_lt_exp hratio_pos, Real.sqrt_div hL.le s]
  constructor <;> intro h
  · refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left h (div_pos hsqrtL_pos hsqrts_pos))
    field_simp [hsqrtL_pos.ne', hsqrts_pos.ne']
  · rw [div_lt_iff₀ hsqrtL_pos]
    refine lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq (mul_lt_mul_of_pos_left h hsqrts_pos) ?_)
    field_simp [hsqrts_pos.ne']

end SelfNormMixtureDefs

/-! ### 6. Gaussian-mixture supermartingale and anytime self-normalized concentration -/

section AnytimeSelfNormalized

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

private lemma measurable_uncurry_exp_quad {m : MeasurableSpace Ω} {a b : Ω → ℝ}
    (ha : StronglyMeasurable[m] a) (hb : StronglyMeasurable[m] b) :
    Measurable[m.prod (inferInstance : MeasurableSpace ℝ)]
      (uncurry fun ω (lam : ℝ) ↦ Real.exp (lam * a ω - lam ^ 2 / 2 * (b ω) ^ 2)) := by
  let _ : MeasurableSpace Ω := m
  exact Real.continuous_exp.measurable.comp
    ((measurable_snd.mul (ha.measurable.comp measurable_fst)).sub
      (((measurable_snd.pow_const 2).div_const 2).mul
        ((hb.measurable.comp measurable_fst).pow_const 2)))

/-- **Supermartingale property of the Gaussian-mixture process `selfNormMixture`** for `0 < L`. -/
theorem supermartingale_selfNormMixture {P : Measure Ω} {ℱ : Filtration ℕ m₀}
    [SigmaFiniteFiltration P ℱ] {A B : ℕ → Ω → ℝ}
    (hA : ∀ n, StronglyMeasurable[ℱ n] (A n)) (hB : ∀ n, StronglyMeasurable[ℱ n] (B n))
    (hsm : ∀ lam : ℝ,
      Supermartingale (fun n ω ↦ Real.exp (lam * A n ω - lam ^ 2 / 2 * (B n ω) ^ 2)) ℱ P)
    (hinit : ∀ lam : ℝ, ∫ ω, Real.exp (lam * A 0 ω - lam ^ 2 / 2 * (B 0 ω) ^ 2) ∂P ≤ 1)
    {L : ℝ} (hL : 0 < L) :
    Supermartingale (fun n ω ↦ selfNormMixture L (A n ω) (B n ω)) ℱ P := by
  let v : ℝ≥0 := ⟨1 / L, (one_div_pos.mpr hL).le⟩
  have : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal 0 v
  let M : ℕ → Ω → ℝ → ℝ := fun n ω lam ↦ Real.exp (lam * A n ω - lam ^ 2 / 2 * (B n ω) ^ 2)
  have heq : (fun n ω ↦ selfNormMixture L (A n ω) (B n ω)) =
      MeasureTheory.mixtureProcess M (gaussianReal 0 v) := by
    ext n ω
    exact (integral_exp_gaussianReal_eq_selfNormMixture hL (one_div_pos.mpr hL).le
      (A n ω) (B n ω)).symm
  rw [heq]
  exact MeasureTheory.supermartingale_mixtureProcess (Θ := ℝ) (h := gaussianReal 0 v)
    (fun n ↦ measurable_uncurry_exp_quad (hA n) (hB n))
    (fun _ _ _ ↦ Real.exp_nonneg _) (ae_of_all _ hsm) (ae_of_all _ hinit)

/-- Initial expectation bound `∫ ω, selfNormMixture L (A 0 ω) (B 0 ω) ∂P ≤ 1` for `0 < L`. -/
theorem integral_selfNormMixture_zero_le_one {P : Measure Ω} {ℱ : Filtration ℕ m₀}
    [SigmaFiniteFiltration P ℱ] {A B : ℕ → Ω → ℝ}
    (hA₀ : StronglyMeasurable[ℱ 0] (A 0)) (hB₀ : StronglyMeasurable[ℱ 0] (B 0))
    (hint₀ : ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * A 0 ω - lam ^ 2 / 2 * (B 0 ω) ^ 2)) P)
    (hinit : ∀ lam : ℝ, ∫ ω, Real.exp (lam * A 0 ω - lam ^ 2 / 2 * (B 0 ω) ^ 2) ∂P ≤ 1)
    {L : ℝ} (hL : 0 < L) :
    ∫ ω, selfNormMixture L (A 0 ω) (B 0 ω) ∂P ≤ 1 := by
  let v : ℝ≥0 := ⟨1 / L, (one_div_pos.mpr hL).le⟩
  have : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal 0 v
  let M : ℕ → Ω → ℝ → ℝ := fun n ω lam ↦ Real.exp (lam * A n ω - lam ^ 2 / 2 * (B n ω) ^ 2)
  have heq : (fun ω ↦ selfNormMixture L (A 0 ω) (B 0 ω)) =
      MeasureTheory.mixtureProcess M (gaussianReal 0 v) 0 := by
    ext ω
    exact (integral_exp_gaussianReal_eq_selfNormMixture hL (one_div_pos.mpr hL).le
      (A 0 ω) (B 0 ω)).symm
  rw [heq]
  exact MeasureTheory.integral_mixtureProcess_zero_le_one (Θ := ℝ) (ℱ := ℱ)
    (h := gaussianReal 0 v) (measurable_uncurry_exp_quad hA₀ hB₀) (fun _ _ ↦ Real.exp_nonneg _)
    (ae_of_all _ hint₀) (ae_of_all _ hinit)

/-- **Time-uniform self-normalized tail bound (`t ≥ 0`, closed threshold)** for all `0 < L, δ`. -/
theorem measureReal_exists_selfNormBoundary_le_abs_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m₀} {A B : ℕ → Ω → ℝ}
    (hA : ∀ n, StronglyMeasurable[ℱ n] (A n)) (hB : ∀ n, StronglyMeasurable[ℱ n] (B n))
    (hsm : ∀ lam : ℝ,
      Supermartingale (fun n ω ↦ Real.exp (lam * A n ω - lam ^ 2 / 2 * (B n ω) ^ 2)) ℱ P)
    (hinit : ∀ lam : ℝ, ∫ ω, Real.exp (lam * A 0 ω - lam ^ 2 / 2 * (B 0 ω) ^ 2) ∂P ≤ 1)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    P.real {ω | ∃ t : ℕ, selfNormBoundary δ L (B t ω) ≤ |A t ω|} ≤ δ := by
  by_cases hδ1 : δ ≤ 1
  · have hset : {ω | ∃ t : ℕ, selfNormBoundary δ L (B t ω) ≤ |A t ω|} =
        {ω | ∃ t : ℕ, 1 / δ ≤ selfNormMixture L (A t ω) (B t ω)} := by
      ext ω; simp only [Set.mem_ofPred_eq, selfNormBoundary_le_abs_iff hδ hδ1 hL]
    rw [hset]
    exact (supermartingale_selfNormMixture hA hB hsm hinit hL).measureReal_exists_one_div_le_le
      (fun _ ↦ ae_of_all _ fun _ ↦ selfNormMixture_nonneg _ _ _)
      (integral_selfNormMixture_zero_le_one (hA 0) (hB 0) (fun lam ↦ (hsm lam).integrable 0)
        hinit hL) hδ
  · exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (not_le.mp hδ1).le

/-- **Time-uniform self-normalized tail bound (`t ≥ 0`, strict threshold)** for all `0 < L, δ`. -/
theorem measureReal_exists_selfNormBoundary_lt_abs_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m₀} {A B : ℕ → Ω → ℝ}
    (hA : ∀ n, StronglyMeasurable[ℱ n] (A n)) (hB : ∀ n, StronglyMeasurable[ℱ n] (B n))
    (hsm : ∀ lam : ℝ,
      Supermartingale (fun n ω ↦ Real.exp (lam * A n ω - lam ^ 2 / 2 * (B n ω) ^ 2)) ℱ P)
    (hinit : ∀ lam : ℝ, ∫ ω, Real.exp (lam * A 0 ω - lam ^ 2 / 2 * (B 0 ω) ^ 2) ∂P ≤ 1)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    P.real {ω | ∃ t : ℕ, selfNormBoundary δ L (B t ω) < |A t ω|} ≤ δ := by
  have hsub : {ω | ∃ t : ℕ, selfNormBoundary δ L (B t ω) < |A t ω|} ⊆
      {ω | ∃ t : ℕ, selfNormBoundary δ L (B t ω) ≤ |A t ω|} := fun _ ⟨t, ht⟩ ↦ ⟨t, ht.le⟩
  exact (measureReal_mono hsub).trans
    (measureReal_exists_selfNormBoundary_le_abs_le hA hB hsm hinit hδ hL)

/-- **Time-uniform self-normalized confidence coverage (`t ≥ 0`)** for all `0 < L, δ`. -/
theorem one_sub_le_measureReal_forall_abs_le_selfNormBoundary {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {A B : ℕ → Ω → ℝ}
    (hA : ∀ n, StronglyMeasurable[ℱ n] (A n)) (hB : ∀ n, StronglyMeasurable[ℱ n] (B n))
    (hsm : ∀ lam : ℝ,
      Supermartingale (fun n ω ↦ Real.exp (lam * A n ω - lam ^ 2 / 2 * (B n ω) ^ 2)) ℱ P)
    (hinit : ∀ lam : ℝ, ∫ ω, Real.exp (lam * A 0 ω - lam ^ 2 / 2 * (B 0 ω) ^ 2) ∂P ≤ 1)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    1 - δ ≤ P.real {ω | ∀ t : ℕ, |A t ω| ≤ selfNormBoundary δ L (B t ω)} := by
  let G : Set Ω := {ω | ∀ t : ℕ, |A t ω| ≤ selfNormBoundary δ L (B t ω)}
  have hBnd_meas : Measurable (selfNormBoundary δ L) := by unfold selfNormBoundary; fun_prop
  have hG_meas : MeasurableSet G := by
    rw [show G = ⋂ t : ℕ, {ω | |A t ω| ≤ selfNormBoundary δ L (B t ω)} by ext ω; simp [G]]
    exact MeasurableSet.iInter fun t ↦ measurableSet_le
      (continuous_abs.measurable.comp ((hA t).mono (ℱ.le t)).measurable)
      (hBnd_meas.comp ((hB t).mono (ℱ.le t)).measurable)
  have hcompl : Gᶜ = {ω | ∃ t : ℕ, selfNormBoundary δ L (B t ω) < |A t ω|} := by ext ω; simp [G]
  have hbad := measureReal_exists_selfNormBoundary_lt_abs_le hA hB hsm hinit hδ hL
  rw [← hcompl, probReal_compl_eq_one_sub hG_meas] at hbad
  linarith

/-- **Time-uniform self-normalized tail bound (`t ≥ 1`, closed threshold)** for all `0 < L, δ`. -/
theorem measureReal_exists_one_le_selfNormBoundary_le_abs_le {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {A B : ℕ → Ω → ℝ}
    (hA : ∀ k, StronglyMeasurable[ℱ (k + 1)] (A (k + 1)))
    (hB : ∀ k, StronglyMeasurable[ℱ (k + 1)] (B (k + 1)))
    (hsm : ∀ lam : ℝ, Supermartingale
      (fun k ω ↦ Real.exp (lam * A (k + 1) ω - lam ^ 2 / 2 * (B (k + 1) ω) ^ 2)) (ℱ.shift 1) P)
    (hinit : ∀ lam : ℝ, ∫ ω, Real.exp (lam * A 1 ω - lam ^ 2 / 2 * (B 1 ω) ^ 2) ∂P ≤ 1)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    P.real {ω | ∃ t ≥ 1, selfNormBoundary δ L (B t ω) ≤ |A t ω|} ≤ δ := by
  have hset : {ω | ∃ t ≥ 1, selfNormBoundary δ L (B t ω) ≤ |A t ω|} =
      {ω | ∃ k : ℕ, selfNormBoundary δ L (B (k + 1) ω) ≤ |A (k + 1) ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨t, ht, h⟩ ↦ let ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ht; ⟨k, hk ▸ h⟩,
      fun ⟨k, h⟩ ↦ ⟨k + 1, Nat.le_add_left 1 k, h⟩⟩
  rw [hset]
  exact measureReal_exists_selfNormBoundary_le_abs_le (ℱ := ℱ.shift 1)
    (A := fun k ↦ A (k + 1)) (B := fun k ↦ B (k + 1)) hA hB hsm hinit hδ hL

/-- **Time-uniform self-normalized tail bound (`t ≥ 1`, strict threshold)** for all `0 < L, δ`. -/
theorem measureReal_exists_one_le_selfNormBoundary_lt_abs_le {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {A B : ℕ → Ω → ℝ}
    (hA : ∀ k, StronglyMeasurable[ℱ (k + 1)] (A (k + 1)))
    (hB : ∀ k, StronglyMeasurable[ℱ (k + 1)] (B (k + 1)))
    (hsm : ∀ lam : ℝ, Supermartingale
      (fun k ω ↦ Real.exp (lam * A (k + 1) ω - lam ^ 2 / 2 * (B (k + 1) ω) ^ 2)) (ℱ.shift 1) P)
    (hinit : ∀ lam : ℝ, ∫ ω, Real.exp (lam * A 1 ω - lam ^ 2 / 2 * (B 1 ω) ^ 2) ∂P ≤ 1)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    P.real {ω | ∃ t ≥ 1, selfNormBoundary δ L (B t ω) < |A t ω|} ≤ δ := by
  have hsub : {ω | ∃ t ≥ 1, selfNormBoundary δ L (B t ω) < |A t ω|} ⊆
      {ω | ∃ t ≥ 1, selfNormBoundary δ L (B t ω) ≤ |A t ω|} :=
    fun _ ⟨t, ht, h⟩ ↦ ⟨t, ht, h.le⟩
  exact (measureReal_mono hsub).trans
    (measureReal_exists_one_le_selfNormBoundary_le_abs_le hA hB hsm hinit hδ hL)

/-- **de la Peña–Lai–Shao anytime self-normalized confidence coverage (`t ≥ 1`)**. -/
theorem one_sub_le_measureReal_forall_one_le_abs_le_selfNormBoundary {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {A B : ℕ → Ω → ℝ}
    (hA : ∀ k, StronglyMeasurable[ℱ (k + 1)] (A (k + 1)))
    (hB : ∀ k, StronglyMeasurable[ℱ (k + 1)] (B (k + 1)))
    (hsm : ∀ lam : ℝ, Supermartingale
      (fun k ω ↦ Real.exp (lam * A (k + 1) ω - lam ^ 2 / 2 * (B (k + 1) ω) ^ 2)) (ℱ.shift 1) P)
    (hinit : ∀ lam : ℝ, ∫ ω, Real.exp (lam * A 1 ω - lam ^ 2 / 2 * (B 1 ω) ^ 2) ∂P ≤ 1)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    1 - δ ≤ P.real {ω | ∀ t ≥ 1, |A t ω| ≤ selfNormBoundary δ L (B t ω)} := by
  have hset : {ω | ∀ t ≥ 1, |A t ω| ≤ selfNormBoundary δ L (B t ω)} =
      {ω | ∀ k : ℕ, |A (k + 1) ω| ≤ selfNormBoundary δ L (B (k + 1) ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h k ↦ h (k + 1) (Nat.le_add_left 1 k),
      fun h t ht ↦ let ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ht; hk ▸ h k⟩
  rw [hset]
  exact one_sub_le_measureReal_forall_abs_le_selfNormBoundary (ℱ := ℱ.shift 1)
    (A := fun k ↦ A (k + 1)) (B := fun k ↦ B (k + 1)) hA hB hsm hinit hδ hL

end AnytimeSelfNormalized

/-! ### 7. Fixed-time self-normalized concentration via `HasCanonicalSelfNormalizedMGF` -/

section FixedTimeCanonicalSelfNorm

variable {Ω : Type*} [MeasurableSpace Ω] {A B : Ω → ℝ} {P : Measure Ω}

/-- For any canonical self-normalized pair `HasCanonicalSelfNormalizedMGF A B P` and any `0 < L`,
`ω ↦ selfNormMixture L (A ω) (B ω)` is `P`-integrable with integral at most `1`. -/
theorem HasCanonicalSelfNormalizedMGF.integrable_and_integral_selfNormMixture_le_one
    (h : HasCanonicalSelfNormalizedMGF A B P) {L : ℝ} (hL : 0 < L) :
    Integrable (fun ω ↦ selfNormMixture L (A ω) (B ω)) P ∧
      ∫ ω, selfNormMixture L (A ω) (B ω) ∂P ≤ 1 := by
  obtain ⟨hint, hle⟩ := h.integrable_and_integral_gaussianMixture_le_one (Real.sqrt_pos.mpr hL)
  have hfun : (fun ω ↦ (Real.sqrt L / Real.sqrt ((B ω) ^ 2 + (Real.sqrt L) ^ 2)) *
      Real.exp ((A ω) ^ 2 / (2 * ((B ω) ^ 2 + (Real.sqrt L) ^ 2)))) =
      fun ω ↦ selfNormMixture L (A ω) (B ω) := by
    ext ω
    rw [Real.sq_sqrt hL.le, add_comm ((B ω) ^ 2) L, ← Real.sqrt_div hL.le, selfNormMixture_def]
  rw [hfun] at hint hle
  exact ⟨hint, hle⟩

/-- **Fixed-time self-normalized tail bound (closed threshold)** under
`HasCanonicalSelfNormalizedMGF A B P`. -/
theorem HasCanonicalSelfNormalizedMGF.measureReal_selfNormBoundary_le_abs_le
    [IsProbabilityMeasure P] (h : HasCanonicalSelfNormalizedMGF A B P)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    P.real {ω | selfNormBoundary δ L (B ω) ≤ |A ω|} ≤ δ := by
  by_cases hδ1 : δ ≤ 1
  · obtain ⟨hint, hle1⟩ := h.integrable_and_integral_selfNormMixture_le_one hL
    have hset : {ω | selfNormBoundary δ L (B ω) ≤ |A ω|} =
        {ω | 1 / δ ≤ selfNormMixture L (A ω) (B ω)} := by
      ext ω; simp only [Set.mem_ofPred_eq, selfNormBoundary_le_abs_iff hδ hδ1 hL]
    rw [hset]
    have hmarkov := (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ selfNormMixture_nonneg _ _ _) hint (1 / δ)).trans hle1
    exact ((le_div_iff₀' (one_div_pos.mpr hδ)).mpr hmarkov).trans_eq (one_div_one_div δ)
  · exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (not_le.mp hδ1).le

/-- **Fixed-time self-normalized tail bound (strict threshold)** under
`HasCanonicalSelfNormalizedMGF A B P`. -/
theorem HasCanonicalSelfNormalizedMGF.measureReal_selfNormBoundary_lt_abs_le
    [IsProbabilityMeasure P] (h : HasCanonicalSelfNormalizedMGF A B P)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    P.real {ω | selfNormBoundary δ L (B ω) < |A ω|} ≤ δ := by
  have hsub : {ω | selfNormBoundary δ L (B ω) < |A ω|} ⊆
      {ω | selfNormBoundary δ L (B ω) ≤ |A ω|} := by
    intro ω hlt; simp only [Set.mem_ofPred_eq] at hlt ⊢; exact hlt.le
  exact (measureReal_mono hsub).trans (h.measureReal_selfNormBoundary_le_abs_le hδ hL)

/-- **Fixed-time self-normalized confidence coverage** under
`HasCanonicalSelfNormalizedMGF A B P`. -/
theorem HasCanonicalSelfNormalizedMGF.one_sub_le_measureReal_abs_le_selfNormBoundary
    [IsProbabilityMeasure P] (h : HasCanonicalSelfNormalizedMGF A B P)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    1 - δ ≤ P.real {ω | |A ω| ≤ selfNormBoundary δ L (B ω)} := by
  have hBnd_meas : Measurable (selfNormBoundary δ L) := by unfold selfNormBoundary; fun_prop
  let G : Set Ω := {ω | |A ω| ≤ selfNormBoundary δ L (B ω)}
  have hG_null : NullMeasurableSet G P := nullMeasurableSet_le
    (continuous_abs.measurable.comp_aemeasurable h.aestronglyMeasurable_left.aemeasurable)
    (hBnd_meas.comp_aemeasurable h.aestronglyMeasurable_right.aemeasurable)
  have hcompl : Gᶜ = {ω | selfNormBoundary δ L (B ω) < |A ω|} := by ext ω; simp [G]
  have hbad := h.measureReal_selfNormBoundary_lt_abs_le hδ hL
  rw [← hcompl, probReal_compl_eq_one_sub₀ hG_null] at hbad
  linarith

end FixedTimeCanonicalSelfNorm

/-! ### 8. Sharpness of constant `L` vs time-varying `L_t = t` -/

section TimeVaryingLCounterexample

private lemma standard_gaussian_measureReal_Icc_lt_one (M : ℝ) :
    (gaussianReal 0 1).real (Set.Icc (-M) M) < 1 := by
  have hpos_Ioi : 0 < gaussianReal 0 1 (Set.Ioi M) := by
    by_contra hle
    have h0 : gaussianReal 0 1 (Set.Ioi M) = 0 := le_antisymm (not_lt.mp hle) bot_le
    have hvol0 : volume (Set.Ioi M) = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    simp at hvol0
  have hsub : Set.Ioi M ⊆ (Set.Icc (-M) M)ᶜ := fun x hx ↦ by
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]; exact Or.inr hx
  have hpos_compl : 0 < (gaussianReal 0 1).real (Set.Icc (-M) M)ᶜ :=
    ENNReal.toReal_pos (lt_of_lt_of_le hpos_Ioi (measure_mono hsub)).ne' (measure_ne_top _ _)
  rw [probReal_compl_eq_one_sub (measurableSet_Icc (a := -M) (b := M))] at hpos_compl
  linarith

private lemma selfNormBoundary_sqrt_nat {δ : ℝ} (hδ : 0 < δ) {t : ℕ} (ht : 1 ≤ t) :
    selfNormBoundary δ (t : ℝ) (Real.sqrt (t : ℝ)) =
      Real.sqrt (4 * Real.log ((1 / δ) * Real.sqrt 2)) * Real.sqrt (t : ℝ) := by
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrt_t : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
  rw [selfNormBoundary_def, Real.sq_sqrt ht_pos.le,
    show (t : ℝ) + (t : ℝ) = 2 * (t : ℝ) by ring, Real.sqrt_mul zero_le_two,
    show (1 / δ) * (Real.sqrt 2 * Real.sqrt (t : ℝ)) / Real.sqrt (t : ℝ) =
      (1 / δ) * Real.sqrt 2 by field_simp [hsqrt_t],
    show 2 * (2 * (t : ℝ)) * Real.log ((1 / δ) * Real.sqrt 2) =
      (4 * Real.log ((1 / δ) * Real.sqrt 2)) * (t : ℝ) by ring,
    Real.sqrt_mul' _ ht_pos.le]

private lemma gaussianWalk_exp_martingale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (lam : ℝ) :
    Martingale
        (fun k ω ↦ Real.exp (lam * partialSumProcess Z (k + 1) ω -
          lam ^ 2 / 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2))
        ((prefixFiltration Z hZ).shift 1) P ∧
      ∫ ω, Real.exp (lam * partialSumProcess Z 1 ω -
        lam ^ 2 / 2 * (Real.sqrt ((1 : ℕ) : ℝ)) ^ 2) ∂P = 1 := by
  let ℱ := prefixFiltration Z hZ
  let A := partialSumProcess Z
  let B : ℕ → Ω → ℝ := fun t _ ↦ Real.sqrt (t : ℝ)
  have hA_adp : ∀ n, StronglyMeasurable[ℱ n] (A n) :=
    stronglyAdapted_partialSumProcess
      (fun k ↦ (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable)
  let E : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (lam * A n ω - lam ^ 2 / 2 * (B n ω) ^ 2)
  let U : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (lam * Z n ω - lam ^ 2 / 2)
  have hU : ∀ n, Integrable (U n) P ∧ ∫ ω, U n ω ∂P = 1 := fun n ↦ by
    have hmgf := mgf_gaussianReal (hlaw n) lam
    have hint_raw : Integrable (fun ω ↦ Real.exp (lam * Z n ω)) P :=
      mgf_pos_iff.mp (hmgf ▸ Real.exp_pos _)
    have hrew : U n = fun ω ↦ Real.exp (-(lam ^ 2 / 2)) * Real.exp (lam * Z n ω) := by
      ext ω; dsimp [U]; rw [← Real.exp_add]; congr 1; ring
    refine ⟨hrew ▸ hint_raw.const_mul _, ?_⟩
    rw [hrew, integral_const_mul]
    change Real.exp (-(lam ^ 2 / 2)) * mgf (Z n) P lam = 1
    rw [hmgf, ← Real.exp_add]; simp
  have hE_rec : ∀ n ω, E (n + 1) ω = E n ω * U n ω := fun n ω ↦ by
    dsimp only [E, U, A, B]
    rw [partialSumProcess_succ, Real.sq_sqrt (Nat.cast_nonneg (n + 1)),
      Real.sq_sqrt (Nat.cast_nonneg n), Nat.cast_add, Nat.cast_one, ← Real.exp_add]
    congr 1; ring
  have hE_adp : StronglyAdapted ℱ E := fun n ↦
    Real.continuous_exp.comp_stronglyMeasurable
      (((hA_adp n).const_mul lam).sub
        ((stronglyMeasurable_const (b := (Real.sqrt (n : ℝ)) ^ 2)).const_mul (lam ^ 2 / 2)))
  have hU_comap : ∀ n, Measurable[MeasurableSpace.comap (Z n) inferInstance] (U n) := fun n ↦
    (Real.continuous_exp.measurable.comp
      ((measurable_id.const_mul lam).sub measurable_const)).comp (comap_measurable (Z n))
  have hIndep_step : ∀ n (g : Ω → ℝ), StronglyMeasurable[ℱ n] g → IndepFun g (U n) P :=
    fun n g hg ↦ (IndepFun_iff_Indep g (U n) P).mpr <| indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (hindep.indep_prefixFiltration hZ n) (hU_comap n).comap_le)
      hg.measurable.comap_le
  have hE_int : ∀ n, Integrable (E n) P := fun n ↦ by
    induction n with
    | zero =>
      rw [show E 0 = fun _ ↦ 1 by ext ω; simp [E, A, B, partialSumProcess_zero]]
      exact integrable_const 1
    | succ n ih =>
      rw [show E (n + 1) = E n * U n from funext (hE_rec n)]
      exact (hIndep_step n (E n) (hE_adp n)).integrable_mul ih (hU n).1
  have hmart : Martingale E ℱ P :=
    martingale_of_setIntegral_eq_succ hE_adp hE_int fun n s hs ↦ by
      have hs_amb : MeasurableSet s := ℱ.le n s hs
      rw [← integral_indicator hs_amb, ← integral_indicator hs_amb,
        show s.indicator (E (n + 1)) = fun ω ↦ s.indicator (E n) ω * U n ω by
          ext ω; by_cases hω : ω ∈ s <;> simp [hω, hE_rec n ω],
        (hIndep_step n _ ((hE_adp n).indicator hs)).integral_fun_mul_eq_mul_integral
          ((hE_int n).indicator hs_amb).aestronglyMeasurable (hU n).1.aestronglyMeasurable,
        (hU n).2, mul_one]
  have hadp_s : StronglyAdapted (ℱ.shift 1) (fun k ω ↦ E (k + 1) ω) :=
    fun k ↦ hmart.stronglyAdapted (k + 1)
  refine ⟨(hadp_s.martingale_iff_setIntegral_eq (fun k ↦ hmart.integrable (k + 1))).mpr
    fun i j hij s hs ↦ hmart.setIntegral_eq (Nat.add_le_add_right hij 1) hs, ?_⟩
  have h0 : ∫ ω, E 0 ω ∂P = 1 := by
    rw [show E 0 = fun _ ↦ 1 by ext ω; simp [E, A, B, partialSumProcess_zero]]; simp
  have h01 := hmart.setIntegral_eq (Nat.zero_le 1) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, h0] at h01
  exact h01.symm

private lemma gaussianWalk_time_varying_L_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    {δ : ℝ} (hδ0 : 0 < δ) :
    P.real {ω | ∀ t ≥ 1,
      |partialSumProcess Z t ω| ≤ selfNormBoundary δ (t : ℝ) (Real.sqrt (t : ℝ))} = 0 := by
  let A := partialSumProcess Z
  let C : ℝ := Real.sqrt (4 * Real.log ((1 / δ) * Real.sqrt 2))
  let M : ℝ := 3 * C
  let blockSet : ℕ → Finset ℕ := fun k ↦ Finset.Ico (4 ^ k) (4 ^ (k + 1))
  let σ : ℕ → ℝ := fun k ↦ Real.sqrt ((3 * 4 ^ k : ℕ) : ℝ)
  let D : ℕ → Ω → ℝ := fun k ω ↦ (∑ i ∈ blockSet k, Z i ω) * (σ k)⁻¹
  have hcard_block : ∀ k, (blockSet k).card = 3 * 4 ^ k := fun k ↦ by
    dsimp [blockSet]; rw [Nat.card_Ico]; ring_nf; omega
  have hσ_pos : ∀ k, 0 < σ k := fun k ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by positivity))
  have hD_law : ∀ k, HasLaw (D k) (gaussianReal 0 1) P := fun k ↦ by
    have hsum_law := (hindep.precomp Subtype.val_injective).hasLaw_sum_gaussianReal
      (ι := blockSet k) (fun i ↦ hlaw i.val)
    have hsum_eq : (fun ω ↦ ∑ i : blockSet k, Z i.val ω) = fun ω ↦ ∑ i ∈ blockSet k, Z i ω := by
      ext ω; exact Finset.sum_coe_sort (blockSet k) (fun i ↦ Z i ω)
    have hvar_eq : (∑ _i : blockSet k, (1 : ℝ≥0)) = (3 * 4 ^ k : ℕ) := by
      simp [Finset.sum_const, hcard_block k]
    rw [hsum_eq, show (∑ _i : blockSet k, (0 : ℝ)) = 0 from Finset.sum_const_zero, hvar_eq]
      at hsum_law
    have hscale := gaussianReal_mul_const hsum_law (σ k)⁻¹
    have hv1 : NNReal.mk (((σ k)⁻¹) ^ 2) (sq_nonneg _) * ((3 * 4 ^ k : ℕ) : ℝ≥0) = 1 := by
      apply NNReal.coe_injective; dsimp [σ]
      have hpos : (0 : ℝ) < (3 * 4 ^ k : ℕ) := Nat.cast_pos.mpr (by positivity)
      rw [NNReal.coe_natCast, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    simpa only [D, mul_zero, hv1] using hscale
  let q : ℝ := (gaussianReal 0 1).real (Set.Icc (-M) M)
  have hD_prob : ∀ k, P (D k ⁻¹' Set.Icc (-M) M) = gaussianReal 0 1 (Set.Icc (-M) M) := fun k ↦ by
    rw [← (hD_law k).map_eq, Measure.map_apply_of_aemeasurable (hD_law k).aemeasurable
      measurableSet_Icc]
  let G : ℕ → Set Ω := fun K ↦ ⋂ k ∈ Finset.range K, D k ⁻¹' Set.Icc (-M) M
  have hG_meas_pow : ∀ K, P (G K) = (gaussianReal 0 1 (Set.Icc (-M) M)) ^ K := by
    intro K
    induction K with
    | zero => simp [G]
    | succ K ih =>
      have hsplit : G (K + 1) = G K ∩ D K ⁻¹' Set.Icc (-M) M := by
        ext ω
        simp only [G, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq, Set.mem_iInter,
          Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨fun k hk ↦ h k (Or.inl hk), h K (Or.inr rfl)⟩,
          fun ⟨h1, h2⟩ k hk ↦ hk.elim (h1 k) (fun hkeq ↦ hkeq ▸ h2)⟩
      let S : Finset ℕ := Finset.range (4 ^ K)
      let T : Finset ℕ := blockSet K
      have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun i hiS hiT ↦ by
        simp only [S, T, blockSet, Finset.mem_range, Finset.mem_Ico] at hiS hiT; omega
      have hind_ST := hindep.indepFun_finset S T hdisj hZ
      let H_K : Set (S → ℝ) := {x | ∀ k (hk : k < K),
        (∑ i : blockSet k, x ⟨i.val, Finset.mem_range.mpr
          ((Finset.mem_Ico.mp i.property).2.trans_le
            (Nat.pow_le_pow_right (by norm_num) hk))⟩) * (σ k)⁻¹ ∈ Set.Icc (-M) M}
      have hHK_meas : MeasurableSet H_K := by
        rw [show H_K = ⋂ (k : ℕ) (hk : k < K),
            (fun x : S → ℝ ↦ (∑ i : blockSet k,
              x ⟨i.val, Finset.mem_range.mpr ((Finset.mem_Ico.mp i.property).2.trans_le
                (Nat.pow_le_pow_right (by norm_num) hk))⟩) * (σ k)⁻¹) ⁻¹' Set.Icc (-M) M by
          ext x; simp [H_K]]
        exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_Icc.preimage (by fun_prop)
      let J_K : Set (T → ℝ) := (fun y : T → ℝ ↦ (∑ i : T, y i) * (σ K)⁻¹) ⁻¹' Set.Icc (-M) M
      have hJK_meas : MeasurableSet J_K := measurableSet_Icc.preimage (by fun_prop)
      have hGK_pre : G K = (fun ω (i : S) ↦ Z i.val ω) ⁻¹' H_K := by
        ext ω; simp only [G, H_K, Finset.mem_range, Set.mem_iInter, Set.mem_preimage]
        exact forall₂_congr fun k _ ↦ by
          simp only [D, Finset.sum_coe_sort (blockSet k) (fun i ↦ Z i ω)]
      have hDK_pre : D K ⁻¹' Set.Icc (-M) M = (fun ω (i : T) ↦ Z i.val ω) ⁻¹' J_K := by
        ext ω; simp only [J_K, Set.mem_preimage, D, T, Finset.sum_coe_sort T (fun i ↦ Z i ω)]
      rw [hsplit, hGK_pre, hDK_pre,
        hind_ST.measure_inter_preimage_eq_mul H_K J_K hHK_meas hJK_meas,
        ← hGK_pre, ← hDK_pre, ih, hD_prob K, pow_succ]
  let E_good : Set Ω :=
    {ω | ∀ t ≥ 1, |A t ω| ≤ selfNormBoundary δ (t : ℝ) (Real.sqrt (t : ℝ))}
  have hsqrt4 : ∀ m : ℕ, Real.sqrt ((4 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := fun m ↦ by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm,
      Real.sqrt_sq (by positivity)]
  have hM_nn : 0 ≤ M := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hsub_G : ∀ K, E_good ⊆ G K := by
    intro K ω hω
    simp only [G, Set.mem_iInter, Set.mem_preimage]
    intro k _
    have ht1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    have ht2 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow (k + 1) 4 (by norm_num)
    have hb1 := hω (4 ^ k) ht1
    have hb2 := hω (4 ^ (k + 1)) ht2
    rw [selfNormBoundary_sqrt_nat hδ0 ht1, hsqrt4 k] at hb1
    rw [selfNormBoundary_sqrt_nat hδ0 ht2, hsqrt4 (k + 1), pow_succ (2 : ℝ) k] at hb2
    have hdiff : ∑ i ∈ blockSet k, Z i ω = A (4 ^ (k + 1)) ω - A (4 ^ k) ω := by
      dsimp only [A, blockSet]
      rw [congrFun (partialSumProcess_def Z (4 ^ (k + 1))) ω,
        congrFun (partialSumProcess_def Z (4 ^ k)) ω]
      linarith [Finset.sum_range_add_sum_Ico (fun i ↦ Z i ω)
        (Nat.pow_le_pow_right (by norm_num : 0 < 4) (Nat.le_succ k))]
    have habs_diff : |∑ i ∈ blockSet k, Z i ω| ≤ M * (2 : ℝ) ^ k := by
      rw [hdiff]; dsimp [M, C] at hb1 hb2 ⊢
      linarith [abs_sub (A (4 ^ (k + 1)) ω) (A (4 ^ k) ω)]
    have hσ_ge : (2 : ℝ) ^ k ≤ σ k := by
      dsimp [σ]; rw [← hsqrt4 k]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ^ k ≤ 3 * 4 ^ k))
    have hDk_abs : |D k ω| ≤ M := by
      dsimp [D]
      have hinv_pos : 0 < (σ k)⁻¹ := inv_pos.mpr (hσ_pos k)
      rw [abs_mul, abs_of_pos hinv_pos]
      exact (mul_le_mul_of_nonneg_right
        (habs_diff.trans (mul_le_mul_of_nonneg_left hσ_ge hM_nn)) hinv_pos.le).trans_eq
        (mul_inv_cancel_right₀ (hσ_pos k).ne' M)
    exact abs_le.mp hDk_abs
  have hle_pow : ∀ K : ℕ, P.real E_good ≤ q ^ K := fun K ↦
    (measureReal_mono (hsub_G K)).trans_eq
      (by rw [measureReal_def, hG_meas_pow K, ENNReal.toReal_pow, ← measureReal_def])
  exact le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg
        (standard_gaussian_measureReal_Icc_lt_one M)) hle_pow)
    measureReal_nonneg

/-- **Failure of anytime self-normalized concentration for time-varying `L_t = t`**:
there exist a probability space `(Ω, m₀, P)`, a filtration `ℱ : Filtration ℕ m₀`, and `ℱ`-adapted
processes `A, B : ℕ → Ω → ℝ` such that for all `lam : ℝ`,
`fun k ω ↦ exp (lam * A (k + 1) ω - lam ^ 2 / 2 * (B (k + 1) ω) ^ 2)` is a unit-mean
`(ℱ.shift 1, P)`-martingale (hence a supermartingale with expectation `≤ 1`), yet for every
`δ ∈ Set.Ioo (0 : ℝ) 1`,
`P.real {ω | ∀ t ≥ 1, |A t ω| ≤ selfNormBoundary δ (t : ℝ) (B t ω)} = 0` (strictly `< 1 - δ`). -/
theorem exists_time_varying_L_violates_anytime_selfNorm :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀) (ℱ : Filtration ℕ m₀)
      (A B : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      (∀ n, StronglyMeasurable[ℱ n] (A n)) ∧
      (∀ n, StronglyMeasurable[ℱ n] (B n)) ∧
      (∀ lam : ℝ, Martingale
        (fun k ω ↦ Real.exp (lam * A (k + 1) ω - lam ^ 2 / 2 * (B (k + 1) ω) ^ 2))
        (ℱ.shift 1) P) ∧
      (∀ lam : ℝ, ∫ ω, Real.exp (lam * A 1 ω - lam ^ 2 / 2 * (B 1 ω) ^ 2) ∂P = 1) ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        P.real {ω | ∀ t ≥ 1, |A t ω| ≤ selfNormBoundary δ (t : ℝ) (B t ω)} = 0 ∧
        P.real {ω | ∀ t ≥ 1, |A t ω| ≤ selfNormBoundary δ (t : ℝ) (B t ω)} < 1 - δ := by
  let Ω₀ : Type := ℕ → ℝ
  let m₀ : MeasurableSpace Ω₀ := inferInstance
  let P₀ : Measure Ω₀ := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1)
  have hP₀ : IsProbabilityMeasure P₀ := inferInstance
  let Z : ℕ → Ω₀ → ℝ := fun i ω ↦ ω i
  have hZ : ∀ i, Measurable (Z i) := fun i ↦ measurable_pi_apply i
  have hindep : iIndepFun Z P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  have hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P₀ := fun i ↦
    ⟨(hZ i).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1) i).map_eq⟩
  refine ⟨Ω₀, m₀, P₀, prefixFiltration Z hZ, partialSumProcess Z,
    fun t _ ↦ Real.sqrt (t : ℝ), hP₀,
    stronglyAdapted_partialSumProcess
      (fun k ↦ (measurable_prefixFiltration_succ Z hZ k).stronglyMeasurable),
    fun _ ↦ stronglyMeasurable_const,
    fun lam ↦ (gaussianWalk_exp_martingale hZ hindep hlaw lam).1,
    fun lam ↦ (gaussianWalk_exp_martingale hZ hindep hlaw lam).2, ?_⟩
  intro δ ⟨hδ0, hδ1⟩
  have h0 := gaussianWalk_time_varying_L_zero hZ hindep hlaw hδ0
  exact ⟨h0, by linarith⟩

end TimeVaryingLCounterexample

end ProbabilityTheory
