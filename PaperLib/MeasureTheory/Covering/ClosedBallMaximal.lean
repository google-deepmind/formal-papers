module

public import Mathlib.MeasureTheory.Covering.Besicovitch
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Closed-Ball Maximal Operators and Universal Besicovitch Maximal Inequalities

On an arbitrary metric measure space `(X, d, μ)` whose measure need not be doubling or
translation-invariant, open-ball averages need not agree with closed-ball averages because
metric spheres can carry positive singular mass, and open-ball maximal functions need not satisfy
measure-independent weak-type `(1, 1)` estimates because Vitali enlargement multiplies ball
measures by uncontrollable factors. By contrast, when `(X, d)` admits no Besicovitch satellite
configuration of `N + 1` points at parameter `τ > 1`, the centered closed-ball Hardy–Littlewood
maximal operator

`closedBallMaximalFunction μ f x = ⨆ r > 0, ⨍⁻ y in closedBall x r, ‖f y‖ₑ ∂μ`

satisfies a universal weak-type `(1, 1)` inequality with geometric constant `N` for **every**
measure `μ` on `X`, without doubling, translation-invariance, or finiteness hypotheses on `μ`,
and a universal strong-type `(p, p)` inequality (`1 < p < ∞`) whenever closed balls of positive
radius have finite `μ`-measure.

## Main declarations

- `MeasureTheory.closedBallMaximalFunction`: the centered closed-ball Hardy–Littlewood maximal
  operator `x ↦ ⨆ r > 0, ⨍⁻ y in closedBall x r, ‖f y‖ₑ ∂μ`, together with its algebraic and
  order interface (`closedBallMaximalFunction_def`,
  `setLAverage_closedBall_le_closedBallMaximalFunction`,
  `setLIntegral_closedBall_le_measure_mul_closedBallMaximalFunction`,
  `closedBallMaximalFunction_le`, `lt_closedBallMaximalFunction_iff`,
  `closedBallMaximalFunction_mono_ae`, `closedBallMaximalFunction_congr_ae`,
  `closedBallMaximalFunction_enorm`, `closedBallMaximalFunction_zero`,
  `closedBallMaximalFunction_const`, `closedBallMaximalFunction_le_eLpNormEssSup`,
  `closedBallMaximalFunction_add_le`, `closedBallMaximalFunction_const_smul`).
- `MeasureTheory.closedBallMaximalFunction_eq_maximalFunction_of_isAddHaarMeasure`,
  `MeasureTheory.enorm_le_closedBallMaximalFunction_of_tendsto`,
  `MeasureTheory.ae_enorm_le_closedBallMaximalFunction_of_isUnifLocDoublingMeasure`,
  `MeasureTheory.ae_enorm_le_closedBallMaximalFunction_of_hasBesicovitchCovering`: agreement with
  `TauCeti.maximalFunction` for additive Haar measures on finite-dimensional real normed spaces,
  and pointwise / almost-everywhere Lebesgue lower bounds `‖f x‖ₑ ≤ M_{cb} f x`.
- `MeasureTheory.closedBallMaximalFunction_eq_iSup_rat`, `Measurable.setLIntegral_closedBall`,
  `Measurable.setLAverage_closedBall`, `MeasureTheory.measurable_closedBallMaximalFunction`,
  `MeasureTheory.aemeasurable_closedBallMaximalFunction`: reduction of the closed-ball supremum to
  positive rational radii by outer continuity of finite measures along decreasing closed balls,
  joint Tonelli measurability of fixed-radius closed-ball integrals and averages, and Borel /
  almost-everywhere measurability of `closedBallMaximalFunction` when positive-radius closed balls
  have finite measure.
- `Besicovitch.mul_measure_le_mul_lintegral_of_forall_exists_closedBall`,
  `Besicovitch.mul_measure_le_mul_lintegral_of_forall_exists_closedBall_self`: two-measure and
  self-measure radius-bounded Besicovitch covering inequalities with constant `N`.
- `Besicovitch.mul_measure_lt_closedBallMaximalFunction_le`,
  `Besicovitch.measure_lt_closedBallMaximalFunction_le`,
  `Besicovitch.exists_mul_measure_lt_closedBallMaximalFunction_le`,
  `Besicovitch.ae_closedBallMaximalFunction_lt_top`: universal weak-type `(1, 1)` Besicovitch
  maximal inequalities for arbitrary measures without finiteness assumptions, and almost-everywhere
  finiteness on `[HasBesicovitchCovering X]`.
- `Besicovitch.lintegral_rpow_closedBallMaximalFunction_le`,
  `Besicovitch.lintegral_rpow_closedBallMaximalFunction_le_of_aemeasurable_enorm`,
  `Besicovitch.eLpNorm_closedBallMaximalFunction_le`,
  `Besicovitch.exists_lintegral_rpow_closedBallMaximalFunction_le`,
  `Besicovitch.exists_eLpNorm_closedBallMaximalFunction_le`,
  `Besicovitch.eLpNorm_closedBallMaximalFunction_lt_top`: universal strong-type `(p, p)`
  Besicovitch maximal inequalities (`1 < p < ∞`) with constant `2 ^ p * p / (p - 1) * N` via
  operator-level Marcinkiewicz interpolation.
- `MeasureTheory.lintegral_enorm_indicator_Icc_zero_one`,
  `MeasureTheory.lintegral_closedBallMaximalFunction_indicator_Icc_zero_one_eq_top`,
  `MeasureTheory.eLpNorm_one_closedBallMaximalFunction_indicator_Icc_zero_one_eq_top`,
  `MeasureTheory.exists_besicovitch_closedBallMaximalFunction_witness`: non-vacuity
  witness on `ℝ` showing that `1_{[0, 1]}` has unit `L¹` norm while its closed-ball maximal
  function has infinite `L¹` integral, demonstrating sharpness of `1 < p`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Fixed-radius closed-ball measurability -/

/-- If every positive-radius closed ball around every point of `X` has finite `μ`-measure, then `μ`
is locally finite. -/
private lemma isLocallyFiniteMeasure_of_closedBall_ne_top {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X)
    (hfin : ∀ x : X, ∀ r > 0, μ (closedBall x r) ≠ ∞) : IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one, (hfin x 1 zero_lt_one).lt_top⟩⟩

section FixedRadiusMeasurable

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- For an `s`-finite measure `μ` on a second-countable pseudometric space with measurable open sets
and any measurable `g : X → ℝ≥0∞`, the fixed-radius closed-ball lower integral
`x ↦ ∫⁻ y in closedBall x r, g y ∂μ` is Borel measurable. -/
@[fun_prop]
theorem _root_.Measurable.setLIntegral_closedBall {μ : Measure X} [SFinite μ]
    {g : X → ℝ≥0∞} (hg : Measurable g) (r : ℝ) :
    Measurable fun x ↦ ∫⁻ y in closedBall x r, g y ∂μ := by
  let D : Set (X × X) := {p | dist p.1 p.2 ≤ r}
  have hD : MeasurableSet D := (isClosed_le continuous_dist continuous_const).measurableSet
  have hF : Measurable (D.indicator fun p : X × X ↦ g p.2) :=
    (hg.comp measurable_snd).indicator hD
  have h_eq : (fun x ↦ ∫⁻ y in closedBall x r, g y ∂μ) =
      fun x ↦ ∫⁻ y, D.indicator (fun p : X × X ↦ g p.2) (x, y) ∂μ := by
    ext x
    rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : dist x y ≤ r
    · have h1 : (x, y) ∈ D := hy
      have h2 : y ∈ closedBall x r := by rwa [mem_closedBall, dist_comm]
      rw [indicator_of_mem h2, indicator_of_mem h1]
    · have h1 : (x, y) ∉ D := hy
      have h2 : y ∉ closedBall x r := by rwa [mem_closedBall, dist_comm]
      rw [indicator_of_notMem h2, indicator_of_notMem h1]
  rw [h_eq]
  exact hF.lintegral_prod_right'

/-- For an `s`-finite measure `μ` on a second-countable pseudometric space with measurable open sets
and any measurable `g : X → ℝ≥0∞`, the fixed-radius closed-ball lower average
`x ↦ ⨍⁻ y in closedBall x r, g y ∂μ` is Borel measurable. -/
@[fun_prop]
theorem _root_.Measurable.setLAverage_closedBall {μ : Measure X} [SFinite μ]
    {g : X → ℝ≥0∞} (hg : Measurable g) (r : ℝ) :
    Measurable fun x ↦ ⨍⁻ y in closedBall x r, g y ∂μ := by
  have h_num : Measurable fun x ↦ ∫⁻ y in closedBall x r, g y ∂μ :=
    hg.setLIntegral_closedBall r
  have h_den : Measurable fun x ↦ μ (closedBall x r) := by
    simpa only [setLIntegral_one] using
      (measurable_const (a := (1 : ℝ≥0∞))).setLIntegral_closedBall (μ := μ) r
  have h_eq : (fun x ↦ ⨍⁻ y in closedBall x r, g y ∂μ) =
      fun x ↦ (∫⁻ y in closedBall x r, g y ∂μ) / μ (closedBall x r) :=
    funext fun _ ↦ setLAverage_eq _ _ _
  rw [h_eq]
  exact h_num.div h_den

end FixedRadiusMeasurable

namespace MeasureTheory

/-! ### Centered closed-ball Hardy–Littlewood maximal operator -/

section PseudoMetricSpace

variable {X F F' : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] [ENorm F']

/-- The **centered closed-ball Hardy–Littlewood maximal operator** of `f` with respect to `μ`:
the supremum over all positive radii `r > 0` of the lower average of `‖f‖ₑ` over `closedBall x r`.

Using closed balls rather than open balls matches the Besicovitch Vitali family and eliminates
sensitivity to positive singular mass on spheres. -/
noncomputable def closedBallMaximalFunction (μ : Measure X) (f : X → F) (x : X) : ℝ≥0∞ :=
  ⨆ r > 0, ⨍⁻ y in closedBall x r, ‖f y‖ₑ ∂μ

variable {μ : Measure X} {f : X → F} {g : X → F'} {x : X} {r : ℝ} {a t : ℝ≥0∞}

/-- Definitional unfolding of `closedBallMaximalFunction` as a supremum over positive radii. -/
theorem closedBallMaximalFunction_def (μ : Measure X) (f : X → F) (x : X) :
    closedBallMaximalFunction μ f x = ⨆ r > 0, ⨍⁻ y in closedBall x r, ‖f y‖ₑ ∂μ :=
  rfl

/-- Every positive-radius closed-ball average of `‖f‖ₑ` is bounded above by
`closedBallMaximalFunction μ f x`. -/
theorem setLAverage_closedBall_le_closedBallMaximalFunction (μ : Measure X) (f : X → F) (x : X)
    (hr : 0 < r) :
    ⨍⁻ y in closedBall x r, ‖f y‖ₑ ∂μ ≤ closedBallMaximalFunction μ f x := by
  rw [closedBallMaximalFunction_def]
  exact le_iSup₂ (f := fun s (_ : 0 < s) ↦ ⨍⁻ y in closedBall x s, ‖f y‖ₑ ∂μ) r hr

/-- For a positive-radius closed ball of finite measure, the integral of `‖f‖ₑ` over
`closedBall x r` is bounded by `μ (closedBall x r)` times `closedBallMaximalFunction μ f x`. -/
theorem setLIntegral_closedBall_le_measure_mul_closedBallMaximalFunction (hr : 0 < r)
    (hμ : μ (closedBall x r) ≠ ∞) :
    ∫⁻ y in closedBall x r, ‖f y‖ₑ ∂μ ≤
      μ (closedBall x r) * closedBallMaximalFunction μ f x := by
  rw [← measure_mul_setLAverage _ hμ]
  gcongr
  exact setLAverage_closedBall_le_closedBallMaximalFunction μ f x hr

/-- A uniform upper bound on all positive-radius closed-ball averages bounds
`closedBallMaximalFunction μ f x`. -/
theorem closedBallMaximalFunction_le
    (h : ∀ r > 0, ⨍⁻ y in closedBall x r, ‖f y‖ₑ ∂μ ≤ a) :
    closedBallMaximalFunction μ f x ≤ a := by
  rw [closedBallMaximalFunction_def]
  exact iSup₂_le h

/-- `closedBallMaximalFunction μ f x` strictly exceeds `t` if and only if the average of `‖f‖ₑ`
over some positive-radius closed ball centered at `x` strictly exceeds `t`. -/
@[simp, grind =]
theorem lt_closedBallMaximalFunction_iff :
    t < closedBallMaximalFunction μ f x ↔
      ∃ r > 0, t < ⨍⁻ y in closedBall x r, ‖f y‖ₑ ∂μ := by
  rw [closedBallMaximalFunction_def]
  simp only [lt_iSup_iff, exists_prop]

/-- Almost-everywhere monotonicity of `closedBallMaximalFunction` in the extended norm `‖f‖ₑ`. -/
theorem closedBallMaximalFunction_mono_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    closedBallMaximalFunction μ f x ≤ closedBallMaximalFunction μ g x :=
  closedBallMaximalFunction_le fun _ hr ↦
    (setLAverage_mono_ae _ h).trans (setLAverage_closedBall_le_closedBallMaximalFunction μ g x hr)

/-- Functions whose extended norms agree `μ`-almost everywhere have identical closed-ball maximal
functions everywhere. -/
theorem closedBallMaximalFunction_congr_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) :
    closedBallMaximalFunction μ f x = closedBallMaximalFunction μ g x :=
  le_antisymm (closedBallMaximalFunction_mono_ae (h.mono fun _ hy ↦ hy.le))
    (closedBallMaximalFunction_mono_ae (h.mono fun _ hy ↦ hy.ge))

/-- Replacing a function by its pointwise extended norm leaves `closedBallMaximalFunction`
unchanged. -/
@[simp]
theorem closedBallMaximalFunction_enorm (μ : Measure X) (f : X → F) :
    closedBallMaximalFunction μ (fun x ↦ ‖f x‖ₑ) = closedBallMaximalFunction μ f :=
  funext fun _ ↦ closedBallMaximalFunction_congr_ae (.of_forall fun _ ↦ by simp)

/-- The `L^∞` contractivity endpoint: `closedBallMaximalFunction μ f x` is bounded everywhere by the
essential supremum `eLpNormEssSup f μ` with constant `1`. -/
theorem closedBallMaximalFunction_le_eLpNormEssSup (μ : Measure X) (f : X → F) (x : X) :
    closedBallMaximalFunction μ f x ≤ eLpNormEssSup f μ := by
  rw [eLpNormEssSup_eq_essSup_eNorm]
  exact closedBallMaximalFunction_le fun _ _ ↦ setLAverage_le_essSup _ _

/-- For an open-positive locally finite measure `μ`, the closed-ball maximal function of a constant
`c` equals `‖c‖ₑ` at every point. -/
@[simp]
theorem closedBallMaximalFunction_const (μ : Measure X) [μ.IsOpenPosMeasure]
    [IsLocallyFiniteMeasure μ] (c : F) (x : X) :
    closedBallMaximalFunction μ (fun _ ↦ c) x = ‖c‖ₑ := by
  refine le_antisymm ((closedBallMaximalFunction_le_eLpNormEssSup μ _ x).trans
    (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun _ ↦ le_rfl))) ?_
  obtain ⟨r, hr, hfinite⟩ := (μ.finiteAt_nhds x).exists_mem_basis nhds_basis_closedBall
  have hpos : 0 < μ (closedBall x r) :=
    (measure_ball_pos μ x hr).trans_le (measure_mono ball_subset_closedBall)
  exact (setLAverage_const hpos.ne' hfinite.ne ‖c‖ₑ).ge.trans
    (setLAverage_closedBall_le_closedBallMaximalFunction μ _ x hr)

/-- Pointwise Lebesgue lower bound: at any point `x` where the closed-ball averages of `‖f‖ₑ`
converge to `‖f x‖ₑ` as `r → 0⁺`, `‖f x‖ₑ` is bounded above by `closedBallMaximalFunction μ f x`. -/
theorem enorm_le_closedBallMaximalFunction_of_tendsto
    (h : Tendsto (fun r ↦ ⨍⁻ y in closedBall x r, ‖f y‖ₑ ∂μ) (𝓝[>] 0) (𝓝 ‖f x‖ₑ)) :
    ‖f x‖ₑ ≤ closedBallMaximalFunction μ f x :=
  le_of_tendsto h (eventually_mem_nhdsWithin.mono fun _ hr ↦
    setLAverage_closedBall_le_closedBallMaximalFunction μ f x hr)

section Sublinear

/-- Positive homogeneity of `closedBallMaximalFunction` under scalar multiplication. -/
@[simp]
theorem closedBallMaximalFunction_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (μ : Measure X) (c : 𝕜) (f : X → F) (x : X) :
    closedBallMaximalFunction μ (c • f) x = ‖c‖ₑ * closedBallMaximalFunction μ f x := by
  rw [closedBallMaximalFunction_def, closedBallMaximalFunction_def]
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ by
    rw [laverage_eq', laverage_eq', lintegral_const_mul' _ _ eNorm_ne_top]

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G] {u v : X → G}

/-- The closed-ball maximal function of the zero function vanishes identically. -/
@[simp]
theorem closedBallMaximalFunction_zero (μ : Measure X) (x : X) :
    closedBallMaximalFunction μ (0 : X → G) x = 0 := by
  simp [closedBallMaximalFunction_def]

/-- Pointwise subadditivity of `closedBallMaximalFunction` when the extended norm of the first
summand is `μ`-almost everywhere measurable. -/
theorem closedBallMaximalFunction_add_le (hu : AEMeasurable (fun y ↦ ‖u y‖ₑ) μ) (x : X) :
    closedBallMaximalFunction μ (u + v) x ≤
      closedBallMaximalFunction μ u x + closedBallMaximalFunction μ v x := by
  refine closedBallMaximalFunction_le fun r hr ↦ ?_
  calc ⨍⁻ y in closedBall x r, ‖(u + v) y‖ₑ ∂μ
      ≤ ⨍⁻ y in closedBall x r, (‖u y‖ₑ + ‖v y‖ₑ) ∂μ :=
        setLAverage_mono_ae _ (.of_forall fun y ↦ eNorm_add_le (u y) (v y))
    _ = ⨍⁻ y in closedBall x r, ‖u y‖ₑ ∂μ + ⨍⁻ y in closedBall x r, ‖v y‖ₑ ∂μ := by
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, lintegral_add_left' hu.restrict,
          ENNReal.add_div]
    _ ≤ closedBallMaximalFunction μ u x + closedBallMaximalFunction μ v x :=
        add_le_add (setLAverage_closedBall_le_closedBallMaximalFunction μ u x hr)
          (setLAverage_closedBall_le_closedBallMaximalFunction μ v x hr)

end Sublinear

end PseudoMetricSpace

/-! ### Comparison with `TauCeti.maximalFunction` and Lebesgue differentiation lower bounds -/

section ComparisonAndDifferentiation

/-- On a finite-dimensional real normed space equipped with an additive Haar measure `μ`, closed and
open balls of positive radius differ by a `μ`-null set, so `closedBallMaximalFunction μ f` coincides
identically with `TauCeti.maximalFunction μ f`. -/
theorem closedBallMaximalFunction_eq_maximalFunction_of_isAddHaarMeasure
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [ENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → F) :
    closedBallMaximalFunction μ f = TauCeti.maximalFunction μ f := by
  ext x
  rw [closedBallMaximalFunction_def, TauCeti.maximalFunction_def]
  exact iSup_congr fun r ↦ iSup_congr fun hr ↦
    setLAverage_congr (μ.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr.ne')

/-- For a locally finite uniformly locally doubling measure `μ` on a second-countable Borel
pseudometric space, `‖f x‖ₑ ≤ closedBallMaximalFunction μ f x` holds `μ`-almost everywhere whenever
`y ↦ ‖f y‖ₑ` is `μ`-a.e. measurable with finite integral. -/
theorem ae_enorm_le_closedBallMaximalFunction_of_isUnifLocDoublingMeasure
    {X F : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [ENorm F]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    {f : X → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (hfin : ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ closedBallMaximalFunction μ f x :=
  haveI : IsFiniteMeasure (μ.withDensity fun y ↦ ‖f y‖ₑ) := isFiniteMeasure_withDensity hfin
  (IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_closedBall μ hf).mono fun _ hx ↦
    enorm_le_closedBallMaximalFunction_of_tendsto hx

/-- On a second-countable Borel metric space with the Besicovitch covering property and any locally
finite measure `μ`, `‖f x‖ₑ ≤ closedBallMaximalFunction μ f x` holds `μ`-almost everywhere whenever
`y ↦ ‖f y‖ₑ` is `μ`-a.e. measurable with finite integral. -/
theorem ae_enorm_le_closedBallMaximalFunction_of_hasBesicovitchCovering
    {X F : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [HasBesicovitchCovering X] [ENorm F]
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {f : X → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (hfin : ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ closedBallMaximalFunction μ f x := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_lintegral_div hf hfin] with x hx
  refine enorm_le_closedBallMaximalFunction_of_tendsto ?_
  refine (hx.comp (Besicovitch.tendsto_filterAt μ x)).congr fun r ↦ ?_
  simp only [Function.comp_apply, setLAverage_eq]

end ComparisonAndDifferentiation

/-! ### Rational radius reduction and Borel measurability -/

section RationalReductionAndMeasurability

/-- Outer-continuity reduction of `closedBallMaximalFunction` to positive rational radii for any
integrand `f` at a center `x` whose positive-radius closed balls have finite `μ`-measure: because
`closedBall x r = ⋂ n, closedBall x (q n)` along any strictly decreasing rational sequence
`q n → r⁺`, downward continuity of `μ` and of `ν := μ.withDensity (fun y ↦ ‖f y‖ₑ)` equates the
supremum over `r > 0` with the countable supremum over `q : ℚ`, `0 < q`. -/
theorem closedBallMaximalFunction_eq_iSup_rat_of_forall
    {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F]
    {μ : Measure X} (f : X → F) {x : X} (hfin : ∀ r > 0, μ (closedBall x r) ≠ ∞) :
    closedBallMaximalFunction μ f x =
      ⨆ (q : ℚ) (_ : 0 < q), ⨍⁻ y in closedBall x (q : ℝ), ‖f y‖ₑ ∂μ := by
  refine le_antisymm (closedBallMaximalFunction_le fun r hr ↦ ?_) ?_
  · obtain ⟨q, hq_anti, hq_mem, hq_lim⟩ :=
      Rat.isDenseEmbedding_coe_real.dense.exists_seq_strictAnti_tendsto_of_lt
        Rat.cast_mono (lt_add_one r)
    have hq_pos : ∀ n, 0 < q n := fun n ↦ Rat.cast_pos.mp (hr.trans (hq_mem n).1)
    have hq_ge : ∀ n, r ≤ (q n : ℝ) := fun n ↦ (hq_mem n).1.le
    have h_inter : (⋂ n, closedBall x (q n : ℝ)) = closedBall x r := by
      ext y
      simp only [mem_iInter, mem_closedBall]
      exact ⟨fun hy ↦ ge_of_tendsto hq_lim (Eventually.of_forall hy),
        fun hy n ↦ hy.trans (hq_ge n)⟩
    have h_anti : Antitone fun n ↦ closedBall x (q n : ℝ) := fun _ _ hmn ↦
      closedBall_subset_closedBall (Rat.cast_mono (hq_anti.antitone hmn))
    have hμ_tend : Tendsto (fun n ↦ μ (closedBall x (q n : ℝ))) atTop
        (𝓝 (μ (closedBall x r))) := by
      rw [← h_inter]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_closedBall.nullMeasurableSet)
        h_anti ⟨0, hfin (q 0) (Rat.cast_pos.mpr (hq_pos 0))⟩
    let ν : Measure X := μ.withDensity fun y ↦ ‖f y‖ₑ
    have hν_eq : ∀ s : ℝ, ν (closedBall x s) = ∫⁻ y in closedBall x s, ‖f y‖ₑ ∂μ :=
      fun _ ↦ withDensity_apply _ measurableSet_closedBall
    by_cases hν_top : ∀ n, ν (closedBall x (q n : ℝ)) = ∞
    · have h0_pos : (0 : ℝ) < q 0 := Rat.cast_pos.mpr (hq_pos 0)
      have htop_av : ⨍⁻ y in closedBall x (q 0 : ℝ), ‖f y‖ₑ ∂μ = ∞ := by
        rw [setLAverage_eq, ← hν_eq (q 0), hν_top 0,
          ENNReal.top_div_of_lt_top (hfin (q 0) h0_pos).lt_top]
      exact le_top.trans_eq (eq_top_iff.mpr <|
        htop_av ▸ le_iSup₂ (f := fun (q : ℚ) (_ : 0 < q) ↦
          ⨍⁻ y in closedBall x (q : ℝ), ‖f y‖ₑ ∂μ) (q 0) (hq_pos 0)).symm
    · push Not at hν_top
      obtain ⟨n₀, hn₀⟩ := hν_top
      have hν_tend : Tendsto (fun n ↦ ν (closedBall x (q n : ℝ))) atTop
          (𝓝 (ν (closedBall x r))) := by
        rw [← h_inter]
        exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_closedBall.nullMeasurableSet)
          h_anti ⟨n₀, hn₀⟩
      by_cases hμ0 : μ (closedBall x r) = 0
      · have hν0 : ∫⁻ y in closedBall x r, ‖f y‖ₑ ∂μ = 0 := setLIntegral_measure_zero _ _ hμ0
        simp [setLAverage_eq, hν0]
      · have hdiv_tend : Tendsto
            (fun n ↦ ν (closedBall x (q n : ℝ)) / μ (closedBall x (q n : ℝ)))
            atTop (𝓝 (ν (closedBall x r) / μ (closedBall x r))) :=
          ENNReal.Tendsto.div hν_tend (.inr hμ0) hμ_tend (.inl (hfin r hr))
        have hdiv_eq : ∀ n, ν (closedBall x (q n : ℝ)) / μ (closedBall x (q n : ℝ)) =
            ⨍⁻ y in closedBall x (q n : ℝ), ‖f y‖ₑ ∂μ := fun n ↦ by
          rw [setLAverage_eq, hν_eq (q n)]
        have hlim_eq : ν (closedBall x r) / μ (closedBall x r) =
            ⨍⁻ y in closedBall x r, ‖f y‖ₑ ∂μ := by
          rw [setLAverage_eq, hν_eq r]
        rw [← hlim_eq]
        refine le_of_tendsto hdiv_tend (Eventually.of_forall fun n ↦ ?_)
        rw [hdiv_eq n]
        exact le_iSup₂ (f := fun (q : ℚ) (_ : 0 < q) ↦
          ⨍⁻ y in closedBall x (q : ℝ), ‖f y‖ₑ ∂μ) (q n) (hq_pos n)
  · exact iSup₂_le fun q hq ↦
      setLAverage_closedBall_le_closedBallMaximalFunction μ f x (Rat.cast_pos.mpr hq)

/-- Rational radius reduction of `closedBallMaximalFunction` for a `μ`-almost everywhere measurable
extended norm `y ↦ ‖f y‖ₑ` when positive-radius closed balls centered at `x` have finite
`μ`-measure, obtained via its Borel-measurable representative `hf.mk`. -/
theorem closedBallMaximalFunction_eq_iSup_rat
    {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F]
    {μ : Measure X} {f : X → F} {x : X} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ)
    (hfin : ∀ r > 0, μ (closedBall x r) ≠ ∞) :
    closedBallMaximalFunction μ f x =
      ⨆ (q : ℚ) (_ : 0 < q), ⨍⁻ y in closedBall x (q : ℝ), ‖f y‖ₑ ∂μ := by
  have hmk : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖hf.mk (fun z ↦ ‖f z‖ₑ) y‖ₑ :=
    hf.ae_eq_mk.mono fun _ hy ↦ by simpa only [eNorm_eq_self] using hy
  rw [closedBallMaximalFunction_congr_ae hmk,
    closedBallMaximalFunction_eq_iSup_rat_of_forall _ hfin]
  refine iSup_congr fun q ↦ iSup_congr fun _ ↦ ?_
  rw [setLAverage_eq, setLAverage_eq,
    lintegral_congr_ae (ae_restrict_of_ae (hmk.mono fun _ hy ↦ hy.symm))]

/-- On a second-countable pseudometric space with measurable open sets, if every positive-radius
closed ball has finite `μ`-measure and `y ↦ ‖f y‖ₑ` is `μ`-almost everywhere measurable, then
`closedBallMaximalFunction μ f` is Borel measurable. Local finiteness, `σ`-finiteness, and
`s`-finiteness of `μ` follow automatically from finiteness on closed balls and second countability.
-/
@[fun_prop]
theorem measurable_closedBallMaximalFunction
    {X F : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F]
    {μ : Measure X} {f : X → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ)
    (hfin : ∀ x : X, ∀ r > 0, μ (closedBall x r) ≠ ∞) :
    Measurable (closedBallMaximalFunction μ f) := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_closedBall_ne_top μ hfin
  let g : X → ℝ≥0∞ := hf.mk fun y ↦ ‖f y‖ₑ
  have hg_meas : Measurable g := hf.measurable_mk
  have hfg : ∀ x, closedBallMaximalFunction μ f x = closedBallMaximalFunction μ g x := fun x ↦
    closedBallMaximalFunction_congr_ae
      (hf.ae_eq_mk.mono fun _ hy ↦ by simpa only [eNorm_eq_self] using hy)
  have h_eq : closedBallMaximalFunction μ f =
      fun x ↦ ⨆ (q : ℚ) (_ : 0 < q), ⨍⁻ y in closedBall x (q : ℝ), g y ∂μ := by
    ext x
    rw [hfg x, closedBallMaximalFunction_eq_iSup_rat_of_forall g (hfin x)]
    simp only [eNorm_eq_self]
  rw [h_eq]
  exact .iSup fun q ↦ .iSup fun _ ↦ hg_meas.setLAverage_closedBall (q : ℝ)

/-- Almost-everywhere measurability of `closedBallMaximalFunction μ f` on a second-countable
pseudometric space whenever `y ↦ ‖f y‖ₑ` is `μ`-a.e. measurable and positive-radius closed balls
have finite `μ`-measure. -/
@[fun_prop]
theorem aemeasurable_closedBallMaximalFunction
    {X F : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F]
    {μ : Measure X} {f : X → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ)
    (hfin : ∀ x : X, ∀ r > 0, μ (closedBall x r) ≠ ∞) :
    AEMeasurable (closedBallMaximalFunction μ f) μ :=
  (measurable_closedBallMaximalFunction hf hfin).aemeasurable

end RationalReductionAndMeasurability

end MeasureTheory

/-! ### Universal Besicovitch covering and maximal inequalities -/

namespace Besicovitch

section CoveringAndWeakType

variable {X F : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F]

/-- **Two-measure radius-bounded Besicovitch covering inequality.** Suppose `(X, d)` is a
second-countable metric space with measurable open sets admitting no satellite configuration of
`N + 1` points at parameter `τ > 1`. For **any** two measures `μ, ν` on `X`, if every `x ∈ S` is
the center of a closed ball `closedBall x r` with `0 < r ≤ R` satisfying
`t * ν (closedBall x r) ≤ ∫⁻ y in closedBall x r, g y ∂μ`, then `t * ν S ≤ N * ∫⁻ y, g y ∂μ`. -/
theorem mul_measure_le_mul_lintegral_of_forall_exists_closedBall
    {N : ℕ} {τ : ℝ} (hτ : 1 < τ) (hN : IsEmpty (SatelliteConfig X N τ))
    {μ ν : Measure X} {S : Set X} {R : ℝ} {t : ℝ≥0∞} {g : X → ℝ≥0∞}
    (hS : ∀ x ∈ S, ∃ r ∈ Ioc 0 R, t * ν (closedBall x r) ≤ ∫⁻ y in closedBall x r, g y ∂μ) :
    t * ν S ≤ N * ∫⁻ y, g y ∂μ := by
  rcases eq_empty_or_nonempty S with rfl | hSne
  · simp
  choose! r hr hle using hS
  let pkg : BallPackage S X :=
    { c := fun x ↦ x.val
      r := fun x ↦ r x.val
      rpos := fun x ↦ (hr x.val x.property).1
      r_bound := R
      r_le := fun x ↦ (hr x.val x.property).2 }
  obtain ⟨u, hdisj, hcov⟩ := exist_disjoint_covering_families hτ hN pkg
  have hcount : ∀ i : Fin N, (u i).Countable := fun i ↦
    (hdisj i).countable_of_nonempty_interior fun j _ ↦
      (nonempty_ball.2 (pkg.rpos j)).mono ball_subset_interior_closedBall
  have hsub : S ⊆ ⋃ i : Fin N, ⋃ j ∈ u i, closedBall j.val (r j.val) := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov ⟨⟨x, hx⟩, rfl⟩)
    obtain ⟨j, hj_mem, hj_ball⟩ := mem_iUnion₂.mp hxi
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨j, hj_mem, ball_subset_closedBall hj_ball⟩⟩
  have hfamily : ∀ i : Fin N,
      t * ν (⋃ j ∈ u i, closedBall j.val (r j.val)) ≤ ∫⁻ y, g y ∂μ := by
    intro i
    have : Countable (u i) := (hcount i).to_subtype
    have hdisj_sub : Pairwise (Function.onFun Disjoint fun j : u i ↦ closedBall j.val.val
        (r j.val.val)) :=
      fun a b hab ↦ hdisj i a.property b.property (Subtype.coe_injective.ne hab)
    calc t * ν (⋃ j ∈ u i, closedBall j.val (r j.val))
        ≤ t * ∑' j : u i, ν (closedBall j.val.val (r j.val.val)) := by
          rw [biUnion_eq_iUnion]
          gcongr
          exact measure_iUnion_le _
      _ = ∑' j : u i, t * ν (closedBall j.val.val (r j.val.val)) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' j : u i, ∫⁻ y in closedBall j.val.val (r j.val.val), g y ∂μ :=
          tsum_le_tsum fun j ↦ hle j.val.val j.val.property
      _ = ∫⁻ y in ⋃ j : u i, closedBall j.val.val (r j.val.val), g y ∂μ :=
          (lintegral_iUnion (fun _ ↦ measurableSet_closedBall) hdisj_sub g).symm
      _ ≤ ∫⁻ y, g y ∂μ := setLIntegral_le_lintegral _ _
  calc t * ν S
      ≤ t * ν (⋃ i : Fin N, ⋃ j ∈ u i, closedBall j.val (r j.val)) := by gcongr
    _ ≤ t * ∑ i : Fin N, ν (⋃ j ∈ u i, closedBall j.val (r j.val)) := by
        gcongr
        exact measure_iUnion_fintype_le ν _
    _ = ∑ i : Fin N, t * ν (⋃ j ∈ u i, closedBall j.val (r j.val)) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin N, ∫⁻ y, g y ∂μ := Finset.sum_le_sum fun i _ ↦ hfamily i
    _ = N * ∫⁻ y, g y ∂μ := by simp

/-- Self-measure specialization of the radius-bounded Besicovitch covering inequality: if every
`x ∈ S` admits `r ∈ (0, R]` with `t * μ (closedBall x r) ≤ ∫⁻ y in closedBall x r, g y ∂μ`, then
`t * μ S ≤ N * ∫⁻ y, g y ∂μ`. -/
theorem mul_measure_le_mul_lintegral_of_forall_exists_closedBall_self
    {N : ℕ} {τ : ℝ} (hτ : 1 < τ) (hN : IsEmpty (SatelliteConfig X N τ))
    {μ : Measure X} {S : Set X} {R : ℝ} {t : ℝ≥0∞} {g : X → ℝ≥0∞}
    (hS : ∀ x ∈ S, ∃ r ∈ Ioc 0 R, t * μ (closedBall x r) ≤ ∫⁻ y in closedBall x r, g y ∂μ) :
    t * μ S ≤ N * ∫⁻ y, g y ∂μ :=
  mul_measure_le_mul_lintegral_of_forall_exists_closedBall hτ hN hS

/-- **Universal weak-type `(1, 1)` Besicovitch maximal inequality.** On a second-countable metric
space `(X, d)` with measurable open sets and `IsEmpty (SatelliteConfig X N τ)` (`1 < τ`), for
**every** measure `μ` on `X` (with zero finiteness or doubling assumptions), **every** function
`f : X → F`, and **every** threshold `t : ℝ≥0∞`,

`t * μ {x | t < closedBallMaximalFunction μ f x} ≤ N * ∫⁻ x, ‖f x‖ₑ ∂μ`. -/
theorem mul_measure_lt_closedBallMaximalFunction_le
    {N : ℕ} {τ : ℝ} (hτ : 1 < τ) (hN : IsEmpty (SatelliteConfig X N τ))
    (μ : Measure X) (f : X → F) (t : ℝ≥0∞) :
    t * μ {x | t < closedBallMaximalFunction μ f x} ≤ N * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  let S : ℕ → Set X := fun k ↦
    {x | ∃ r ∈ Ioc 0 (k + 1 : ℝ), t < ⨍⁻ y in closedBall x r, ‖f y‖ₑ ∂μ}
  have hS_eq : {x | t < closedBallMaximalFunction μ f x} = ⋃ k : ℕ, S k := by
    ext x
    simp only [S, mem_ofPred_eq, mem_iUnion, lt_closedBallMaximalFunction_iff]
    constructor
    · rintro ⟨r, hr, hlt⟩
      obtain ⟨k, hk⟩ := exists_nat_ge r
      exact ⟨k, r, ⟨hr, hk.trans (by linarith)⟩, hlt⟩
    · rintro ⟨_, r, hr, hlt⟩
      exact ⟨r, hr.1, hlt⟩
  have hS_mono : Monotone S := fun j k hjk x ⟨r, hr, hlt⟩ ↦
    ⟨r, ⟨hr.1, hr.2.trans (by gcongr)⟩, hlt⟩
  rw [hS_eq, hS_mono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun k ↦
    mul_measure_le_mul_lintegral_of_forall_exists_closedBall_self (R := (k + 1 : ℝ)) hτ hN ?_
  rintro x ⟨r, hr, hlt⟩
  rw [setLAverage_eq] at hlt
  exact ⟨r, hr, (ENNReal.mul_lt_of_lt_div hlt).le⟩

/-- Quotient form of the universal weak-type `(1, 1)` Besicovitch maximal inequality for nonzero
thresholds `t ≠ 0`. -/
theorem measure_lt_closedBallMaximalFunction_le
    {N : ℕ} {τ : ℝ} (hτ : 1 < τ) (hN : IsEmpty (SatelliteConfig X N τ))
    (μ : Measure X) (f : X → F) {t : ℝ≥0∞} (ht : t ≠ 0) :
    μ {x | t < closedBallMaximalFunction μ f x} ≤ (N * ∫⁻ x, ‖f x‖ₑ ∂μ) / t := by
  rcases eq_or_ne t ∞ with rfl | ht_top
  · simp
  refine (ENNReal.le_div_iff_mul_le (.inl ht) (.inl ht_top)).mpr ?_
  rw [mul_comm]
  exact mul_measure_lt_closedBallMaximalFunction_le hτ hN μ f t

/-- On any second-countable metric space with `[HasBesicovitchCovering X]` and measurable open sets,
there exists a universal geometric constant `N : ℕ` depending only on `X` such that the weak-type
`(1, 1)` closed-ball maximal inequality holds simultaneously for all measures `μ`, functions `f`,
and thresholds `t`. -/
theorem exists_mul_measure_lt_closedBallMaximalFunction_le [HasBesicovitchCovering X] :
    ∃ N : ℕ, ∀ (μ : Measure X) (f : X → F) (t : ℝ≥0∞),
      t * μ {x | t < closedBallMaximalFunction μ f x} ≤ N * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := X)
  exact ⟨N, fun μ f t ↦ mul_measure_lt_closedBallMaximalFunction_le hτ hN μ f t⟩

/-- On a second-countable metric space with `[HasBesicovitchCovering X]` and measurable open sets,
for **any** measure `μ` (without finiteness hypotheses) and any `f : X → F` with
`∫⁻ x, ‖f x‖ₑ ∂μ ≠ ∞`, `closedBallMaximalFunction μ f x < ∞` holds `μ`-almost everywhere. -/
theorem ae_closedBallMaximalFunction_lt_top [HasBesicovitchCovering X]
    (μ : Measure X) (f : X → F) (hf : ∫⁻ x, ‖f x‖ₑ ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, closedBallMaximalFunction μ f x < ∞ := by
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := X)
  have hC : (N : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ∂μ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hf
  have hsub : ∀ t : ℝ≥0∞, t ≠ ∞ →
      t * μ {x | closedBallMaximalFunction μ f x = ∞} ≤ N * ∫⁻ x, ‖f x‖ₑ ∂μ := fun t ht ↦
    (mul_le_mul_right (measure_mono fun x hx ↦ by
      simp only [mem_ofPred_eq] at hx ⊢
      exact (lt_top_iff_ne_top.mpr ht).trans_le hx.ge) t).trans
      (mul_measure_lt_closedBallMaximalFunction_le hτ hN μ f t)
  have hm : μ {x | closedBallMaximalFunction μ f x = ∞} = 0 := by
    by_contra hm'
    rcases eq_or_ne (μ {x | closedBallMaximalFunction μ f x = ∞}) ∞ with hm_top | hm_top
    · exact hC (top_le_iff.mp (by simpa [hm_top] using hsub 1 ENNReal.one_ne_top))
    · have hle := hsub (((N : ℝ≥0∞) * ∫⁻ x, ‖f x‖ₑ ∂μ + 1) /
        μ {x | closedBallMaximalFunction μ f x = ∞})
        (ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hC, ENNReal.one_ne_top⟩) hm')
      rw [ENNReal.div_mul_cancel hm' hm_top] at hle
      exact absurd hle (not_le.mpr (ENNReal.lt_add_right hC one_ne_zero))
  rw [ae_iff]
  simpa only [not_lt, top_le_iff] using hm

end CoveringAndWeakType

/-! ### Universal strong-type `(p, p)` Besicovitch maximal inequalities -/

section StrongType

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Simplifies the Marcinkiewicz interpolation constant at splitting parameters `c = d = 1 / 2` and
`b = 1` into `ENNReal.ofReal (2 ^ p * p / (p - 1)) * A`. -/
private lemma marcinkiewicz_half_const_eq (p : ℝ) (A : ℝ≥0∞) :
    ENNReal.ofReal (p * (2 : ℝ)⁻¹ ^ (1 - p) / (p - 1)) * (ENNReal.ofReal (2 : ℝ)⁻¹⁻¹ * A) =
      ENNReal.ofReal (2 ^ p * p / (p - 1)) * A := by
  have h1 : ((2 : ℝ)⁻¹)⁻¹ = 2 := inv_inv 2
  have h2 : 2 * p * (2 : ℝ) ^ (p - 1) / (p - 1) = (2 : ℝ) ^ p * p / (p - 1) := by
    have hp2 : (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
      conv_rhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add two_pos, Real.rpow_one]
    calc 2 * p * (2 : ℝ) ^ (p - 1) / (p - 1)
        = (2 * (2 : ℝ) ^ (p - 1)) * p / (p - 1) := by ring
      _ = (2 : ℝ) ^ p * p / (p - 1) := by rw [hp2]
  rw [h1, ENNReal.ofReal_ofNat, ENNReal.ofReal_mul_inv_two_rpow_div_mul_two_mul, h2]

/-- **Universal strong-type `(p, p)` Besicovitch maximal inequality** (`1 < p < ∞`) for any
`ESeminormedAddMonoid`-valued `μ`-a.e. measurable map `v : X → G` on a second-countable metric
space with `IsEmpty (SatelliteConfig X N τ)` (`1 < τ`) and finite `μ`-measure on positive-radius
closed balls:

`∫⁻ x, (M_{cb} v x) ^ p ∂μ ≤ (2 ^ p * p / (p - 1)) * N * ∫⁻ x, ‖v x‖ₑ ^ p ∂μ`.
-/
theorem lintegral_rpow_closedBallMaximalFunction_le
    {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G]
    [ESeminormedAddMonoid G]
    {N : ℕ} {τ : ℝ} (hτ : 1 < τ) (hN : IsEmpty (SatelliteConfig X N τ))
    {μ : Measure X} (hfin : ∀ x : X, ∀ r > 0, μ (closedBall x r) ≠ ∞)
    {v : X → G} (hv : AEMeasurable v μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, closedBallMaximalFunction μ v x ^ p ∂μ ≤
      ENNReal.ofReal (2 ^ p * p / (p - 1)) * N * ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
  rw [← marcinkiewicz_half_const_eq p N]
  exact TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
    (T := closedBallMaximalFunction μ) (A := N) (b := 1) (c := 2⁻¹) (d := 2⁻¹)
    hv (aemeasurable_closedBallMaximalFunction hv.eNorm hfin) hp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun g h hg _ ↦ .of_forall fun y ↦ closedBallMaximalFunction_add_le hg.eNorm y)
    (fun g _ s ↦ mul_measure_lt_closedBallMaximalFunction_le hτ hN μ g s)
    (fun g _ ↦ .of_forall fun y ↦ by
      simpa only [ENNReal.ofReal_one, one_mul] using
        closedBallMaximalFunction_le_eLpNormEssSup μ g y)

/-- Strong-type `(p, p)` Besicovitch maximal inequality (`1 < p < ∞`) requiring only `[ENorm F]` on
the target and `μ`-a.e. measurability of the extended norm `x ↦ ‖f x‖ₑ`. -/
theorem lintegral_rpow_closedBallMaximalFunction_le_of_aemeasurable_enorm
    {F : Type*} [ENorm F]
    {N : ℕ} {τ : ℝ} (hτ : 1 < τ) (hN : IsEmpty (SatelliteConfig X N τ))
    {μ : Measure X} (hfin : ∀ x : X, ∀ r > 0, μ (closedBall x r) ≠ ∞)
    {f : X → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, closedBallMaximalFunction μ f x ^ p ∂μ ≤
      ENNReal.ofReal (2 ^ p * p / (p - 1)) * N * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [← closedBallMaximalFunction_enorm μ f]
  simpa only [eNorm_eq_self] using
    lintegral_rpow_closedBallMaximalFunction_le (G := ℝ≥0∞) hτ hN hfin hf hp

/-- **Universal strong-type `(p, p)` Besicovitch maximal inequality in `eLpNorm` form** for
`1 < p < ∞`: under `IsEmpty (SatelliteConfig X N τ)` (`1 < τ`) and finiteness of `μ` on
positive-radius closed balls, `eLpNorm (closedBallMaximalFunction μ f) p μ` is bounded by
`(2 ^ p * p / (p - 1) * N) ^ (1 / p) * eLpNorm f p μ`. -/
theorem eLpNorm_closedBallMaximalFunction_le
    {F : Type*} [TopologicalSpace F] [ENorm F]
    {N : ℕ} {τ : ℝ} (hτ : 1 < τ) (hN : IsEmpty (SatelliteConfig X N τ))
    {μ : Measure X} (hfin : ∀ x : X, ∀ r > 0, μ (closedBall x r) ≠ ∞)
    {f : X → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (closedBallMaximalFunction μ f) p μ ≤
      (ENNReal.ofReal (2 ^ p.toReal * p.toReal / (p.toReal - 1)) * N) ^ (1 / p.toReal) *
        eLpNorm f p μ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hfle : (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤ eLpNorm f p μ := by
    by_cases hfm : AEStronglyMeasurable f μ
    · exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top hfm).ge
    · simp [eLpNorm_of_not_aestronglyMeasurable hfm]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top
    (measurable_closedBallMaximalFunction hf hfin).aestronglyMeasurable]
  calc (∫⁻ x, ‖closedBallMaximalFunction μ f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (2 ^ p.toReal * p.toReal / (p.toReal - 1)) * N *
          ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        simpa only [eNorm_eq_self] using
          lintegral_rpow_closedBallMaximalFunction_le_of_aemeasurable_enorm hτ hN hfin hf hpr
    _ = (ENNReal.ofReal (2 ^ p.toReal * p.toReal / (p.toReal - 1)) * N) ^ (1 / p.toReal) *
          (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ _ := by gcongr

/-- Existential `[HasBesicovitchCovering X]` corollary of
`Besicovitch.lintegral_rpow_closedBallMaximalFunction_le` with a measure-independent geometric
constant `N`. -/
theorem exists_lintegral_rpow_closedBallMaximalFunction_le [HasBesicovitchCovering X]
    {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G]
    [ESeminormedAddMonoid G] :
    ∃ N : ℕ, ∀ {μ : Measure X}, (∀ x : X, ∀ r > 0, μ (closedBall x r) ≠ ∞) →
      ∀ {v : X → G}, AEMeasurable v μ → ∀ {p : ℝ}, 1 < p →
        ∫⁻ x, closedBallMaximalFunction μ v x ^ p ∂μ ≤
          ENNReal.ofReal (2 ^ p * p / (p - 1)) * N * ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := X)
  exact ⟨N, fun {_} hfin {_} hv {_} hp ↦
    lintegral_rpow_closedBallMaximalFunction_le hτ hN hfin hv hp⟩

/-- Existential `[HasBesicovitchCovering X]` corollary of
`Besicovitch.eLpNorm_closedBallMaximalFunction_le` with a measure-independent geometric constant
`N`. -/
theorem exists_eLpNorm_closedBallMaximalFunction_le [HasBesicovitchCovering X]
    {F : Type*} [TopologicalSpace F] [ENorm F] :
    ∃ N : ℕ, ∀ {μ : Measure X}, (∀ x : X, ∀ r > 0, μ (closedBall x r) ≠ ∞) →
      ∀ {f : X → F}, AEMeasurable (fun x ↦ ‖f x‖ₑ) μ →
        ∀ {p : ℝ≥0∞}, 1 < p → p ≠ ∞ →
          eLpNorm (closedBallMaximalFunction μ f) p μ ≤
            (ENNReal.ofReal (2 ^ p.toReal * p.toReal / (p.toReal - 1)) * N) ^ (1 / p.toReal) *
              eLpNorm f p μ := by
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := X)
  exact ⟨N, fun {_} hfin {_} hf {_} hp hp_top ↦
    eLpNorm_closedBallMaximalFunction_le hτ hN hfin hf hp hp_top⟩

/-- On a second-countable metric space with `[HasBesicovitchCovering X]` and finite `μ`-measure on
positive-radius closed balls, `closedBallMaximalFunction μ f` has finite `L^p` seminorm for every
`1 < p ≤ ∞` whenever `eLpNorm f p μ ≠ ∞` and `x ↦ ‖f x‖ₑ` is `μ`-a.e. measurable. -/
theorem eLpNorm_closedBallMaximalFunction_lt_top [HasBesicovitchCovering X]
    {F : Type*} [TopologicalSpace F] [ENorm F]
    {μ : Measure X} (hfin : ∀ x : X, ∀ r > 0, μ (closedBall x r) ≠ ∞)
    {f : X → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ)
    {p : ℝ≥0∞} (hf_top : eLpNorm f p μ ≠ ∞) (hp : 1 < p) :
    eLpNorm (closedBallMaximalFunction μ f) p μ < ∞ := by
  have hfm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top hf_top
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top (measurable_closedBallMaximalFunction hf hfin).aestronglyMeasurable]
    refine (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)).trans_lt
      (by simpa only [eLpNorm_exponent_top hfm] using hf_top.lt_top)
    rw [eNorm_eq_self]
    exact closedBallMaximalFunction_le_eLpNormEssSup μ f x
  · obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := X)
    exact (eLpNorm_closedBallMaximalFunction_le hτ hN hfin hf hp hp_top).trans_lt
      (ENNReal.mul_lt_top (by finiteness) hf_top.lt_top)

end StrongType

end Besicovitch

/-! ### Non-vacuity witness and sharp failure of strong type `(1, 1)` on `ℝ` -/

namespace MeasureTheory

/-- The indicator function `(Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)` on `ℝ` has unit `L¹` lower
integral with respect to Lebesgue measure. -/
theorem lintegral_enorm_indicator_Icc_zero_one :
    ∫⁻ x : ℝ, ‖(Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x‖ₑ ∂volume = 1 := by
  simp_rw [eNorm_indicator_eq_indicator_eNorm]
  rw [lintegral_indicator measurableSet_Icc]
  simp [Real.volume_Icc]

/-- **Sharp failure of strong type `(1, 1)` on `ℝ`.** Although `(Icc (0 : ℝ) 1).indicator 1` is
integrable with `∫⁻ x, ‖1_{[0, 1]} x‖ₑ ∂volume = 1` and `ℝ` satisfies `[HasBesicovitchCovering ℝ]`,
its closed-ball maximal function dominates `(2 * x)⁻¹` for every `x > 1` and therefore has infinite
`L¹` integral, demonstrating that `1 < p` in
`Besicovitch.lintegral_rpow_closedBallMaximalFunction_le` is sharp. -/
theorem lintegral_closedBallMaximalFunction_indicator_Icc_zero_one_eq_top :
    ∫⁻ x : ℝ,
      closedBallMaximalFunction volume ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) x ∂volume = ∞ := by
  have hbound : ∀ x ∈ Ioi (1 : ℝ),
      ENNReal.ofReal ((2 * x)⁻¹) ≤
        closedBallMaximalFunction volume ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) x := by
    intro x hx
    have hx1 : 1 < x := hx
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hsub : Icc (0 : ℝ) 1 ⊆ closedBall x x := fun y hy ↦ by
      rw [Real.closedBall_eq_Icc]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hint : (1 : ℝ≥0∞) ≤ ∫⁻ y in closedBall x x,
        ‖(Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y‖ₑ ∂volume := by
      calc (1 : ℝ≥0∞)
          = volume (Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
        _ = ∫⁻ y in Icc (0 : ℝ) 1, ‖(1 : ℝ)‖ₑ ∂volume := by simp
        _ = ∫⁻ y in Icc (0 : ℝ) 1,
              ‖(Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y‖ₑ ∂volume := by
            refine setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
            rw [indicator_of_mem hy, Pi.one_apply]
        _ ≤ ∫⁻ y in closedBall x x,
              ‖(Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y‖ₑ ∂volume :=
            lintegral_mono_set hsub
    refine le_trans ?_
      (setLAverage_closedBall_le_closedBallMaximalFunction volume _ x hx_pos)
    rw [setLAverage_eq, Real.volume_closedBall]
    calc ENNReal.ofReal ((2 * x)⁻¹)
        = 1 / ENNReal.ofReal (2 * x) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      _ ≤ (∫⁻ y in closedBall x x,
            ‖(Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y‖ₑ ∂volume) /
            ENNReal.ofReal (2 * x) := by gcongr
  have htail : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ (-1 : ℝ)) ∂volume = ∞ := by
    by_contra hne
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun x : ℝ ↦ x ^ (-1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Real.rpow_nonneg (zero_lt_one.trans hx).le _
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) le_rfl
      ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).mp hne)
  have hdiv : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((2 * x)⁻¹) ∂volume = ∞ := by
    have hrew : ∀ x ∈ Ioi (1 : ℝ),
        ENNReal.ofReal ((2 * x)⁻¹) = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (x ^ (-1 : ℝ)) := by
      intro x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [mul_inv, ENNReal.ofReal_mul (by norm_num), Real.rpow_neg_one,
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [setLIntegral_congr_fun measurableSet_Ioi hrew,
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr two_ne_zero), htail,
      ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)]
  refine top_unique (hdiv ▸ ?_)
  exact (setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hbound)).trans
    (setLIntegral_le_lintegral _ _)

/-- In `eLpNorm` form, `(Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)` has infinite `L¹` closed-ball
maximal seminorm on `[HasBesicovitchCovering ℝ]` despite having `L¹` seminorm `1`. -/
theorem eLpNorm_one_closedBallMaximalFunction_indicator_Icc_zero_one_eq_top :
    eLpNorm (closedBallMaximalFunction volume ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)))
      1 volume = ∞ := by
  have hm : Measurable
      (closedBallMaximalFunction volume ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ))) :=
    measurable_closedBallMaximalFunction
      ((measurable_const.indicator measurableSet_Icc).eNorm.aemeasurable)
      fun x r _ ↦ measure_closedBall_lt_top.ne
  rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
  simpa only [eNorm_eq_self] using lintegral_closedBallMaximalFunction_indicator_Icc_zero_one_eq_top

/-- Active non-vacuity witness for the universal weak-type `(1, 1)` and strong-type `(2, 2)`
Besicovitch maximal inequalities on `ℝ`: the nontrivial function `f = 1_{[0, 1]}` satisfies
`∫⁻ x, ‖f x‖ₑ ∂volume = 1`, finite a.e. closed-ball maximal function, finite `L²` maximal integral,
and infinite `L¹` maximal integral. -/
theorem exists_besicovitch_closedBallMaximalFunction_witness :
    ∃ f : ℝ → ℝ,
      (∫⁻ x, ‖f x‖ₑ ∂volume = 1) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), closedBallMaximalFunction volume f x < ∞) ∧
      (∫⁻ x, closedBallMaximalFunction volume f x ^ (2 : ℝ) ∂volume < ∞) ∧
      (∫⁻ x, closedBallMaximalFunction volume f x ∂volume = ∞) := by
  let f : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator 1
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
  have hf_l1 : ∫⁻ x, ‖f x‖ₑ ∂volume = 1 := lintegral_enorm_indicator_Icc_zero_one
  have hf_l2 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume = 1 := by
    have hsq : (fun x : ℝ ↦ ‖f x‖ₑ ^ (2 : ℝ)) = fun x : ℝ ↦ ‖f x‖ₑ := by
      ext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · simp [f, hx]
      · simp [f, hx]
    rw [hsq, hf_l1]
  obtain ⟨N, hN⟩ := Besicovitch.exists_lintegral_rpow_closedBallMaximalFunction_le
    (X := ℝ) (G := ℝ)
  have h_rpow := hN (μ := volume) (fun _ _ _ ↦ measure_closedBall_lt_top.ne)
    hf_meas.aemeasurable one_lt_two
  refine ⟨f, hf_l1,
    Besicovitch.ae_closedBallMaximalFunction_lt_top volume f (by simp [hf_l1]), ?_,
    lintegral_closedBallMaximalFunction_indicator_Icc_zero_one_eq_top⟩
  refine h_rpow.trans_lt ?_
  rw [hf_l2, mul_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top N)

end MeasureTheory
