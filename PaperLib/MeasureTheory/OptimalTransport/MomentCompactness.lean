module

public import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Moment Balls, Wasserstein Compactness, and Empirical Perturbation Bounds

This module develops moment-ball compactness and empirical coupling bounds on
`TauCeti.WassersteinSpace`, building directly on `TauCeti.HasFiniteMoment`,
`TauCeti.WassersteinSpace`,
`TauCeti.WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le`,
`TauCeti.Probability.empiricalMeasureOfFintype`, and
`PaperLib.MeasureTheory.OptimalTransport.MomentConvergence`:

1. **Moment functional and Wasserstein moment balls**: `MeasureTheory.moment` and
   `MeasureTheory.wassersteinMomentBall`, with evaluation, nonnegativity, Dirac evaluation,
   extended-integral bridges, integrability, and monotonicity APIs.
2. **Weak lower semicontinuity and closedness**: weak lower semicontinuity of
   `μ ↦ ∫⁻ x, edist x₀ x ^ q ∂μ` on `ProbabilityMeasure` via
   `TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure`, implying
   `MeasureTheory.isClosed_wassersteinMomentBall` in `TauCeti.WassersteinSpace p₁ E` for
   `1 ≤ p₁` and `p₂ ≠ ∞`.
3. **Uniform higher-moment tail bounds**: Markov/Chebyshev power decay on `{x | R ≤ ‖x‖}` for
   `p₁ ≤ p₂ < ∞`, yielding both Bochner and extended `lintegral` tail estimates on
   `wassersteinMomentBall p₁ p₂ K`.
4. **Compactness of moment balls and sublevel sets**:
   `MeasureTheory.isCompact_wassersteinMomentBall` on proper normed spaces for `1 ≤ p₁ < p₂ < ∞`,
   sequential compactness, and compactness of `Icc ×ˢ wassersteinMomentBall` sublevel sets of
   lower semicontinuous functionals.
5. **Empirical $W_1$ coupling perturbation bounds**: quantitative `TauCeti.wassersteinEDist 1` and
   `.toReal` bounds between empirical measures `TauCeti.Probability.empiricalMeasureOfFintype` via
   `TauCeti.wassersteinEDist_map_le_eLpNorm`.
6. **Non-vacuity and sharpness witnesses on $\mathbb{R}$**: Dirac membership in
   `wassersteinMomentBall 2 3 K`, a non-member witness, and non-compactness of
   `wassersteinMomentBall (E := ℝ) 2 2 1` via `MeasureTheory.escapingSqrtProba`.

## Main declarations

- `MeasureTheory.moment`, `MeasureTheory.moment_def`, `MeasureTheory.moment_apply`,
  `MeasureTheory.moment_nonneg`, `MeasureTheory.moment_dirac`,
  `MeasureTheory.moment_zero_exponent`, `MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment`,
  `MeasureTheory.moment_eq_toReal_lintegral`, `MeasureTheory.moment_toReal_eq_toReal_lintegral`.
- `MeasureTheory.wassersteinMomentBall`, `MeasureTheory.wassersteinMomentBall_def`,
  `MeasureTheory.mem_wassersteinMomentBall_iff`,
  `MeasureTheory.hasFiniteMoment_of_mem_wassersteinMomentBall`,
  `MeasureTheory.moment_le_of_mem_wassersteinMomentBall`,
  `MeasureTheory.wassersteinMomentBall_mono_radius`,
  `MeasureTheory.wassersteinMomentBall_eq_empty_of_lt_zero`.
- `MeasureTheory.lowerSemicontinuous_lintegral_edist_rpow`,
  `MeasureTheory.isClosed_wassersteinMomentBall`.
- `MeasureTheory.norm_rpow_le_norm_rpow_div_rpow`,
  `MeasureTheory.setIntegral_norm_rpow_le_of_mem_wassersteinMomentBall`,
  `MeasureTheory.setLIntegral_edist_rpow_le_of_mem_wassersteinMomentBall`.
- `MeasureTheory.isCompact_wassersteinMomentBall`,
  `MeasureTheory.isSeqCompact_wassersteinMomentBall`,
  `MeasureTheory.isCompact_sublevel_Icc_prod_wassersteinMomentBall`.
- `MeasureTheory.wassersteinEDist_one_empiricalMeasureOfFintype_le`,
  `MeasureTheory.wassersteinEDist_one_empiricalMeasureOfFintype_toReal_le`,
  `MeasureTheory.wassersteinEDist_one_empiricalMeasureOfFintype_fin_le`,
  `MeasureTheory.wassersteinEDist_one_empiricalMeasureOfFintype_fin_toReal_le`,
  `MeasureTheory.wassersteinEDist_one_empiricalMeasureOfFintype_sub_le`,
  `MeasureTheory.wassersteinEDist_one_empiricalMeasureOfFintype_sub_toReal_le`.
- `MeasureTheory.dirac_zero_mem_wassersteinMomentBall`,
  `MeasureTheory.exists_mem_wassersteinMomentBall_two_three`,
  `MeasureTheory.exists_notMem_wassersteinMomentBall_two_three`,
  `MeasureTheory.not_isCompact_wassersteinMomentBall_two_two`.

## References

* Erhan Bayraktar, Hang Cheung, Ibrahim Ekren, Jinniao Qiu, Ho Man Tai, et al., *Viscosity
  Solutions of Fully second-order HJB Equations in the Wasserstein Space*, arXiv:2501.01612
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Moment functional and Wasserstein moment ball -/

section MomentBall

/-- The `p`-th absolute moment `∫ x, ‖x‖ ^ p ∂μ` of a measure `μ` on a normed additive
commutative group. -/
def moment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (p : ℝ) (μ : Measure E) : ℝ :=
  ∫ x, ‖x‖ ^ p ∂μ

/-- Definitional equation for `MeasureTheory.moment`. -/
theorem moment_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (p : ℝ)
    (μ : Measure E) : moment p μ = ∫ x, ‖x‖ ^ p ∂μ := by
  rw [moment]

@[simp, grind =]
theorem moment_apply {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (p : ℝ)
    (μ : Measure E) : moment p μ = ∫ x, ‖x‖ ^ p ∂μ := by
  rw [moment]

/-- Every absolute moment is nonnegative. -/
theorem moment_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (p : ℝ)
    (μ : Measure E) : 0 ≤ moment p μ := by
  rw [moment_def]
  exact integral_nonneg fun _ ↦ by positivity

/-- The `p`-th moment of a Dirac measure at `x` is `‖x‖ ^ p`. -/
@[grind =]
theorem moment_dirac {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (p : ℝ) (x : E) :
    moment p (Measure.dirac x) = ‖x‖ ^ p := by
  rw [moment_def, integral_dirac]

/-- The `0`-th moment of any probability measure equals `1`. -/
theorem moment_zero_exponent {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] : moment 0 μ = 1 := by
  rw [moment_def]
  simp

/-- If a finite measure `μ` on a normed space has finite `p`-moment, then `x ↦ ‖x‖ ^ q` is
Bochner integrable for every `0 ≤ q ≤ p.toReal`. -/
theorem integrable_norm_rpow_of_hasFiniteMoment {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {p : ℝ≥0∞} {q : ℝ} {μ : Measure E}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment p μ) (hq0 : 0 ≤ q)
    (hqp : q ≤ p.toReal) : Integrable (fun x : E ↦ ‖x‖ ^ q) μ := by
  simpa only [dist_zero_right] using integrable_dist_rpow_of_hasFiniteMoment hμ hq0 hqp (0 : E)

/-- For `0 ≤ p` and a finite measure `μ` with `TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ`,
`moment p μ` equals `(∫⁻ x, edist (0 : E) x ^ p ∂μ).toReal`. -/
theorem moment_eq_toReal_lintegral {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {p : ℝ} {μ : Measure E} [IsFiniteMeasure μ] (hp0 : 0 ≤ p)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ) :
    moment p μ = (∫⁻ x, edist (0 : E) x ^ p ∂μ).toReal := by
  rw [moment_def]
  simpa only [dist_zero_right] using
    integral_dist_rpow_eq_toReal_lintegral hμ hp0 (ENNReal.toReal_ofReal hp0).ge (0 : E)

/-- Under `TauCeti.HasFiniteMoment p μ`, `moment p.toReal μ` equals
`(∫⁻ x, edist (0 : E) x ^ p.toReal ∂μ).toReal`. -/
theorem moment_toReal_eq_toReal_lintegral {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {p : ℝ≥0∞} {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) :
    moment p.toReal μ = (∫⁻ x, edist (0 : E) x ^ p.toReal ∂μ).toReal := by
  rw [moment_def]
  simpa only [dist_zero_right] using
    integral_dist_rpow_eq_toReal_lintegral hμ ENNReal.toReal_nonneg le_rfl (0 : E)

/-- The `p₂`-moment ball of radius `K` inside `TauCeti.WassersteinSpace p₁ E`, consisting of all
laws in `TauCeti.WassersteinSpace p₁ E` having finite `p₂`-moment and `moment p₂.toReal μ ≤ K`. -/
def wassersteinMomentBall {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (p₁ p₂ : ℝ≥0∞) (K : ℝ) : Set (TauCeti.WassersteinSpace p₁ E) :=
  {μ | TauCeti.HasFiniteMoment p₂ ((μ : ProbabilityMeasure E) : Measure E) ∧
    moment p₂.toReal ((μ : ProbabilityMeasure E) : Measure E) ≤ K}

/-- Definitional equation for `MeasureTheory.wassersteinMomentBall`. -/
theorem wassersteinMomentBall_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (p₁ p₂ : ℝ≥0∞) (K : ℝ) :
    wassersteinMomentBall (E := E) p₁ p₂ K =
      {μ : TauCeti.WassersteinSpace p₁ E |
        TauCeti.HasFiniteMoment p₂ ((μ : ProbabilityMeasure E) : Measure E) ∧
          moment p₂.toReal ((μ : ProbabilityMeasure E) : Measure E) ≤ K} := by
  rw [wassersteinMomentBall]

@[simp, grind =]
theorem mem_wassersteinMomentBall_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {p₁ p₂ : ℝ≥0∞} {K : ℝ} {μ : TauCeti.WassersteinSpace p₁ E} :
    μ ∈ wassersteinMomentBall p₁ p₂ K ↔
      TauCeti.HasFiniteMoment p₂ ((μ : ProbabilityMeasure E) : Measure E) ∧
        moment p₂.toReal ((μ : ProbabilityMeasure E) : Measure E) ≤ K := by
  rw [wassersteinMomentBall_def]
  rfl

/-- Every law in `wassersteinMomentBall p₁ p₂ K` has finite `p₂`-moment. -/
theorem hasFiniteMoment_of_mem_wassersteinMomentBall {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {p₁ p₂ : ℝ≥0∞} {K : ℝ}
    {μ : TauCeti.WassersteinSpace p₁ E} (hμ : μ ∈ wassersteinMomentBall p₁ p₂ K) :
    TauCeti.HasFiniteMoment p₂ ((μ : ProbabilityMeasure E) : Measure E) :=
  (mem_wassersteinMomentBall_iff.1 hμ).1

/-- Every law in `wassersteinMomentBall p₁ p₂ K` satisfies `moment p₂.toReal μ ≤ K`. -/
theorem moment_le_of_mem_wassersteinMomentBall {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {p₁ p₂ : ℝ≥0∞} {K : ℝ}
    {μ : TauCeti.WassersteinSpace p₁ E} (hμ : μ ∈ wassersteinMomentBall p₁ p₂ K) :
    moment p₂.toReal ((μ : ProbabilityMeasure E) : Measure E) ≤ K :=
  (mem_wassersteinMomentBall_iff.1 hμ).2

/-- `MeasureTheory.wassersteinMomentBall` is monotone in the moment radius `K`. -/
theorem wassersteinMomentBall_mono_radius {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (p₁ p₂ : ℝ≥0∞) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    wassersteinMomentBall (E := E) p₁ p₂ K₁ ⊆ wassersteinMomentBall p₁ p₂ K₂ :=
  fun _ hμ ↦ mem_wassersteinMomentBall_iff.2
    ⟨hasFiniteMoment_of_mem_wassersteinMomentBall hμ,
      (moment_le_of_mem_wassersteinMomentBall hμ).trans hK⟩

/-- For negative radius `K < 0`, `MeasureTheory.wassersteinMomentBall` is empty. -/
theorem wassersteinMomentBall_eq_empty_of_lt_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (p₁ p₂ : ℝ≥0∞) {K : ℝ} (hK : K < 0) :
    wassersteinMomentBall (E := E) p₁ p₂ K = ∅ := by
  ext μ
  simp only [mem_wassersteinMomentBall_iff, mem_empty_iff_false, iff_false, not_and, not_le]
  intro _
  exact hK.trans_le (moment_nonneg _ _)

end MomentBall

/-! ### 2. Weak lower semicontinuity and closedness of moment balls -/

section LowerSemicontinuity

/-- For any basepoint `x₀ : X` and real exponent `q : ℝ`, the extended moment functional
`μ ↦ ∫⁻ x, edist x₀ x ^ q ∂μ` is weakly lower semicontinuous on `ProbabilityMeasure X`. -/
theorem lowerSemicontinuous_lintegral_edist_rpow {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (x₀ : X) (q : ℝ) :
    LowerSemicontinuous fun μ : ProbabilityMeasure X ↦
      ∫⁻ x, edist x₀ x ^ q ∂(μ : Measure X) :=
  TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure
    (ENNReal.continuous_rpow_const.comp (continuous_const.edist continuous_id)).lowerSemicontinuous

private theorem hasFiniteMoment_zero_of_isProbabilityMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    TauCeti.HasFiniteMoment 0 μ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  exact TauCeti.hasFiniteMoment_def.2 ⟨x₀, memLp_zero_iff.2
    ⟨measurable_edist_right.aestronglyMeasurable, measure_lt_top μ _⟩⟩

/-- For `1 ≤ p₁` and finite `p₂ ≠ ∞`, `MeasureTheory.wassersteinMomentBall p₁ p₂ K` is closed
in `TauCeti.WassersteinSpace p₁ E` for every radius `K : ℝ`. -/
theorem isClosed_wassersteinMomentBall {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E] {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] (hp₂ : p₂ ≠ ∞) (K : ℝ) :
    IsClosed (wassersteinMomentBall (E := E) p₁ p₂ K) := by
  rcases lt_or_ge K 0 with hK | hK
  · rw [wassersteinMomentBall_eq_empty_of_lt_zero p₁ p₂ hK]
    exact isClosed_empty
  rcases eq_or_ne p₂ 0 with rfl | hp₂0
  · by_cases hK1 : 1 ≤ K
    · have huniv : wassersteinMomentBall (E := E) p₁ 0 K = Set.univ := by
        ext μ
        simp only [mem_wassersteinMomentBall_iff, ENNReal.toReal_zero, moment_zero_exponent,
          mem_univ, iff_true]
        exact ⟨hasFiniteMoment_zero_of_isProbabilityMeasure _, hK1⟩
      rw [huniv]
      exact isClosed_univ
    · have hempty : wassersteinMomentBall (E := E) p₁ 0 K = ∅ := by
        ext μ
        simp only [mem_wassersteinMomentBall_iff, ENNReal.toReal_zero, moment_zero_exponent,
          mem_empty_iff_false, iff_false, not_and]
        intro _
        exact hK1
      rw [hempty]
      exact isClosed_empty
  have hpre : wassersteinMomentBall (E := E) p₁ p₂ K =
      (fun μ : TauCeti.WassersteinSpace p₁ E ↦
        ∫⁻ x, edist (0 : E) x ^ p₂.toReal ∂((μ : ProbabilityMeasure E) : Measure E)) ⁻¹'
        Set.Iic (ENNReal.ofReal K) := by
    ext μ
    rw [mem_wassersteinMomentBall_iff, Set.mem_preimage, Set.mem_Iic]
    constructor
    · rintro ⟨hfin, hmom⟩
      rw [moment_toReal_eq_toReal_lintegral hfin] at hmom
      have hne : ∫⁻ x, edist (0 : E) x ^ p₂.toReal
          ∂((μ : ProbabilityMeasure E) : Measure E) ≠ ∞ :=
        (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp₂0 hp₂ (0 : E) _).1 hfin
      calc ∫⁻ x, edist (0 : E) x ^ p₂.toReal ∂((μ : ProbabilityMeasure E) : Measure E)
          = ENNReal.ofReal (∫⁻ x, edist (0 : E) x ^ p₂.toReal
              ∂((μ : ProbabilityMeasure E) : Measure E)).toReal := (ENNReal.ofReal_toReal hne).symm
        _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal hmom
    · intro hle
      have hne : ∫⁻ x, edist (0 : E) x ^ p₂.toReal
          ∂((μ : ProbabilityMeasure E) : Measure E) ≠ ∞ :=
        (hle.trans_lt ENNReal.ofReal_lt_top).ne
      have hfin : TauCeti.HasFiniteMoment p₂ ((μ : ProbabilityMeasure E) : Measure E) :=
        (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp₂0 hp₂ (0 : E) _).2 hne
      refine ⟨hfin, ?_⟩
      rw [moment_toReal_eq_toReal_lintegral hfin]
      exact ENNReal.toReal_le_of_le_ofReal hK hle
  rw [hpre]
  exact ((lowerSemicontinuous_lintegral_edist_rpow (0 : E) p₂.toReal).comp
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure).isClosed_preimage (ENNReal.ofReal K)

end LowerSemicontinuity

/-! ### 3. Uniform higher-moment tail bounds -/

section TailBounds

/-- Pointwise Markov/Chebyshev power inequality: on `{x | R ≤ ‖x‖}` with `0 < R` and `q₁ ≤ q₂`,
`‖x‖ ^ q₁ ≤ ‖x‖ ^ q₂ / R ^ (q₂ - q₁)`. -/
theorem norm_rpow_le_norm_rpow_div_rpow {E : Type*} [NormedAddCommGroup E] {x : E} {R q₁ q₂ : ℝ}
    (hR : 0 < R) (hx : R ≤ ‖x‖) (hq : q₁ ≤ q₂) :
    ‖x‖ ^ q₁ ≤ ‖x‖ ^ q₂ / R ^ (q₂ - q₁) := by
  have hx0 : 0 < ‖x‖ := hR.trans_le hx
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hR _)]
  calc ‖x‖ ^ q₁ * R ^ (q₂ - q₁)
      ≤ ‖x‖ ^ q₁ * ‖x‖ ^ (q₂ - q₁) := by gcongr
    _ = ‖x‖ ^ (q₁ + (q₂ - q₁)) := (Real.rpow_add hx0 _ _).symm
    _ = ‖x‖ ^ q₂ := by rw [add_sub_cancel]

private theorem set_edist_ge_eq_norm_ge {E : Type*} [NormedAddCommGroup E] (R : ℝ≥0) :
    {x : E | (R : ℝ≥0∞) ≤ edist (0 : E) x} = {x : E | (R : ℝ) ≤ ‖x‖} := by
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, edist_dist, dist_comm, dist_zero_right,
    ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (norm_nonneg x)]

private theorem set_nndist_ge_eq_edist_ge {E : Type*} [NormedAddCommGroup E] (R : ℝ≥0) :
    {x : E | R ≤ nnDist (0 : E) x} = {x : E | (R : ℝ≥0∞) ≤ edist (0 : E) x} := by
  ext x
  simp [mem_ofPred_eq, eDist_nnDist]

/-- Uniform Bochner higher-moment tail bound on `MeasureTheory.wassersteinMomentBall`: for
`p₁ ≤ p₂ < ∞`, `0 < R`, and `μ ∈ wassersteinMomentBall p₁ p₂ K`, the tail integral of
`‖x‖ ^ p₁.toReal` over `{x | R ≤ ‖x‖}` is at most `K / R ^ (p₂.toReal - p₁.toReal)`. -/
theorem setIntegral_norm_rpow_le_of_mem_wassersteinMomentBall {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {p₁ p₂ : ℝ≥0∞}
    (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≠ ∞) {K R : ℝ} (hR : 0 < R)
    {μ : TauCeti.WassersteinSpace p₁ E} (hμ : μ ∈ wassersteinMomentBall p₁ p₂ K) :
    ∫ x in {x : E | R ≤ ‖x‖}, ‖x‖ ^ p₁.toReal ∂((μ : ProbabilityMeasure E) : Measure E) ≤
      K / R ^ (p₂.toReal - p₁.toReal) := by
  have hfin := hasFiniteMoment_of_mem_wassersteinMomentBall hμ
  have hmom := moment_le_of_mem_wassersteinMomentBall hμ
  have hq : p₁.toReal ≤ p₂.toReal := ENNReal.toReal_mono hp₂ hp₁₂
  have hint₁ : Integrable (fun x : E ↦ ‖x‖ ^ p₁.toReal)
      ((μ : ProbabilityMeasure E) : Measure E) :=
    integrable_norm_rpow_of_hasFiniteMoment hfin ENNReal.toReal_nonneg hq
  have hint₂ : Integrable (fun x : E ↦ ‖x‖ ^ p₂.toReal)
      ((μ : ProbabilityMeasure E) : Measure E) :=
    integrable_norm_rpow_of_hasFiniteMoment hfin ENNReal.toReal_nonneg le_rfl
  have hs : MeasurableSet {x : E | R ≤ ‖x‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hden : 0 < R ^ (p₂.toReal - p₁.toReal) := Real.rpow_pos_of_pos hR _
  calc ∫ x in {x : E | R ≤ ‖x‖}, ‖x‖ ^ p₁.toReal ∂((μ : ProbabilityMeasure E) : Measure E)
      ≤ ∫ x in {x : E | R ≤ ‖x‖}, ‖x‖ ^ p₂.toReal / R ^ (p₂.toReal - p₁.toReal)
          ∂((μ : ProbabilityMeasure E) : Measure E) :=
        setIntegral_mono_on hint₁.integrableOn (hint₂.div_const _).integrableOn hs fun x hx ↦
          norm_rpow_le_norm_rpow_div_rpow hR hx hq
    _ = (∫ x in {x : E | R ≤ ‖x‖}, ‖x‖ ^ p₂.toReal
          ∂((μ : ProbabilityMeasure E) : Measure E)) / R ^ (p₂.toReal - p₁.toReal) :=
        integral_div _ _
    _ ≤ (∫ x, ‖x‖ ^ p₂.toReal ∂((μ : ProbabilityMeasure E) : Measure E)) /
          R ^ (p₂.toReal - p₁.toReal) :=
        div_le_div_of_nonneg_right
          (setIntegral_le_integral hint₂ (ae_of_all _ fun _ ↦ by positivity)) hden.le
    _ ≤ K / R ^ (p₂.toReal - p₁.toReal) := by
        rw [← moment_def]
        exact div_le_div_of_nonneg_right hmom hden.le

/-- Extended-valued higher-moment tail bound on `MeasureTheory.wassersteinMomentBall`: for
`p₁ ≤ p₂ < ∞`, `0 < R`, and `μ ∈ wassersteinMomentBall p₁ p₂ K`, the extended tail integral
`∫⁻ x in {x | (R : ℝ≥0∞) ≤ edist 0 x}, edist 0 x ^ p₁.toReal ∂μ` is at most
`ENNReal.ofReal (K / (R : ℝ) ^ (p₂.toReal - p₁.toReal))`. -/
theorem setLIntegral_edist_rpow_le_of_mem_wassersteinMomentBall {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {p₁ p₂ : ℝ≥0∞}
    (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≠ ∞) {K : ℝ} {R : ℝ≥0} (hR : 0 < R)
    {μ : TauCeti.WassersteinSpace p₁ E} (hμ : μ ∈ wassersteinMomentBall p₁ p₂ K) :
    ∫⁻ x in {x : E | (R : ℝ≥0∞) ≤ edist (0 : E) x}, edist (0 : E) x ^ p₁.toReal
      ∂((μ : ProbabilityMeasure E) : Measure E) ≤
      ENNReal.ofReal (K / (R : ℝ) ^ (p₂.toReal - p₁.toReal)) := by
  have hboch := setIntegral_norm_rpow_le_of_mem_wassersteinMomentBall hp₁₂ hp₂
    (show (0 : ℝ) < (R : ℝ) by exact_mod_cast hR) hμ
  have hfin := hasFiniteMoment_of_mem_wassersteinMomentBall hμ
  have hq : p₁.toReal ≤ p₂.toReal := ENNReal.toReal_mono hp₂ hp₁₂
  have hint₁ : Integrable (fun x : E ↦ ‖x‖ ^ p₁.toReal)
      ((μ : ProbabilityMeasure E) : Measure E) :=
    integrable_norm_rpow_of_hasFiniteMoment hfin ENNReal.toReal_nonneg hq
  have hne : ∫⁻ x in {x : E | (R : ℝ≥0∞) ≤ edist (0 : E) x}, edist (0 : E) x ^ p₁.toReal
      ∂((μ : ProbabilityMeasure E) : Measure E) ≠ ∞ := by
    refine ne_top_of_le_ne_top hint₁.hasFiniteIntegral.ne ?_
    refine (setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr fun x ↦ ?_)
    rw [Real.eNorm_eq_ofReal (by positivity), edist_dist, dist_comm, dist_zero_right,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg]
  have hset := setIntegral_dist_rpow_eq_toReal_setLIntegral (X := E) (x₀ := (0 : E))
    (s := {x : E | (R : ℝ) ≤ ‖x‖}) ENNReal.toReal_nonneg
    (by simpa only [set_edist_ge_eq_norm_ge] using hne)
  simp only [dist_zero_right] at hset
  rw [← set_edist_ge_eq_norm_ge R] at hboch hset
  rw [hset] at hboch
  calc ∫⁻ x in {x : E | (R : ℝ≥0∞) ≤ edist (0 : E) x}, edist (0 : E) x ^ p₁.toReal
        ∂((μ : ProbabilityMeasure E) : Measure E)
      = ENNReal.ofReal (∫⁻ x in {x : E | (R : ℝ≥0∞) ≤ edist (0 : E) x},
          edist (0 : E) x ^ p₁.toReal ∂((μ : ProbabilityMeasure E) : Measure E)).toReal :=
        (ENNReal.ofReal_toReal hne).symm
    _ ≤ ENNReal.ofReal (K / (R : ℝ) ^ (p₂.toReal - p₁.toReal)) :=
        ENNReal.ofReal_le_ofReal hboch

end TailBounds

/-! ### 4. Compactness of Wasserstein moment balls and sublevel sets -/

section MomentBallCompactness

/-- **Compactness of higher-moment balls in Wasserstein space.** On a proper normed space, for
exponents `1 ≤ p₁ < p₂ < ∞`, `MeasureTheory.wassersteinMomentBall p₁ p₂ K` is compact in
`TauCeti.WassersteinSpace p₁ E` for every `K : ℝ`. -/
theorem isCompact_wassersteinMomentBall {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [ProperSpace E] {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] (hp₁₂ : p₁ < p₂)
    (hp₂ : p₂ ≠ ∞) (K : ℝ) :
    IsCompact (wassersteinMomentBall (E := E) p₁ p₂ K) := by
  have hclosed : IsClosed (wassersteinMomentBall (E := E) p₁ p₂ K) :=
    isClosed_wassersteinMomentBall hp₂ K
  rw [← hclosed.closure_eq]
  refine (TauCeti.WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le
    hp₁₂.ne_top (0 : E)).2 fun ε hε ↦ ?_
  rcases lt_or_ge K 0 with hK | hK
  · refine ⟨1, fun μ hμ ↦ ?_⟩
    rw [wassersteinMomentBall_eq_empty_of_lt_zero p₁ p₂ hK] at hμ
    exact False.elim hμ
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact ⟨1, fun _ _ ↦ le_top⟩
  have hδ : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  have hdiff : 0 < p₂.toReal - p₁.toReal :=
    sub_pos.2 (ENNReal.toReal_strict_mono hp₂ hp₁₂)
  have hlim : Tendsto (fun R : ℝ ↦ K / R ^ (p₂.toReal - p₁.toReal)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hdiff)
  obtain ⟨R₀, hR₀⟩ := (hlim.eventually (ge_mem_nhds hδ)).exists_forall_of_atTop
  let R : ℝ≥0 := ⟨max R₀ 1, le_trans zero_le_one (le_max_right R₀ 1)⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_ge : R₀ ≤ (R : ℝ) := le_max_left R₀ 1
  refine ⟨R, fun μ hμ ↦ ?_⟩
  rw [set_nndist_ge_eq_edist_ge]
  calc ∫⁻ x in {x : E | (R : ℝ≥0∞) ≤ edist (0 : E) x}, edist (0 : E) x ^ p₁.toReal
        ∂((μ : ProbabilityMeasure E) : Measure E)
      ≤ ENNReal.ofReal (K / (R : ℝ) ^ (p₂.toReal - p₁.toReal)) :=
        setLIntegral_edist_rpow_le_of_mem_wassersteinMomentBall hp₁₂.le hp₂ hR_pos hμ
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (hR₀ (R : ℝ) hR_ge)
    _ = ε := ENNReal.ofReal_toReal hε_top

/-- Sequential compactness of `MeasureTheory.wassersteinMomentBall p₁ p₂ K` on a proper normed
space for `1 ≤ p₁ < p₂ < ∞`. -/
theorem isSeqCompact_wassersteinMomentBall {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [ProperSpace E] {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] (hp₁₂ : p₁ < p₂)
    (hp₂ : p₂ ≠ ∞) (K : ℝ) :
    IsSeqCompact (wassersteinMomentBall (E := E) p₁ p₂ K) :=
  (isCompact_wassersteinMomentBall hp₁₂ hp₂ K).isSeqCompact

/-- Compactness of sublevel sets `{z ∈ Icc a b ×ˢ wassersteinMomentBall p₁ p₂ K | f z ≤ c}`
for any lower semicontinuous functional `f : ℝ × TauCeti.WassersteinSpace p₁ E → ℝ`. -/
theorem isCompact_sublevel_Icc_prod_wassersteinMomentBall {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E] {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)]
    (hp₁₂ : p₁ < p₂) (hp₂ : p₂ ≠ ∞) (a b K c : ℝ)
    {f : ℝ × TauCeti.WassersteinSpace p₁ E → ℝ} (hf : LowerSemicontinuous f) :
    IsCompact {z : ℝ × TauCeti.WassersteinSpace p₁ E |
      z.1 ∈ Set.Icc a b ∧ z.2 ∈ wassersteinMomentBall p₁ p₂ K ∧ f z ≤ c} := by
  have hprod : IsCompact (Set.Icc a b ×ˢ wassersteinMomentBall (E := E) p₁ p₂ K) :=
    isCompact_Icc.prod (isCompact_wassersteinMomentBall hp₁₂ hp₂ K)
  have heq : {z : ℝ × TauCeti.WassersteinSpace p₁ E |
      z.1 ∈ Set.Icc a b ∧ z.2 ∈ wassersteinMomentBall p₁ p₂ K ∧ f z ≤ c} =
      (Set.Icc a b ×ˢ wassersteinMomentBall (E := E) p₁ p₂ K) ∩ f ⁻¹' Set.Iic c := by
    ext z
    simp [Set.mem_prod, Set.mem_preimage, Set.mem_Iic, and_assoc]
  rw [heq]
  exact hprod.inter_right (hf.isClosed_preimage c)

end MomentBallCompactness

/-! ### 5. Empirical $W_1$ coupling perturbation bounds -/

section EmpiricalPerturbation

/-- **Empirical $W_1$ coupling perturbation bound.** For any nonempty finite family `x, z : ι → E`,
the `1`-Wasserstein extended distance between their empirical probability measures is at most
`ENNReal.ofReal ((∑ j, ‖x j - z j‖) / Fintype.card ι)`. -/
theorem wassersteinEDist_one_empiricalMeasureOfFintype_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [Nonempty ι] (x z : ι → E) :
    TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
      (TauCeti.Probability.empiricalMeasureOfFintype z : Measure E) ≤
      ENNReal.ofReal ((∑ j, ‖x j - z j‖) / Fintype.card ι) := by
  let _ : MeasurableSpace ι := ⊤
  have hms : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let ρ : Measure ι := ProbabilityTheory.uniformOn (Set.univ : Set ι)
  let π : Measure (ι × ι) := TauCeti.graphPlan id ρ
  have hx_eq : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) = ρ.map x :=
    TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn x
  have hz_eq : (TauCeti.Probability.empiricalMeasureOfFintype z : Measure E) = ρ.map z :=
    TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn z
  have hπ : TauCeti.IsCoupling π ρ ρ := TauCeti.isCoupling_graphPlan_id ρ
  have hx_meas : AEStronglyMeasurable x ρ :=
    (stronglyMeasurable_iff_measurable_separable.2
      ⟨measurable_of_countable x, (Set.finite_range x).countable.isSeparable⟩).aestronglyMeasurable
  have hz_meas : AEStronglyMeasurable z ρ :=
    (stronglyMeasurable_iff_measurable_separable.2
      ⟨measurable_of_countable z, (Set.finite_range z).countable.isSeparable⟩).aestronglyMeasurable
  have hd_meas : AEStronglyMeasurable (fun q : ι × ι ↦ edist (x q.1) (z q.2)) π :=
    (measurable_of_countable (fun q : ι × ι ↦ edist (x q.1) (z q.2))).aestronglyMeasurable
  rw [hx_eq, hz_eq]
  refine (TauCeti.wassersteinEDist_map_le_eLpNorm hπ hx_meas hz_meas).trans_eq ?_
  rw [eLpNorm_one_eq_lintegral_eNorm hd_meas]
  simp only [eNorm_eq_self]
  dsimp only [π]
  rw [TauCeti.graphPlan_def, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  dsimp only [id_eq]
  have hlin : ∫⁻ j : ι, edist (x j) (z j) ∂ρ =
      ((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : ι, edist (x j) (z j) := by
    have heq := TauCeti.Probability.lintegral_empiricalMeasureOfFintype (x := id)
      (f := fun j : ι ↦ edist (x j) (z j)) (measurable_of_countable _)
    rwa [TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn, Measure.map_id] at heq
  rw [hlin, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ norm_nonneg _)]
  simp only [edist_dist, dist_eq_norm]

/-- Real-valued empirical $W_1$ coupling perturbation bound. -/
theorem wassersteinEDist_one_empiricalMeasureOfFintype_toReal_le {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    [Nonempty ι] (x z : ι → E) :
    (TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
      (TauCeti.Probability.empiricalMeasureOfFintype z : Measure E)).toReal ≤
      (∑ j, ‖x j - z j‖) / Fintype.card ι :=
  ENNReal.toReal_le_of_le_ofReal (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Nat.cast_nonneg _)) (wassersteinEDist_one_empiricalMeasureOfFintype_le x z)

/-- `Fin n` specialization of `MeasureTheory.wassersteinEDist_one_empiricalMeasureOfFintype_le`. -/
theorem wassersteinEDist_one_empiricalMeasureOfFintype_fin_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (n : ℕ) [NeZero n] (x z : Fin n → E) :
    TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
      (TauCeti.Probability.empiricalMeasureOfFintype z : Measure E) ≤
      ENNReal.ofReal ((∑ j, ‖x j - z j‖) / n) := by
  simpa only [Fintype.card_fin] using wassersteinEDist_one_empiricalMeasureOfFintype_le x z

/-- Real-valued `Fin n` specialization of
`MeasureTheory.wassersteinEDist_one_empiricalMeasureOfFintype_toReal_le`. -/
theorem wassersteinEDist_one_empiricalMeasureOfFintype_fin_toReal_le {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) [NeZero n]
    (x z : Fin n → E) :
    (TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
      (TauCeti.Probability.empiricalMeasureOfFintype z : Measure E)).toReal ≤
      (∑ j, ‖x j - z j‖) / n := by
  simpa only [Fintype.card_fin] using wassersteinEDist_one_empiricalMeasureOfFintype_toReal_le x z

/-- Empirical $W_1$ perturbation bound for shifted sample points `fun j ↦ x j - y j`. -/
theorem wassersteinEDist_one_empiricalMeasureOfFintype_sub_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → E) :
    TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ x j - y j) : Measure E) ≤
      ENNReal.ofReal ((∑ j, ‖y j‖) / Fintype.card ι) := by
  simpa only [sub_sub_cancel] using
    wassersteinEDist_one_empiricalMeasureOfFintype_le x (fun j ↦ x j - y j)

/-- Real-valued empirical $W_1$ perturbation bound for shifted sample points `fun j ↦ x j - y j`. -/
theorem wassersteinEDist_one_empiricalMeasureOfFintype_sub_toReal_le {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    [Nonempty ι] (x y : ι → E) :
    (TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ x j - y j) : Measure E)).toReal ≤
      (∑ j, ‖y j‖) / Fintype.card ι := by
  simpa only [sub_sub_cancel] using
    wassersteinEDist_one_empiricalMeasureOfFintype_toReal_le x (fun j ↦ x j - y j)

end EmpiricalPerturbation

/-! ### 6. Non-vacuity and sharpness witnesses on $\mathbb{R}$ -/

section Witnesses

/-- On any Borel normed space, the Dirac measure at `0` belongs to `wassersteinMomentBall p₁ p₂ K`
whenever `0 < p₂ < ∞` and `0 ≤ K`. -/
theorem dirac_zero_mem_wassersteinMomentBall {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {p₁ p₂ : ℝ≥0∞} (hp₂0 : p₂ ≠ 0) (hp₂ : p₂ ≠ ∞) {K : ℝ} (hK : 0 ≤ K) :
    TauCeti.WassersteinSpace.mk (diracProba (0 : E))
      (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
        TauCeti.hasFiniteMoment_dirac p₁ (0 : E)) ∈
      wassersteinMomentBall p₁ p₂ K := by
  have hmom2 : TauCeti.HasFiniteMoment p₂
      ((TauCeti.WassersteinSpace.mk (diracProba (0 : E))
        (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
          TauCeti.hasFiniteMoment_dirac p₁ (0 : E)) : ProbabilityMeasure E) : Measure E) := by
    rw [TauCeti.WassersteinSpace.coe_mk]
    simpa only [diracProba, ProbabilityMeasure.coe_mk] using
      TauCeti.hasFiniteMoment_dirac p₂ (0 : E)
  refine mem_wassersteinMomentBall_iff.2 ⟨hmom2, ?_⟩
  rw [TauCeti.WassersteinSpace.coe_mk]
  have hdir : ((diracProba (0 : E) : ProbabilityMeasure E) : Measure E) = Measure.dirac 0 := rfl
  rw [hdir, moment_dirac, norm_zero, Real.zero_rpow (ENNReal.toReal_pos hp₂0 hp₂).ne']
  exact hK

/-- Non-vacuity witness on `ℝ`: `wassersteinMomentBall 2 3 K` is nonempty for every `K ≥ 0`. -/
theorem exists_mem_wassersteinMomentBall_two_three {K : ℝ} (hK : 0 ≤ K) :
    ∃ μ : TauCeti.WassersteinSpace 2 ℝ, μ ∈ wassersteinMomentBall 2 3 K :=
  ⟨_, dirac_zero_mem_wassersteinMomentBall (by positivity) ENNReal.ofNat_ne_top hK⟩

/-- Negative non-tautology witness on `ℝ`: `diracProba 2` lies outside
`wassersteinMomentBall 2 3 1`. -/
theorem exists_notMem_wassersteinMomentBall_two_three :
    ∃ μ : TauCeti.WassersteinSpace 2 ℝ, μ ∉ wassersteinMomentBall 2 3 1 := by
  let μ : TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mk (diracProba (2 : ℝ))
      (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
        TauCeti.hasFiniteMoment_dirac 2 (2 : ℝ))
  refine ⟨μ, fun hμ ↦ ?_⟩
  have hle := moment_le_of_mem_wassersteinMomentBall hμ
  have hdir : ((μ : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac 2 := by
    rw [TauCeti.WassersteinSpace.coe_mk]
    rfl
  rw [hdir, moment_dirac] at hle
  norm_num at hle

private theorem one_sub_inv_nat_add_inv_nat (n : ℕ) :
    (1 - ((n : ℝ≥0∞) + 1)⁻¹) + ((n : ℝ≥0∞) + 1)⁻¹ = 1 :=
  tsub_add_cancel_of_le (ENNReal.inv_le_one.2 le_add_self)

private theorem toReal_inv_nat_add_one (n : ℕ) :
    ((n : ℝ≥0∞) + 1)⁻¹.toReal = ((n : ℝ) + 1)⁻¹ := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast,
    ENNReal.toReal_one]

/-- **Sharpness witness on `ℝ`.** The `2`-moment ball `wassersteinMomentBall (E := ℝ) 2 2 1` is
not compact in `TauCeti.WassersteinSpace 2 ℝ`, showing that the strict exponent gap `p₁ < p₂` in
`MeasureTheory.isCompact_wassersteinMomentBall` cannot be relaxed to `p₁ = p₂`. -/
theorem not_isCompact_wassersteinMomentBall_two_two :
    ¬ IsCompact (wassersteinMomentBall (E := ℝ) 2 2 1) := by
  have hmom (n : ℕ) : TauCeti.HasFiniteMoment 2
      ((escapingSqrtProba n : ProbabilityMeasure ℝ) : Measure ℝ) := by
    rw [escapingSqrtProba_toMeasure]
    have ha : (1 - ((n : ℝ≥0∞) + 1)⁻¹) ≠ ∞ :=
      (ENNReal.add_ne_top.1 (one_sub_inv_nat_add_inv_nat n ▸ ENNReal.one_ne_top)).1
    have hb : ((n : ℝ≥0∞) + 1)⁻¹ ≠ ∞ :=
      (ENNReal.add_ne_top.1 (one_sub_inv_nat_add_inv_nat n ▸ ENNReal.one_ne_top)).2
    let _ : IsFiniteMeasure (((n : ℝ≥0∞) + 1)⁻¹ • Measure.dirac (Real.sqrt ((n : ℝ) + 1))) :=
      Measure.smul_finite _ hb
    exact ((TauCeti.hasFiniteMoment_dirac 2 (0 : ℝ)).smul_measure ha).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 (Real.sqrt ((n : ℝ) + 1))).smul_measure hb)
  let μs : ℕ → TauCeti.WassersteinSpace 2 ℝ :=
    fun n ↦ TauCeti.WassersteinSpace.mk (escapingSqrtProba n) (hmom n)
  let δ₀ : TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mk (diracProba (0 : ℝ))
      (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
        TauCeti.hasFiniteMoment_dirac 2 (0 : ℝ))
  have hmem (n : ℕ) : μs n ∈ wassersteinMomentBall (E := ℝ) 2 2 1 := by
    refine mem_wassersteinMomentBall_iff.2 ⟨?_, ?_⟩
    · rw [TauCeti.WassersteinSpace.coe_mk]
      exact hmom n
    · rw [moment_def, TauCeti.WassersteinSpace.coe_mk, escapingSqrtProba_toMeasure]
      have ha : (1 - ((n : ℝ≥0∞) + 1)⁻¹) ≠ ∞ :=
        (ENNReal.add_ne_top.1 (one_sub_inv_nat_add_inv_nat n ▸ ENNReal.one_ne_top)).1
      have hb : ((n : ℝ≥0∞) + 1)⁻¹ ≠ ∞ :=
        (ENNReal.add_ne_top.1 (one_sub_inv_nat_add_inv_nat n ▸ ENNReal.one_ne_top)).2
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ha)
        ((integrable_dirac (by simp)).smul_measure hb), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_zero, abs_of_nonneg
        (Real.sqrt_nonneg _), Real.rpow_two, zero_pow two_ne_zero, mul_zero, zero_add,
        toReal_inv_nat_add_one, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]
      rw [inv_mul_cancel₀ (by positivity)]
  have hweak : Tendsto (fun n ↦ (μs n : ProbabilityMeasure ℝ)) atTop (𝓝 (diracProba 0)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have hint (n : ℕ) :
        ∫ x, g x ∂((μs n : ProbabilityMeasure ℝ) : Measure ℝ) =
          (1 - ((n : ℝ) + 1)⁻¹) * g 0 + ((n : ℝ) + 1)⁻¹ * g (Real.sqrt ((n : ℝ) + 1)) := by
      rw [TauCeti.WassersteinSpace.coe_mk, escapingSqrtProba_toMeasure]
      have ha : (1 - ((n : ℝ≥0∞) + 1)⁻¹) ≠ ∞ :=
        (ENNReal.add_ne_top.1 (one_sub_inv_nat_add_inv_nat n ▸ ENNReal.one_ne_top)).1
      have hb : ((n : ℝ≥0∞) + 1)⁻¹ ≠ ∞ :=
        (ENNReal.add_ne_top.1 (one_sub_inv_nat_add_inv_nat n ▸ ENNReal.one_ne_top)).2
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ha)
        ((integrable_dirac (by simp)).smul_measure hb), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.2 le_add_self) ENNReal.one_ne_top,
        ENNReal.toReal_one, toReal_inv_nat_add_one]
    simp_rw [hint]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        tendsto_const_nhds)
    have h1_lim : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 1)⁻¹) * g 0) atTop (𝓝 (g 0)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const (g 0)
    have h2_lim :
        Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * g (Real.sqrt ((n : ℝ) + 1))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hinv.abs.mul_const ‖g‖)
      rw [norm_mul, Real.norm_eq_abs, abs_inv]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (by positivity)
    have hdir : ∫ x, g x ∂((diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) = g 0 := by
      simp [diracProba]
    simpa [hdir] using h1_lim.add h2_lim
  intro hcomp
  obtain ⟨ν, -, φ, hφ, hφ_lim⟩ := hcomp.isSeqCompact hmem
  have hν_prob : (ν : ProbabilityMeasure ℝ) = diracProba 0 :=
    tendsto_nhds_unique ((TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto
      ν).comp hφ_lim) (hweak.comp hφ.tendsto_atTop)
  have hν_eq : ν = δ₀ := by
    apply TauCeti.WassersteinSpace.ext
    rw [hν_prob, TauCeti.WassersteinSpace.coe_mk]
  rw [hν_eq, tendsto_iff_dist_tendsto_zero] at hφ_lim
  have hdist (n : ℕ) : dist (μs n) δ₀ = 1 := by
    have hdir : ((δ₀ : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac 0 := by
      rw [show (δ₀ : ProbabilityMeasure ℝ) = diracProba 0 from TauCeti.WassersteinSpace.coe_mk _ _]
      rfl
    rw [TauCeti.WassersteinSpace.dist_def, hdir, TauCeti.WassersteinSpace.coe_mk,
      TauCeti.wassersteinEDist_dirac_right measurable_edist]
    have hpow : eLpNorm (fun x : ℝ ↦ edist x 0) 2
        ((escapingSqrtProba n : ProbabilityMeasure ℝ) : Measure ℝ) ^ (2 : ℝ) = 1 := by
      have hr := TauCeti.eLpNorm_rpow_eq_lintegral (μ := ((escapingSqrtProba n :
        ProbabilityMeasure ℝ) : Measure ℝ)) (f := fun x : ℝ ↦ edist x 0)
        two_ne_zero ENNReal.ofNat_ne_top (measurable_id.edist measurable_const).aemeasurable
      simp only [ENNReal.toReal_ofNat] at hr
      have hmom_val : moment (2 : ℝ) ((escapingSqrtProba n : ProbabilityMeasure ℝ) : Measure ℝ) =
          1 := by
        rw [moment_def, escapingSqrtProba_toMeasure]
        have ha : (1 - ((n : ℝ≥0∞) + 1)⁻¹) ≠ ∞ :=
          (ENNReal.add_ne_top.1 (one_sub_inv_nat_add_inv_nat n ▸ ENNReal.one_ne_top)).1
        have hb : ((n : ℝ≥0∞) + 1)⁻¹ ≠ ∞ :=
          (ENNReal.add_ne_top.1 (one_sub_inv_nat_add_inv_nat n ▸ ENNReal.one_ne_top)).2
        rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ha)
          ((integrable_dirac (by simp)).smul_measure hb), integral_smul_measure,
          integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
        simp only [Real.norm_eq_abs, abs_zero, abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
          zero_pow two_ne_zero, mul_zero, zero_add, toReal_inv_nat_add_one,
          Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]
        rw [inv_mul_cancel₀ (by positivity)]
      rw [hr]
      have hcongr : ∫⁻ a : ℝ, edist a 0 ^ (2 : ℝ)
          ∂((escapingSqrtProba n : ProbabilityMeasure ℝ) : Measure ℝ) =
          ∫⁻ a : ℝ, edist (0 : ℝ) a ^ (2 : ℝ)
            ∂((escapingSqrtProba n : ProbabilityMeasure ℝ) : Measure ℝ) :=
        lintegral_congr fun a ↦ by rw [edist_comm]
      rw [hcongr, ← ENNReal.ofReal_one, ← hmom_val,
        moment_eq_toReal_lintegral zero_le_two (by simpa using hmom n),
        ENNReal.ofReal_toReal]
      exact (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
        ENNReal.ofNat_ne_top 0 _).1 (hmom n)
    have h1 : eLpNorm (fun x : ℝ ↦ edist x 0) 2
        ((escapingSqrtProba n : ProbabilityMeasure ℝ) : Measure ℝ) = 1 := by
      have := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)⁻¹) hpow
      simpa only [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one, ENNReal.one_rpow] using this
    rw [h1, ENNReal.toReal_one]
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds
    (hφ_lim.congr fun n ↦ hdist (φ n))
  norm_num at h10

end Witnesses

end MeasureTheory
