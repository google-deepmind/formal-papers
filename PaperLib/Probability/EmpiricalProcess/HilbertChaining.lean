module

public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Probability.EmpiricalProcess.HilbertCovariance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.McDiarmid.Basic

/-!
# Hilbert-Space Dudley Metric Entropy Chaining and Witnesses

Dudley shifted metric entropy integrand `ProbabilityTheory.shiftedMetricEntropyIntegrand` and
integral `ProbabilityTheory.metricEntropyIntegral`, rescaling and comparison to
`ProbabilityTheory.dudleyEntropyIntegral`, deterministic dyadic Rademacher chaining in real inner
product spaces, global and local ball uniform Hilbert-space empirical process chaining bounds,
$O_P(n^{-1/2})$ uniform tightness, and nontrivial positive and negative metric-entropy witnesses.

## Main declarations

- `ProbabilityTheory.shiftedMetricEntropyIntegrand`,
  `ProbabilityTheory.shiftedMetricEntropyIntegrand_def`,
  `ProbabilityTheory.shiftedMetricEntropyIntegrand_nonneg`,
  `ProbabilityTheory.metricEntropyIntegral`, `ProbabilityTheory.metricEntropyIntegral_def`,
  `ProbabilityTheory.metricEntropyIntegral_empty`,
  `ProbabilityTheory.metricEntropyIntegral_singleton`,
  `ProbabilityTheory.metricEntropyIntegral_of_nonpos`,
  `ProbabilityTheory.metricEntropyIntegral_nonneg`,
  `ProbabilityTheory.metricEntropyIntegral_mono_right`,
  `ProbabilityTheory.metricEntropyIntegral_eq_intervalIntegral`,
  `ProbabilityTheory.metricEntropyIntegral_image_isometry`,
  `ProbabilityTheory.aestronglyMeasurable_shiftedMetricEntropyIntegrand_Ioc`,
  `ProbabilityTheory.integrableOn_shiftedMetricEntropyIntegrand_mul_left_iff`,
  `ProbabilityTheory.metricEntropyIntegral_eq_mul_integral_rescale`,
  `ProbabilityTheory.integrableOn_metricEntropyIntegrand_of_one`,
  `ProbabilityTheory.dudleyEntropyIntegral_le_metricEntropyIntegral`,
  `ProbabilityTheory.metricEntropyIntegral_le_max_add_dudleyEntropyIntegral`.
- `ProbabilityTheory.expect_sup'_norm_rademacher_lipschitz_le_metricEntropyIntegral`,
  `ProbabilityTheory.integrable_iSup_norm_hilbertEmpiricalProcess`,
  `ProbabilityTheory.integral_iSup_norm_hilbertEmpiricalIncrement_le`,
  `ProbabilityTheory.integral_iSup_norm_hilbertEmpiricalProcess_le`,
  `ProbabilityTheory.integral_iSup_norm_hilbertEmpiricalIncrement_ball_le`,
  `ProbabilityTheory.isTightFamily_sqrt_mul_iSup_norm_hilbertEmpiricalProcess`.
- `ProbabilityTheory.coveringNumber_nat_univ_eq_top`,
  `ProbabilityTheory.exists_nontrivial_hilbertChaining_witness`.

## References

* Satarupa Bhattacharjee, Bing Li, Lingzhou Xue, *Nonlinear global Fréchet regression for random
  objects via weak conditional expectation*, arXiv:2310.07817 (2023) (source licensed under CC0
  1.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Shifted Dudley Metric Entropy Integral -/

section MetricEntropyIntegral
variable {T T' : Type*} [PseudoMetricSpace T] [PseudoMetricSpace T']

/-- Shifted Dudley metric entropy integrand
$\sqrt{1 + \log N(\varepsilon, S, d)}$. -/
def shiftedMetricEntropyIntegrand (S : Set T) (ε : ℝ) : ℝ :=
  √(1 + Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))

/-- Definitional expansion of `shiftedMetricEntropyIntegrand`. -/
theorem shiftedMetricEntropyIntegrand_def (S : Set T) (ε : ℝ) :
    shiftedMetricEntropyIntegrand S ε =
      √(1 + Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)) := by
  rw [shiftedMetricEntropyIntegrand]

/-- `shiftedMetricEntropyIntegrand S ε` is unconditionally nonnegative. -/
theorem shiftedMetricEntropyIntegrand_nonneg (S : Set T) (ε : ℝ) :
    0 ≤ shiftedMetricEntropyIntegrand S ε :=
  Real.sqrt_nonneg _

/-- The shifted Dudley metric entropy integral
$\int_{(0, D]} \sqrt{1 + \log N(\varepsilon, S, d)}\,\mathrm{d}\varepsilon$. -/
def metricEntropyIntegral (D : ℝ) (S : Set T) : ℝ :=
  ∫ ε in Set.Ioc 0 D, shiftedMetricEntropyIntegrand S ε

/-- Definitional expansion of `metricEntropyIntegral`. -/
theorem metricEntropyIntegral_def (D : ℝ) (S : Set T) :
    metricEntropyIntegral D S = ∫ ε in Set.Ioc 0 D, shiftedMetricEntropyIntegrand S ε := by
  rw [metricEntropyIntegral]

/-- `metricEntropyIntegral D ∅ = max D 0`. -/
@[simp, grind =] theorem metricEntropyIntegral_empty (D : ℝ) :
    metricEntropyIntegral D (∅ : Set T) = max D 0 := by
  rw [metricEntropyIntegral_def]
  simp only [shiftedMetricEntropyIntegrand_def, Metric.coveringNumber_empty, ENat.toNat_zero,
    Nat.cast_zero, Real.log_zero, add_zero, Real.sqrt_one, setIntegral_const, smul_eq_mul,
    mul_one, Real.volume_real_Ioc, sub_zero]

/-- `metricEntropyIntegral D {x} = max D 0`. -/
@[simp, grind =] theorem metricEntropyIntegral_singleton (D : ℝ) (x : T) :
    metricEntropyIntegral D ({x} : Set T) = max D 0 := by
  rw [metricEntropyIntegral_def]
  simp only [shiftedMetricEntropyIntegrand_def, Metric.coveringNumber_singleton, ENat.toNat_one,
    Nat.cast_one, Real.log_one, add_zero, Real.sqrt_one, setIntegral_const, smul_eq_mul,
    mul_one, Real.volume_real_Ioc, sub_zero]

/-- `metricEntropyIntegral D S` vanishes when $D \le 0$. -/
@[simp] theorem metricEntropyIntegral_of_nonpos {D : ℝ} (hD : D ≤ 0) (S : Set T) :
    metricEntropyIntegral D S = 0 := by
  rw [metricEntropyIntegral_def, Set.Ioc_eq_empty (not_lt.mpr hD), Measure.restrict_empty,
    integral_zero_measure]

/-- `metricEntropyIntegral D S` is unconditionally nonnegative. -/
theorem metricEntropyIntegral_nonneg (D : ℝ) (S : Set T) : 0 ≤ metricEntropyIntegral D S :=
  integral_nonneg fun _ ↦ shiftedMetricEntropyIntegrand_nonneg _ _

/-- Monotonicity of `metricEntropyIntegral` in the upper limit $D_1 \le D_2$. -/
theorem metricEntropyIntegral_mono_right {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) {S : Set T}
    (hint : IntegrableOn (shiftedMetricEntropyIntegrand S) (Set.Ioc 0 D₂)) :
    metricEntropyIntegral D₁ S ≤ metricEntropyIntegral D₂ S :=
  setIntegral_mono_set hint (ae_of_all _ fun _ ↦ shiftedMetricEntropyIntegrand_nonneg _ _)
    (Set.Ioc_subset_Ioc_right hD).eventuallySubset

/-- For $D \ge 0$, `metricEntropyIntegral D S` coincides with the oriented interval integral. -/
theorem metricEntropyIntegral_eq_intervalIntegral {D : ℝ} (hD : 0 ≤ D) (S : Set T) :
    metricEntropyIntegral D S =
      ∫ ε in (0 : ℝ)..D, shiftedMetricEntropyIntegrand S ε :=
  (intervalIntegral.integral_of_le hD).symm

/-- Isometric invariance of `metricEntropyIntegral` under an injective isometry on $S$. -/
theorem metricEntropyIntegral_image_isometry {φ : T → T'} (hφ : Isometry φ) {S : Set T}
    (hinj : Set.InjOn φ S) (D : ℝ) :
    metricEntropyIntegral D (φ '' S) = metricEntropyIntegral D S := by
  simp_rw [metricEntropyIntegral_def, shiftedMetricEntropyIntegrand_def,
    hφ.coveringNumber_image' hinj]

private lemma coveringNumber_ne_top_of_totallyBounded {S : Set T} (hS : TotallyBounded S)
    {r : ℝ≥0} (hr : 0 < r) : Metric.coveringNumber r S ≠ ⊤ := by
  obtain ⟨N, hNS, hN_fin, hN_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hr.ne' hS
  exact ((hN_cov.coveringNumber_le_encard hNS).trans_lt (Set.encard_lt_top_iff.mpr hN_fin)).ne

private lemma antitoneOn_entropyIntegrand_of_totallyBounded {S : Set T} (hS : TotallyBounded S) :
    AntitoneOn (shiftedMetricEntropyIntegrand S) (Set.Ioi 0) := fun ε₁ hε₁ ε₂ hε₂ hle ↦ by
  simp only [shiftedMetricEntropyIntegrand_def]
  have hnat : (Metric.coveringNumber (Real.toNNReal ε₂) S).toNat ≤
      (Metric.coveringNumber (Real.toNNReal ε₁) S).toNat :=
    ENat.toNat_le_toNat (Metric.coveringNumber_anti (Real.toNNReal_mono hle))
      (coveringNumber_ne_top_of_totallyBounded hS (Real.toNNReal_pos.mpr hε₁))
  rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal ε₂) S).toNat with h0 | hpos
  · have hS_empty : S = ∅ := Metric.coveringNumber_eq_zero.mp <|
      (ENat.natCast_toNat (coveringNumber_ne_top_of_totallyBounded hS
        (Real.toNNReal_pos.mpr hε₂))).symm.trans (by simp [h0])
    simp [hS_empty]
  · exact Real.sqrt_le_sqrt (add_le_add_right
      (Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hnat)) 1)

/-- For a totally bounded set $S$ and $a \ge 0$, `shiftedMetricEntropyIntegrand S` is a.e.
strongly measurable on $(a, b]$. -/
theorem aestronglyMeasurable_shiftedMetricEntropyIntegrand_Ioc {S : Set T} (hS : TotallyBounded S)
    {a b : ℝ} (ha : 0 ≤ a) :
    AEStronglyMeasurable (shiftedMetricEntropyIntegrand S) (volume.restrict (Set.Ioc a b)) := by
  let g : ℝ → ℝ := shiftedMetricEntropyIntegrand S
  have hanti := antitoneOn_entropyIntegrand_of_totallyBounded hS
  have hmeas_pos : ∀ k : ℕ, Measurable (fun ε : ℝ ↦ g (max ε (1 / (k + 1 : ℝ)))) := fun k ↦ by
    have hk : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    exact Antitone.measurable fun ε₁ ε₂ hle ↦
      hanti (lt_of_lt_of_le hk (le_max_right _ _)) (lt_of_lt_of_le hk (le_max_right _ _))
        (max_le_max_right _ hle)
  have htend : ∀ᵐ ε ∂(volume.restrict (Set.Ioc a b)),
      Tendsto (fun k : ℕ ↦ g (max ε (1 / (k + 1 : ℝ)))) atTop (𝓝 (g ε)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (lt_of_le_of_lt ha hε.1)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
    dsimp only; rw [max_eq_left <| (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hK.le]
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmeas_pos k).aestronglyMeasurable) htend

/-- Change of variables $u = \delta \varepsilon$ ($\delta > 0$) for integrability of
`shiftedMetricEntropyIntegrand S` on $(0, 1]$ versus $(0, \delta]$. -/
theorem integrableOn_shiftedMetricEntropyIntegrand_mul_left_iff {δ : ℝ} (hδ : 0 < δ)
    (S : Set T) :
    IntegrableOn (fun ε : ℝ ↦ shiftedMetricEntropyIntegrand S (δ * ε)) (Set.Ioc 0 1) ↔
      IntegrableOn (shiftedMetricEntropyIntegrand S) (Set.Ioc 0 δ) := by
  constructor
  · intro hint
    have hcomp := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      hint).comp_mul_left (c := δ⁻¹)
    have hfun : (fun x ↦ shiftedMetricEntropyIntegrand S (δ * (δ⁻¹ * x))) =
        shiftedMetricEntropyIntegrand S := funext fun x ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
    rw [hfun, zero_div, one_div, inv_inv] at hcomp
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp hcomp
  · intro hint
    have hcomp := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mpr
      hint).comp_mul_left (c := δ)
    rw [zero_div, div_self hδ.ne'] at hcomp
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hcomp

/-- Scaling identity for `metricEntropyIntegral`: for $\delta \ge 0$,
`metricEntropyIntegral δ S = δ * ∫ ε in Set.Ioc 0 1, shiftedMetricEntropyIntegrand S (δ * ε)`. -/
theorem metricEntropyIntegral_eq_mul_integral_rescale {δ : ℝ} (hδ : 0 ≤ δ) (S : Set T) :
    metricEntropyIntegral δ S =
      δ * ∫ ε in Set.Ioc 0 1, shiftedMetricEntropyIntegrand S (δ * ε) := by
  rw [metricEntropyIntegral_eq_intervalIntegral hδ,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left
      (shiftedMetricEntropyIntegrand S) δ, mul_zero, mul_one]

/-- For a totally bounded set $S$, integrability of `shiftedMetricEntropyIntegrand S` on
$(0, 1]$ implies integrability on $(0, D]$ for every $D \in \mathbb{R}$. -/
theorem integrableOn_metricEntropyIntegrand_of_one {S : Set T} (hS : TotallyBounded S)
    (hint1 : IntegrableOn (shiftedMetricEntropyIntegrand S) (Set.Ioc 0 1)) (D : ℝ) :
    IntegrableOn (shiftedMetricEntropyIntegrand S) (Set.Ioc 0 D) := by
  rcases le_or_gt D 1 with hD | hD
  · exact hint1.mono_set (Set.Ioc_subset_Ioc_right hD)
  · have hanti := antitoneOn_entropyIntegrand_of_totallyBounded hS
    rw [(Set.Ioc_union_Ioc_eq_Ioc zero_le_one hD.le).symm]; refine hint1.union ?_
    refine (integrableOn_const (C := shiftedMetricEntropyIntegrand S 1)
      (hs := measure_Ioc_lt_top.ne)).mono'
      (aestronglyMeasurable_shiftedMetricEntropyIntegrand_Ioc hS zero_le_one) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun ε hε ↦
      (Real.norm_of_nonneg (shiftedMetricEntropyIntegrand_nonneg _ _)).trans_le
        (hanti zero_lt_one (lt_trans zero_lt_one hε.1) hε.1.le)

/-- Unshifted Dudley entropy integral is bounded above by `metricEntropyIntegral D S` whenever
`shiftedMetricEntropyIntegrand S` is integrable on $(0, D]$. -/
theorem dudleyEntropyIntegral_le_metricEntropyIntegral {D : ℝ} {S : Set T}
    (hint : IntegrableOn (shiftedMetricEntropyIntegrand S) (Set.Ioc 0 D)) :
    dudleyEntropyIntegral D S ≤ metricEntropyIntegral D S := by
  rw [dudleyEntropyIntegral_def, metricEntropyIntegral_def]
  have hlog_nn : ∀ ε : ℝ,
      0 ≤ Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ) := fun ε ↦
    Real.log_natCast_nonneg _
  have hle : ∀ ε : ℝ,
      √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)) ≤
        shiftedMetricEntropyIntegrand S ε := fun ε ↦ by
    rw [shiftedMetricEntropyIntegrand_def]
    exact Real.sqrt_le_sqrt (by linarith [hlog_nn ε])
  have heq : (fun ε : ℝ ↦
      √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) =
      fun ε : ℝ ↦ √((shiftedMetricEntropyIntegrand S ε) ^ 2 - 1) := by
    ext ε
    rw [shiftedMetricEntropyIntegrand_def, Real.sq_sqrt (by linarith [hlog_nn ε]),
      add_sub_cancel_left]
  have hmeas : AEStronglyMeasurable
      (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)))
      (volume.restrict (Set.Ioc 0 D)) := by
    rw [heq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hint.aestronglyMeasurable.pow 2).sub aestronglyMeasurable_const)
  have hint_dud : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)))
      (Set.Ioc 0 D) :=
    hint.mono' hmeas (ae_of_all _ fun ε ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hle ε)
  exact integral_mono hint_dud hint hle

/-- Shifted Dudley entropy integral is bounded above by `max D 0 + dudleyEntropyIntegral D S`
whenever the unshifted integrand is integrable on $(0, D]$. -/
theorem metricEntropyIntegral_le_max_add_dudleyEntropyIntegral {D : ℝ} {S : Set T}
    (hint : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)))
      (Set.Ioc 0 D)) :
    metricEntropyIntegral D S ≤ max D 0 + dudleyEntropyIntegral D S := by
  rw [metricEntropyIntegral_def, dudleyEntropyIntegral_def]
  have hlog_nn : ∀ ε : ℝ,
      0 ≤ Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ) := fun ε ↦
    Real.log_natCast_nonneg _
  have hle : ∀ ε : ℝ,
      shiftedMetricEntropyIntegrand S ε ≤
        1 + √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)) := fun ε ↦ by
    rw [shiftedMetricEntropyIntegrand_def]
    have hsq := Real.sq_sqrt (hlog_nn ε)
    have h1 : 1 + Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ) ≤
        (1 + √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) ^ 2 := by
      have hnn :=
        Real.sqrt_nonneg (Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))
      nlinarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have heq : shiftedMetricEntropyIntegrand S = fun ε : ℝ ↦
      √(1 + (√(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) ^ 2) := by
    ext ε
    rw [shiftedMetricEntropyIntegrand_def, Real.sq_sqrt (hlog_nn ε)]
  have hmeas : AEStronglyMeasurable (shiftedMetricEntropyIntegrand S)
      (volume.restrict (Set.Ioc 0 D)) := by
    rw [heq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hint.aestronglyMeasurable.pow 2))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 D) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hint_shift : IntegrableOn (shiftedMetricEntropyIntegrand S) (Set.Ioc 0 D) :=
    (hconst_int.add hint).mono' hmeas (ae_of_all _ fun ε ↦ by
      rw [Real.norm_of_nonneg (shiftedMetricEntropyIntegrand_nonneg S ε)]
      exact hle ε)
  refine (integral_mono hint_shift (hconst_int.add hint) hle).trans_eq ?_
  dsimp only [Pi.add_apply]
  rw [integral_add hconst_int hint]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc, sub_zero]

end MetricEntropyIntegral

/-! ### 2. Deterministic and Empirical Hilbert-Space Dudley Chaining -/

section HilbertDudleyChaining

private lemma exists_finset_cover_of_totallyBounded {T : Type*} [PseudoMetricSpace T]
    {S : Set T} (hS_ne : S.Nonempty) (hS_tb : TotallyBounded S) {r : ℝ≥0} (hr : 0 < r) :
    ∃ (C : Finset T) (π : T → T), C.Nonempty ∧ (C : Set T) ⊆ S ∧
      C.card = (Metric.coveringNumber r S).toNat ∧ ∀ t ∈ S, π t ∈ C ∧ dist t (π t) ≤ r := by
  classical
  have htop := coveringNumber_ne_top_of_totallyBounded hS_tb hr
  let C : Finset T := (Metric.finite_minimalCover (ε := r) (A := S)).toFinset
  have hC_coe : (C : Set T) = Metric.minimalCover r S := Set.Finite.coe_toFinset _
  have hcover : Metric.IsCover r S (C : Set T) := hC_coe ▸ Metric.isCover_minimalCover htop
  rcases Finset.coe_nonempty.mp (hcover.nonempty hS_ne) with ⟨c₀, hc₀⟩
  have hex : ∀ t : T, ∃ c : T, t ∈ S → c ∈ C ∧ dist t c ≤ r := fun t ↦
    if ht : t ∈ S then
      let ⟨c, hc_mem, htc⟩ := Set.mem_iUnion₂.mp (hcover.subset_iUnion_closedBall ht)
      ⟨c, fun _ ↦ ⟨Finset.mem_coe.mp hc_mem, Metric.mem_closedBall.mp htc⟩⟩
    else ⟨c₀, fun h ↦ False.elim (ht h)⟩
  choose π hπ using hex
  refine ⟨C, π, ⟨c₀, hc₀⟩, hC_coe.trans_subset Metric.minimalCover_subset, ?_, hπ⟩
  have henc := Metric.encard_minimalCover htop
  rw [← hC_coe, Set.encard_coe_eq_coe_finsetCard] at henc
  exact (ENat.toNat_natCast C.card).symm.trans (congrArg ENat.toNat henc)

private lemma dyadic_sum_le_two_mul_metricEntropyIntegral {T : Type*} [PseudoMetricSpace T]
    {S : Set T} (hS_tb : TotallyBounded S) {D : ℝ} (hD : 0 < D) (K : ℕ)
    (hint : IntegrableOn (shiftedMetricEntropyIntegrand S) (Set.Ioc 0 D)) :
    (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * shiftedMetricEntropyIntegrand S (D / 2 ^ k)) ≤
      2 * metricEntropyIntegral D S := by
  let g : ℝ → ℝ := shiftedMetricEntropyIntegrand S
  have hanti := antitoneOn_entropyIntegrand_of_totallyBounded hS_tb
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc (D / 2 ^ (k + 1)) (D / 2 ^ k)
  have hsub : ∀ k ∈ Finset.Icc 1 K, I k ⊆ Set.Ioc 0 D := fun k hk ε hε ↦ by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Icc.mp hk).1
    exact ⟨lt_trans (by positivity) hε.1,
      hε.2.trans ((div_le_div_of_nonneg_left hD.le zero_lt_two hpow).trans (by linarith))⟩
  have hterm : ∀ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k) ≤ 2 * ∫ ε in I k, g ε := by
    intro k hk
    have hle_end : D / 2 ^ (k + 1) ≤ D / 2 ^ k := div_le_div_of_nonneg_left hD.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k))
    have hconst_le : ∫ _ in I k, g (D / 2 ^ k) ≤ ∫ ε in I k, g ε :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint.mono_set (hsub k hk)) measurableSet_Ioc fun ε hε ↦
        hanti (lt_trans (by positivity : (0 : ℝ) < D / 2 ^ (k + 1)) hε.1)
          (by positivity : (0 : ℝ) < D / 2 ^ k) hε.2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hle_end, smul_eq_mul] at hconst_le
    rw [show D / 2 ^ k * g (D / 2 ^ k) =
      2 * ((D / 2 ^ k - D / 2 ^ (k + 1)) * g (D / 2 ^ k)) by rw [pow_succ]; ring]
    exact mul_le_mul_of_nonneg_left hconst_le zero_le_two
  have hdisj : ((Finset.Icc 1 K : Set ℕ)).Pairwise (Function.onFun Disjoint I) := by
    intro k₁ _ k₂ _ hne
    have haux : ∀ m n : ℕ, m < n → Disjoint (I m) (I n) := fun m n hmn ↦
      Set.disjoint_left.mpr fun x hxm hxn ↦ by
        have hbd : D / 2 ^ n ≤ D / 2 ^ (m + 1) := div_le_div_of_nonneg_left hD.le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hmn))
        linarith [hxm.1, hxn.2]
    exact (lt_or_gt_of_ne hne).elim (haux k₁ k₂) fun hgt ↦ (haux k₂ k₁ hgt).symm
  calc (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k))
    _ ≤ 2 * ∑ k ∈ Finset.Icc 1 K, ∫ ε in I k, g ε :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ = 2 * ∫ ε in ⋃ k ∈ Finset.Icc 1 K, I k, g ε := by
        rw [integral_biUnion_finset (Finset.Icc 1 K) (fun _ _ ↦ measurableSet_Ioc) hdisj
          (fun k hk ↦ hint.mono_set (hsub k hk))]
    _ ≤ 2 * metricEntropyIntegral D S := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hint (ae_of_all _ fun _ ↦ shiftedMetricEntropyIntegrand_nonneg _ _)
          (Set.iUnion₂_subset hsub).eventuallySubset) zero_le_two

private lemma one_add_sqrt_two_log_sq_le {N : ℕ} (hN : 1 ≤ N) :
    1 + √(2 * Real.log ((N : ℝ) ^ 2)) ≤ 3 * √(1 + Real.log (N : ℝ)) := by
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h1 : (1 : ℝ) ≤ √(1 + Real.log (N : ℝ)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + Real.log N)
  have h2 : √(2 * Real.log ((N : ℝ) ^ 2)) ≤ 2 * √(1 + Real.log (N : ℝ)) := by
    rw [Real.log_pow, Nat.cast_ofNat, show 2 * (2 * Real.log (N : ℝ)) = 2 ^ 2 * Real.log N by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two
  linarith

/-- **Deterministic Hilbert-space dyadic Rademacher chaining**: for a finite subset $F \subseteq S$
of a totally bounded metric set $S$ with $t_0 \in F$, $\mathrm{dist}(t, t_0) \le D$ ($D > 0$),
vectors $\varphi : \mathrm{Fin}\,n \to H$ ($n > 0$), and $L$-Lipschitz scalar weights
$g : T \to \mathrm{Fin}\,n \to \mathbb{R}$,
$\mathbb{E}_\varepsilon\bigl[\max_{t \in F} \|n^{-1} \sum_i \varepsilon_i (g(t, i) - g(t_0, i))
\varphi_i\|\bigr] \le 18\,(L / \sqrt{n}) \sqrt{n^{-1}\sum_i \|\varphi_i\|^2}\,J(D, S)$. -/
theorem expect_sup'_norm_rademacher_lipschitz_le_metricEntropyIntegral
    {T H : Type*} [PseudoMetricSpace T] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set T} (hS_tb : TotallyBounded S) {F : Finset T} (hFS : (F : Set T) ⊆ S)
    {t₀ : T} (ht₀ : t₀ ∈ F) {D : ℝ} (hD : 0 < D) (hdiam : ∀ t ∈ F, dist t t₀ ≤ D)
    (hint : IntegrableOn (shiftedMetricEntropyIntegrand S) (Set.Ioc 0 D))
    {n : ℕ} (hn : 0 < n) (φ : Fin n → H) (g : T → Fin n → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hg : ∀ t ∈ S, ∀ s ∈ S, ∀ i : Fin n, |g t i - g s i| ≤ L * dist t s) :
    (𝔼 ε : Fin n → ℤˣ, F.sup' ⟨t₀, ht₀⟩ fun t ↦
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • (g t i - g t₀ i) • φ i‖) ≤
      18 * (L / √(n : ℝ)) * √((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ i‖ ^ 2) * metricEntropyIntegral D S := by
  classical
  have hF : F.Nonempty := ⟨t₀, ht₀⟩; have hS_ne : S.Nonempty := ⟨t₀, hFS ht₀⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set sφ : ℝ := √((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ i‖ ^ 2)
  have hsφ_sq : sφ ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ i‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hrad_pair : ∀ u ∈ S, ∀ v ∈ S, ∀ b : ℝ, 0 ≤ b → dist u v ≤ b →
      ∑ i : Fin n, ‖((n : ℝ)⁻¹ * (g u i - g v i)) • φ i‖ ^ 2 ≤
        (L * b / √(n : ℝ) * sφ) ^ 2 := fun u hu v hv b hb hdist ↦ by
    have hsum : ∑ i : Fin n, ‖((n : ℝ)⁻¹ * (g u i - g v i)) • φ i‖ ^ 2 ≤
        ((n : ℝ)⁻¹ * (L * b)) ^ 2 * ∑ i : Fin n, ‖φ i‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((hg u hu v hv i).trans (mul_le_mul_of_nonneg_left hdist hL))
          (inv_nonneg.mpr hn_pos.le)) 2) (sq_nonneg _)
    refine hsum.trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le, hsφ_sq]
    field_simp [hn_pos.ne']
  choose C_pos π_pos _ hC_sub hC_card hπ_pos using fun m : ℕ ↦
    exists_finset_cover_of_totallyBounded hS_ne hS_tb (r := Real.toNNReal (D / 2 ^ (m + 1)))
      (Real.toNNReal_pos.mpr (by positivity))
  let C : ℕ → Finset T := fun k ↦ Nat.casesOn k {t₀} C_pos
  let π : ℕ → T → T := fun k ↦ Nat.casesOn k (fun _ ↦ t₀) π_pos
  have hπ_mem_S : ∀ k, ∀ t ∈ F, π k t ∈ S := fun k t ht ↦ by
    cases k with | zero => exact hFS ht₀ | succ m => exact hC_sub m (hπ_pos m t (hFS ht)).1
  have hπ_mem_C : ∀ k, ∀ t ∈ F, π k t ∈ C k := fun k t ht ↦ by
    cases k with | zero => simp [C, π] | succ m => exact (hπ_pos m t (hFS ht)).1
  have hπ_dist : ∀ k, ∀ t ∈ F, dist t (π k t) ≤ D / 2 ^ k := fun k t ht ↦ by
    cases k with
    | zero => simpa [π] using hdiam t ht
    | succ m => exact (hπ_pos m t (hFS ht)).2.trans_eq (Real.coe_toNNReal _ (by positivity))
  let P : ℕ → Finset (T × T) := fun k ↦ F.image fun t ↦ (π k t, π (k - 1) t)
  have hP_ne : ∀ k, (P k).Nonempty := fun k ↦ hF.image _
  have hP_sub_S : ∀ k, ∀ p ∈ P k, p.1 ∈ S ∧ p.2 ∈ S := fun k p hp ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp; exact ⟨hπ_mem_S k t ht, hπ_mem_S (k - 1) t ht⟩
  have hP_dist : ∀ k, 1 ≤ k → ∀ p ∈ P k, dist p.1 p.2 ≤ 3 * (D / 2 ^ k) := fun k hk p hp ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    have hscale : D / 2 ^ (k - 1) = 2 * (D / 2 ^ k) := by
      conv_rhs => rw [(Nat.sub_add_cancel hk).symm, pow_succ]
      ring
    linarith [dist_triangle_left (π k t) (π (k - 1) t) t, hπ_dist k t ht, hπ_dist (k - 1) t ht,
      hscale]
  have hNk_pos : ∀ k : ℕ, 1 ≤ (Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) S).toNat :=
    fun k ↦ Nat.succ_le_of_lt <| Nat.pos_of_ne_zero fun h0 ↦
      (Metric.coveringNumber_pos_iff.mpr hS_ne).ne'
        ((ENat.natCast_toNat (coveringNumber_ne_top_of_totallyBounded hS_tb
          (Real.toNNReal_pos.mpr (by positivity : 0 < D / 2 ^ k)))).symm.trans (by simp [h0]))
  have hP_card : ∀ k, 1 ≤ k → (P k).card ≤
      ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) S).toNat) ^ 2 := fun k hk ↦ by
    let Nk : ℕ := (Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) S).toNat
    have htop := coveringNumber_ne_top_of_totallyBounded hS_tb
      (Real.toNNReal_pos.mpr (by positivity : 0 < D / 2 ^ k))
    have hCk : (C k).card = Nk := by cases k with | zero => omega | succ m => exact hC_card m
    have hCprev : (C (k - 1)).card ≤ Nk := by
      cases k with
      | zero => omega
      | succ m => cases m with
        | zero => simpa [C, Nk] using hNk_pos 1
        | succ j =>
          rw [show j + 1 + 1 - 1 = j + 1 by omega, hC_card j]
          exact ENat.toNat_le_toNat (Metric.coveringNumber_anti (Real.toNNReal_mono
            (div_le_div_of_nonneg_left hD.le (by positivity)
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ (j + 1)))))) htop
    have hsub : P k ⊆ C k ×ˢ C (k - 1) := fun p hp ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨hπ_mem_C k t ht, hπ_mem_C (k - 1) t ht⟩
    exact ((Finset.card_le_card hsub).trans_eq (by rw [Finset.card_product, hCk])).trans
      ((Nat.mul_le_mul_left Nk hCprev).trans_eq (sq Nk).symm)
  let Z : T → (Fin n → ℤˣ) → H := fun t ε ↦
    (n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • g t i • φ i
  have hZ_sub : ∀ u v ε, Z u ε - Z v ε =
      ∑ i : Fin n, ((ε i : ℤ) : ℝ) • (((n : ℝ)⁻¹ * (g u i - g v i)) • φ i) := fun u v ε ↦ by
    simp only [Z, ← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring
  have hZ_t0 : ∀ t ε, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • (g t i - g t₀ i) • φ i‖ =
      ‖Z t ε - Z t₀ ε‖ := fun t ε ↦ by
    rw [hZ_sub]; congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  simp_rw [hZ_t0]
  have hK_bound : ∀ K : ℕ, (𝔼 ε : Fin n → ℤˣ, F.sup' hF fun t ↦ ‖Z t ε - Z t₀ ε‖) ≤
      18 * (L / √(n : ℝ)) * sφ * metricEntropyIntegral D S +
        (L * D / √(n : ℝ) * sφ * (1 + √(2 * Real.log F.card))) * (1 / 2 : ℝ) ^ K := fun K ↦ by
    have hpt : ∀ ε, F.sup' hF (fun t ↦ ‖Z t ε - Z t₀ ε‖) ≤
        (∑ k ∈ Finset.Icc 1 K, (P k).sup' (hP_ne k) fun p ↦ ‖Z p.1 ε - Z p.2 ε‖) +
          F.sup' hF fun t ↦ ‖Z t ε - Z (π K t) ε‖ := fun ε ↦ Finset.sup'_le hF _ fun t ht ↦ by
      have htele : Z t ε - Z t₀ ε =
          (∑ k ∈ Finset.Icc 1 K, (Z (π k t) ε - Z (π (k - 1) t) ε)) +
            (Z t ε - Z (π K t) ε) := by
        have hsum : (∑ k ∈ Finset.Icc 1 K, (Z (π k t) ε - Z (π (k - 1) t) ε)) =
            ∑ j ∈ Finset.range K, (Z (π (j + 1) t) ε - Z (π j t) ε) :=
          Finset.sum_bij (fun k _ ↦ k - 1)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
            (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
            (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega,
              by rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])
        rw [hsum, Finset.sum_range_sub (fun j ↦ Z (π j t) ε) K]; simp [π]
      rw [htele]
      exact (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k _ ↦ Finset.le_sup' (s := P k) (fun p ↦ ‖Z p.1 ε - Z p.2 ε‖)
          (Finset.mem_image_of_mem _ ht)))
        (Finset.le_sup' (s := F) (fun u ↦ ‖Z u ε - Z (π K u) ε‖) ht))
    have hstep_exp : ∀ k ∈ Finset.Icc 1 K,
        (𝔼 ε : Fin n → ℤˣ, (P k).sup' (hP_ne k) fun p ↦ ‖Z p.1 ε - Z p.2 ε‖) ≤
          9 * (L / √(n : ℝ)) * sφ * ((D / 2 ^ k) *
            √(1 + Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) S).toNat : ℝ))) := by
      intro k hk; have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      let Rk : ℝ := L * (3 * (D / 2 ^ k)) / √(n : ℝ) * sφ
      have hmax := expect_sup'_norm_rademacherSum_le (hP_ne k)
        (v := fun p i ↦ ((n : ℝ)⁻¹ * (g p.1 i - g p.2 i)) • φ i) (R := Rk) (by positivity)
        fun p hp ↦ hrad_pair p.1 (hP_sub_S k p hp).1 p.2 (hP_sub_S k p hp).2
          (3 * (D / 2 ^ k)) (by positivity) (hP_dist k hk1 p hp)
      simp_rw [hZ_sub]; set Nk : ℕ := (Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) S).toNat
      have hcard_r : ((P k).card : ℝ) ≤ (Nk : ℝ) ^ 2 := by
        have hnat : (P k).card ≤ Nk ^ 2 := hP_card k hk1; exact_mod_cast hnat
      have hlog_le : Real.log ((P k).card : ℝ) ≤ Real.log ((Nk : ℝ) ^ 2) :=
        Real.log_le_log (Nat.cast_pos.mpr (hP_ne k).card_pos) hcard_r
      have hfac := (add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le
        zero_le_two)) 1).trans (one_add_sqrt_two_log_sq_le (hNk_pos k))
      exact (hmax.trans (mul_le_mul_of_nonneg_left hfac (by positivity))).trans_eq
        (by dsimp only [Rk]; ring)
    have hrem_exp : (𝔼 ε : Fin n → ℤˣ, F.sup' hF fun t ↦ ‖Z t ε - Z (π K t) ε‖) ≤
        (L * D / √(n : ℝ) * sφ * (1 + √(2 * Real.log F.card))) * (1 / 2 : ℝ) ^ K := by
      let RK : ℝ := L * (D / 2 ^ K) / √(n : ℝ) * sφ
      have hmax := expect_sup'_norm_rademacherSum_le hF
        (v := fun t i ↦ ((n : ℝ)⁻¹ * (g t i - g (π K t) i)) • φ i) (R := RK) (by positivity)
        fun t ht ↦ hrad_pair t (hFS ht) (π K t) (hπ_mem_S K t ht) (D / 2 ^ K) (by positivity)
          (hπ_dist K t ht)
      simp_rw [hZ_sub]; refine hmax.trans_eq ?_
      dsimp only [RK]; rw [one_div, inv_pow, div_eq_mul_inv]; ring
    have hdy := dyadic_sum_le_two_mul_metricEntropyIntegral hS_tb hD K hint
    simp_rw [← shiftedMetricEntropyIntegrand_def] at hstep_exp
    calc (𝔼 ε : Fin n → ℤˣ, F.sup' hF fun t ↦ ‖Z t ε - Z t₀ ε‖)
      _ ≤ (∑ k ∈ Finset.Icc 1 K, 𝔼 ε, (P k).sup' (hP_ne k) fun p ↦ ‖Z p.1 ε - Z p.2 ε‖) +
            𝔼 ε, F.sup' hF fun t ↦ ‖Z t ε - Z (π K t) ε‖ := by
          rw [← Finset.expect_sum_comm, ← Finset.expect_add_distrib]
          exact Finset.expect_le_expect fun ε _ ↦ hpt ε
      _ ≤ 9 * (L / √(n : ℝ)) * sφ * (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) *
              shiftedMetricEntropyIntegrand S (D / 2 ^ k)) +
            (L * D / √(n : ℝ) * sφ * (1 + √(2 * Real.log F.card))) * (1 / 2 : ℝ) ^ K := by
          rw [Finset.mul_sum]; exact add_le_add (Finset.sum_le_sum hstep_exp) hrem_exp
      _ ≤ 18 * (L / √(n : ℝ)) * sφ * metricEntropyIntegral D S +
            (L * D / √(n : ℝ) * sφ * (1 + √(2 * Real.log F.card))) * (1 / 2 : ℝ) ^ K := by
          have h1 := mul_le_mul_of_nonneg_left hdy (show 0 ≤ 9 * (L / √(n : ℝ)) * sφ by positivity)
          linarith
  have htend : Tendsto (fun K : ℕ ↦ 18 * (L / √(n : ℝ)) * sφ * metricEntropyIntegral D S +
      (L * D / √(n : ℝ) * sφ * (1 + √(2 * Real.log F.card))) * (1 / 2 : ℝ) ^ K) atTop
      (𝓝 (18 * (L / √(n : ℝ)) * sφ * metricEntropyIntegral D S)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul _)
  exact ge_of_tendsto htend (Eventually.of_forall hK_bound)

section UniformHilbertEmpirical
variable {Ω α β T H : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup H] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure (α × β)}

private lemma empNorm_le_envelope [NormedSpace ℝ H] {S : Set T} {n : ℕ} (X : Fin n → α)
    (Y : Fin n → β) (φ : α → H) (g : T → β → ℝ) {M : ℝ} (hg_bd : ∀ t ∈ S, ∀ y : β, |g t y| ≤ M)
    (hφ_int : Integrable (fun p : α × β ↦ ‖φ p.1‖) μ)
    (hg_int : ∀ t ∈ S, Integrable (fun p : α × β ↦ g t p.2 • φ p.1) μ) {t : T} (ht : t ∈ S) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i) • φ (X i) - ∫ p, g t p.2 • φ p.1 ∂μ‖ ≤
      M * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i)‖ + ∫ p, ‖φ p.1‖ ∂μ) := by
  have h1 : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i) • φ (X i)‖ ≤
      M * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i)‖) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hsum : ‖∑ i : Fin n, g t (Y i) • φ (X i)‖ ≤ M * ∑ i : Fin n, ‖φ (X i)‖ := by
      rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hg_bd t ht (Y i)) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by ring)
  have h2 : ‖∫ p, g t p.2 • φ p.1 ∂μ‖ ≤ M * ∫ p, ‖φ p.1‖ ∂μ := calc
    ‖∫ p, g t p.2 • φ p.1 ∂μ‖ ≤ ∫ p, ‖g t p.2 • φ p.1‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, M * ‖φ p.1‖ ∂μ := integral_mono (hg_int t ht).norm (hφ_int.const_mul _) fun p ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hg_bd t ht p.2) (norm_nonneg _)
    _ = M * ∫ p, ‖φ p.1‖ ∂μ := integral_const_mul _ _
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma integrable_sqrt_mean_sq {n : ℕ}
    {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_map : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = μ)
    {φ : α → H} (hφ_lp : MemLp (fun p : α × β ↦ φ p.1) 2 μ) :
    Integrable (fun ω ↦ √((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2)) P := by
  have hcoord_sq : ∀ i : Fin n, Integrable (fun ω ↦ ‖φ (X i ω)‖ ^ 2) P := fun i ↦
    (integrable_map_measure (hφ_lp.norm.integrable_sq.aestronglyMeasurable.mono_ac
      (by rw [hXY_map i])) (hXY_meas i)).mp (by rw [hXY_map i]; exact hφ_lp.norm.integrable_sq)
  have havg_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hcoord_sq i).const_mul _
  exact ((memLp_two_iff_integrable_sq_norm
    (Real.continuous_sqrt.comp_aestronglyMeasurable havg_int.aestronglyMeasurable)).mpr <|
    havg_int.congr <| ae_of_all _ fun ω ↦ by
      dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    ).integrable one_le_two

private lemma integral_sqrt_mean_sq_le {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_map : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = μ)
    {φ : α → H} (hφ_lp : MemLp (fun p : α × β ↦ φ p.1) 2 μ) :
    ∫ ω, √((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) ∂P ≤ √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcoord_sq : ∀ i : Fin n, Integrable (fun ω ↦ ‖φ (X i ω)‖ ^ 2) P := fun i ↦
    (integrable_map_measure (hφ_lp.norm.integrable_sq.aestronglyMeasurable.mono_ac
      (by rw [hXY_map i])) (hXY_meas i)).mp (by rw [hXY_map i]; exact hφ_lp.norm.integrable_sq)
  have havg_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hcoord_sq i).const_mul _
  have hsqrt_int := integrable_sqrt_mean_sq hXY_meas hXY_map hφ_lp
  have hmean_eq : ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) ∂P = ∫ p, ‖φ p.1‖ ^ 2 ∂μ := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord_sq i]
    have hterm : ∀ i : Fin n, ∫ ω, ‖φ (X i ω)‖ ^ 2 ∂P = ∫ p, ‖φ p.1‖ ^ 2 ∂μ := fun i ↦ by
      rw [← hXY_map i, integral_map (hXY_meas i)
        (hXY_map i ▸ hφ_lp.norm.integrable_sq.aestronglyMeasurable)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hn_pos.ne' _
  set m : ℝ := ∫ ω, √((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) ∂P with hm_def
  have hvar : 0 ≤ ∫ ω, (√((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) - m) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : Integrable (fun ω ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) -
      2 * m * √((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2)) P :=
    havg_int.sub (hsqrt_int.const_mul (2 * m))
  have hexpand : ∀ ω, (√((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) - m) ^ 2 =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) -
        2 * m * √((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) + m ^ 2 := fun ω ↦ by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2)
    nlinarith
  simp_rw [hexpand] at hvar
  rw [integral_add hsub_int (integrable_const _), integral_sub havg_int (hsqrt_int.const_mul _),
    hmean_eq, integral_const_mul, ← hm_def, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hvar
  exact (Real.sqrt_sq (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith))

variable [PseudoMetricSpace T] [InnerProductSpace ℝ H]

private lemma continuousOn_empiricalNorm_of_lipschitz
    {S : Set T} {n : ℕ} (X : Fin n → α) (Y : Fin n → β) (φ : α → H)
    (g : T → β → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ t ∈ S, ∀ s ∈ S, ∀ y : β, |g t y - g s y| ≤ L * dist t s)
    (hφ_int : Integrable (fun p : α × β ↦ ‖φ p.1‖) μ)
    (hg_int : ∀ t ∈ S, Integrable (fun p : α × β ↦ g t p.2 • φ p.1) μ) :
    ContinuousOn (fun t : T ↦
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i) • φ (X i) - ∫ p, g t p.2 • φ p.1 ∂μ‖) S := by
  let M : ℝ := L * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i)‖ + ∫ p, ‖φ p.1‖ ∂μ)
  have hM : 0 ≤ M := by
    have : 0 ≤ ∫ p, ‖φ p.1‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _; positivity
  refine (LipschitzOnWith.of_dist_le_mul (K := M.toNNReal) fun t ht s hs ↦ ?_).continuousOn
  rw [Real.coe_toNNReal M hM, Real.dist_eq]
  have hdiff_emp : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i) • φ (X i) -
      (n : ℝ)⁻¹ • ∑ i : Fin n, g s (Y i) • φ (X i)‖ ≤
      L * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i)‖) * dist t s := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hsum : ‖∑ i : Fin n, (g t (Y i) • φ (X i) - g s (Y i) • φ (X i))‖ ≤
        L * dist t s * ∑ i : Fin n, ‖φ (X i)‖ := by
      rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hg_lip t ht s hs (Y i)) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by ring)
  have hdiff_pop : ‖∫ p, g t p.2 • φ p.1 ∂μ - ∫ p, g s p.2 • φ p.1 ∂μ‖ ≤
      L * (∫ p, ‖φ p.1‖ ∂μ) * dist t s := by
    rw [← integral_sub (hg_int t ht) (hg_int s hs)]
    calc ‖∫ p, (g t p.2 • φ p.1 - g s p.2 • φ p.1) ∂μ‖
      _ ≤ ∫ p, ‖g t p.2 • φ p.1 - g s p.2 • φ p.1‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ p, (L * dist t s) * ‖φ p.1‖ ∂μ :=
          integral_mono ((hg_int t ht).sub (hg_int s hs)).norm (hφ_int.const_mul _) fun p ↦ by
            rw [← sub_smul, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hg_lip t ht s hs p.2) (norm_nonneg _)
      _ = L * (∫ p, ‖φ p.1‖ ∂μ) * dist t s := by rw [integral_const_mul]; ring
  calc |‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i) • φ (X i) - ∫ p, g t p.2 • φ p.1 ∂μ‖ -
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g s (Y i) • φ (X i) - ∫ p, g s p.2 • φ p.1 ∂μ‖|
    _ ≤ ‖((n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i) • φ (X i) -
            (n : ℝ)⁻¹ • ∑ i : Fin n, g s (Y i) • φ (X i)) -
          (∫ p, g t p.2 • φ p.1 ∂μ - ∫ p, g s p.2 • φ p.1 ∂μ)‖ := by
        refine (abs_norm_sub_norm_le _ _).trans_eq ?_; congr 1; abel
    _ ≤ M * dist t s :=
        ((norm_sub_le _ _).trans (add_le_add hdiff_emp hdiff_pop)).trans_eq
          (by dsimp only [M]; ring)

private lemma exists_dense_seq_of_totallyBounded {S : Set T} (hS_tb : TotallyBounded S)
    {t₀ : T} (ht₀ : t₀ ∈ S) :
    ∃ u : ℕ → S, S ⊆ closure (Set.range fun k ↦ (u k : T)) := by
  choose C hC_sub hC_fin hC_cov using fun k : ℕ ↦
    Metric.exists_finite_isCover_of_totallyBounded (ε := (1 / (k + 1 : ℝ≥0))) (by positivity) hS_tb
  let D : Set T := insert t₀ (⋃ k : ℕ, C k)
  have hD_count : D.Countable := (Set.countable_iUnion fun k ↦ (hC_fin k).countable).insert t₀
  have hD_sub : D ⊆ S := Set.insert_subset ht₀ (Set.iUnion_subset hC_sub)
  obtain ⟨u0, hu0⟩ := hD_count.exists_eq_range (Set.insert_nonempty t₀ _)
  refine ⟨fun k ↦ ⟨u0 k, hD_sub (hu0 ▸ Set.mem_range_self k)⟩, fun t ht ↦ ?_⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨c, hcC, hdist⟩ := hC_cov k ht
  have hcD : c ∈ D := Set.mem_insert_of_mem t₀ (Set.mem_iUnion.mpr ⟨k, hcC⟩)
  rw [hu0] at hcD; obtain ⟨m, rfl⟩ := hcD
  refine ⟨u0 m, ⟨m, rfl⟩, lt_of_le_of_lt ?_ hk⟩
  have h1 : edist t (u0 m) ≤ ((1 / (k + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := hdist
  rw [edist_dist] at h1
  have h2 := ENNReal.toReal_mono ENNReal.coe_ne_top h1
  rw [ENNReal.toReal_ofReal dist_nonneg, ENNReal.coe_toReal] at h2
  exact h2.trans_eq (by push_cast; rfl)

private lemma iSup_eq_iSup_of_dense_range {S : Set T} {u : ℕ → S} {f : T → ℝ}
    (hf_cont : ContinuousOn f S) (hbdd : BddAbove (Set.range fun t : S ↦ f t))
    (hden : S ⊆ closure (Set.range fun k ↦ (u k : T))) :
    (⨆ t : S, f t) = ⨆ k : ℕ, f (u k) := by
  have : Nonempty S := ⟨u 0⟩
  have hbdd_u : BddAbove (Set.range fun k : ℕ ↦ f (u k)) :=
    hbdd.mono (by rintro _ ⟨k, rfl⟩; exact ⟨u k, rfl⟩)
  refine le_antisymm (ciSup_le fun t ↦ ?_) (ciSup_le fun k ↦ le_ciSup hbdd (u k))
  obtain ⟨v, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp (hden t.property)
  have hfv : Tendsto (fun m ↦ f (v m)) atTop (𝓝 (f t)) :=
    (hf_cont t t.property).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tend
        (Eventually.of_forall fun m ↦ by obtain ⟨k, hk⟩ := hv_mem m; exact hk ▸ (u k).property))
  refine le_of_tendsto hfv (Eventually.of_forall fun m ↦ ?_)
  obtain ⟨k, hk⟩ := hv_mem m; exact hk ▸ le_ciSup hbdd_u k

/-- Integrability (and in particular a.e. measurability) of the Hilbert-space empirical process
supremum $\omega \mapsto \sup_{t \in S} \|n^{-1}\sum_i g(t, Y_i(\omega))\varphi(X_i(\omega)) -
\mathbb{E}[g(t, Y_0)\varphi(X_0)]\|$ over a nonempty totally bounded set $S$ with uniformly
bounded $L$-Lipschitz weights. -/
theorem integrable_iSup_norm_hilbertEmpiricalProcess
    {S : Set T} (hS_tb : TotallyBounded S) {t₀ : T} (ht₀ : t₀ ∈ S) {D : ℝ}
    (hdiam : ∀ t ∈ S, dist t t₀ ≤ D)
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_map : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = μ)
    {φ : α → H} (hφ_lp : MemLp (fun p : α × β ↦ φ p.1) 2 μ)
    {g : T → β → ℝ} {B L : ℝ} (hL : 0 ≤ L)
    (hg_meas : ∀ t ∈ S, AEMeasurable (fun p : α × β ↦ g t p.2) μ)
    (hg_bdd : ∀ y : β, |g t₀ y| ≤ B)
    (hg_lip : ∀ t ∈ S, ∀ s ∈ S, ∀ y : β, |g t y - g s y| ≤ L * dist t s) :
    Integrable (fun ω ↦ ⨆ t : S, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i ω) • φ (X i ω) -
        ∫ p, g t p.2 • φ p.1 ∂μ‖) P := by
  have : IsProbabilityMeasure μ := ⟨by
    let i₀ : Fin n := ⟨0, hn⟩
    rw [← hXY_map i₀, Measure.map_apply_of_aemeasurable (hXY_meas i₀) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : Nonempty S := ⟨⟨t₀, ht₀⟩⟩
  have hφ_int : Integrable (fun p : α × β ↦ ‖φ p.1‖) μ := (hφ_lp.integrable one_le_two).norm
  have hg_bound : ∀ t ∈ S, ∀ y : β, |g t y| ≤ B + L * D := fun t ht y ↦ by
    have h1 := hg_lip t ht t₀ ht₀ y; have h2 := abs_sub_abs_le_abs_sub (g t y) (g t₀ y)
    have h3 : L * dist t t₀ ≤ L * D := mul_le_mul_of_nonneg_left (hdiam t ht) hL
    linarith [hg_bdd y]
  have hf_int : ∀ t ∈ S, Integrable (fun p : α × β ↦ g t p.2 • φ p.1) μ := fun t ht ↦
    (hφ_int.const_mul (B + L * D)).mono'
      ((hg_meas t ht).aestronglyMeasurable.smul hφ_lp.aestronglyMeasurable) (ae_of_all _ fun p ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hg_bound t ht p.2) (norm_nonneg _))
  let proc : T → Ω → ℝ := fun t ω ↦
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i ω) • φ (X i ω) - ∫ p, g t p.2 • φ p.1 ∂μ‖
  let dom : Ω → ℝ := fun ω ↦
    (B + L * D) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ + ∫ p, ‖φ p.1‖ ∂μ)
  have hdom_le : ∀ ω, ∀ t ∈ S, proc t ω ≤ dom ω := fun ω t ht ↦
    empNorm_le_envelope (μ := μ) (fun i ↦ X i ω) (fun i ↦ Y i ω) φ g hg_bound hφ_int hf_int ht
  have hdom_int : Integrable dom P := by
    have hcoord : ∀ i : Fin n, Integrable (fun ω ↦ ‖φ (X i ω)‖) P := fun i ↦
      (integrable_map_measure (hφ_int.aestronglyMeasurable.mono_ac (by rw [hXY_map i]))
        (hXY_meas i)).mp (by rw [hXY_map i]; exact hφ_int)
    exact (((integrable_finsetSum Finset.univ fun i _ ↦ hcoord i).const_mul _).add
      (integrable_const _)).const_mul _
  obtain ⟨u, hS_clos⟩ := exists_dense_seq_of_totallyBounded hS_tb ht₀
  have hsup_eq : ∀ ω, (⨆ t : S, proc t ω) = ⨆ k : ℕ, proc (u k) ω := fun ω ↦
    iSup_eq_iSup_of_dense_range
      (continuousOn_empiricalNorm_of_lipschitz (μ := μ) (fun i ↦ X i ω) (fun i ↦ Y i ω) φ g hL
        hg_lip hφ_int hf_int) ⟨dom ω, fun _ ⟨t, ht⟩ ↦ ht ▸ hdom_le ω t t.property⟩ hS_clos
  have hproc_aem : ∀ k : ℕ, AEMeasurable (fun ω ↦ proc (u k) ω) P := fun k ↦
    (((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((hf_int (u k) (u k).property).aestronglyMeasurable.mono_ac
        (by rw [hXY_map i])).comp_aemeasurable
        (hXY_meas i)).const_smul _).sub aestronglyMeasurable_const).norm.aemeasurable
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⨆ t : S, proc t ω) P := by
    simp_rw [hsup_eq]; exact (AEMeasurable.iSup hproc_aem).aestronglyMeasurable
  refine hdom_int.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  have hbdd : BddAbove (Set.range fun t : S ↦ proc t ω) :=
    ⟨dom ω, fun _ ⟨t, ht⟩ ↦ ht ▸ hdom_le ω t t.property⟩
  rw [Real.norm_of_nonneg (le_trans (norm_nonneg _) (le_ciSup hbdd ⟨t₀, ht₀⟩))]
  exact ciSup_le fun t ↦ hdom_le ω t t.property

variable [CompleteSpace H]

private lemma aestronglyMeasurable_sup'_of_finset {γ ι : Type*} [MeasurableSpace γ] {ν : Measure γ}
    {s : Finset ι} (hs : s.Nonempty) {g : ι → γ → ℝ}
    (hg : ∀ j ∈ s, AEStronglyMeasurable (g j) ν) :
    AEStronglyMeasurable (fun x ↦ s.sup' hs fun j ↦ g j x) ν := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have heq : (fun x ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun j ↦ g j x)) =
        fun x ↦ g a x ⊔ t.sup' hne (fun j ↦ g j x) := funext fun _ ↦ Finset.sup'_cons hne _
    rw [heq]
    exact (hg a (Finset.mem_cons_self a t)).sup (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

/-- **Uniform Hilbert-space empirical increment chaining bound**: for i.i.d. observations
$(X_i, Y_i) \sim \mu$ ($n > 0$), a totally bounded index set $S$ with $t_0 \in S$ and radius
$\mathrm{dist}(t, t_0) \le D$ ($D > 0$), $L$-Lipschitz weights $g : T \to \beta \to \mathbb{R}$,
and $\varphi \in L^2(\mu; H)$,
$\mathbb{E}\bigl[\sup_{t \in S} \|n^{-1}\sum_i (g(t, Y_i) - g(t_0, Y_i))\varphi(X_i) -
\mathbb{E}[(g(t, Y_0) - g(t_0, Y_0))\varphi(X_0)]\|\bigr] \le
(36 L / \sqrt{n}) \sqrt{\mathbb{E}[\|\varphi(X_0)\|^2]}\,J(D, S)$. -/
theorem integral_iSup_norm_hilbertEmpiricalIncrement_le
    {S : Set T} (hS_tb : TotallyBounded S) {t₀ : T} (ht₀ : t₀ ∈ S) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ t ∈ S, dist t t₀ ≤ D)
    (hint : IntegrableOn (shiftedMetricEntropyIntegrand S) (Set.Ioc 0 D))
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hXY_map : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = μ)
    {φ : α → H} (hφ_lp : MemLp (fun p : α × β ↦ φ p.1) 2 μ)
    {g : T → β → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg_meas : ∀ t ∈ S, AEMeasurable (fun p : α × β ↦ g t p.2) μ)
    (hg_lip : ∀ t ∈ S, ∀ s ∈ S, ∀ y : β, |g t y - g s y| ≤ L * dist t s) :
    ∫ ω, (⨆ t : S, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω) -
        ∫ p, (g t p.2 - g t₀ p.2) • φ p.1 ∂μ‖) ∂P ≤
      (36 * L / √(n : ℝ)) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * metricEntropyIntegral D S := by
  classical
  have : IsProbabilityMeasure μ := ⟨by
    let i₀ : Fin n := ⟨0, hn⟩
    rw [← hXY_map i₀, Measure.map_apply_of_aemeasurable (hXY_meas i₀) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hφ_int : Integrable (fun p : α × β ↦ ‖φ p.1‖) μ := (hφ_lp.integrable one_le_two).norm
  have hdiff_bd : ∀ t ∈ S, ∀ y : β, |g t y - g t₀ y| ≤ L * D := fun t ht y ↦
    (hg_lip t ht t₀ ht₀ y).trans (mul_le_mul_of_nonneg_left (hdiam t ht) hL)
  have hf_int : ∀ t ∈ S, Integrable (fun p : α × β ↦ (g t p.2 - g t₀ p.2) • φ p.1) μ := fun t ht ↦
    (hφ_int.const_mul (L * D)).mono'
      (((hg_meas t ht).sub (hg_meas t₀ ht₀)).aestronglyMeasurable.smul hφ_lp.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hdiff_bd t ht p.2) (norm_nonneg _))
  obtain ⟨u, hS_clos⟩ := exists_dense_seq_of_totallyBounded hS_tb ht₀
  let inc : T → Ω → ℝ := fun t ω ↦
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω) -
      ∫ p, (g t p.2 - g t₀ p.2) • φ p.1 ∂μ‖
  let dom : Ω → ℝ := fun ω ↦
    L * D * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ + ∫ p, ‖φ p.1‖ ∂μ)
  have hdom_le : ∀ ω, ∀ t ∈ S, inc t ω ≤ dom ω := fun ω t ht ↦
    empNorm_le_envelope (μ := μ) (fun i ↦ X i ω) (fun i ↦ Y i ω) φ (fun s y ↦ g s y - g t₀ y)
      hdiff_bd hφ_int hf_int ht
  have hdom_int : Integrable dom P := by
    have hcoord : ∀ i : Fin n, Integrable (fun ω ↦ ‖φ (X i ω)‖) P := fun i ↦
      (integrable_map_measure (hφ_int.aestronglyMeasurable.mono_ac (by rw [hXY_map i]))
        (hXY_meas i)).mp (by rw [hXY_map i]; exact hφ_int)
    exact (((integrable_finsetSum Finset.univ fun i _ ↦ hcoord i).const_mul _).add
      (integrable_const _)).const_mul _
  have hinc_meas : ∀ t ∈ S, AEStronglyMeasurable (inc t) P := fun t ht ↦
    (((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((hf_int t ht).aestronglyMeasurable.mono_ac (by rw [hXY_map i])).comp_aemeasurable
        (hXY_meas i)).const_smul _).sub aestronglyMeasurable_const).norm
  let F : ℕ → Finset T := fun m ↦ insert t₀ ((Finset.range (m + 1)).image fun k ↦ (u k : T))
  have hF_t0 : ∀ m, t₀ ∈ F m := fun m ↦ Finset.mem_insert_self _ _
  have hF_sub : ∀ m, (F m : Set T) ⊆ S := fun m t ht ↦ by
    rcases Finset.mem_insert.mp ht with rfl | hmem
    · exact ht₀
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem; exact (u k).property
  have hstep : ∀ m : ℕ, ∫ ω, (F m).sup' ⟨t₀, hF_t0 m⟩ (fun t ↦ inc t ω) ∂P ≤
      (36 * L / √(n : ℝ)) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * metricEntropyIntegral D S := fun m ↦ by
    have hsymm := integral_sup'_norm_empiricalProcess_le_two_mul_rademacher hn hXY_meas hXY_indep
      hXY_map ⟨t₀, hF_t0 m⟩ (f := fun t (p : α × β) ↦ (g t p.2 - g t₀ p.2) • φ p.1)
      (fun t ht ↦ hf_int t (hF_sub m ht))
    have hrad_int : Integrable (fun ω ↦ 𝔼 ε : Fin n → ℤˣ, (F m).sup' ⟨t₀, hF_t0 m⟩ fun t ↦
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) •
          (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω)‖) P := by
      have hcoord : ∀ t ∈ F m, ∀ i : Fin n, Integrable
          (fun ω ↦ (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω)) P := fun t ht i ↦
        (integrable_map_measure ((hf_int t (hF_sub m ht)).aestronglyMeasurable.mono_ac
          (by rw [hXY_map i])) (hXY_meas i)).mp (by rw [hXY_map i]; exact hf_int t (hF_sub m ht))
      have heq : (fun ω ↦ 𝔼 ε : Fin n → ℤˣ, (F m).sup' ⟨t₀, hF_t0 m⟩ fun t ↦
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) •
              (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω)‖) =
          fun ω ↦ (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ * ∑ ε : Fin n → ℤˣ,
            (F m).sup' ⟨t₀, hF_t0 m⟩ fun t ↦
              ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) •
                (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω)‖ := by
        ext ω; simp [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
      rw [heq]
      exact (integrable_finsetSum Finset.univ fun ε _ ↦
        integrable_sup'_of_finset ⟨t₀, hF_t0 m⟩ fun t ht ↦
          ((integrable_finsetSum Finset.univ fun i _ ↦
            (hcoord t ht i).smul ((ε i : ℤ) : ℝ)).smul (n : ℝ)⁻¹).norm).const_mul _
    have hpt_chain : ∀ ω, (𝔼 ε : Fin n → ℤˣ, (F m).sup' ⟨t₀, hF_t0 m⟩ fun t ↦
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) •
            (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω)‖) ≤
        (18 * (L / √(n : ℝ)) * metricEntropyIntegral D S) *
          √((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) := fun ω ↦
      (expect_sup'_norm_rademacher_lipschitz_le_metricEntropyIntegral hS_tb (hF_sub m) (hF_t0 m) hD
        (fun t ht ↦ hdiam t (hF_sub m ht)) hint hn (fun i ↦ φ (X i ω)) (fun t i ↦ g t (Y i ω)) hL
        fun t ht s hs i ↦ hg_lip t ht s hs (Y i ω)).trans_eq (by ring)
    have hrad_bd : ∫ ω, (𝔼 ε : Fin n → ℤˣ, (F m).sup' ⟨t₀, hF_t0 m⟩ fun t ↦
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) •
            (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω)‖) ∂P ≤
        (18 * (L / √(n : ℝ)) * metricEntropyIntegral D S) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) :=
      (integral_mono hrad_int ((integrable_sqrt_mean_sq hXY_meas hXY_map hφ_lp).const_mul _)
        hpt_chain).trans <| by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_sqrt_mean_sq_le hn hXY_meas hXY_map hφ_lp)
          (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hL (Real.sqrt_nonneg _)))
            (metricEntropyIntegral_nonneg D S))
    exact (hsymm.trans (mul_le_mul_of_nonneg_left hrad_bd zero_le_two)).trans_eq (by ring)
  have htend_pt : ∀ ω, Tendsto (fun m : ℕ ↦ (F m).sup' ⟨t₀, hF_t0 m⟩ fun t ↦ inc t ω) atTop
      (𝓝 (⨆ t : S, inc t ω)) := fun ω ↦ by
    have hcont : ContinuousOn (fun t : T ↦ inc t ω) S :=
      continuousOn_empiricalNorm_of_lipschitz (μ := μ) (fun i ↦ X i ω) (fun i ↦ Y i ω) φ
        (fun t y ↦ g t y - g t₀ y) hL
        (fun t ht s hs y ↦ by simpa [sub_sub_sub_cancel_right] using hg_lip t ht s hs y)
        hφ_int hf_int
    have hbdd : BddAbove (Set.range fun t : S ↦ inc t ω) :=
      ⟨dom ω, fun _ ⟨t, ht⟩ ↦ ht ▸ hdom_le ω t t.property⟩
    have hsup_eq : (⨆ t : S, inc t ω) = ⨆ k : ℕ, inc (u k) ω :=
      iSup_eq_iSup_of_dense_range hcont hbdd hS_clos
    rw [hsup_eq]
    have hmono : Monotone (fun m : ℕ ↦ (F m).sup' ⟨t₀, hF_t0 m⟩ fun t ↦ inc t ω) := fun m₁ m₂ hle ↦
      Finset.sup'_mono _ (Finset.insert_subset_insert _
        (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hle 1)))) ⟨t₀, hF_t0 m₁⟩
    refine tendsto_atTop_isLUB hmono ⟨?_, ?_⟩
    · rintro _ ⟨m, rfl⟩; refine Finset.sup'_le ⟨t₀, hF_t0 m⟩ _ fun t ht ↦ ?_
      rw [← hsup_eq]; exact le_ciSup hbdd ⟨t, hF_sub m ht⟩
    · intro b hb; refine ciSup_le fun k ↦ ?_
      have hk : (u k : T) ∈ F k := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      exact (Finset.le_sup' (fun t ↦ inc t ω) hk).trans (hb ⟨k, rfl⟩)
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence dom
    (fun m ↦ aestronglyMeasurable_sup'_of_finset ⟨t₀, hF_t0 m⟩ fun t ht ↦ hinc_meas t (hF_sub m ht))
    hdom_int (fun m ↦ ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (le_trans (norm_nonneg _)
      (Finset.le_sup' (fun t ↦ inc t ω) (hF_t0 m)))).trans_le
      (Finset.sup'_le ⟨t₀, hF_t0 m⟩ _ fun t ht ↦ hdom_le ω t (hF_sub m ht)))
    (ae_of_all _ htend_pt)) (Eventually.of_forall hstep)

/-- **Global uniform Hilbert-space empirical chaining bound**: for i.i.d. observations
$(X_i, Y_i) \sim \mu$ ($n > 0$), a totally bounded index set $S$ with basepoint $t_0 \in S$ and
radius $\mathrm{dist}(t, t_0) \le D$ ($D > 0$), $L$-Lipschitz weights $g : T \to \beta \to
\mathbb{R}$ bounded by $B$ at $t_0$, and $\varphi \in L^2(\mu; H)$,
$\mathbb{E}\bigl[\sup_{t \in S} \|n^{-1}\sum_i g(t, Y_i)\varphi(X_i) -
\mathbb{E}[g(t, Y_0)\varphi(X_0)]\|\bigr] \le
(36 / \sqrt{n}) \sqrt{\mathbb{E}[\|\varphi(X_0)\|^2]}\,(B + L\,J(D, S))$. -/
theorem integral_iSup_norm_hilbertEmpiricalProcess_le
    {S : Set T} (hS_tb : TotallyBounded S) {t₀ : T} (ht₀ : t₀ ∈ S) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ t ∈ S, dist t t₀ ≤ D)
    (hint : IntegrableOn (shiftedMetricEntropyIntegrand S) (Set.Ioc 0 D))
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hXY_map : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = μ)
    {φ : α → H} (hφ_lp : MemLp (fun p : α × β ↦ φ p.1) 2 μ)
    {g : T → β → ℝ} {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hg_meas : ∀ t ∈ S, AEMeasurable (fun p : α × β ↦ g t p.2) μ)
    (hg_bdd : ∀ y : β, |g t₀ y| ≤ B)
    (hg_lip : ∀ t ∈ S, ∀ s ∈ S, ∀ y : β, |g t y - g s y| ≤ L * dist t s) :
    ∫ ω, (⨆ t : S, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i ω) • φ (X i ω) -
        ∫ p, g t p.2 • φ p.1 ∂μ‖) ∂P ≤
      (36 / √(n : ℝ)) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * (B + L * metricEntropyIntegral D S) := by
  have : IsProbabilityMeasure μ := ⟨by
    let i₀ : Fin n := ⟨0, hn⟩
    rw [← hXY_map i₀, Measure.map_apply_of_aemeasurable (hXY_meas i₀) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hφ_int : Integrable (fun p : α × β ↦ ‖φ p.1‖) μ := (hφ_lp.integrable one_le_two).norm
  have hgt0_int : Integrable (fun p : α × β ↦ g t₀ p.2 • φ p.1) μ :=
    (hφ_int.const_mul B).mono'
      ((hg_meas t₀ ht₀).aestronglyMeasurable.smul hφ_lp.aestronglyMeasurable) (ae_of_all _ fun p ↦
        by rw [norm_smul, Real.norm_eq_abs]
           exact mul_le_mul_of_nonneg_right (hg_bdd p.2) (norm_nonneg _))
  have hg_int : ∀ t ∈ S, Integrable (fun p : α × β ↦ g t p.2 • φ p.1) μ := fun t ht ↦
    (hφ_int.const_mul (B + L * D)).mono'
      ((hg_meas t ht).aestronglyMeasurable.smul hφ_lp.aestronglyMeasurable) (ae_of_all _ fun p ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        have hbd : |g t p.2| ≤ B + L * D := by
          have h1 := hg_lip t ht t₀ ht₀ p.2; have h2 := abs_sub_abs_le_abs_sub (g t p.2) (g t₀ p.2)
          have h3 : L * dist t t₀ ≤ L * D := mul_le_mul_of_nonneg_left (hdiam t ht) hL
          linarith [hg_bdd p.2]
        exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
  let base : Ω → ℝ := fun ω ↦
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t₀ (Y i ω) • φ (X i ω) - ∫ p, g t₀ p.2 • φ p.1 ∂μ‖
  let supInc : Ω → ℝ := fun ω ↦
    ⨆ t : S, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω) -
      ∫ p, (g t p.2 - g t₀ p.2) • φ p.1 ∂μ‖
  have hproc_int := integrable_iSup_norm_hilbertEmpiricalProcess hS_tb ht₀ hdiam hn hXY_meas
    hXY_map hφ_lp hL hg_meas hg_bdd hg_lip
  have hinc_int : Integrable supInc P := by
    simpa only [sub_self, abs_zero] using integrable_iSup_norm_hilbertEmpiricalProcess
      (g := fun t y ↦ g t y - g t₀ y) (B := 0) hS_tb ht₀ hdiam hn hXY_meas hXY_map hφ_lp hL
      (fun t ht ↦ (hg_meas t ht).sub (hg_meas t₀ ht₀)) (fun _ ↦ by simp)
      (fun t ht s hs y ↦ by simpa [sub_sub_sub_cancel_right] using hg_lip t ht s hs y)
  have hbase_int : Integrable base P := by
    have hcoord : ∀ i : Fin n, Integrable (fun ω ↦ g t₀ (Y i ω) • φ (X i ω)) P := fun i ↦
      (integrable_map_measure (hgt0_int.aestronglyMeasurable.mono_ac (by rw [hXY_map i]))
        (hXY_meas i)).mp (by rw [hXY_map i]; exact hgt0_int)
    exact (((integrable_finsetSum Finset.univ fun i _ ↦ hcoord i).smul _).sub
      (integrable_const _)).norm
  have hbase_le : ∫ ω, base ω ∂P ≤ (2 / √(n : ℝ)) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * B := by
    have hsymm := integral_sup'_norm_empiricalProcess_le_two_mul_rademacher hn hXY_meas hXY_indep
      hXY_map (Finset.singleton_nonempty ()) (f := fun _ (p : α × β) ↦ g t₀ p.2 • φ p.1)
      (fun _ _ ↦ hgt0_int)
    simp only [Finset.sup'_singleton] at hsymm
    have hrad_int : Integrable (fun ω ↦ 𝔼 ε : Fin n → ℤˣ,
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • g t₀ (Y i ω) • φ (X i ω)‖) P := by
      have hcoord : ∀ i : Fin n, Integrable (fun ω ↦ g t₀ (Y i ω) • φ (X i ω)) P := fun i ↦
        (integrable_map_measure (hgt0_int.aestronglyMeasurable.mono_ac (by rw [hXY_map i]))
          (hXY_meas i)).mp (by rw [hXY_map i]; exact hgt0_int)
      have heq : (fun ω ↦ 𝔼 ε : Fin n → ℤˣ,
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • g t₀ (Y i ω) • φ (X i ω)‖) =
          fun ω ↦ (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ * ∑ ε : Fin n → ℤˣ,
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • g t₀ (Y i ω) • φ (X i ω)‖ := by
        ext ω; simp [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
      rw [heq]
      exact (integrable_finsetSum Finset.univ fun ε _ ↦
        ((integrable_finsetSum Finset.univ fun i _ ↦
          (hcoord i).smul ((ε i : ℤ) : ℝ)).smul _).norm).const_mul _
    have hpt : ∀ ω, (𝔼 ε : Fin n → ℤˣ,
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • g t₀ (Y i ω) • φ (X i ω)‖) ≤
        (B / √(n : ℝ)) * √((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) := fun ω ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hrw : ∀ ε : Fin n → ℤˣ,
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • g t₀ (Y i ω) • φ (X i ω)‖ =
          ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • (((n : ℝ)⁻¹ * g t₀ (Y i ω)) • φ (X i ω))‖ := fun ε ↦ by
        congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
      simp_rw [hrw]; refine (expect_norm_rademacherSum_le _).trans ?_
      have hsum : ∑ i : Fin n, ‖((n : ℝ)⁻¹ * g t₀ (Y i ω)) • φ (X i ω)‖ ^ 2 ≤
          (B / √(n : ℝ)) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ ^ 2) := by
        rw [div_pow, Real.sq_sqrt hn_pos.le, show B ^ 2 / n * ((n : ℝ)⁻¹ * ∑ i, ‖φ (X i ω)‖ ^ 2) =
          ((n : ℝ)⁻¹ * B) ^ 2 * ∑ i, ‖φ (X i ω)‖ ^ 2 by field_simp [hn_pos.ne'], Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, mul_pow, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hg_bdd (Y i ω)) (inv_nonneg.mpr hn_pos.le)) 2) (sq_nonneg _)
      exact (Real.sqrt_le_sqrt hsum).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    have hrad_bd : ∫ ω, (𝔼 ε : Fin n → ℤˣ,
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ((ε i : ℤ) : ℝ) • g t₀ (Y i ω) • φ (X i ω)‖) ∂P ≤
        (B / √(n : ℝ)) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) :=
      (integral_mono hrad_int ((integrable_sqrt_mean_sq hXY_meas hXY_map hφ_lp).const_mul _)
        hpt).trans <| by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_sqrt_mean_sq_le hn hXY_meas hXY_map hφ_lp)
          (by positivity)
    exact (hsymm.trans (mul_le_mul_of_nonneg_left hrad_bd zero_le_two)).trans_eq (by ring)
  have hpt_tri : ∀ ω, (⨆ t : S, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i ω) • φ (X i ω) -
        ∫ p, g t p.2 • φ p.1 ∂μ‖) ≤ base ω + supInc ω := fun ω ↦ by
    have : Nonempty S := ⟨⟨t₀, ht₀⟩⟩
    have hf_sub : ∀ t ∈ S, Integrable (fun p : α × β ↦ (g t p.2 - g t₀ p.2) • φ p.1) μ :=
      fun t ht ↦ by
        have hsub : (fun p : α × β ↦ (g t p.2 - g t₀ p.2) • φ p.1) =
            (fun p ↦ g t p.2 • φ p.1) - (fun p ↦ g t₀ p.2 • φ p.1) := funext fun p ↦ sub_smul _ _ _
        rw [hsub]; exact (hg_int t ht).sub hgt0_int
    have hbdd_inc : BddAbove (Set.range fun t : S ↦
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω) -
          ∫ p, (g t p.2 - g t₀ p.2) • φ p.1 ∂μ‖) := by
      refine ⟨L * D * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ + ∫ p, ‖φ p.1‖ ∂μ), ?_⟩
      rintro _ ⟨t, rfl⟩
      exact empNorm_le_envelope (μ := μ) (fun i ↦ X i ω) (fun i ↦ Y i ω) φ
        (fun s y ↦ g s y - g t₀ y)
        (fun s hs y ↦ (hg_lip s hs t₀ ht₀ y).trans (mul_le_mul_of_nonneg_left (hdiam s hs) hL))
        hφ_int hf_sub t.property
    refine ciSup_le fun t ↦ ?_
    have hsplit : (n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i ω) • φ (X i ω) - ∫ p, g t p.2 • φ p.1 ∂μ =
        ((n : ℝ)⁻¹ • ∑ i : Fin n, g t₀ (Y i ω) • φ (X i ω) - ∫ p, g t₀ p.2 • φ p.1 ∂μ) +
        ((n : ℝ)⁻¹ • ∑ i : Fin n, (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω) -
          ∫ p, (g t p.2 - g t₀ p.2) • φ p.1 ∂μ) := by
      have hint_eq : ∫ p, (g t p.2 - g t₀ p.2) • φ p.1 ∂μ =
          ∫ p, g t p.2 • φ p.1 ∂μ - ∫ p, g t₀ p.2 • φ p.1 ∂μ := by
        simp_rw [sub_smul]; exact integral_sub (hg_int t t.property) hgt0_int
      have hsum_eq : ∑ i : Fin n, (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω) =
          ∑ i : Fin n, g t (Y i ω) • φ (X i ω) - ∑ i : Fin n, g t₀ (Y i ω) • φ (X i ω) := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
      rw [hint_eq, hsum_eq, smul_sub]; abel
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add_right (le_ciSup hbdd_inc t) _)
  have hinc_le := integral_iSup_norm_hilbertEmpiricalIncrement_le hS_tb ht₀ hD hdiam hint hn
    hXY_meas hXY_indep hXY_map hφ_lp hL hg_meas hg_lip
  calc ∫ ω, (⨆ t : S, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i ω) • φ (X i ω) -
          ∫ p, g t p.2 • φ p.1 ∂μ‖) ∂P
    _ ≤ ∫ ω, base ω ∂P + ∫ ω, supInc ω ∂P :=
        (integral_mono hproc_int (hbase_int.add hinc_int) hpt_tri).trans_eq
          (integral_add hbase_int hinc_int)
    _ ≤ (2 / √(n : ℝ)) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * B +
          (36 * L / √(n : ℝ)) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * metricEntropyIntegral D S :=
        add_le_add hbase_le hinc_le
    _ ≤ (36 / √(n : ℝ)) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * (B + L * metricEntropyIntegral D S) := by
        have hnn : 0 ≤ (√(n : ℝ))⁻¹ * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * B := by positivity
        nlinarith [show (2 / √(n : ℝ)) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * B =
            2 * ((√(n : ℝ))⁻¹ * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * B) by ring,
          show (36 / √(n : ℝ)) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * (B + L * metricEntropyIntegral D S) =
            36 * ((√(n : ℝ))⁻¹ * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * B) +
              (36 * L / √(n : ℝ)) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * metricEntropyIntegral D S by ring]

/-- **Local ball increment Hilbert-space chaining bound** with change of variables
$u = \delta \varepsilon$: on a totally bounded open ball $B(t_0, \delta)$ ($\delta > 0$),
$\mathbb{E}\bigl[\sup_{t \in B(t_0, \delta)} \|n^{-1}\sum_i (g(t, Y_i) - g(t_0, Y_i))\varphi(X_i) -
\mathbb{E}[(g(t, Y_0) - g(t_0, Y_0))\varphi(X_0)]\|\bigr] \le
(36 L \delta / \sqrt{n}) \sqrt{\mathbb{E}[\|\varphi(X_0)\|^2]}
\int_{(0, 1]} \sqrt{1 + \log N(\delta \varepsilon, B(t_0, \delta))}\,\mathrm{d}\varepsilon$. -/
theorem integral_iSup_norm_hilbertEmpiricalIncrement_ball_le
    {t₀ : T} {δ : ℝ} (hδ : 0 < δ) (hball_tb : TotallyBounded (Metric.ball t₀ δ))
    (hint : IntegrableOn
      (fun ε : ℝ ↦ shiftedMetricEntropyIntegrand (Metric.ball t₀ δ) (δ * ε)) (Set.Ioc 0 1))
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → α} {Y : Fin n → Ω → β}
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hXY_map : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = μ)
    {φ : α → H} (hφ_lp : MemLp (fun p : α × β ↦ φ p.1) 2 μ)
    {g : T → β → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg_meas : ∀ t ∈ Metric.ball t₀ δ, AEMeasurable (fun p : α × β ↦ g t p.2) μ)
    (hg_lip : ∀ t ∈ Metric.ball t₀ δ, ∀ s ∈ Metric.ball t₀ δ, ∀ y : β,
      |g t y - g s y| ≤ L * dist t s) :
    ∫ ω, (⨆ t : Metric.ball t₀ δ,
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (g t (Y i ω) - g t₀ (Y i ω)) • φ (X i ω) -
          ∫ p, (g t p.2 - g t₀ p.2) • φ p.1 ∂μ‖) ∂P ≤
      (36 * L * δ / √(n : ℝ)) * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) *
        ∫ ε in Set.Ioc 0 1, shiftedMetricEntropyIntegrand (Metric.ball t₀ δ) (δ * ε) := by
  have hint_δ : IntegrableOn (shiftedMetricEntropyIntegrand (Metric.ball t₀ δ)) (Set.Ioc 0 δ) :=
    (integrableOn_shiftedMetricEntropyIntegrand_mul_left_iff hδ (Metric.ball t₀ δ)).mp hint
  have hcov_change := metricEntropyIntegral_eq_mul_integral_rescale hδ.le (Metric.ball t₀ δ)
  exact (integral_iSup_norm_hilbertEmpiricalIncrement_le hball_tb (Metric.mem_ball_self hδ) hδ
    (fun t ht ↦ (Metric.mem_ball.mp ht).le) hint_δ hn hXY_meas hXY_indep hXY_map hφ_lp hL hg_meas
    hg_lip).trans_eq (by rw [hcov_change]; ring)

/-- **$O_P(n^{-1/2})$ uniform tightness** of the Hilbert-space empirical process over a nonempty
totally bounded set $S$ with finite Dudley metric entropy integral. -/
theorem isTightFamily_sqrt_mul_iSup_norm_hilbertEmpiricalProcess
    {S : Set T} (hS_tb : TotallyBounded S) {t₀ : T} (ht₀ : t₀ ∈ S) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ t ∈ S, dist t t₀ ≤ D)
    (hint : IntegrableOn (shiftedMetricEntropyIntegrand S) (Set.Ioc 0 D))
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (hXY_meas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hXY_map : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = μ)
    {φ : α → H} (hφ_lp : MemLp (fun p : α × β ↦ φ p.1) 2 μ)
    {g : T → β → ℝ} {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hg_meas : ∀ t ∈ S, AEMeasurable (fun p : α × β ↦ g t p.2) μ)
    (hg_bdd : ∀ y : β, |g t₀ y| ≤ B)
    (hg_lip : ∀ t ∈ S, ∀ s ∈ S, ∀ y : β, |g t y - g s y| ≤ L * dist t s) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) *
      ⨆ t : S, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i ω) • φ (X i ω) -
        ∫ p, g t p.2 • φ p.1 ∂μ‖) := by
  have : IsProbabilityMeasure μ := ⟨by
    rw [← hXY_map 0, Measure.map_apply_of_aemeasurable (hXY_meas 0) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hφ_int : Integrable (fun p : α × β ↦ ‖φ p.1‖) μ := (hφ_lp.integrable one_le_two).norm
  have hg_bound : ∀ t ∈ S, ∀ y : β, |g t y| ≤ B + L * D := fun t ht y ↦ by
    have h1 := hg_lip t ht t₀ ht₀ y; have h2 := abs_sub_abs_le_abs_sub (g t y) (g t₀ y)
    have h3 : L * dist t t₀ ≤ L * D := mul_le_mul_of_nonneg_left (hdiam t ht) hL
    linarith [hg_bdd y]
  have hf_int : ∀ t ∈ S, Integrable (fun p : α × β ↦ g t p.2 • φ p.1) μ := fun t ht ↦
    (hφ_int.const_mul (B + L * D)).mono'
      ((hg_meas t ht).aestronglyMeasurable.smul hφ_lp.aestronglyMeasurable) (ae_of_all _ fun p ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hg_bound t ht p.2) (norm_nonneg _))
  have hint_proc : ∀ n : ℕ, 0 < n → Integrable (fun ω ↦ ⨆ t : S,
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i ω) • φ (X i ω) - ∫ p, g t p.2 • φ p.1 ∂μ‖) P :=
    fun n hn ↦ integrable_iSup_norm_hilbertEmpiricalProcess hS_tb ht₀ hdiam hn
      (fun i ↦ hXY_meas i) (fun i ↦ hXY_map i) hφ_lp hL hg_meas hg_bdd hg_lip
  refine isTightFamily_of_lintegral_rpow_le (r := 1) zero_lt_one
    (eventually_atTop.mpr ⟨1, fun n hn ↦
      ((hint_proc n (Nat.succ_le_iff.mp hn)).const_mul √(n : ℝ)).aestronglyMeasurable.eNorm⟩)
    ⟨ENNReal.ofReal (36 * √(∫ p, ‖φ p.1‖ ^ 2 ∂μ) * (B + L * metricEntropyIntegral D S)),
      ENNReal.ofReal_ne_top, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
  have hsqrt_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hproc_nn : ∀ ω, 0 ≤ ⨆ t : S,
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i ω) • φ (X i ω) - ∫ p, g t p.2 • φ p.1 ∂μ‖ := fun ω ↦ by
    have hbdd : BddAbove (Set.range fun t : S ↦
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i ω) • φ (X i ω) - ∫ p, g t p.2 • φ p.1 ∂μ‖) := by
      refine ⟨(B + L * D) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X i ω)‖ + ∫ p, ‖φ p.1‖ ∂μ), ?_⟩
      rintro _ ⟨t, rfl⟩
      exact empNorm_le_envelope (μ := μ) (fun i ↦ X i ω) (fun i ↦ Y i ω) φ g hg_bound hφ_int
        hf_int t.property
    exact le_trans (norm_nonneg _) (le_ciSup hbdd ⟨t₀, ht₀⟩)
  have heq : ∀ ω, ‖√(n : ℝ) * ⨆ t : S, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i ω) • φ (X i ω) -
        ∫ p, g t p.2 • φ p.1 ∂μ‖‖ₑ ^ (1 : ℝ) =
      ENNReal.ofReal (√(n : ℝ) * ⨆ t : S, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g t (Y i ω) • φ (X i ω) -
        ∫ p, g t p.2 • φ p.1 ∂μ‖) := fun ω ↦ by
    rw [ENNReal.rpow_one, ← ofReal_norm,
      Real.norm_of_nonneg (mul_nonneg hsqrt_pos.le (hproc_nn ω))]
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal ((hint_proc n hn_pos).const_mul √(n : ℝ))
    (ae_of_all _ fun ω ↦ mul_nonneg hsqrt_pos.le (hproc_nn ω)), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmain := integral_iSup_norm_hilbertEmpiricalProcess_le hS_tb ht₀ hD hdiam hint hn_pos
    (fun i ↦ hXY_meas i) (hXY_indep.precomp Fin.val_injective) (fun i ↦ hXY_map i)
    hφ_lp hB hL hg_meas hg_bdd hg_lip
  exact (mul_le_mul_of_nonneg_left hmain hsqrt_pos.le).trans_eq (by field_simp [hsqrt_pos.ne'])

end UniformHilbertEmpirical
end HilbertDudleyChaining

/-! ### 3. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Negative covering-number witness: the non-totally-bounded discrete space $\mathbb{N}$ has
infinite $(1/2)$-covering number `Metric.coveringNumber (1 / 2) Set.univ = ⊤`. -/
theorem coveringNumber_nat_univ_eq_top :
    Metric.coveringNumber ((1 / 2 : ℝ≥0)) (Set.univ : Set ℕ) = ⊤ := by
  rw [Metric.coveringNumber, iInf_eq_top]; intro C
  rw [iInf_eq_top]; intro _; rw [iInf_eq_top]; intro hcov
  rw [Set.encard_eq_top_iff]
  refine Set.infinite_of_forall_exists_gt fun m ↦ ?_
  obtain ⟨c, hcC, hdist⟩ := hcov (Set.mem_univ (m + 1))
  have hdist_r : dist (m + 1 : ℕ) c ≤ (1 / 2 : ℝ) := by
    have h1 : edist (m + 1 : ℕ) c ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := hdist
    rw [edist_dist] at h1
    have h2 := ENNReal.toReal_mono ENNReal.coe_ne_top h1
    simpa [ENNReal.toReal_ofReal dist_nonneg] using h2
  have hce : c = m + 1 := by
    rw [Nat.dist_eq] at hdist_r; by_contra hne
    have h1 : (1 : ℝ) ≤ |((m + 1 : ℕ) : ℝ) - (c : ℝ)| := by
      have : ((m + 1 : ℕ) : ℤ) ≠ (c : ℤ) := by exact_mod_cast (Ne.symm hne)
      have hint : (1 : ℤ) ≤ |((m + 1 : ℕ) : ℤ) - (c : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr this)
      exact_mod_cast hint
    linarith
  exact ⟨c, hcC, hce ▸ Nat.lt_succ_self m⟩

private lemma coveringNumber_Icc_le_two_div {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((Metric.coveringNumber (Real.toNNReal ε) (Set.Icc (0 : ℝ) 1)).toNat : ℝ) ≤ 2 / ε := by
  let N : ℕ := Nat.ceil (1 / (2 * ε))
  have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  let pt : Fin N → ℝ := fun k ↦ min 1 ((2 * (k : ℝ) + 1) * ε)
  have hC_sub : Set.range pt ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨k, rfl⟩; exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hC_cov : Metric.IsCover (Real.toNNReal ε) (Set.Icc (0 : ℝ) 1) (Set.range pt) := by
    intro x hx
    let k0 : ℕ := min (N - 1) ⌊x / (2 * ε)⌋₊
    have hk0_lt : k0 < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN_pos zero_lt_one)
    refine ⟨pt ⟨k0, hk0_lt⟩, ⟨⟨k0, hk0_lt⟩, rfl⟩, ?_⟩
    change edist x (pt ⟨k0, hk0_lt⟩) ≤ (Real.toNNReal ε : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le]
    refine ENNReal.ofReal_le_ofReal ?_; rw [Real.dist_eq]
    have hfl : (⌊x / (2 * ε)⌋₊ : ℝ) * (2 * ε) ≤ x :=
      (le_div_iff₀ (by positivity : 0 < 2 * ε)).mp (Nat.floor_le (div_nonneg hx.1 (by positivity)))
    have hfu : x < (⌊x / (2 * ε)⌋₊ + 1 : ℝ) * (2 * ε) :=
      (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp (Nat.lt_floor_add_one _)
    have h2N : 1 ≤ (N : ℝ) * (2 * ε) :=
      (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp (Nat.le_ceil _)
    by_cases hcmp : ⌊x / (2 * ε)⌋₊ ≤ N - 1
    · have hk0_eq : k0 = ⌊x / (2 * ε)⌋₊ := min_eq_right hcmp
      by_cases hmin : (2 * (k0 : ℝ) + 1) * ε ≤ 1
      · simp only [pt, min_eq_right hmin]; rw [hk0_eq]
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · simp only [pt, min_eq_left (le_of_not_ge hmin)]
        exact abs_le.mpr ⟨by rw [hk0_eq] at hmin; nlinarith [hx.2], by linarith [hx.2]⟩
    · have hk0_eq : k0 = N - 1 := min_eq_left (le_of_not_ge hcmp)
      have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        simpa only [Nat.cast_one] using Nat.cast_sub hN_pos
      have hge : (N : ℝ) ≤ (⌊x / (2 * ε)⌋₊ : ℝ) := by
        exact_mod_cast (by omega : N ≤ ⌊x / (2 * ε)⌋₊)
      by_cases hmin : (2 * (k0 : ℝ) + 1) * ε ≤ 1
      · simp only [pt, min_eq_right hmin]
        exact abs_le.mpr ⟨by rw [hk0_eq, hN_cast]; nlinarith [hx.2],
          by rw [hk0_eq, hN_cast]; nlinarith [hx.2]⟩
      · simp only [pt, min_eq_left (le_of_not_ge hmin)]
        exact abs_le.mpr ⟨by nlinarith [hx.2], by linarith [hx.2]⟩
  have hcov_le : Metric.coveringNumber (Real.toNNReal ε) (Set.Icc (0 : ℝ) 1) ≤ (N : ℕ∞) := by
    refine (hC_cov.coveringNumber_le_encard hC_sub).trans ?_
    have hfin : (Set.range pt).encard ≤ (Finset.univ.image pt : Set ℝ).encard :=
      Set.encard_le_encard fun _ ⟨k, hk⟩ ↦
        hk ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem pt (Finset.mem_univ k))
    refine hfin.trans ?_; rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (Finset.card_image_le.trans_eq (by simp))
  have htoNat : (Metric.coveringNumber (Real.toNNReal ε) (Set.Icc (0 : ℝ) 1)).toNat ≤ N :=
    Nat.cast_le.mp ((ENat.natCast_toNat (hcov_le.trans_lt (ENat.natCast_lt_top N)).ne).symm ▸
      hcov_le)
  have hN_le : (N : ℝ) ≤ 2 / ε := (Nat.ceil_lt_add_one (by positivity)).le.trans <| by
    rw [div_add_one (by positivity : (2 * ε) ≠ 0), div_le_div_iff₀ (by positivity) hε]; nlinarith
  exact (Nat.cast_le.mpr htoNat).trans hN_le

private lemma integrableOn_metricEntropyIntegrand_Icc :
    IntegrableOn (shiftedMetricEntropyIntegrand (Set.Icc (0 : ℝ) 1)) (Set.Ioc 0 1) := by
  have hIcc_tb : TotallyBounded (Set.Icc (0 : ℝ) 1) := isCompact_Icc.totallyBounded
  have hdom_int : IntegrableOn (fun ε : ℝ ↦ √(2 * ε⁻¹)) (Set.Ioc 0 1) := by
    have hr : IntegrableOn (fun ε : ℝ ↦ ε ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine IntegrableOn.congr_fun (hr.const_mul √2) (fun ε (hε : ε ∈ Set.Ioc 0 1) ↦ ?_)
      measurableSet_Ioc
    rw [Real.sqrt_mul zero_le_two]; congr 1
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hε.1.le, ← Real.rpow_neg hε.1.le]
  refine hdom_int.mono' (aestronglyMeasurable_shiftedMetricEntropyIntegrand_Ioc hIcc_tb le_rfl) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun ε hε ↦ ?_
  rw [Real.norm_of_nonneg (shiftedMetricEntropyIntegrand_nonneg _ _),
    shiftedMetricEntropyIntegrand_def]; have hε_pos : 0 < ε := hε.1
  have hpos_cov :
      0 < ((Metric.coveringNumber (Real.toNNReal ε) (Set.Icc (0 : ℝ) 1)).toNat : ℝ) :=
    Nat.cast_pos.mpr <| Nat.pos_of_ne_zero fun h0 ↦
      (Metric.coveringNumber_pos_iff.mpr ⟨0, left_mem_Icc.mpr zero_le_one⟩).ne'
        ((ENat.natCast_toNat (coveringNumber_ne_top_of_totallyBounded hIcc_tb
          (Real.toNNReal_pos.mpr hε_pos))).symm.trans (by simp [h0]))
  have hlog_le : Real.log ((Metric.coveringNumber (Real.toNNReal ε)
      (Set.Icc (0 : ℝ) 1)).toNat : ℝ) ≤ Real.log (2 / ε) :=
    Real.log_le_log hpos_cov (coveringNumber_Icc_le_two_div hε_pos hε.2)
  have hlog_sub : Real.log (2 / ε) ≤ 2 / ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
  exact Real.sqrt_le_sqrt (by rw [div_eq_mul_inv] at hlog_sub hlog_le; linarith)

private lemma witness_rademacher_tight :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ i, AEMeasurable (X i) P) ∧ (∃ x₁ x₂, φ x₁ ≠ φ x₂) ∧
      IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) *
        ⨆ t : Set.Icc (0 : ℝ) 1,
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (t : ℝ) • φ (X i ω) -
            ∫ ω', (t : ℝ) • φ (X 0 ω') ∂P‖) := by
  let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![x, 0]
  have hX_meas : ∀ i : ℕ, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_indep : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hX_map : ∀ i : ℕ, P.map (X i) = ν := fun i ↦ (measurePreserving_eval_infinitePi _ i).map_eq
  have hφ_cont : Continuous φ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun j ↦ by fin_cases j <;> [exact continuous_id; exact continuous_const])
  have hφ_ne : φ 0 ≠ φ 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [φ] at h0
  let μ : Measure (ℝ × Unit) := ν.prod (Measure.dirac ())
  let pair : ℝ → ℝ × Unit := fun x ↦ (x, ())
  have hpair_m : Measurable pair := measurable_id.prodMk measurable_const
  have hXY_meas : ∀ i : ℕ, AEMeasurable (fun ω ↦ (X i ω, ())) P := fun i ↦
    (hpair_m.comp (hX_meas i)).aemeasurable
  have hXY_indep : iIndepFun (fun i ω ↦ (X i ω, ())) P :=
    hX_indep.comp (fun _ ↦ pair) (fun _ ↦ hpair_m)
  have hXY_map : ∀ i : ℕ, P.map (fun ω ↦ (X i ω, ())) = μ := fun i ↦ by
    change P.map (pair ∘ X i) = μ
    rw [← Measure.map_map hpair_m (hX_meas i), hX_map i]
    ext s hs
    rw [Measure.map_apply hpair_m hs, Measure.prod_apply hs]
    have hdir : ∀ x : ℝ, Measure.dirac () (Prod.mk x ⁻¹' s) = Set.indicator (pair ⁻¹' s) 1 x := by
      intro x
      by_cases hx : (x, ()) ∈ s
      · have hmem : x ∈ pair ⁻¹' s := hx
        rw [Set.indicator_of_mem hmem, Pi.one_apply,
          Measure.dirac_apply' _ (measurable_prodMk_left hs)]
        simp [hx]
      · have hnmem : x ∉ pair ⁻¹' s := hx
        rw [Set.indicator_of_notMem hnmem,
          Measure.dirac_apply' _ (measurable_prodMk_left hs)]
        simp [hx]
    simp_rw [hdir]
    simp [lintegral_indicator (hpair_m hs)]
  have hφ_lp : MemLp (fun p : ℝ × Unit ↦ φ p.1) 2 μ := by
    refine MemLp.of_bound (hφ_cont.comp continuous_fst).aestronglyMeasurable 1 ?_
    have hrad_ae : ∀ᵐ x ∂ν, x = 1 ∨ x = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := Measure.dirac ())).ae
      hrad_ae] with p hp
    have hnorm : ‖φ p.1‖ = |p.1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [φ, Real.sqrt_sq_eq_abs]
    rw [hnorm]; rcases hp with h | h <;> simp [h]
  have htight := isTightFamily_sqrt_mul_iSup_norm_hilbertEmpiricalProcess
    (P := P) (μ := μ) (S := Set.Icc (0 : ℝ) 1) isCompact_Icc.totallyBounded
    (left_mem_Icc.mpr zero_le_one) zero_lt_one
    (fun t ht ↦ by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2)
    integrableOn_metricEntropyIntegrand_Icc hXY_meas hXY_indep hXY_map hφ_lp
    (g := fun (t : ℝ) (_ : Unit) ↦ t) (B := 0) (L := 1) le_rfl zero_le_one
    (fun _ _ ↦ measurable_const.aemeasurable) (fun _ ↦ by simp)
    (fun t _ s _ _ ↦ by rw [one_mul, Real.dist_eq])
  have hint_eq : ∀ t : Set.Icc (0 : ℝ) 1,
      ∫ p : ℝ × Unit, (t : ℝ) • φ p.1 ∂μ = ∫ ω', (t : ℝ) • φ (X 0 ω') ∂P := fun t ↦ by
    have hsm : AEStronglyMeasurable (fun p : ℝ × Unit ↦ (t : ℝ) • φ p.1) μ :=
      ((continuous_const (y := (t : ℝ))).smul (hφ_cont.comp continuous_fst)).aestronglyMeasurable
    rw [← hXY_map 0] at hsm ⊢
    exact integral_map (hXY_meas 0) hsm
  have htight' : IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) *
      ⨆ t : Set.Icc (0 : ℝ) 1,
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (t : ℝ) • φ (X i ω) -
          ∫ ω', (t : ℝ) • φ (X 0 ω') ∂P‖) := by
    refine htight.congr' (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ ?_)
    exact congrArg (√(n : ℝ) * ·) (iSup_congr fun t ↦ congrArg (fun v ↦
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (t : ℝ) • φ (X i ω) - v‖) (hint_eq t))
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, φ, fun i ↦ (hX_meas i).aemeasurable,
    ⟨0, 1, hφ_ne⟩, htight'⟩

/-- `[Nontrivial]` positive Hilbert-space chaining witness on `EuclideanSpace ℝ (Fin 2)` and the
unit interval $[0, 1] \subseteq \mathbb{R}$: $[0, 1]$ is totally bounded with integrable Dudley
entropy integrand, and an explicit non-degenerate i.i.d. Hilbert-space empirical process on
`EuclideanSpace ℝ (Fin 2)` satisfies $O_P(n^{-1/2})$ uniform tightness alongside the negative
witness `Metric.coveringNumber (1 / 2) (Set.univ : Set ℕ) = ⊤`. -/
theorem exists_nontrivial_hilbertChaining_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      TotallyBounded (Set.Icc (0 : ℝ) 1) ∧
      IntegrableOn (shiftedMetricEntropyIntegrand (Set.Icc (0 : ℝ) 1)) (Set.Ioc 0 1) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (X : ℕ → Ω → ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ i, AEMeasurable (X i) P) ∧
        (∃ x₁ x₂, φ x₁ ≠ φ x₂) ∧
        IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) *
          ⨆ t : Set.Icc (0 : ℝ) 1,
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (t : ℝ) • φ (X i ω) -
              ∫ ω', (t : ℝ) • φ (X 0 ω') ∂P‖)) ∧
      Metric.coveringNumber ((1 / 2 : ℝ≥0)) (Set.univ : Set ℕ) = ⊤ :=
  ⟨inferInstance, isCompact_Icc.totallyBounded, integrableOn_metricEntropyIntegrand_Icc,
    witness_rademacher_tight, coveringNumber_nat_univ_eq_top⟩

end Witnesses
end ProbabilityTheory
