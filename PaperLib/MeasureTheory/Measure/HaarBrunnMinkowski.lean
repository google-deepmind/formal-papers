module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Brunn–Minkowski Inequalities for Additive Haar Measures

This module generalizes the multiplicative and additive Brunn–Minkowski inequalities from
Euclidean spaces to arbitrary finite-dimensional real normed spaces `E` equipped with any Borel
additive Haar measure `μ`, and derives the Minkowski open-ball enlargement lower bound without any
measurability assumption on the set being enlarged.

## Main declarations

- `MeasureTheory.Measure.addHaar_rpow_mul_addHaar_rpow_le`: multiplicative Brunn–Minkowski
  inequality `μ A ^ (1 - θ) * μ B ^ θ ≤ μ ((1 - θ) • A + θ • B)` for null-measurable sets
  `A, B ⊆ E` and `0 < θ < 1`.
- `MeasureTheory.Measure.mul_addHaar_rpow_add_mul_addHaar_rpow_le`: weighted additive
  Brunn–Minkowski inequality for nonempty null-measurable sets `A, B ⊆ E` and nonnegative weights
  `c, d ≥ 0` when `Module.finrank ℝ E ≠ 0`.
- `MeasureTheory.Measure.addHaar_rpow_add_rpow_le`: unweighted additive Brunn–Minkowski inequality
  `μ A ^ d⁻¹ + μ B ^ d⁻¹ ≤ μ (A + B) ^ d⁻¹`.
- `MeasureTheory.Measure.add_ball_zero_eq_iUnion_ball`,
  `MeasureTheory.Measure.isOpen_add_ball_zero`,
  `MeasureTheory.Measure.add_closedBall_zero_eq_iUnion_closedBall`: union descriptions and
  openness of Minkowski enlargements by centered balls in seminormed additive commutative groups.
- `MeasureTheory.Measure.addHaar_rpow_add_ball_ge`, `MeasureTheory.Measure.addHaar_add_ball_ge`:
  Minkowski open-ball enlargement lower bounds
  `(μ Y ^ d⁻¹ + ENNReal.ofReal ε * μ (Metric.ball (0 : E) 1) ^ d⁻¹) ^ d ≤ μ (Y + Metric.ball 0 ε)`
  for arbitrary nonempty sets `Y ⊆ E` and `ε > 0`, proved by splitting `ball 0 ε` into
  `ball 0 (ε - ε') + ball 0 ε'` and passing `ε' ↑ ε`.
- `MeasureTheory.Measure.addHaar_add_ball_ge_real_witness`,
  `MeasureTheory.Measure.exists_not_addHaar_add_ball_ge_empty`: non-vacuity and sharpness
  witnesses on `ℝ` with `volume`.

## Source correspondence

- Literature: R. J. Gardner, *The Brunn–Minkowski inequality*, Bull. Amer. Math. Soc. **39**
  (2002), 355–405; H. Federer, *Geometric Measure Theory*, Springer (1969), Section 2.10 and
  Theorem 3.2.41.

## References

* Jason Vander Woude, Peter Dixon, A. Pavan, Jamie Radcliffe, N. V. Vinodchandran, *Neighborhood
  Variants of the KKM Lemma, Lebesgue Covering Theorem, and Sperner's Lemma on the Cube*,
  arXiv:2306.12593 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Pointwise Topology

namespace MeasureTheory.Measure

section HaarBrunnMinkowski

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Multiplicative Brunn–Minkowski inequality for additive Haar measures.** For any
null-measurable sets `A, B ⊆ E` and weight `0 < θ < 1`,
`μ A ^ (1 - θ) * μ B ^ θ ≤ μ ((1 - θ) • A + θ • B)`. -/
theorem addHaar_rpow_mul_addHaar_rpow_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {A B : Set E} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    μ A ^ (1 - θ) * μ B ^ θ ≤ μ ((1 - θ) • A + θ • B) := by
  obtain ⟨K, hKA, hK, hKv⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨L, hLB, hL, hLv⟩ := hB.exists_measurable_subset_ae_eq
  let S := toMeasurable μ ((1 - θ) • A + θ • B)
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hPL := hasPrekopaLeindler_of_isAddHaarMeasure μ hθ₀.le hθ₁.le
  rw [Measure.hasPrekopaLeindler_def] at hPL
  have key := hPL (f := K.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (g := L.indicator (fun _ ↦ (1 : ℝ≥0∞))) (h := S.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (measurable_const.indicator hK) (measurable_const.indicator hL)
    (measurable_const.indicator hS)
    (fun x y ↦ by
      by_cases hx : x ∈ K
      · by_cases hy : y ∈ L
        · have hz : (1 - θ) • x + θ • y ∈ S :=
            subset_toMeasurable μ _ (add_mem_add (smul_mem_smul_set (hKA hx))
              (smul_mem_smul_set (hLB hy)))
          simp [hx, hy, hz]
        · simp [hy, ENNReal.zero_rpow_of_pos hθ₀]
      · simp [hx, ENNReal.zero_rpow_of_pos (sub_pos.2 hθ₁)])
  simpa only [lintegral_indicator_const hK, lintegral_indicator_const hL,
    lintegral_indicator_const hS, one_mul, measure_congr hKv, measure_congr hLv,
    S, measure_toMeasurable, ENNReal.rpow_eq_pow] using key

private theorem addHaar_smul_rpow (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : Module.finrank ℝ E ≠ 0) (c : ℝ) (A : Set E) :
    μ (c • A) ^ ((Module.finrank ℝ E : ℝ)⁻¹) =
      ENNReal.ofReal |c| * μ A ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  rw [Measure.addHaar_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    abs_pow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg c) hn]

private theorem addHaar_pow_add_root_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {A B : Set E} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hAμ : μ A = ENNReal.ofReal (a ^ Module.finrank ℝ E))
    (hBμ : μ B = ENNReal.ofReal (b ^ Module.finrank ℝ E)) :
    ENNReal.ofReal ((a + b) ^ Module.finrank ℝ E) ≤ μ (A + B) := by
  let θ := b / (a + b)
  have hθ₀ : 0 < θ := div_pos hb (add_pos ha hb)
  have hθ₁ : θ < 1 := (div_lt_one (add_pos ha hb)).2 (lt_add_of_pos_left _ ha)
  have hscale {S : Set E} {r : ℝ} (hr : 0 < r)
      (hSμ : μ S = ENNReal.ofReal (r ^ Module.finrank ℝ E)) :
      μ (((a + b) / r) • S) = ENNReal.ofReal ((a + b) ^ Module.finrank ℝ E) := by
    rw [μ.addHaar_smul_of_nonneg (by positivity), hSμ,
      ← ENNReal.ofReal_mul (by positivity), div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  have hleft : (1 - θ) * ((a + b) / a) = 1 := by
    dsimp [θ]
    field_simp
    ring
  have hright : θ * ((a + b) / b) = 1 := by
    dsimp [θ]
    field_simp
  have key := addHaar_rpow_mul_addHaar_rpow_le μ
    (MeasureTheory.NullMeasurableSet.const_smul hA ((a + b) / a))
    (MeasureTheory.NullMeasurableSet.const_smul hB ((a + b) / b)) hθ₀ hθ₁
  rw [hscale ha hAμ, hscale hb hBμ,
    ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hθ₁.le) hθ₀.le,
    sub_add_cancel, ENNReal.rpow_one, smul_smul, smul_smul,
    hleft, hright, one_smul, one_smul] at key
  exact key

/-- **Weighted additive Brunn–Minkowski inequality for additive Haar measures.** For nonempty
null-measurable sets `A, B ⊆ E` in positive dimension and nonnegative scalars `c, d ≥ 0`,
`ENNReal.ofReal c * μ A ^ d⁻¹ + ENNReal.ofReal d * μ B ^ d⁻¹ ≤ μ (c • A + d • B) ^ d⁻¹`. -/
theorem mul_addHaar_rpow_add_mul_addHaar_rpow_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : Module.finrank ℝ E ≠ 0) {A B : Set E} (hAn : A.Nonempty) (hA : NullMeasurableSet A μ)
    (hBn : B.Nonempty) (hB : NullMeasurableSet B μ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ENNReal.ofReal c * μ A ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      ENNReal.ofReal d * μ B ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        μ (c • A + d • B) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  let C := c • A
  let D := d • B
  have hC := MeasureTheory.NullMeasurableSet.const_smul hA c
  have hD := MeasureTheory.NullMeasurableSet.const_smul hB d
  suffices h : μ C ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      μ D ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        μ (C + D) ^ ((Module.finrank ℝ E : ℝ)⁻¹) by
    simpa only [C, D, addHaar_smul_rpow μ hn, abs_of_nonneg hc, abs_of_nonneg hd] using h
  have hp : 0 < (Module.finrank ℝ E : ℝ)⁻¹ := by positivity
  have hAle : μ C ≤ μ (C + D) := by
    obtain ⟨b, hb⟩ := (hBn.smul_set : D.Nonempty)
    have hsub : b +ᵥ C ⊆ C + D := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, b, hb, add_comm x b⟩
    calc
      μ C = μ (b +ᵥ C) := (measure_vadd μ b C).symm
      _ ≤ μ (C + D) := measure_mono hsub
  have hBle : μ D ≤ μ (C + D) := by
    obtain ⟨a, ha⟩ := (hAn.smul_set : C.Nonempty)
    have hsub : a +ᵥ D ⊆ C + D := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨a, ha, y, hy, rfl⟩
    calc
      μ D = μ (a +ᵥ D) := (measure_vadd μ a D).symm
      _ ≤ μ (C + D) := measure_mono hsub
  by_cases hAfin : μ C = ∞
  · have hsum : μ (C + D) = ∞ := top_unique (hAfin ▸ hAle)
    simp [hAfin, hsum, ENNReal.top_rpow_of_pos hp]
  by_cases hBfin : μ D = ∞
  · have hsum : μ (C + D) = ∞ := top_unique (hBfin ▸ hBle)
    simp [hBfin, hsum, ENNReal.top_rpow_of_pos hp]
  by_cases hAz : μ C = 0
  · simpa only [hAz, ENNReal.zero_rpow_of_pos hp, zero_add] using
      ENNReal.rpow_le_rpow hBle hp.le
  by_cases hBz : μ D = 0
  · simpa only [hBz, ENNReal.zero_rpow_of_pos hp, add_zero] using
      ENNReal.rpow_le_rpow hAle hp.le
  let a := (μ C).toReal ^ ((Module.finrank ℝ E : ℝ)⁻¹)
  let b := (μ D).toReal ^ ((Module.finrank ℝ E : ℝ)⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos (ENNReal.toReal_pos hAz hAfin) _
  have hb : 0 < b := Real.rpow_pos_of_pos (ENNReal.toReal_pos hBz hBfin) _
  have hAμ : μ C = ENNReal.ofReal (a ^ Module.finrank ℝ E) := by
    rw [Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn, ENNReal.ofReal_toReal hAfin]
  have hBμ : μ D = ENNReal.ofReal (b ^ Module.finrank ℝ E) := by
    rw [Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn, ENNReal.ofReal_toReal hBfin]
  have key := ENNReal.rpow_le_rpow (addHaar_pow_add_root_le μ hC hD ha hb hAμ hBμ) hp.le
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    Real.pow_rpow_inv_natCast (by positivity) hn, ENNReal.ofReal_add ha.le hb.le] at key
  simpa only [a, b, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
    ENNReal.ofReal_toReal hAfin, ENNReal.ofReal_toReal hBfin] using key

/-- **Additive Brunn–Minkowski inequality for additive Haar measures.** For nonempty
null-measurable sets `A, B ⊆ E` in positive dimension,
`μ A ^ d⁻¹ + μ B ^ d⁻¹ ≤ μ (A + B) ^ d⁻¹`. -/
theorem addHaar_rpow_add_rpow_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : Module.finrank ℝ E ≠ 0) {A B : Set E} (hAn : A.Nonempty) (hA : NullMeasurableSet A μ)
    (hBn : B.Nonempty) (hB : NullMeasurableSet B μ) :
    μ A ^ ((Module.finrank ℝ E : ℝ)⁻¹) + μ B ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
      μ (A + B) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  simpa only [ENNReal.ofReal_one, one_mul, one_smul] using
    mul_addHaar_rpow_add_mul_addHaar_rpow_le μ hn hAn hA hBn hB
      (c := 1) (d := 1) zero_le_one zero_le_one

end HaarBrunnMinkowski

section BallMinkowski

/-- The Minkowski sum `Y + Metric.ball (0 : E) ε` equals the union of open balls of radius `ε`
centered at points of `Y`. -/
theorem add_ball_zero_eq_iUnion_ball {E : Type*} [SeminormedAddCommGroup E]
    (Y : Set E) (ε : ℝ) :
    Y + Metric.ball (0 : E) ε = ⋃ y ∈ Y, Metric.ball y ε := by
  rw [add_ball_zero, Metric.thickening_eq_biUnion_ball]

/-- The Minkowski open-ball enlargement `Y + Metric.ball (0 : E) ε` is open for any set `Y`
and any radius `ε`. -/
theorem isOpen_add_ball_zero {E : Type*} [SeminormedAddCommGroup E]
    (Y : Set E) (ε : ℝ) :
    IsOpen (Y + Metric.ball (0 : E) ε) := by
  rw [add_ball_zero]
  exact Metric.isOpen_thickening

/-- The Minkowski sum `Y + Metric.closedBall (0 : E) ε` equals the union of closed balls of
radius `ε` centered at points of `Y`. -/
theorem add_closedBall_zero_eq_iUnion_closedBall {E : Type*} [SeminormedAddCommGroup E]
    (Y : Set E) (ε : ℝ) :
    Y + Metric.closedBall (0 : E) ε = ⋃ y ∈ Y, Metric.closedBall y ε := by
  ext x
  simp only [Set.mem_add, Metric.mem_closedBall, dist_eq_norm, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, hy, by simpa using hz⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, hy, x - y, by simpa using hxy, add_sub_cancel y x⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Dimension-root Minkowski open-ball enlargement lower bound.** For any nonempty set `Y ⊆ E`
(not assumed measurable) and `ε > 0` in positive dimension `d`,
`μ Y ^ d⁻¹ + ENNReal.ofReal ε * μ (Metric.ball 0 1) ^ d⁻¹ ≤ μ (Y + Metric.ball 0 ε) ^ d⁻¹`. -/
theorem addHaar_rpow_add_ball_ge (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : Module.finrank ℝ E ≠ 0) {Y : Set E} (hY : Y.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    μ Y ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      ENNReal.ofReal ε * μ (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        μ (Y + Metric.ball (0 : E) ε) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  have hp : 0 < (Module.finrank ℝ E : ℝ)⁻¹ := by positivity
  by_cases hYtop : μ Y = ∞
  · have hsub : Y ⊆ Y + Metric.ball (0 : E) ε :=
      Set.subset_add_left Y (Metric.mem_ball_self hε)
    have hsum : μ (Y + Metric.ball (0 : E) ε) = ∞ := top_unique (hYtop ▸ measure_mono hsub)
    rw [hYtop, hsum, ENNReal.top_rpow_of_pos hp]
    exact le_top
  have hev : ∀ᶠ ε' in 𝓝[<] ε,
      μ Y ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
        ENNReal.ofReal ε' * μ (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
          μ (Y + Metric.ball (0 : E) ε) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
    filter_upwards [Ioo_mem_nhdsLT hε] with ε' hε'
    have hε'0 : 0 < ε' := hε'.1
    have hδ : 0 < ε - ε' := sub_pos.2 hε'.2
    have hsplit : Y + Metric.ball (0 : E) ε =
        (Y + Metric.ball (0 : E) (ε - ε')) + Metric.ball (0 : E) ε' := by
      have hball : Metric.ball (0 : E) (ε - ε') + Metric.ball (0 : E) ε' =
          Metric.ball (0 : E) ε := by
        simpa [add_zero, sub_add_cancel] using ball_add_ball hδ hε'0 (0 : E) (0 : E)
      rw [← hball, add_assoc]
    have hAn : (Y + Metric.ball (0 : E) (ε - ε')).Nonempty :=
      hY.add (Metric.nonempty_ball.2 hδ)
    have hAm : NullMeasurableSet (Y + Metric.ball (0 : E) (ε - ε')) μ :=
      (isOpen_add_ball_zero Y (ε - ε')).measurableSet.nullMeasurableSet
    have hBn : (Metric.ball (0 : E) ε').Nonempty := Metric.nonempty_ball.2 hε'0
    have hBm : NullMeasurableSet (Metric.ball (0 : E) ε') μ :=
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
    have hBM := addHaar_rpow_add_rpow_le μ hn hAn hAm hBn hBm
    rw [← hsplit] at hBM
    have hmono : μ Y ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        μ (Y + Metric.ball (0 : E) (ε - ε')) ^ ((Module.finrank ℝ E : ℝ)⁻¹) :=
      ENNReal.rpow_le_rpow (measure_mono (Set.subset_add_left Y (Metric.mem_ball_self hδ))) hp.le
    have hball_eq : μ (Metric.ball (0 : E) ε') ^ ((Module.finrank ℝ E : ℝ)⁻¹) =
        ENNReal.ofReal ε' * μ (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
      rw [μ.addHaar_ball_of_pos 0 hε'0, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
        Real.pow_rpow_inv_natCast hε'0.le hn]
    calc
      μ Y ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
          ENNReal.ofReal ε' * μ (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹)
        ≤ μ (Y + Metric.ball (0 : E) (ε - ε')) ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
            μ (Metric.ball (0 : E) ε') ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
          rw [hball_eq]
          gcongr
      _ ≤ μ (Y + Metric.ball (0 : E) ε) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := hBM
  have htend_ofReal : Tendsto ENNReal.ofReal (𝓝[<] ε) (𝓝 (ENNReal.ofReal ε)) :=
    ENNReal.continuous_ofReal.continuousWithinAt.tendsto
  have hball_ne_top : μ (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le measure_ball_lt_top.ne
  have htend_mul :
      Tendsto (fun ε' : ℝ ↦
        ENNReal.ofReal ε' * μ (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹))
        (𝓝[<] ε)
        (𝓝 (ENNReal.ofReal ε * μ (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹))) :=
    ENNReal.Tendsto.mul htend_ofReal (Or.inr hball_ne_top) tendsto_const_nhds
      (Or.inr ENNReal.ofReal_ne_top)
  have htend :
      Tendsto (fun ε' : ℝ ↦
        μ Y ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
          ENNReal.ofReal ε' * μ (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹))
        (𝓝[<] ε)
        (𝓝 (μ Y ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
          ENNReal.ofReal ε * μ (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹))) :=
    tendsto_const_nhds.add htend_mul
  exact le_of_tendsto htend hev

/-- **Minkowski open-ball enlargement lower bound.** For any nonempty set `Y ⊆ E`
(not assumed measurable) and `ε > 0` in positive dimension `d`,
`(μ Y ^ d⁻¹ + ENNReal.ofReal ε * μ (Metric.ball 0 1) ^ d⁻¹) ^ d ≤ μ (Y + Metric.ball 0 ε)`. -/
theorem addHaar_add_ball_ge (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : Module.finrank ℝ E ≠ 0) {Y : Set E} (hY : Y.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (μ Y ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      ENNReal.ofReal ε * μ (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹)) ^
        Module.finrank ℝ E ≤
      μ (Y + Metric.ball (0 : E) ε) := by
  calc
    (μ Y ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      ENNReal.ofReal ε * μ (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹)) ^
        Module.finrank ℝ E
      ≤ (μ (Y + Metric.ball (0 : E) ε) ^ ((Module.finrank ℝ E : ℝ)⁻¹)) ^
          Module.finrank ℝ E := pow_le_pow_left (addHaar_rpow_add_ball_ge μ hn hY hε) _
    _ = μ (Y + Metric.ball (0 : E) ε) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), ENNReal.rpow_one]

end BallMinkowski

section Witnesses

/-- Non-vacuity and sharpness witness on `ℝ`: `Y = [0, 1]` and `ε = 1` satisfy the hypotheses of
`MeasureTheory.Measure.addHaar_add_ball_ge` under `volume` and attain equality at `3`. -/
theorem addHaar_add_ball_ge_real_witness :
    let Y : Set ℝ := Set.Icc (0 : ℝ) 1
    let ε : ℝ := 1
    Module.finrank ℝ ℝ ≠ 0 ∧ Y.Nonempty ∧ 0 < ε ∧
      (volume Y ^ ((Module.finrank ℝ ℝ : ℝ)⁻¹) +
        ENNReal.ofReal ε * volume (Metric.ball (0 : ℝ) 1) ^ ((Module.finrank ℝ ℝ : ℝ)⁻¹)) ^
          Module.finrank ℝ ℝ ≤
        volume (Y + Metric.ball (0 : ℝ) ε) ∧
      volume (Y + Metric.ball (0 : ℝ) ε) = 3 := by
  intro Y ε
  have hn : Module.finrank ℝ ℝ ≠ 0 := by simp
  have hY : Y.Nonempty := ⟨0, by norm_num [Y]⟩
  have hε : 0 < ε := zero_lt_one
  refine ⟨hn, hY, hε, addHaar_add_ball_ge volume hn hY hε, ?_⟩
  have hsum : Y + Metric.ball (0 : ℝ) ε = Set.Ioo (-1 : ℝ) 2 := by
    ext x
    simp only [Y, ε, Set.mem_add, Set.mem_Icc, Metric.mem_ball, Real.dist_eq, sub_zero,
      Set.mem_Ioo]
    constructor
    · rintro ⟨y, ⟨hy₀, hy₁⟩, z, hz, rfl⟩
      rw [abs_lt] at hz
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx₀, hx₁⟩
      rcases le_total x 0 with hx | hx
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, x, by rw [abs_lt]; exact ⟨by linarith, by linarith⟩,
          zero_add x⟩
      · rcases le_total x 1 with hx' | hx'
        · exact ⟨x, ⟨hx, hx'⟩, 0, by simp, add_zero x⟩
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, x - 1,
            by rw [abs_lt]; exact ⟨by linarith, by linarith⟩, by ring⟩
  rw [hsum, Real.volume_Ioo]
  norm_num

/-- Sharpness witness showing `Y.Nonempty` is necessary in
`MeasureTheory.Measure.addHaar_add_ball_ge`: on `ℝ` with `volume`, `Y = ∅` and `ε = 1`
satisfy `Module.finrank ℝ ℝ ≠ 0` and `0 < ε`, yet refute the inequality (`2 ≤ 0` fails). -/
theorem exists_not_addHaar_add_ball_ge_empty :
    ∃ (Y : Set ℝ) (ε : ℝ),
      Module.finrank ℝ ℝ ≠ 0 ∧ ¬ Y.Nonempty ∧ 0 < ε ∧
      ¬ ((volume Y ^ ((Module.finrank ℝ ℝ : ℝ)⁻¹) +
          ENNReal.ofReal ε *
            volume (Metric.ball (0 : ℝ) 1) ^ ((Module.finrank ℝ ℝ : ℝ)⁻¹)) ^
          Module.finrank ℝ ℝ ≤
        volume (Y + Metric.ball (0 : ℝ) ε)) := by
  refine ⟨∅, 1, by simp, by simp, zero_lt_one, ?_⟩
  have hball : volume (Metric.ball (0 : ℝ) 1) = 2 := by
    rw [Real.volume_ball]
    norm_num
  simp [hball]

end Witnesses

end MeasureTheory.Measure
