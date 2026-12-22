module

public import PaperLib.Probability.LargeDeviations.Cramer
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# One-Dimensional CGF–Rate Inversion Duality and Continuous-Speed Cramér Windows

One-dimensional cumulant-generating-function differentiation, strict monotonicity, convexity,
exact Legendre–Fenchel inversion duality between `cgf` and `t ↦ β * t - t * cramerRate t⁻¹` on
`(0, c₁)`, `(c₁, ∞)`, and `(0, ∞)`, continuous-speed Cramér asymptotics for `⌊t * u⌋₊` partial
sums, two-time crossing window estimates via independent block splitting, and the unit exponential
i.i.d. witness.

## Main declarations

- `ProbabilityTheory.hasDerivAt_cgf_of_mem_Iio`,
  `ProbabilityTheory.deriv_cgf_zero_eq_integral`,
  `ProbabilityTheory.deriv_cgf_pos_of_ae_pos`,
  `ProbabilityTheory.strictMonoOn_cgf_Iio`,
  `ProbabilityTheory.convexOn_cgf_Iio`,
  `ProbabilityTheory.strictMonoOn_deriv_cgf_Iio`,
  `ProbabilityTheory.cramerRate_deriv_cgf`,
  `ProbabilityTheory.cramerRate_ne_top_of_measure_ge_pos`,
  `ProbabilityTheory.cramerRate_ne_top_of_measure_le_pos`.
- `ProbabilityTheory.cramerInversion_eq`,
  `ProbabilityTheory.cramerInversion_lt`,
  `ProbabilityTheory.cramerInversion_gt`,
  `ProbabilityTheory.ereal_cramerInversion_lt`,
  `ProbabilityTheory.ereal_cramerInversion_gt`.
- `ProbabilityTheory.tendsto_inv_mul_log_prob_sum_gt_floor`,
  `ProbabilityTheory.tendsto_inv_mul_log_prob_sum_lt_floor`,
  `ProbabilityTheory.tendsto_inv_mul_log_prob_sum_window_gt`,
  `ProbabilityTheory.tendsto_inv_mul_log_prob_sum_window_lt`.
- `ProbabilityTheory.cramerRate_id_expMeasure_one`,
  `ProbabilityTheory.cramerInversion_expMeasure_one_lt`,
  `ProbabilityTheory.cramerInversion_expMeasure_one_gt`,
  `ProbabilityTheory.tendsto_inv_mul_log_prob_sum_window_gt_expMeasure_one`,
  `ProbabilityTheory.tendsto_inv_mul_log_prob_sum_window_lt_expMeasure_one`.

## References

* Morris Ang, Xin Sun, Pu Yu, Zijie Zhuang, *Boundary touching probability and nested-path
  exponent for non-simple CLE*, arXiv:2401.15904 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### CGF derivatives, monotonicity, convexity, and 1D CGF–rate inversion duality -/

section CGFInversion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma mem_interior_of_Iio_subset {X : Ω → ℝ} {lam_c lam : ℝ}
    (hdom : Iio lam_c ⊆ integrableExpSet X P) (hlam : lam < lam_c) :
    lam ∈ interior (integrableExpSet X P) :=
  interior_maximal hdom isOpen_Iio hlam

/-- For `lam < lam_c` when `Iio lam_c ⊆ integrableExpSet X P`, the cumulant-generating function
`cgf X P` is differentiable at `lam` with derivative
`(∫ ω, X ω * exp (lam * X ω) ∂P) / mgf X P lam`. -/
theorem hasDerivAt_cgf_of_mem_Iio {X : Ω → ℝ} {lam_c lam : ℝ}
    (hdom : Iio lam_c ⊆ integrableExpSet X P) (hlam : lam < lam_c) :
    HasDerivAt (cgf X P) ((∫ ω, X ω * exp (lam * X ω) ∂P) / mgf X P lam) lam := by
  have hmem := mem_interior_of_Iio_subset hdom hlam
  have hd := (analyticAt_cgf hmem).differentiableAt.hasDerivAt
  rwa [deriv_cgf hmem] at hd

/-- When `0 < lam_c` and `Iio lam_c ⊆ integrableExpSet X P`, `deriv (cgf X P) 0 = ∫ ω, X ω ∂P`. -/
theorem deriv_cgf_zero_eq_integral [IsProbabilityMeasure P] {X : Ω → ℝ} {lam_c : ℝ}
    (hlam_c : 0 < lam_c) (hdom : Iio lam_c ⊆ integrableExpSet X P) :
    deriv (cgf X P) 0 = ∫ ω, X ω ∂P := by
  rw [deriv_cgf_zero (mem_interior_of_Iio_subset hdom hlam_c), probReal_univ, div_one]

/-- If `0 < X` a.e. under a probability measure `P` and `Iio lam_c ⊆ integrableExpSet X P`, then
`0 < deriv (cgf X P) lam` for all `lam < lam_c`. -/
theorem deriv_cgf_pos_of_ae_pos [IsProbabilityMeasure P] {X : Ω → ℝ} {lam_c lam : ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hdom : Iio lam_c ⊆ integrableExpSet X P) (hlam : lam < lam_c) :
    0 < deriv (cgf X P) lam := by
  have hmem := mem_interior_of_Iio_subset hdom hlam
  rw [deriv_cgf hmem]
  refine div_pos ?_ (mgf_pos (hdom hlam))
  have hint : Integrable (fun ω ↦ X ω * exp (lam * X ω)) P := by
    simpa [pow_one] using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 1
  rw [integral_pos_iff_support_of_nonneg_ae
    (hpos.mono fun ω hω ↦ mul_nonneg hω.le (exp_pos _).le) hint]
  have hsup : Function.support (fun ω ↦ X ω * exp (lam * X ω)) =ᵐ[P] (univ : Set Ω) :=
    hpos.mono fun ω hω ↦ iff_of_true (mul_pos hω (exp_pos _)).ne' trivial
  rw [measure_congr hsup, measure_univ]
  exact zero_lt_one

/-- For a.e. positive `X` with `Iio lam_c ⊆ integrableExpSet X P`, `cgf X P` is strictly increasing
on `(-∞, lam_c)`. -/
theorem strictMonoOn_cgf_Iio [IsProbabilityMeasure P] {X : Ω → ℝ} {lam_c : ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hdom : Iio lam_c ⊆ integrableExpSet X P) :
    StrictMonoOn (cgf X P) (Iio lam_c) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio lam_c)
    (analyticOnNhd_cgf.mono (interior_maximal hdom isOpen_Iio)).continuousOn fun lam hlam ↦ ?_
  rw [interior_Iio] at hlam
  exact deriv_cgf_pos_of_ae_pos hpos hdom hlam

/-- When `Iio lam_c ⊆ integrableExpSet X P`, `cgf X P` is convex on `(-∞, lam_c)`. -/
theorem convexOn_cgf_Iio [IsProbabilityMeasure P] {X : Ω → ℝ} {lam_c : ℝ}
    (hdom : Iio lam_c ⊆ integrableExpSet X P) :
    ConvexOn ℝ (Iio lam_c) (cgf X P) := by
  have han : AnalyticOnNhd ℝ (cgf X P) (Iio lam_c) :=
    analyticOnNhd_cgf.mono (interior_maximal hdom isOpen_Iio)
  refine convexOn_of_deriv2_nonneg (convex_Iio lam_c) han.continuousOn
    (han.differentiableOn.mono interior_subset)
    (han.deriv.differentiableOn.mono interior_subset) ?_
  intro lam hlam
  rw [interior_Iio] at hlam
  have h2 : deriv^[2] (cgf X P) lam = iteratedDeriv 2 (cgf X P) lam := by
    simp [Function.iterate_succ, iteratedDeriv_succ]
  rw [h2, iteratedDeriv_two_cgf_eq_integral (mem_interior_of_Iio_subset hdom hlam)]
  exact div_nonneg (integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (exp_pos _).le)
    (mgf_pos (hdom hlam)).le

/-- For non-degenerate `X` (`¬ ∃ c, X =ᵐ[P] fun _ ↦ c`) with `Iio lam_c ⊆ integrableExpSet X P`,
`deriv (cgf X P)` is strictly increasing on `(-∞, lam_c)`. -/
theorem strictMonoOn_deriv_cgf_Iio [IsProbabilityMeasure P] {X : Ω → ℝ} {lam_c : ℝ}
    (hnc : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c) (hdom : Iio lam_c ⊆ integrableExpSet X P) :
    StrictMonoOn (deriv (cgf X P)) (Iio lam_c) := by
  have han : AnalyticOnNhd ℝ (cgf X P) (Iio lam_c) :=
    analyticOnNhd_cgf.mono (interior_maximal hdom isOpen_Iio)
  refine strictMonoOn_of_deriv_pos (convex_Iio lam_c) han.deriv.continuousOn fun lam hlam ↦ ?_
  rw [interior_Iio] at hlam
  have hmem := mem_interior_of_Iio_subset hdom hlam
  have h2 : deriv (deriv (cgf X P)) lam = iteratedDeriv 2 (cgf X P) lam := by
    simp [iteratedDeriv_succ]
  rw [h2, iteratedDeriv_two_cgf_eq_integral hmem]
  refine div_pos ?_ (mgf_pos (hdom hlam))
  have hnn : 0 ≤ fun ω ↦ (X ω - deriv (cgf X P) lam) ^ 2 * exp (lam * X ω) :=
    fun ω ↦ mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hint : Integrable (fun ω ↦ (X ω - deriv (cgf X P) lam) ^ 2 * exp (lam * X ω)) P := by
    have h0 : Integrable (fun ω ↦ exp (lam * X ω)) P := hdom hlam
    have h1 : Integrable (fun ω ↦ X ω * exp (lam * X ω)) P := by
      simpa [pow_one] using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 1
    have h2 : Integrable (fun ω ↦ X ω ^ 2 * exp (lam * X ω)) P :=
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 2
    have heq : (fun ω ↦ (X ω - deriv (cgf X P) lam) ^ 2 * exp (lam * X ω)) =
        fun ω ↦ X ω ^ 2 * exp (lam * X ω) -
          2 * deriv (cgf X P) lam * (X ω * exp (lam * X ω)) +
          deriv (cgf X P) lam ^ 2 * exp (lam * X ω) := by funext ω; ring
    rw [heq]; exact (h2.sub (h1.const_mul _)).add (h0.const_mul _)
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  by_contra hzero
  rw [not_lt, nonpos_iff_eq_zero] at hzero
  refine hnc ⟨deriv (cgf X P) lam, ?_⟩
  have hae : ∀ᵐ ω ∂P, (X ω - deriv (cgf X P) lam) ^ 2 * exp (lam * X ω) = 0 := ae_iff.mpr hzero
  filter_upwards [hae] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hω).resolve_right (exp_pos _).ne'))

/-- **Legendre attainment at `deriv (cgf X P) r₀`**: for `r₀ < lam_c` when
`Iio lam_c ⊆ integrableExpSet X P`, the Cramér rate function at `deriv (cgf X P) r₀` equals
`ENNReal.ofReal (r₀ * deriv (cgf X P) r₀ - cgf X P r₀)`. -/
theorem cramerRate_deriv_cgf [IsProbabilityMeasure P] {X : Ω → ℝ} {lam_c r₀ : ℝ}
    (hdom : Iio lam_c ⊆ integrableExpSet X P) (hr₀ : r₀ < lam_c) :
    cramerRate X P (deriv (cgf X P) r₀) =
      ENNReal.ofReal (r₀ * deriv (cgf X P) r₀ - cgf X P r₀) := by
  have hr₀_int := mem_interior_of_Iio_subset hdom hr₀
  have hr₀_mem := hdom hr₀
  rw [cramerRate_def]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨r₀, hr₀_mem, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  let Q : Measure Ω := P.tilted (r₀ * X ·)
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hr₀_mem
  have hX_intQ : Integrable X Q := (memLp_tilted_mul hr₀_int 1).integrable le_rfl
  have hmeanQ : Q[X] = deriv (cgf X P) r₀ := integral_tilted_mul_self hr₀_int
  have ht_sub_mem : t - r₀ ∈ integrableExpSet X Q := by
    rw [integrableExpSet, mem_ofPred_eq, integrable_tilted_iff hr₀_mem]
    refine ht.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [smul_eq_mul]; rw [← exp_add]; congr 1; ring
  have hmgfQ : mgf X Q (t - r₀) = mgf X P t / mgf X P r₀ := by
    rw [mgf, integral_tilted_mul_eq_mgf, mgf, mgf, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← exp_add]
    congr 2; ring
  have hcgfQ : cgf X Q (t - r₀) = cgf X P t - cgf X P r₀ := by
    rw [cgf, hmgfQ, log_div (mgf_pos ht).ne' (mgf_pos hr₀_mem).ne', cgf, cgf]
  have hj := mul_integral_le_cgf (μ := Q) hX_intQ ht_sub_mem
  rw [hmeanQ, hcgfQ] at hj
  linarith

/-- If `Integrable X P`, `∫ ω, X ω ∂P ≤ x`, and `0 < P {ω | x ≤ X ω}`, then
`cramerRate X P x ≠ ∞`. -/
theorem cramerRate_ne_top_of_measure_ge_pos [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {x : ℝ} (hx : ∫ ω, X ω ∂P ≤ x) (hpos : 0 < P {ω | x ≤ X ω}) :
    cramerRate X P x ≠ ∞ := by
  rw [cramerRate_eq_cramerRatePos_of_ge hX hx, cramerRatePos_def]
  have hreal_pos : 0 < P.real {ω | x ≤ X ω} := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hle : sSup ((fun t ↦ ENNReal.ofReal (t * x - cgf X P t)) '' (integrableExpSet X P ∩ Ici 0))
      ≤ ENNReal.ofReal (-log (P.real {ω | x ≤ X ω})) := by
    refine sSup_le ?_
    rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog := (log_le_log hreal_pos (measure_ge_le_exp_cgf (X := X) (μ := P) x ht0 ht)).trans_eq
      (log_exp _)
    linarith
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- If `Integrable X P`, `x ≤ ∫ ω, X ω ∂P`, and `0 < P {ω | X ω ≤ x}`, then
`cramerRate X P x ≠ ∞`. -/
theorem cramerRate_ne_top_of_measure_le_pos [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {x : ℝ} (hx : x ≤ ∫ ω, X ω ∂P) (hpos : 0 < P {ω | X ω ≤ x}) :
    cramerRate X P x ≠ ∞ := by
  have h := cramerRate_ne_top_of_measure_ge_pos hX.neg (x := -x)
    (by simp only [Pi.neg_apply, integral_neg]; exact neg_le_neg hx)
    (by simpa [neg_le_neg_iff] using hpos)
  simpa [cramerRate_neg] using h

private lemma ereal_coe_ennreal_eq_toReal {x : ℝ≥0∞} (hx : x ≠ ∞) :
    (x : EReal) = ((x.toReal : ℝ) : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hx]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

private lemma inversion_term_le {X : Ω → ℝ} {β r₀ t : ℝ}
    (hr₀_mem : r₀ ∈ integrableExpSet X P) (hcgf : cgf X P r₀ = -β)
    (ht : 0 < t) (hfin : cramerRate X P t⁻¹ ≠ ∞) :
    β * t - t * (cramerRate X P t⁻¹).toReal ≤ -r₀ := by
  have hle := le_cramerRate_of_mem hr₀_mem t⁻¹
  have htoReal : r₀ * t⁻¹ - cgf X P r₀ ≤ (cramerRate X P t⁻¹).toReal := by
    rcases le_total (r₀ * t⁻¹ - cgf X P r₀) 0 with hneg | hnn
    · exact hneg.trans ENNReal.toReal_nonneg
    · have := ENNReal.toReal_mono hfin hle
      rwa [ENNReal.toReal_ofReal hnn] at this
  have hmul := mul_le_mul_of_nonneg_left htoReal ht.le
  have hlhs : t * (r₀ * t⁻¹ - cgf X P r₀) = r₀ + β * t := by
    rw [hcgf]; field_simp [ht.ne']; ring
  linarith

private lemma inversion_term_ereal_le {X : Ω → ℝ} {β r₀ t : ℝ}
    (hr₀_mem : r₀ ∈ integrableExpSet X P) (hcgf : cgf X P r₀ = -β) (ht : 0 < t) :
    ((β * t : ℝ) : EReal) - ((t : ℝ) : EReal) * (cramerRate X P t⁻¹ : EReal) ≤
      ((-r₀ : ℝ) : EReal) := by
  by_cases htop : cramerRate X P t⁻¹ = ∞
  · rw [htop, EReal.coe_ennreal_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr ht)]
    exact bot_le
  · rw [ereal_coe_ennreal_eq_toReal htop, ← EReal.coe_mul, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr (inversion_term_le hr₀_mem hcgf ht htop)

private lemma inversion_term_at_opt [IsProbabilityMeasure P] {X : Ω → ℝ} {lam_c β r₀ : ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hdom : Iio lam_c ⊆ integrableExpSet X P)
    (hr₀ : r₀ < lam_c) (hcgf : cgf X P r₀ = -β) :
    let t₀ := (deriv (cgf X P) r₀)⁻¹
    0 < t₀ ∧ cramerRate X P t₀⁻¹ ≠ ∞ ∧
      β * t₀ - t₀ * (cramerRate X P t₀⁻¹).toReal = -r₀ := by
  intro t₀
  have hd_pos : 0 < deriv (cgf X P) r₀ := deriv_cgf_pos_of_ae_pos hpos hdom hr₀
  have hrate : cramerRate X P t₀⁻¹ =
      ENNReal.ofReal (r₀ * deriv (cgf X P) r₀ - cgf X P r₀) := by
    rw [inv_inv]; exact cramerRate_deriv_cgf hdom hr₀
  have hnn : 0 ≤ r₀ * deriv (cgf X P) r₀ - cgf X P r₀ := by
    have hmem := mem_interior_of_Iio_subset hdom hr₀
    have _ : IsProbabilityMeasure (P.tilted (r₀ * X ·)) := isProbabilityMeasure_tilted (hdom hr₀)
    have hX_intQ : Integrable X (P.tilted (r₀ * X ·)) := (memLp_tilted_mul hmem 1).integrable le_rfl
    have hneg_mem : -r₀ ∈ integrableExpSet X (P.tilted (r₀ * X ·)) := by
      rw [integrableExpSet, mem_ofPred_eq, integrable_tilted_iff (hdom hr₀)]
      refine (integrable_const (1 : ℝ)).congr (ae_of_all _ fun ω ↦ ?_)
      dsimp only [smul_eq_mul]; rw [← exp_add]; simp
    have hmgfQ : mgf X (P.tilted (r₀ * X ·)) (-r₀) = (mgf X P r₀)⁻¹ := by
      rw [mgf, integral_tilted_mul_eq_mgf]
      have heq : (fun ω ↦ (exp (r₀ * X ω) / mgf X P r₀) • exp (-r₀ * X ω)) =
          fun _ ↦ (mgf X P r₀)⁻¹ := by
        funext ω; simp only [smul_eq_mul, div_mul_eq_mul_div, ← exp_add]; simp [one_div]
      rw [heq, integral_const, probReal_univ, one_smul]
    have hj := mul_integral_le_cgf (μ := P.tilted (r₀ * X ·)) hX_intQ hneg_mem
    rw [integral_tilted_mul_self hmem, cgf, hmgfQ, log_inv, ← cgf] at hj
    linarith
  refine ⟨inv_pos.mpr hd_pos, hrate ▸ ENNReal.ofReal_ne_top, ?_⟩
  rw [hrate, ENNReal.toReal_ofReal hnn, hcgf]
  dsimp only [t₀]; field_simp [hd_pos.ne']; ring

/-- **Full-line 1D CGF–rate inversion duality**: for a.e. positive `X` with
`Iio lam_c ⊆ integrableExpSet X P`, `r₀ < lam_c` solving `cgf X P r₀ = -β`, and finite rate on
`(0, ∞)`, `sSup ((fun t ↦ β * t - t * (cramerRate X P t⁻¹).toReal) '' Ioi 0) = -r₀`. -/
theorem cramerInversion_eq [IsProbabilityMeasure P] {X : Ω → ℝ} {lam_c β r₀ : ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hdom : Iio lam_c ⊆ integrableExpSet X P)
    (hr₀ : r₀ < lam_c) (hcgf : cgf X P r₀ = -β)
    (hfin : ∀ t ∈ Ioi (0 : ℝ), cramerRate X P t⁻¹ ≠ ∞) :
    sSup ((fun t : ℝ ↦ β * t - t * (cramerRate X P t⁻¹).toReal) '' Ioi 0) = -r₀ := by
  obtain ⟨ht₀_pos, _, hval⟩ := inversion_term_at_opt hpos hdom hr₀ hcgf
  set t₀ := (deriv (cgf X P) r₀)⁻¹
  refine le_antisymm (csSup_le ⟨_, ⟨t₀, ht₀_pos, rfl⟩⟩ ?_)
    (hval ▸ le_csSup ⟨-r₀, ?_⟩ ⟨t₀, ht₀_pos, rfl⟩) <;>
    (rintro _ ⟨t, ht, rfl⟩; exact inversion_term_le (hdom hr₀) hcgf ht (hfin t ht))

/-- **Left-branch 1D CGF–rate inversion duality (`β < 0`, `0 < r₀ < lam_c`)**: for a.e. positive
non-degenerate `X` with `0 < lam_c`, `Iio lam_c ⊆ integrableExpSet X P`, `r₀ ∈ Ioo 0 lam_c`
solving `cgf X P r₀ = -β`, and finite rate on `(0, (∫ X)⁻¹)`,
`sSup ((fun t ↦ β * t - t * (cramerRate X P t⁻¹).toReal) '' Ioo 0 (∫ ω, X ω ∂P)⁻¹) = -r₀`. -/
theorem cramerInversion_lt [IsProbabilityMeasure P] {X : Ω → ℝ} {lam_c β r₀ : ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hnc : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c)
    (hlam_c : 0 < lam_c) (hdom : Iio lam_c ⊆ integrableExpSet X P)
    (hr₀ : r₀ ∈ Ioo 0 lam_c) (hcgf : cgf X P r₀ = -β)
    (hfin : ∀ t ∈ Ioo 0 (∫ ω, X ω ∂P)⁻¹, cramerRate X P t⁻¹ ≠ ∞) :
    sSup ((fun t : ℝ ↦ β * t - t * (cramerRate X P t⁻¹).toReal) ''
      Ioo 0 (∫ ω, X ω ∂P)⁻¹) = -r₀ := by
  obtain ⟨ht₀_pos, _, hval⟩ := inversion_term_at_opt hpos hdom hr₀.2 hcgf
  set t₀ := (deriv (cgf X P) r₀)⁻¹
  have hm_pos : 0 < ∫ ω, X ω ∂P :=
    deriv_cgf_zero_eq_integral hlam_c hdom ▸ deriv_cgf_pos_of_ae_pos hpos hdom hlam_c
  have hd_gt : ∫ ω, X ω ∂P < deriv (cgf X P) r₀ :=
    deriv_cgf_zero_eq_integral hlam_c hdom ▸ strictMonoOn_deriv_cgf_Iio hnc hdom hlam_c hr₀.2 hr₀.1
  have ht₀_mem : t₀ ∈ Ioo 0 (∫ ω, X ω ∂P)⁻¹ := ⟨ht₀_pos, inv_strictAnti₀ hm_pos hd_gt⟩
  refine le_antisymm (csSup_le ⟨_, ⟨t₀, ht₀_mem, rfl⟩⟩ ?_)
    (hval ▸ le_csSup ⟨-r₀, ?_⟩ ⟨t₀, ht₀_mem, rfl⟩) <;>
    (rintro _ ⟨t, ht, rfl⟩; exact inversion_term_le (hdom hr₀.2) hcgf ht.1 (hfin t ht))

/-- **Right-branch 1D CGF–rate inversion duality (`β > 0`, `r₀ < 0`)**: for a.e. positive
non-degenerate `X` with `0 < lam_c`, `Iio lam_c ⊆ integrableExpSet X P`, `r₀ < 0` solving
`cgf X P r₀ = -β`, and finite rate on `((∫ X)⁻¹, ∞)`,
`sSup ((fun t ↦ β * t - t * (cramerRate X P t⁻¹).toReal) '' Ioi (∫ ω, X ω ∂P)⁻¹) = -r₀`. -/
theorem cramerInversion_gt [IsProbabilityMeasure P] {X : Ω → ℝ} {lam_c β r₀ : ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hnc : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c)
    (hlam_c : 0 < lam_c) (hdom : Iio lam_c ⊆ integrableExpSet X P)
    (hr₀ : r₀ < 0) (hcgf : cgf X P r₀ = -β)
    (hfin : ∀ t ∈ Ioi (∫ ω, X ω ∂P)⁻¹, cramerRate X P t⁻¹ ≠ ∞) :
    sSup ((fun t : ℝ ↦ β * t - t * (cramerRate X P t⁻¹).toReal) ''
      Ioi (∫ ω, X ω ∂P)⁻¹) = -r₀ := by
  have hr₀_lt : r₀ < lam_c := hr₀.trans hlam_c
  obtain ⟨_, _, hval⟩ := inversion_term_at_opt hpos hdom hr₀_lt hcgf
  set t₀ := (deriv (cgf X P) r₀)⁻¹
  have hd_pos : 0 < deriv (cgf X P) r₀ := deriv_cgf_pos_of_ae_pos hpos hdom hr₀_lt
  have hd_lt : deriv (cgf X P) r₀ < ∫ ω, X ω ∂P :=
    deriv_cgf_zero_eq_integral hlam_c hdom ▸ strictMonoOn_deriv_cgf_Iio hnc hdom hr₀_lt hlam_c hr₀
  have hm_pos : 0 < ∫ ω, X ω ∂P := hd_pos.trans hd_lt
  have ht₀_mem : t₀ ∈ Ioi (∫ ω, X ω ∂P)⁻¹ := inv_strictAnti₀ hd_pos hd_lt
  refine le_antisymm (csSup_le ⟨_, ⟨t₀, ht₀_mem, rfl⟩⟩ ?_)
    (hval ▸ le_csSup ⟨-r₀, ?_⟩ ⟨t₀, ht₀_mem, rfl⟩) <;>
    (rintro _ ⟨t, ht, rfl⟩
     exact inversion_term_le (hdom hr₀_lt) hcgf ((inv_pos.mpr hm_pos).trans ht) (hfin t ht))

/-- **Unconditional `EReal` left-branch CGF–rate inversion duality** without requiring finite
`cramerRate` throughout `(0, (∫ X)⁻¹)`. -/
theorem ereal_cramerInversion_lt [IsProbabilityMeasure P] {X : Ω → ℝ} {lam_c β r₀ : ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hnc : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c)
    (hlam_c : 0 < lam_c) (hdom : Iio lam_c ⊆ integrableExpSet X P)
    (hr₀ : r₀ ∈ Ioo 0 lam_c) (hcgf : cgf X P r₀ = -β) :
    sSup ((fun t : ℝ ↦ ((β * t : ℝ) : EReal) - ((t : ℝ) : EReal) * (cramerRate X P t⁻¹ : EReal)) ''
      Ioo 0 (∫ ω, X ω ∂P)⁻¹) = ((-r₀ : ℝ) : EReal) := by
  obtain ⟨ht₀_pos, hfin₀, hval⟩ := inversion_term_at_opt hpos hdom hr₀.2 hcgf
  set t₀ := (deriv (cgf X P) r₀)⁻¹
  have hm_pos : 0 < ∫ ω, X ω ∂P :=
    deriv_cgf_zero_eq_integral hlam_c hdom ▸ deriv_cgf_pos_of_ae_pos hpos hdom hlam_c
  have hd_gt : ∫ ω, X ω ∂P < deriv (cgf X P) r₀ :=
    deriv_cgf_zero_eq_integral hlam_c hdom ▸ strictMonoOn_deriv_cgf_Iio hnc hdom hlam_c hr₀.2 hr₀.1
  have ht₀_mem : t₀ ∈ Ioo 0 (∫ ω, X ω ∂P)⁻¹ := ⟨ht₀_pos, inv_strictAnti₀ hm_pos hd_gt⟩
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨t₀, ht₀_mem, ?_⟩)
  · rintro _ ⟨t, ht, rfl⟩; exact inversion_term_ereal_le (hdom hr₀.2) hcgf ht.1
  · dsimp only
    rw [ereal_coe_ennreal_eq_toReal hfin₀, ← EReal.coe_mul, ← EReal.coe_sub, hval]

/-- **Unconditional `EReal` right-branch CGF–rate inversion duality** without requiring finite
`cramerRate` throughout `((∫ X)⁻¹, ∞)`. -/
theorem ereal_cramerInversion_gt [IsProbabilityMeasure P] {X : Ω → ℝ} {lam_c β r₀ : ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hnc : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c)
    (hlam_c : 0 < lam_c) (hdom : Iio lam_c ⊆ integrableExpSet X P)
    (hr₀ : r₀ < 0) (hcgf : cgf X P r₀ = -β) :
    sSup ((fun t : ℝ ↦ ((β * t : ℝ) : EReal) - ((t : ℝ) : EReal) * (cramerRate X P t⁻¹ : EReal)) ''
      Ioi (∫ ω, X ω ∂P)⁻¹) = ((-r₀ : ℝ) : EReal) := by
  have hr₀_lt : r₀ < lam_c := hr₀.trans hlam_c
  obtain ⟨_, hfin₀, hval⟩ := inversion_term_at_opt hpos hdom hr₀_lt hcgf
  set t₀ := (deriv (cgf X P) r₀)⁻¹
  have hd_pos : 0 < deriv (cgf X P) r₀ := deriv_cgf_pos_of_ae_pos hpos hdom hr₀_lt
  have hd_lt : deriv (cgf X P) r₀ < ∫ ω, X ω ∂P :=
    deriv_cgf_zero_eq_integral hlam_c hdom ▸ strictMonoOn_deriv_cgf_Iio hnc hdom hr₀_lt hlam_c hr₀
  have hm_pos : 0 < ∫ ω, X ω ∂P := hd_pos.trans hd_lt
  have ht₀_mem : t₀ ∈ Ioi (∫ ω, X ω ∂P)⁻¹ := inv_strictAnti₀ hd_pos hd_lt
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨t₀, ht₀_mem, ?_⟩)
  · rintro _ ⟨t, ht, rfl⟩
    exact inversion_term_ereal_le (hdom hr₀_lt) hcgf ((inv_pos.mpr hm_pos).trans ht)
  · dsimp only
    rw [ereal_coe_ennreal_eq_toReal hfin₀, ← EReal.coe_mul, ← EReal.coe_sub, hval]

end CGFInversion

/-! ### Continuous-speed Cramér bounds and two-time window estimates -/

section ContinuousSpeedCramer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integral_pos_of_ae_pos [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < Y ω) (hY : Integrable Y P) : 0 < ∫ ω, Y ω ∂P := by
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hY]
  have hsup : Function.support Y =ᵐ[P] (univ : Set Ω) :=
    hpos.mono fun _ h ↦ iff_of_true h.ne' trivial
  rw [measure_congr hsup, measure_univ]; exact zero_lt_one

private lemma tendsto_natFloor_mul_div {α : ℝ} (hα : 0 < α) :
    Tendsto (fun u : ℝ ↦ (⌊α * u⌋₊ : ℝ) / u) atTop (𝓝 α) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun u : ℝ ↦ α - u⁻¹)
    (h := fun _ : ℝ ↦ α) ?_ tendsto_const_nhds ?_ ?_
  · simpa using (tendsto_const_nhds (x := α)).sub tendsto_inv_atTop_zero
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hlt := Nat.lt_floor_add_one (α * u)
    rw [le_div_iff₀ hu, sub_mul, inv_mul_cancel₀ hu.ne']; linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [div_le_iff₀ hu]; exact Nat.floor_le (mul_nonneg hα.le hu.le)

private lemma tendsto_natFloor_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun u : ℝ ↦ ⌊α * u⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hα)

private lemma tendsto_div_natFloor_mul {α : ℝ} (hα : 0 < α) :
    Tendsto (fun u : ℝ ↦ u / (⌊α * u⌋₊ : ℝ)) atTop (𝓝 α⁻¹) :=
  ((tendsto_natFloor_mul_div hα).inv₀ hα.ne').congr fun _ ↦ inv_div _ _

private lemma natFloor_mul_le_of_le {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (u : ℝ) :
    ⌊α * u⌋₊ ≤ ⌊β * u⌋₊ := by
  rcases le_or_gt 0 u with hu | hu
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_right hαβ hu)
  · have hβ : 0 < β := hα.trans_le hαβ
    rw [Nat.floor_eq_zero.mpr (by nlinarith : α * u < 1),
      Nat.floor_eq_zero.mpr (by nlinarith : β * u < 1)]

private lemma tendsto_natFloor_sub_div {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun u : ℝ ↦ ((⌊β * u⌋₊ - ⌊α * u⌋₊ : ℕ) : ℝ) / u) atTop (𝓝 (β - α)) := by
  have hsub := (tendsto_natFloor_mul_div (hα.trans hαβ)).sub (tendsto_natFloor_mul_div hα)
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
  rw [Nat.cast_sub (natFloor_mul_le_of_le hα hαβ.le u), sub_div]

private lemma tendsto_natFloor_sub_atTop {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun u : ℝ ↦ ⌊β * u⌋₊ - ⌊α * u⌋₊) atTop atTop := by
  have hgap : 0 < β - α := sub_pos.mpr hαβ
  rw [tendsto_atTop_atTop]; intro b
  have hev := ((tendsto_natFloor_sub_div hα hαβ).eventually (Ioi_mem_nhds (half_lt_self hgap))).and
    (eventually_gt_atTop (max 0 ((b : ℝ) / ((β - α) / 2))))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine ⟨M, fun u hu ↦ ?_⟩
  obtain ⟨hdiv, hgtM⟩ := hM u hu
  have hu_pos : 0 < u := lt_of_le_of_lt (le_max_left _ _) hgtM
  have hgt_b : (b : ℝ) / ((β - α) / 2) < u := lt_of_le_of_lt (le_max_right _ _) hgtM
  have h1 : (b : ℝ) < ((⌊β * u⌋₊ - ⌊α * u⌋₊ : ℕ) : ℝ) := by
    calc (b : ℝ) = ((β - α) / 2) * ((b : ℝ) / ((β - α) / 2)) := by
          field_simp [(half_pos hgap).ne']
      _ < ((β - α) / 2) * u := mul_lt_mul_of_pos_left hgt_b (half_pos hgap)
      _ < (((⌊β * u⌋₊ - ⌊α * u⌋₊ : ℕ) : ℝ) / u) * u := mul_lt_mul_of_pos_right hdiv hu_pos
      _ = ((⌊β * u⌋₊ - ⌊α * u⌋₊ : ℕ) : ℝ) := div_mul_cancel₀ _ hu_pos.ne'
  exact Nat.le_of_lt (by exact_mod_cast h1)

private lemma tendsto_inv_mul_log_real_of_ereal [IsProbabilityMeasure P] {E : ℝ → Set Ω} {L : ℝ}
    (hub : ∀ ε > 0, ∀ᶠ u : ℝ in atTop,
      ((u⁻¹ : ℝ) : EReal) * ENNReal.log (P (E u)) ≤ ((L + ε : ℝ) : EReal))
    (hlb : ∀ ε > 0, ∀ᶠ u : ℝ in atTop,
      ((L - ε : ℝ) : EReal) ≤ ((u⁻¹ : ℝ) : EReal) * ENNReal.log (P (E u))) :
    Tendsto (fun u : ℝ ↦ u⁻¹ * log (P.real (E u))) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hev := ((hub (ε / 2) (half_pos hε)).and (hlb (ε / 2) (half_pos hε))).and
    (eventually_gt_atTop (0 : ℝ))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine ⟨M, fun u hu ↦ ?_⟩
  obtain ⟨⟨hupper, hlower⟩, hu_pos⟩ := hM u hu
  have hP0 : P (E u) ≠ 0 := by
    intro h0
    rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hu_pos))]
      at hlower
    exact not_lt_of_ge hlower (EReal.bot_lt_coe _)
  rw [ENNReal.log_pos_real hP0 (measure_ne_top P (E u)), ← EReal.coe_mul,
    EReal.coe_le_coe_iff] at hupper hlower
  rw [Real.dist_eq, abs_lt, Measure.real]
  constructor <;> linarith

private lemma eventually_ereal_upper_of_subset_tendsto [IsProbabilityMeasure P]
    {E F : ℝ → Set Ω} {L : ℝ} (hsub : ∀ u, E u ⊆ F u)
    (htend : Tendsto (fun u : ℝ ↦ u⁻¹ * log (P.real (F u))) atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop,
      ((u⁻¹ : ℝ) : EReal) * ENNReal.log (P (E u)) ≤ ((L + ε : ℝ) : EReal) := by
  filter_upwards [htend.eventually (Iio_mem_nhds (by linarith : L < L + ε)),
    eventually_gt_atTop (0 : ℝ)] with u hlt hu_pos
  by_cases h0 : P (F u) = 0
  · have hE0 : P (E u) = 0 := le_antisymm ((measure_mono (μ := P) (hsub u)).trans h0.le) bot_le
    rw [hE0, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hu_pos))]
    exact bot_le
  · have hmono := mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono (μ := P) (hsub u)))
      (EReal.coe_nonneg.mpr (inv_pos.mpr hu_pos).le)
    rw [ENNReal.log_pos_real h0 (measure_ne_top P (F u)), ← EReal.coe_mul] at hmono
    exact hmono.trans (EReal.coe_le_coe_iff.mpr hlt.le)

private lemma ereal_rescale_mul {u n : ℝ} {x : EReal} (hu : 0 < u) (hn : 0 < n) :
    ((u⁻¹ : ℝ) : EReal) * x = ((n / u : ℝ) : EReal) * (((n⁻¹ : ℝ) : EReal) * x) := by
  cases x with
  | bot =>
    rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hu)),
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hn)),
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (div_pos hn hu))]
  | top =>
    rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hu)),
      EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hn)),
      EReal.mul_top_of_pos (EReal.coe_pos.mpr (div_pos hn hu))]
  | coe v =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul]; congr 1; field_simp [hu.ne', hn.ne']

private lemma ereal_mul_log_prod [IsProbabilityMeasure P] {u : ℝ} (hu : 0 < u) {A B : Set Ω}
    (hAB : P (A ∩ B) = P A * P B) :
    ((u⁻¹ : ℝ) : EReal) * ENNReal.log (P (A ∩ B)) =
      ((u⁻¹ : ℝ) : EReal) * ENNReal.log (P A) + ((u⁻¹ : ℝ) : EReal) * ENNReal.log (P B) := by
  rw [hAB, ENNReal.log_mul_add]
  have hu_pos : (0 : EReal) < ((u⁻¹ : ℝ) : EReal) := EReal.coe_pos.mpr (inv_pos.mpr hu)
  have hleA : ENNReal.log (P A) ≤ 0 := ENNReal.log_le_zero_iff.mpr prob_le_one
  have hleB : ENNReal.log (P B) ≤ 0 := ENNReal.log_le_zero_iff.mpr prob_le_one
  cases hA : ENNReal.log (P A) with
  | bot =>
    rw [EReal.bot_add, EReal.mul_bot_of_pos hu_pos, EReal.bot_add]
  | top => exact absurd (hA ▸ hleA) (by decide)
  | coe a =>
    cases hB : ENNReal.log (P B) with
    | bot =>
      rw [EReal.add_bot, EReal.mul_bot_of_pos hu_pos, EReal.add_bot]
    | top => exact absurd (hB ▸ hleB) (by decide)
    | coe b =>
      rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      congr 1; ring

private lemma eventually_ereal_open_lower [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    {G : Set ℝ} (hG : IsOpen G) {x₀ : ℝ} (hx₀ : x₀ ∈ G) (hfin : cramerRate (X 0) P x₀ ≠ ∞)
    {α : ℝ} (hα : 0 < α) {n : ℝ → ℕ}
    (hn_top : Tendsto n atTop atTop) (hn_div : Tendsto (fun u : ℝ ↦ (n u : ℝ) / u) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u : ℝ in atTop,
      ((-(α * (cramerRate (X 0) P x₀).toReal) - η : ℝ) : EReal) ≤
        ((u⁻¹ : ℝ) : EReal) *
          ENNReal.log (P {ω | ((n u : ℝ))⁻¹ * ∑ i ∈ Finset.range (n u), X i ω ∈ G}) := by
  set r : ℝ := (cramerRate (X 0) P x₀).toReal
  let δ : ℝ := η / (2 * α)
  have hδ : 0 < δ := by positivity
  have hlim_lt : ((-(r + δ) : ℝ) : EReal) <
      liminf (fun k : ℕ ↦ (((k + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((P.map (fun ω ↦ ((k + 1 : ℝ))⁻¹ * ∑ i ∈ Finset.range (k + 1), X i ω)) G))
          atTop := by
    calc ((-(r + δ) : ℝ) : EReal)
      _ < ((-r : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
      _ = -(cramerRate (X 0) P x₀ : EReal) := by
          rw [ereal_coe_ennreal_eq_toReal hfin, EReal.coe_neg]
      _ ≤ -((sInf (cramerRate (X 0) P '' G) : ℝ≥0∞) : EReal) :=
          EReal.neg_le_neg_iff.mpr
            (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (sInf_le ⟨x₀, hx₀, rfl⟩))
      _ ≤ _ := le_liminf_empiricalMean_isOpen hindep hident hG
  have hev_nat : ∀ᶠ k : ℕ in atTop,
      ((-(r + δ) : ℝ) : EReal) <
        (((k + 1 : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P {ω | ((k + 1 : ℝ))⁻¹ * ∑ i ∈ Finset.range (k + 1), X i ω ∈ G}) := by
    filter_upwards [eventually_lt_of_lt_liminf hlim_lt] with k hk
    have hmap : (P.map (fun ω ↦ ((k + 1 : ℝ))⁻¹ * ∑ i ∈ Finset.range (k + 1), X i ω)) G =
        P {ω | ((k + 1 : ℝ))⁻¹ * ∑ i ∈ Finset.range (k + 1), X i ω ∈ G} :=
      Measure.map_apply_of_aemeasurable
        ((Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst).const_mul _)
        hG.measurableSet
    rwa [hmap] at hk
  have hev_n_ge : ∀ᶠ u : ℝ in atTop, 1 ≤ n u := hn_top.eventually (eventually_ge_atTop 1)
  have hev_n_pred : ∀ᶠ u : ℝ in atTop,
      ((-(r + δ) : ℝ) : EReal) <
        (((n u : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P {ω | ((n u : ℝ))⁻¹ * ∑ i ∈ Finset.range (n u), X i ω ∈ G}) := by
    have hpred : Tendsto (fun u : ℝ ↦ n u - 1) atTop atTop := by
      rw [tendsto_atTop_atTop] at hn_top ⊢
      intro b; obtain ⟨M, hM⟩ := hn_top (b + 1)
      exact ⟨M, fun u hu ↦ Nat.le_sub_of_add_le (hM u hu)⟩
    filter_upwards [hpred.eventually hev_nat, hev_n_ge] with u hu h1
    have hsucc : n u - 1 + 1 = n u := Nat.sub_add_cancel h1
    have hcast : ((n u - 1 : ℕ) : ℝ) + 1 = (n u : ℝ) := by exact_mod_cast hsucc
    simpa [hsucc, hcast] using hu
  have hev_mul : ∀ᶠ u : ℝ in atTop, -(α * r) - η ≤ ((n u : ℝ) / u) * (-(r + δ)) := by
    have hlt : -(α * r) - η < α * (-(r + δ)) := by
      dsimp only [δ]; field_simp [hα.ne']; linarith
    filter_upwards [(hn_div.mul_const _).eventually (Ioi_mem_nhds hlt)] with _ hu using hu.le
  filter_upwards [hev_n_pred, hev_n_ge, hev_mul, eventually_gt_atTop (0 : ℝ)]
    with u hlow h1 hmul hu_pos
  have hn_pos : (0 : ℝ) < (n u : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1
  rw [ereal_rescale_mul hu_pos hn_pos]
  calc ((-(α * r) - η : ℝ) : EReal)
    _ ≤ (((n u : ℝ) / u * (-(r + δ)) : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hmul
    _ = (((n u : ℝ) / u : ℝ) : EReal) * ((-(r + δ) : ℝ) : EReal) := EReal.coe_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow.le (EReal.coe_nonneg.mpr (div_pos hn_pos hu_pos).le)

private lemma identDistrib_sum_Ico_range {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (k m : ℕ) :
    IdentDistrib (fun ω ↦ ∑ i ∈ Finset.Ico k (k + m), X i ω)
      (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) P P := by
  have hsum_eq : (fun ω ↦ ∑ i ∈ Finset.Ico k (k + m), X i ω) =
      (fun y : Fin m → ℝ ↦ ∑ j, y j) ∘ (fun ω (j : Fin m) ↦ X (k + j) ω) := by
    funext ω; simp only [Function.comp_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ X (k + j) ω) m, Finset.sum_Ico_eq_sum_range,
      add_tsub_cancel_left]
  have hsum_eq0 : (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) =
      (fun y : Fin m → ℝ ↦ ∑ j, y j) ∘ (fun ω (j : Fin m) ↦ X j ω) := by
    funext ω; simp only [Function.comp_apply]
    exact (Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) m).symm
  have hmeas_sum : Measurable (fun y : Fin m → ℝ ↦ ∑ j, y j) := by fun_prop
  have hmeas1 : ∀ j : Fin m, AEMeasurable (X (k + j)) P := fun j ↦ (hident _).aemeasurable_fst
  have hmeas0 : ∀ j : Fin m, AEMeasurable (X j) P := fun j ↦ (hident _).aemeasurable_fst
  have hinj1 : Function.Injective (fun j : Fin m ↦ k + (j : ℕ)) :=
    fun _ _ hab ↦ Fin.ext (add_left_cancel hab)
  have hpi1 : P.map (fun ω (j : Fin m) ↦ X (k + j) ω) =
      Measure.pi (fun _ : Fin m ↦ P.map (X 0)) :=
    ((hindep.precomp hinj1).map_fun_eq_pi_map hmeas1).trans
      (congrArg Measure.pi (funext fun _ ↦ (hident _).map_eq))
  have hpi0 : P.map (fun ω (j : Fin m) ↦ X j ω) =
      Measure.pi (fun _ : Fin m ↦ P.map (X 0)) :=
    ((hindep.precomp Fin.val_injective).map_fun_eq_pi_map hmeas0).trans
      (congrArg Measure.pi (funext fun _ ↦ (hident _).map_eq))
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_eq]; exact hmeas_sum.comp_aemeasurable (AEMeasurable.of_eval hmeas1)
  · rw [hsum_eq0]; exact hmeas_sum.comp_aemeasurable (AEMeasurable.of_eval hmeas0)
  · rw [hsum_eq, hsum_eq0,
      ← AEMeasurable.map_map_of_aemeasurable hmeas_sum.aemeasurable (AEMeasurable.of_eval hmeas1),
      ← AEMeasurable.map_map_of_aemeasurable hmeas_sum.aemeasurable (AEMeasurable.of_eval hmeas0),
      hpi1, hpi0]

private lemma indepFun_sum_range_Ico {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {k n : ℕ} :
    IndepFun (fun ω ↦ ∑ i ∈ Finset.range k, X i ω)
      (fun ω ↦ ∑ i ∈ Finset.Ico k n, X i ω) P := by
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k n) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
  have hind := hindep.indepFun_finset₀ (Finset.range k) (Finset.Ico k n) hdisj
    fun i ↦ (hident i).aemeasurable_fst
  have hcomp := hind.comp (by fun_prop : Measurable fun f : Finset.range k → ℝ ↦ ∑ i, f i)
    (by fun_prop : Measurable fun f : Finset.Ico k n → ℝ ↦ ∑ i, f i)
  have h1 : (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) =
      (fun f : Finset.range k → ℝ ↦ ∑ i, f i) ∘ fun ω (i : Finset.range k) ↦ X i ω := by
    funext ω; simp only [Function.comp_apply, Finset.univ_eq_attach]
    exact (Finset.sum_attach (Finset.range k) (fun i ↦ X i ω)).symm
  have h2 : (fun ω ↦ ∑ i ∈ Finset.Ico k n, X i ω) =
      (fun f : Finset.Ico k n → ℝ ↦ ∑ i, f i) ∘ fun ω (i : Finset.Ico k n) ↦ X i ω := by
    funext ω; simp only [Function.comp_apply, Finset.univ_eq_attach]
    exact (Finset.sum_attach (Finset.Ico k n) (fun i ↦ X i ω)).symm
  rwa [← h1, ← h2] at hcomp

private lemma eventually_ereal_block_inter_lower [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    {G₁ G₂ : Set ℝ} (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ G₁) (hx₂ : x₂ ∈ G₂)
    (hfin₁ : cramerRate (X 0) P x₁ ≠ ∞) (hfin₂ : cramerRate (X 0) P x₂ ≠ ∞)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u : ℝ in atTop,
      ((-(α * (cramerRate (X 0) P x₁).toReal +
          (β - α) * (cramerRate (X 0) P x₂).toReal) - η : ℝ) : EReal) ≤
        ((u⁻¹ : ℝ) : EReal) * ENNReal.log (P
          ({ω | ((⌊α * u⌋₊ : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌊α * u⌋₊, X i ω ∈ G₁} ∩
           {ω | (((⌊β * u⌋₊ - ⌊α * u⌋₊ : ℕ) : ℝ))⁻¹ *
              ∑ i ∈ Finset.Ico ⌊α * u⌋₊ ⌊β * u⌋₊, X i ω ∈ G₂})) := by
  have hgap : 0 < β - α := sub_pos.mpr hαβ
  have hlb₁ := eventually_ereal_open_lower hindep hident hG₁ hx₁ hfin₁ hα
    (tendsto_natFloor_mul_atTop hα) (tendsto_natFloor_mul_div hα) (half_pos hη)
  have hlb₂ := eventually_ereal_open_lower hindep hident hG₂ hx₂ hfin₂ hgap
    (tendsto_natFloor_sub_atTop hα hαβ) (tendsto_natFloor_sub_div hα hαβ) (half_pos hη)
  filter_upwards [hlb₁, hlb₂, eventually_gt_atTop (0 : ℝ)] with u h1 h2 hu_pos
  set k := ⌊α * u⌋₊; set n := ⌊β * u⌋₊; set m := n - k
  have hkn : k + m = n := Nat.add_sub_of_le (natFloor_mul_le_of_le hα hαβ.le u)
  let A : Set Ω := {ω | ((k : ℝ))⁻¹ * ∑ i ∈ Finset.range k, X i ω ∈ G₁}
  let B : Set Ω := {ω | ((m : ℝ))⁻¹ * ∑ i ∈ Finset.Ico k n, X i ω ∈ G₂}
  have hAB : P (A ∩ B) = P A * P B := by
    have hind := (indepFun_sum_range_Ico hindep hident (k := k) (n := n)).comp
      (measurable_const_mul ((k : ℝ))⁻¹) (measurable_const_mul ((m : ℝ))⁻¹)
    simpa only [A, B, Set.preimage, Function.comp_apply] using
      hind.measure_inter_preimage_eq_mul (s := G₁) (t := G₂) hG₁.measurableSet hG₂.measurableSet
  have hPB : P B = P {ω | ((m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, X i ω ∈ G₂} := by
    have hid := (identDistrib_sum_Ico_range hindep hident k m).comp
      (measurable_const_mul ((m : ℝ))⁻¹)
    have hmap := congrArg (fun ν : Measure ℝ ↦ ν G₂) hid.map_eq
    rw [Measure.map_apply_of_aemeasurable hid.aemeasurable_fst hG₂.measurableSet,
      Measure.map_apply_of_aemeasurable hid.aemeasurable_snd hG₂.measurableSet] at hmap
    simpa only [B, hkn, Set.preimage, Function.comp_apply] using hmap
  have hsplit : ((-(α * (cramerRate (X 0) P x₁).toReal +
        (β - α) * (cramerRate (X 0) P x₂).toReal) - η : ℝ) : EReal) =
      ((-(α * (cramerRate (X 0) P x₁).toReal) - η / 2 : ℝ) : EReal) +
        ((-((β - α) * (cramerRate (X 0) P x₂).toReal) - η / 2 : ℝ) : EReal) := by
    rw [← EReal.coe_add]; congr 1; ring
  rw [hsplit, ereal_mul_log_prod hu_pos hAB, hPB]
  exact add_le_add h1 h2

private lemma exists_rate_lt_of_continuousAt_gt {X : ℕ → Ω → ℝ}
    {t ε : ℝ} (ht_pos : 0 < t) (hε : 0 < ε)
    (hcont : ContinuousAt (cramerRate (X 0) P) t⁻¹)
    (hfin : cramerRate (X 0) P t⁻¹ ≠ ∞) :
    ∃ η > 0, ∀ x, |x - t⁻¹| < η →
      cramerRate (X 0) P x < ENNReal.ofReal ((cramerRate (X 0) P t⁻¹).toReal + ε / (2 * t)) ∧
        -(t * (cramerRate (X 0) P t⁻¹).toReal) - ε ≤
          -(t * (cramerRate (X 0) P x).toReal) - ε / 2 := by
  set r : ℝ := (cramerRate (X 0) P t⁻¹).toReal
  have hlt_r : cramerRate (X 0) P t⁻¹ < ENNReal.ofReal (r + ε / (2 * t)) := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by linarith [show 0 < ε / (2 * t) by positivity])
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hlt_r))
  refine ⟨η, hη, fun x hx ↦ ?_⟩
  have hx_lt : cramerRate (X 0) P x < ENNReal.ofReal (r + ε / (2 * t)) :=
    hball (by rwa [Real.dist_eq])
  have hx_le : (cramerRate (X 0) P x).toReal ≤ r + ε / (2 * t) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx_lt.le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have h1 := mul_le_mul_of_nonneg_left hx_le ht_pos.le
  have h2 : t * (r + ε / (2 * t)) = t * r + ε / 2 := by field_simp [ht_pos.ne']
  exact ⟨hx_lt, by linarith⟩

/-- **Continuous-speed Cramér right-tail asymptotic** for `⌊t * u⌋₊` partial sums of i.i.d.
positive random variables when `0 < t < (∫ ω, X 0 ω ∂P)⁻¹`. -/
theorem tendsto_inv_mul_log_prob_sum_gt_floor [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < X 0 ω) (hX0 : Integrable (X 0) P)
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < (∫ ω, X 0 ω ∂P)⁻¹)
    (hcont : ContinuousAt (cramerRate (X 0) P) t⁻¹)
    (hfin : cramerRate (X 0) P t⁻¹ ≠ ∞) :
    Tendsto
      (fun u : ℝ ↦ u⁻¹ * log (P.real {ω | u < ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω}))
      atTop (𝓝 (-(t * (cramerRate (X 0) P t⁻¹).toReal))) := by
  set r : ℝ := (cramerRate (X 0) P t⁻¹).toReal
  have hm_pos : 0 < ∫ ω, X 0 ω ∂P := integral_pos_of_ae_pos hpos hX0
  have ht_inv_gt : ∫ ω, X 0 ω ∂P < t⁻¹ := (lt_inv_comm₀ ht_pos hm_pos).mp ht_lt
  refine tendsto_inv_mul_log_real_of_ereal (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · have hev_ge1 := (tendsto_natFloor_mul_atTop ht_pos).eventually (eventually_ge_atTop 1)
    have hev_mul : ∀ᶠ u : ℝ in atTop, ((⌊t * u⌋₊ : ℝ) / u) * (-r) ≤ -(t * r) + ε := by
      filter_upwards [((tendsto_natFloor_mul_div ht_pos).mul_const (-r)).eventually
        (Iio_mem_nhds (by linarith : t * (-r) < -(t * r) + ε))] with _ hu using hu.le
    filter_upwards [hev_ge1, hev_mul, eventually_gt_atTop (0 : ℝ)] with u h1 hmul hu_pos
    have hn_pos : (0 : ℝ) < (⌊t * u⌋₊ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1
    have hsub : {ω | u < ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω} ⊆
        {ω | t⁻¹ ≤ ((⌊t * u⌋₊ : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω} := by
      intro ω hω; simp only [mem_ofPred_eq] at hω ⊢
      have ht_le : t⁻¹ ≤ u / (⌊t * u⌋₊ : ℝ) := by
        rw [le_div_iff₀ hn_pos, inv_mul_le_iff₀ ht_pos]
        exact Nat.floor_le (mul_nonneg ht_pos.le hu_pos.le)
      exact ht_le.trans
        (by rw [div_eq_inv_mul]; exact (mul_lt_mul_of_pos_left hω (inv_pos.mpr hn_pos)).le)
    have hchern := ereal_mul_log_prob_empiricalMean_ge_le hindep hident (⌊t * u⌋₊ - 1) t⁻¹
    have hsucc : ⌊t * u⌋₊ - 1 + 1 = ⌊t * u⌋₊ := Nat.sub_add_cancel h1
    have hcast : ((⌊t * u⌋₊ - 1 : ℕ) : ℝ) + 1 = (⌊t * u⌋₊ : ℝ) := by exact_mod_cast hsucc
    rw [hsucc, hcast, ← cramerRate_eq_cramerRatePos_of_ge hX0 ht_inv_gt.le,
      ereal_coe_ennreal_eq_toReal hfin, ← EReal.coe_neg] at hchern
    rw [ereal_rescale_mul hu_pos hn_pos]
    calc (((⌊t * u⌋₊ : ℝ) / u : ℝ) : EReal) *
          ((((⌊t * u⌋₊ : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P {ω | u < ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω}))
      _ ≤ (((⌊t * u⌋₊ : ℝ) / u : ℝ) : EReal) * ((-r : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
              (EReal.coe_nonneg.mpr (inv_pos.mpr hn_pos).le)).trans hchern)
            (EReal.coe_nonneg.mpr (div_pos hn_pos hu_pos).le)
      _ = (((⌊t * u⌋₊ : ℝ) / u * (-r) : ℝ) : EReal) := (EReal.coe_mul _ _).symm
      _ ≤ ((-(t * r) + ε : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hmul
  · obtain ⟨η, hη, hnear⟩ := exists_rate_lt_of_continuousAt_gt ht_pos hε hcont hfin
    let x₀ : ℝ := t⁻¹ + η / 2
    obtain ⟨hx₀_lt, hconst_le⟩ := hnear x₀ (by
      rw [show x₀ - t⁻¹ = η / 2 by dsimp only [x₀]; ring, abs_of_pos (half_pos hη)]; linarith)
    have hev_lb := eventually_ereal_open_lower hindep hident isOpen_Ioi
      (mem_Ioi.mpr (by dsimp only [x₀]; linarith : t⁻¹ + η / 4 < x₀)) (ne_top_of_lt hx₀_lt) ht_pos
      (tendsto_natFloor_mul_atTop ht_pos) (tendsto_natFloor_mul_div ht_pos) (half_pos hε)
    have hev_ratio := (tendsto_div_natFloor_mul ht_pos).eventually
      (Iio_mem_nhds (by linarith : t⁻¹ < t⁻¹ + η / 4))
    have hev_ge1 := (tendsto_natFloor_mul_atTop ht_pos).eventually (eventually_ge_atTop 1)
    filter_upwards [hev_lb, hev_ratio, hev_ge1, eventually_gt_atTop (0 : ℝ)]
      with u hlb hrat h1 hu_pos
    have hn_pos : (0 : ℝ) < (⌊t * u⌋₊ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1
    have hsub : {ω | ((⌊t * u⌋₊ : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω ∈ Ioi (t⁻¹ + η / 4)} ⊆
        {ω | u < ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω} := by
      intro ω hω; simp only [mem_ofPred_eq, mem_Ioi] at hω ⊢
      have h1' := hrat.trans hω; rw [div_eq_inv_mul] at h1'
      exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hn_pos)).mp h1'
    exact (EReal.coe_le_coe_iff.mpr hconst_le).trans <| hlb.trans <|
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
        (EReal.coe_nonneg.mpr (inv_pos.mpr hu_pos).le)

/-- **Continuous-speed Cramér left-tail asymptotic** for `⌊t * u⌋₊` partial sums of i.i.d.
positive random variables when `(∫ ω, X 0 ω ∂P)⁻¹ < t`. -/
theorem tendsto_inv_mul_log_prob_sum_lt_floor [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < X 0 ω) (hX0 : Integrable (X 0) P)
    {t : ℝ} (ht_gt : (∫ ω, X 0 ω ∂P)⁻¹ < t)
    (hcont : ContinuousAt (cramerRate (X 0) P) t⁻¹)
    (hfin : cramerRate (X 0) P t⁻¹ ≠ ∞) :
    Tendsto
      (fun u : ℝ ↦ u⁻¹ * log (P.real {ω | ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω < u}))
      atTop (𝓝 (-(t * (cramerRate (X 0) P t⁻¹).toReal))) := by
  set r : ℝ := (cramerRate (X 0) P t⁻¹).toReal
  have hm_pos : 0 < ∫ ω, X 0 ω ∂P := integral_pos_of_ae_pos hpos hX0
  have ht_pos : 0 < t := (inv_pos.mpr hm_pos).trans ht_gt
  have ht_inv_lt : t⁻¹ < ∫ ω, X 0 ω ∂P := (inv_lt_comm₀ hm_pos ht_pos).mp ht_gt
  refine tendsto_inv_mul_log_real_of_ereal (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := cramerRate (X 0) P t⁻¹)) with hr0 | hr_pos
    · have hr0' : r = 0 := hr0.symm
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu_pos
      have hprod : ((u⁻¹ : ℝ) : EReal) *
          ENNReal.log (P {ω | ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω < u}) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (inv_pos.mpr hu_pos).le)
          (ENNReal.log_le_zero_iff.mpr prob_le_one)
      exact hprod.trans (EReal.coe_le_coe_iff.mpr (by rw [hr0']; linarith))
    · let r' : ℝ := max 0 (r - ε / (2 * t))
      have hr'_lt : ENNReal.ofReal r' < cramerRate (X 0) P t⁻¹ := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr
          (max_lt hr_pos (by linarith [show 0 < ε / (2 * t) by positivity]))
      obtain ⟨η, hη, hball⟩ :=
        Metric.eventually_nhds_iff.mp (hcont.eventually (Ioi_mem_nhds hr'_lt))
      let η' : ℝ := min (η / 2) ((∫ ω, X 0 ω ∂P - t⁻¹) / 2)
      have hη' : 0 < η' := lt_min (half_pos hη) (half_pos (sub_pos.mpr ht_inv_lt))
      let a : ℝ := t⁻¹ + η'
      have ha_le_m : a ≤ ∫ ω, X 0 ω ∂P := by
        dsimp only [a, η']; linarith [min_le_right (η / 2) ((∫ ω, X 0 ω ∂P - t⁻¹) / 2)]
      have ha_gt : ENNReal.ofReal r' < cramerRate (X 0) P a := by
        refine hball ?_
        rw [Real.dist_eq, show a - t⁻¹ = η' by dsimp only [a]; ring, abs_of_pos hη']
        exact (min_le_left _ _).trans_lt (half_lt_self hη)
      have hev_ge1 := (tendsto_natFloor_mul_atTop ht_pos).eventually (eventually_ge_atTop 1)
      have hev_rat : ∀ᶠ u : ℝ in atTop, u / (⌊t * u⌋₊ : ℝ) ≤ a := by
        filter_upwards [(tendsto_div_natFloor_mul ht_pos).eventually
          (Iio_mem_nhds (by dsimp only [a]; linarith : t⁻¹ < a))] with _ hu using hu.le
      have hev_mul : ∀ᶠ u : ℝ in atTop, ((⌊t * u⌋₊ : ℝ) / u) * (-r') ≤ -(t * r) + ε := by
        have hlt : t * (-r') < -(t * r) + ε := by
          have := mul_le_mul_of_nonneg_left (le_max_right 0 (r - ε / (2 * t))) ht_pos.le
          have : t * (r - ε / (2 * t)) = t * r - ε / 2 := by field_simp [ht_pos.ne']
          linarith
        filter_upwards [((tendsto_natFloor_mul_div ht_pos).mul_const (-r')).eventually
          (Iio_mem_nhds hlt)] with _ hu using hu.le
      filter_upwards [hev_ge1, hev_rat, hev_mul, eventually_gt_atTop (0 : ℝ)]
        with u h1 hrat hmul hu_pos
      have hn_pos : (0 : ℝ) < (⌊t * u⌋₊ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1
      have hsub : {ω | ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω < u} ⊆
          {ω | ((⌊t * u⌋₊ : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω ≤ a} := by
        intro ω hω; simp only [mem_ofPred_eq] at hω ⊢
        have hlt : ((⌊t * u⌋₊ : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω <
            u / (⌊t * u⌋₊ : ℝ) := by
          rw [← div_eq_inv_mul]; exact div_lt_div_of_pos_right hω hn_pos
        exact hlt.le.trans hrat
      have hchern := ereal_mul_log_prob_empiricalMean_le_le hindep hident (⌊t * u⌋₊ - 1) a
      have hsucc : ⌊t * u⌋₊ - 1 + 1 = ⌊t * u⌋₊ := Nat.sub_add_cancel h1
      have hcast : ((⌊t * u⌋₊ - 1 : ℕ) : ℝ) + 1 = (⌊t * u⌋₊ : ℝ) := by exact_mod_cast hsucc
      rw [hsucc, hcast, ← cramerRate_eq_cramerRateNeg_of_le hX0 ha_le_m] at hchern
      have hchern' : (((⌊t * u⌋₊ : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P {ω | ((⌊t * u⌋₊ : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω ≤ a}) ≤
          ((-r' : ℝ) : EReal) := by
        refine hchern.trans ?_
        rw [EReal.coe_neg, EReal.neg_le_neg_iff]
        have hr'_coe : ((r' : ℝ) : EReal) = (ENNReal.ofReal r' : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left (le_max_left 0 _)]
        rw [hr'_coe]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr ha_gt.le
      rw [ereal_rescale_mul hu_pos hn_pos]
      calc (((⌊t * u⌋₊ : ℝ) / u : ℝ) : EReal) *
            ((((⌊t * u⌋₊ : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log (P {ω | ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω < u}))
        _ ≤ (((⌊t * u⌋₊ : ℝ) / u : ℝ) : EReal) * ((-r' : ℝ) : EReal) :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
                (EReal.coe_nonneg.mpr (inv_pos.mpr hn_pos).le)).trans hchern')
              (EReal.coe_nonneg.mpr (div_pos hn_pos hu_pos).le)
        _ = (((⌊t * u⌋₊ : ℝ) / u * (-r') : ℝ) : EReal) := (EReal.coe_mul _ _).symm
        _ ≤ ((-(t * r) + ε : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hmul
  · obtain ⟨η, hη, hnear⟩ := exists_rate_lt_of_continuousAt_gt ht_pos hε hcont hfin
    let x₀ : ℝ := t⁻¹ - η / 2
    obtain ⟨hx₀_lt, hconst_le⟩ := hnear x₀ (by
      rw [show x₀ - t⁻¹ = -(η / 2) by dsimp only [x₀]; ring, abs_neg, abs_of_pos (half_pos hη)]
      linarith)
    have hev_lb := eventually_ereal_open_lower hindep hident isOpen_Iio
      (mem_Iio.mpr (by dsimp only [x₀]; linarith : x₀ < t⁻¹)) (ne_top_of_lt hx₀_lt) ht_pos
      (tendsto_natFloor_mul_atTop ht_pos) (tendsto_natFloor_mul_div ht_pos) (half_pos hε)
    have hev_ge1 := (tendsto_natFloor_mul_atTop ht_pos).eventually (eventually_ge_atTop 1)
    filter_upwards [hev_lb, hev_ge1, eventually_gt_atTop (0 : ℝ)] with u hlb h1 hu_pos
    have hn_pos : (0 : ℝ) < (⌊t * u⌋₊ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1
    have hsub : {ω | ((⌊t * u⌋₊ : ℝ))⁻¹ * ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω ∈ Iio t⁻¹} ⊆
        {ω | ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω < u} := by
      intro ω hω; simp only [mem_ofPred_eq, mem_Iio] at hω ⊢
      have ht_le : t⁻¹ ≤ u / (⌊t * u⌋₊ : ℝ) := by
        rw [le_div_iff₀ hn_pos, inv_mul_le_iff₀ ht_pos]
        exact Nat.floor_le (mul_nonneg ht_pos.le hu_pos.le)
      have hlt := hω.trans_le ht_le; rw [div_eq_inv_mul] at hlt
      exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hn_pos)).mp hlt
    exact (EReal.coe_le_coe_iff.mpr hconst_le).trans <| hlb.trans <|
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
        (EReal.coe_nonneg.mpr (inv_pos.mpr hu_pos).le)

/-- **Two-time window Cramér asymptotic (fast crossing, `t < (∫ X 0)⁻¹`)**: intersecting
`{u < ∑_{i < ⌊t * u⌋₊} X i}` with `{∑_{i < ⌊(1 - δ) * t * u⌋₊} X i < u - c}` preserves the exact
exponential decay rate `-(t * (cramerRate (X 0) P t⁻¹).toReal)`. -/
theorem tendsto_inv_mul_log_prob_sum_window_gt [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < X 0 ω) (hX0 : Integrable (X 0) P)
    {t δ : ℝ} (ht_pos : 0 < t) (ht_lt : t < (∫ ω, X 0 ω ∂P)⁻¹)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (c : ℝ)
    (hcont : ContinuousAt (cramerRate (X 0) P) t⁻¹)
    (hfin : cramerRate (X 0) P t⁻¹ ≠ ∞) :
    Tendsto
      (fun u : ℝ ↦ u⁻¹ * log (P.real
        {ω | u < ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω ∧
             ∑ i ∈ Finset.range ⌊(1 - δ) * t * u⌋₊, X i ω < u - c}))
      atTop (𝓝 (-(t * (cramerRate (X 0) P t⁻¹).toReal))) := by
  have hδ0 : 0 < δ := hδ.1
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hα : 0 < (1 - δ) * t := mul_pos h1mδ ht_pos
  have hα_lt : (1 - δ) * t < t := by nlinarith
  have hgt := tendsto_inv_mul_log_prob_sum_gt_floor hindep hident hpos hX0 ht_pos ht_lt hcont hfin
  refine tendsto_inv_mul_log_real_of_ereal
    (fun _ hε ↦ eventually_ereal_upper_of_subset_tendsto
      (E := fun u ↦ {ω | u < ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω ∧
        ∑ i ∈ Finset.range ⌊(1 - δ) * t * u⌋₊, X i ω < u - c})
      (fun _ _ ⟨h, _⟩ ↦ h) hgt hε)
    (fun ε hε ↦ ?_)
  obtain ⟨η₀, hη₀, hnear⟩ := exists_rate_lt_of_continuousAt_gt ht_pos hε hcont hfin
  let η : ℝ := min η₀ (δ / (2 * (1 - δ) * t))
  have hη : 0 < η := lt_min hη₀ (by positivity)
  let x₀ : ℝ := t⁻¹ + η / 2
  obtain ⟨hx₀_lt, hrate_le⟩ := hnear x₀ (by
    rw [show x₀ - t⁻¹ = η / 2 by dsimp only [x₀]; ring, abs_of_pos (half_pos hη)]
    exact (half_lt_self hη).trans_le (min_le_left _ _))
  have hblk := eventually_ereal_block_inter_lower hindep hident isOpen_Ioo isOpen_Ioi
    (show x₀ ∈ Ioo (t⁻¹ + η / 4) (t⁻¹ + 3 * η / 4) from
      ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩)
    (mem_Ioi.mpr (by dsimp only [x₀]; linarith : t⁻¹ + η / 4 < x₀))
    (ne_top_of_lt hx₀_lt) (ne_top_of_lt hx₀_lt) hα hα_lt (half_pos hε)
  have hcoeff_lt : (1 - δ) * t * (t⁻¹ + 3 * η / 4) < 1 := by
    have h1 : (1 - δ) * t * (t⁻¹ + 3 * η / 4) = (1 - δ) + 3 / 4 * ((1 - δ) * t * η) := by
      field_simp [ht_pos.ne']
    have h2 : (1 - δ) * t * η ≤ δ / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right η₀ (δ / (2 * (1 - δ) * t))) hα.le
      have hrew : (1 - δ) * t * (δ / (2 * (1 - δ) * t)) = δ / 2 := by
        field_simp [h1mδ.ne', ht_pos.ne']
      linarith
    linarith [hδ0]
  have hev_uc : ∀ᶠ u : ℝ in atTop, (1 - δ) * t * (t⁻¹ + 3 * η / 4) * u < u - c := by
    have hgap : 0 < 1 - (1 - δ) * t * (t⁻¹ + 3 * η / 4) := sub_pos.mpr hcoeff_lt
    filter_upwards [eventually_gt_atTop (c / (1 - (1 - δ) * t * (t⁻¹ + 3 * η / 4)))] with u hu
    linarith [(div_lt_iff₀ hgap).mp hu]
  have hev_un := (tendsto_div_natFloor_mul ht_pos).eventually
    (Iio_mem_nhds (by linarith : t⁻¹ < t⁻¹ + η / 4))
  have hev_k1 := (tendsto_natFloor_mul_atTop hα).eventually (eventually_ge_atTop 1)
  have hev_m1 := (tendsto_natFloor_sub_atTop hα hα_lt).eventually (eventually_ge_atTop 1)
  filter_upwards [hblk, hev_uc, hev_un, hev_k1, hev_m1, eventually_gt_atTop (0 : ℝ)]
    with u hlb huc hun hk1 hm1 hu_pos
  set k := ⌊(1 - δ) * t * u⌋₊; set n := ⌊t * u⌋₊; set m := n - k
  have hk_le_n : k ≤ n := natFloor_mul_le_of_le hα hα_lt.le u
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hk1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hk1.trans hk_le_n)
  have hsub :
      ({ω | ((k : ℝ))⁻¹ * ∑ i ∈ Finset.range k, X i ω ∈ Ioo (t⁻¹ + η / 4) (t⁻¹ + 3 * η / 4)} ∩
       {ω | ((m : ℝ))⁻¹ * ∑ i ∈ Finset.Ico k n, X i ω ∈ Ioi (t⁻¹ + η / 4)}) ⊆
      {ω | u < ∑ i ∈ Finset.range n, X i ω ∧ ∑ i ∈ Finset.range k, X i ω < u - c} := by
    intro ω ⟨hA, hB⟩; simp only [mem_ofPred_eq, mem_Ioo, mem_Ioi] at hA hB
    have hS1_gt : (k : ℝ) * (t⁻¹ + η / 4) < ∑ i ∈ Finset.range k, X i ω := by
      have := (mul_lt_mul_iff_right₀ hk_pos).mpr hA.1; rwa [mul_inv_cancel_left₀ hk_pos.ne'] at this
    have hS1_lt : ∑ i ∈ Finset.range k, X i ω < (k : ℝ) * (t⁻¹ + 3 * η / 4) := by
      have := (mul_lt_mul_iff_right₀ hk_pos).mpr hA.2; rwa [mul_inv_cancel_left₀ hk_pos.ne'] at this
    have hS2_gt : (m : ℝ) * (t⁻¹ + η / 4) < ∑ i ∈ Finset.Ico k n, X i ω := by
      have := (mul_lt_mul_iff_right₀ hm_pos).mpr hB; rwa [mul_inv_cancel_left₀ hm_pos.ne'] at this
    have hkm : (k : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hk_le_n
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_range_add_sum_Ico (fun i ↦ X i ω) hk_le_n]
      have hu_lt : u < (n : ℝ) * (t⁻¹ + η / 4) := by rwa [div_lt_iff₀ hn_pos, mul_comm] at hun
      calc u < (n : ℝ) * (t⁻¹ + η / 4) := hu_lt
        _ = (k : ℝ) * (t⁻¹ + η / 4) + (m : ℝ) * (t⁻¹ + η / 4) := by rw [← add_mul, hkm]
        _ < _ := add_lt_add hS1_gt hS2_gt
    · calc ∑ i ∈ Finset.range k, X i ω < (k : ℝ) * (t⁻¹ + 3 * η / 4) := hS1_lt
        _ ≤ ((1 - δ) * t * u) * (t⁻¹ + 3 * η / 4) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hα.le hu_pos.le)) (by positivity)
        _ = (1 - δ) * t * (t⁻¹ + 3 * η / 4) * u := by ring
        _ < u - c := huc
  have hconst_le : -(t * (cramerRate (X 0) P t⁻¹).toReal) - ε ≤
      -((1 - δ) * t * (cramerRate (X 0) P x₀).toReal +
        (t - (1 - δ) * t) * (cramerRate (X 0) P x₀).toReal) - ε / 2 := by
    linarith
  exact (EReal.coe_le_coe_iff.mpr hconst_le).trans <| hlb.trans <|
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
      (EReal.coe_nonneg.mpr (inv_pos.mpr hu_pos).le)

/-- **Two-time window Cramér asymptotic (slow crossing, `(∫ X 0)⁻¹ < t`)**: intersecting
`{∑_{i < ⌊t * u⌋₊} X i < u}` with `{u + c < ∑_{i < ⌊(1 + δ) * t * u⌋₊} X i}` preserves the exact
exponential decay rate `-(t * (cramerRate (X 0) P t⁻¹).toReal)`. -/
theorem tendsto_inv_mul_log_prob_sum_window_lt [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < X 0 ω) (hX0 : Integrable (X 0) P)
    {t δ : ℝ} (ht_gt : (∫ ω, X 0 ω ∂P)⁻¹ < t) (hδ : 0 < δ) (c : ℝ)
    (hcont : ContinuousAt (cramerRate (X 0) P) t⁻¹)
    (hfin : cramerRate (X 0) P t⁻¹ ≠ ∞) :
    Tendsto
      (fun u : ℝ ↦ u⁻¹ * log (P.real
        {ω | ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω < u ∧
             u + c < ∑ i ∈ Finset.range ⌊(1 + δ) * t * u⌋₊, X i ω}))
      atTop (𝓝 (-(t * (cramerRate (X 0) P t⁻¹).toReal))) := by
  set μ0 : ℝ := ∫ ω, X 0 ω ∂P
  have hm_pos : 0 < μ0 := integral_pos_of_ae_pos hpos hX0
  have ht_pos : 0 < t := (inv_pos.mpr hm_pos).trans ht_gt
  have hβ_gt : t < (1 + δ) * t := by nlinarith
  have hlt := tendsto_inv_mul_log_prob_sum_lt_floor hindep hident hpos hX0 ht_gt hcont hfin
  refine tendsto_inv_mul_log_real_of_ereal
    (fun _ hε ↦ eventually_ereal_upper_of_subset_tendsto
      (E := fun u ↦ {ω | ∑ i ∈ Finset.range ⌊t * u⌋₊, X i ω < u ∧
        u + c < ∑ i ∈ Finset.range ⌊(1 + δ) * t * u⌋₊, X i ω})
      (fun _ _ ⟨h, _⟩ ↦ h) hlt hε)
    (fun ε hε ↦ ?_)
  obtain ⟨η₀, hη₀, hnear⟩ := exists_rate_lt_of_continuousAt_gt ht_pos hε hcont hfin
  let η : ℝ := min η₀ (min (t⁻¹ / 2) (δ * μ0 / 4))
  have hη : 0 < η := lt_min hη₀ (lt_min (by positivity) (by positivity))
  let x₀ : ℝ := t⁻¹ - η / 2
  obtain ⟨hx₀_lt, hrate_le⟩ := hnear x₀ (by
    rw [show x₀ - t⁻¹ = -(η / 2) by dsimp only [x₀]; ring, abs_neg, abs_of_pos (half_pos hη)]
    exact (half_lt_self hη).trans_le (min_le_left _ _))
  have hμ0_fin : cramerRate (X 0) P μ0 ≠ ∞ := by
    rw [cramerRate_integral_eq_zero hX0]; exact ENNReal.zero_ne_top
  have hblk := eventually_ereal_block_inter_lower hindep hident isOpen_Ioo isOpen_Ioi
    (show x₀ ∈ Ioo (t⁻¹ - η) t⁻¹ from ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩)
    (mem_Ioi.mpr (by linarith : μ0 / 2 < μ0)) (ne_top_of_lt hx₀_lt) hμ0_fin ht_pos hβ_gt
    (half_pos hε)
  have hcoeff_gt : 1 < t * (t⁻¹ - η) + ((1 + δ) * t - t) * (μ0 / 2) := by
    have hη_le : η ≤ δ * μ0 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : t * (t⁻¹ - η) + ((1 + δ) * t - t) * (μ0 / 2) = 1 + t * (δ * μ0 / 2 - η) := by
      field_simp [ht_pos.ne']; ring
    linarith [mul_pos ht_pos (by linarith [mul_pos hδ hm_pos] : 0 < δ * μ0 / 2 - η)]
  have hev_sum_gt : ∀ᶠ u : ℝ in atTop,
      u + c < (⌊t * u⌋₊ : ℝ) * (t⁻¹ - η) +
        ((⌊(1 + δ) * t * u⌋₊ - ⌊t * u⌋₊ : ℕ) : ℝ) * (μ0 / 2) := by
    have hcu : Tendsto (fun u : ℝ ↦ c / u) atTop (𝓝 0) :=
      (by simpa using tendsto_inv_atTop_zero.const_mul c :
        Tendsto (fun u ↦ c * u⁻¹) atTop (𝓝 0)).congr fun u ↦ (div_eq_mul_inv c u).symm
    have htend := (((tendsto_natFloor_mul_div ht_pos).mul_const (t⁻¹ - η)).add
      ((tendsto_natFloor_sub_div ht_pos hβ_gt).mul_const (μ0 / 2))).sub hcu
    rw [sub_zero] at htend
    filter_upwards [htend.eventually (Ioi_mem_nhds hcoeff_gt), eventually_gt_atTop (0 : ℝ)]
      with u hu hu_pos
    have hm := mul_lt_mul_of_pos_right hu hu_pos
    have hrhs : (((⌊t * u⌋₊ : ℝ) / u) * (t⁻¹ - η) +
        (((⌊(1 + δ) * t * u⌋₊ - ⌊t * u⌋₊ : ℕ) : ℝ) / u) * (μ0 / 2) - c / u) * u =
        (⌊t * u⌋₊ : ℝ) * (t⁻¹ - η) +
          ((⌊(1 + δ) * t * u⌋₊ - ⌊t * u⌋₊ : ℕ) : ℝ) * (μ0 / 2) - c := by
      field_simp [hu_pos.ne']
    linarith
  have hev_n1 := (tendsto_natFloor_mul_atTop ht_pos).eventually (eventually_ge_atTop 1)
  have hev_m1 := (tendsto_natFloor_sub_atTop ht_pos hβ_gt).eventually (eventually_ge_atTop 1)
  filter_upwards [hblk, hev_sum_gt, hev_n1, hev_m1, eventually_gt_atTop (0 : ℝ)]
    with u hlb hsum_gt hn1 hm1 hu_pos
  set n := ⌊t * u⌋₊; set N := ⌊(1 + δ) * t * u⌋₊; set m := N - n
  have hn_le_N : n ≤ N := natFloor_mul_le_of_le ht_pos hβ_gt.le u
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn1
  have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hm1
  have hsub : ({ω | ((n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, X i ω ∈ Ioo (t⁻¹ - η) t⁻¹} ∩
      {ω | ((m : ℝ))⁻¹ * ∑ i ∈ Finset.Ico n N, X i ω ∈ Ioi (μ0 / 2)}) ⊆
      {ω | ∑ i ∈ Finset.range n, X i ω < u ∧ u + c < ∑ i ∈ Finset.range N, X i ω} := by
    intro ω ⟨hA, hB⟩; simp only [mem_ofPred_eq, mem_Ioo, mem_Ioi] at hA hB
    have hS1_gt : (n : ℝ) * (t⁻¹ - η) < ∑ i ∈ Finset.range n, X i ω := by
      have := (mul_lt_mul_iff_right₀ hn_pos).mpr hA.1; rwa [mul_inv_cancel_left₀ hn_pos.ne'] at this
    have hS1_lt : ∑ i ∈ Finset.range n, X i ω < (n : ℝ) * t⁻¹ := by
      have := (mul_lt_mul_iff_right₀ hn_pos).mpr hA.2; rwa [mul_inv_cancel_left₀ hn_pos.ne'] at this
    have hS2_gt : (m : ℝ) * (μ0 / 2) < ∑ i ∈ Finset.Ico n N, X i ω := by
      have := (mul_lt_mul_iff_right₀ hm_pos').mpr hB; rwa [mul_inv_cancel_left₀ hm_pos'.ne'] at this
    refine ⟨?_, ?_⟩
    · calc ∑ i ∈ Finset.range n, X i ω < (n : ℝ) * t⁻¹ := hS1_lt
        _ ≤ (t * u) * t⁻¹ := mul_le_mul_of_nonneg_right
            (Nat.floor_le (mul_nonneg ht_pos.le hu_pos.le)) (inv_pos.mpr ht_pos).le
        _ = u := by field_simp [ht_pos.ne']
    · rw [← Finset.sum_range_add_sum_Ico (fun i ↦ X i ω) hn_le_N]
      exact hsum_gt.trans (add_lt_add hS1_gt hS2_gt)
  have hconst_le : -(t * (cramerRate (X 0) P t⁻¹).toReal) - ε ≤
      -(t * (cramerRate (X 0) P x₀).toReal +
        ((1 + δ) * t - t) * (cramerRate (X 0) P μ0).toReal) - ε / 2 := by
    rw [cramerRate_integral_eq_zero hX0, ENNReal.toReal_zero, mul_zero, add_zero]
    exact hrate_le
  exact (EReal.coe_le_coe_iff.mpr hconst_le).trans <| hlb.trans <|
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
      (EReal.coe_nonneg.mpr (inv_pos.mpr hu_pos).le)

end ContinuousSpeedCramer

/-! ### Unit exponential i.i.d. non-vacuity witnesses -/

section ExponentialWitness

/-- Closed form of the Cramér rate function for the unit exponential law `expMeasure 1`:
for every `x > 0`, `cramerRate id (expMeasure 1) x = ENNReal.ofReal (x - 1 - log x)`. -/
theorem cramerRate_id_expMeasure_one {x : ℝ} (hx : 0 < x) :
    cramerRate id (expMeasure 1) x = ENNReal.ofReal (x - 1 - log x) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [cramerRate_def, integrableExpSet_id_expMeasure one_pos]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨1 - x⁻¹, sub_lt_self 1 (inv_pos.mpr hx), ?_⟩)
  · rintro _ ⟨s, hs, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    rw [cgf_id_expMeasure one_pos hs, one_div, log_inv, sub_neg_eq_add]
    have h1s : 0 < 1 - s := sub_pos.mpr hs
    have hlog := Real.log_le_sub_one_of_pos (mul_pos h1s hx)
    rw [log_mul h1s.ne' hx.ne'] at hlog
    linarith
  · dsimp only
    rw [cgf_id_expMeasure one_pos (sub_lt_self 1 (inv_pos.mpr hx)), sub_sub_cancel, div_inv_eq_mul,
      one_mul]
    congr 1; field_simp [hx.ne']

private lemma not_ae_const_id_expMeasure_one :
    ¬ ∃ c : ℝ, (id : ℝ → ℝ) =ᵐ[expMeasure 1] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  have h1 : expMeasure 1 (Ioi (max c 0 + 1)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hc)
    simp only [mem_ofPred_eq, id_eq]
    linarith [show max c 0 + 1 < x from hx, le_max_left c 0]
  rw [measure_Ioi_expMeasure one_pos, ite_eq_left (by linarith [le_max_right c 0])] at h1
  exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' h1

/-- Non-vacuity witness for `cramerInversion_lt` on the unit exponential distribution
`expMeasure 1` with `β < 0` and `r₀ = 1 - exp β ∈ (0, 1)`. -/
theorem cramerInversion_expMeasure_one_lt {β : ℝ} (hβ : β < 0) :
    sSup ((fun t : ℝ ↦ β * t - t * (cramerRate id (expMeasure 1) t⁻¹).toReal) '' Ioo 0 1) =
      exp β - 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmean : ∫ x, id x ∂expMeasure 1 = 1 := by simp [integral_id_expMeasure one_pos]
  have hexp_lt : exp β < 1 := exp_lt_one_iff.mpr hβ
  have hr₀ : 1 - exp β ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [exp_pos β]⟩
  have hcgf : cgf id (expMeasure 1) (1 - exp β) = -β := by
    rw [cgf_id_expMeasure one_pos hr₀.2, sub_sub_cancel, one_div, log_inv, log_exp]
  have hfin : ∀ t ∈ Ioo (0 : ℝ) (∫ x, id x ∂expMeasure 1)⁻¹,
      cramerRate id (expMeasure 1) t⁻¹ ≠ ∞ := fun t ht ↦ by
    rw [cramerRate_id_expMeasure_one (inv_pos.mpr ht.1)]; exact ENNReal.ofReal_ne_top
  have h := cramerInversion_lt (P := expMeasure 1) (X := id) (lam_c := 1) (β := β)
    (r₀ := 1 - exp β) (ae_pos_expMeasure 1) not_ae_const_id_expMeasure_one one_pos
    (integrableExpSet_id_expMeasure one_pos).symm.subset hr₀ hcgf hfin
  simpa [hmean] using h

/-- Non-vacuity witness for `cramerInversion_gt` on the unit exponential distribution
`expMeasure 1` with `β > 0` and `r₀ = 1 - exp β < 0`. -/
theorem cramerInversion_expMeasure_one_gt {β : ℝ} (hβ : 0 < β) :
    sSup ((fun t : ℝ ↦ β * t - t * (cramerRate id (expMeasure 1) t⁻¹).toReal) '' Ioi 1) =
      exp β - 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmean : ∫ x, id x ∂expMeasure 1 = 1 := by simp [integral_id_expMeasure one_pos]
  have hexp_gt : 1 < exp β := one_lt_exp_iff.mpr hβ
  have hr₀ : 1 - exp β < 0 := by linarith
  have hcgf : cgf id (expMeasure 1) (1 - exp β) = -β := by
    rw [cgf_id_expMeasure one_pos (by linarith), sub_sub_cancel, one_div, log_inv, log_exp]
  have hfin : ∀ t ∈ Ioi (∫ x, id x ∂expMeasure 1)⁻¹,
      cramerRate id (expMeasure 1) t⁻¹ ≠ ∞ := fun t ht ↦ by
    rw [hmean, inv_one] at ht
    rw [cramerRate_id_expMeasure_one (inv_pos.mpr (zero_lt_one.trans ht))]
    exact ENNReal.ofReal_ne_top
  have h := cramerInversion_gt (P := expMeasure 1) (X := id) (lam_c := 1) (β := β)
    (r₀ := 1 - exp β) (ae_pos_expMeasure 1) not_ae_const_id_expMeasure_one one_pos
    (integrableExpSet_id_expMeasure one_pos).symm.subset hr₀ hcgf hfin
  simpa [hmean] using h

private lemma continuousAt_cramerRate_expMeasure_one {x : ℝ} (hx : 0 < x) :
    ContinuousAt (cramerRate id (expMeasure 1)) x := by
  have hev : cramerRate id (expMeasure 1) =ᶠ[𝓝 x] fun y ↦ ENNReal.ofReal (y - 1 - log y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using cramerRate_id_expMeasure_one hy
  refine ContinuousAt.congr ?_ hev.symm
  exact ENNReal.continuous_ofReal.continuousAt.comp
    ((continuousAt_id.sub continuousAt_const).sub (continuousAt_log hx.ne'))

private lemma iid_infinitePi_expMeasure_one :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∀ k, IdentDistrib (X k) (X 0) P P) ∧
      (∀ᵐ ω ∂P, 0 < X 0 ω) ∧ Integrable (X 0) P ∧ (∫ ω, X 0 ω ∂P = 1) ∧
      cramerRate (X 0) P = cramerRate id (expMeasure 1) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hmap (k : ℕ) : P.map (X k) = expMeasure 1 :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ expMeasure 1) k
  have hindep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply k)]
    simp [P, X, hmap]
  have hident (k : ℕ) : IdentDistrib (X k) (X 0) P P :=
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hmap k, hmap 0]⟩
  have hpos : ∀ᵐ ω ∂P, 0 < X 0 ω :=
    ae_pos_of_hasLaw_expMeasure ⟨(measurable_pi_apply 0).aemeasurable, hmap 0⟩
  have hmeas0 : Measurable (X 0) := measurable_pi_apply 0
  have hX0_int : Integrable (X 0) P :=
    (integrable_map_measure (μ := P) aestronglyMeasurable_id hmeas0.aemeasurable).mp
      (by rw [hmap 0]; exact (memLp_id_expMeasure one_pos).integrable one_le_two)
  have hmean : ∫ ω, X 0 ω ∂P = 1 := by
    have := integral_map (μ := P) hmeas0.aemeasurable (f := id) aestronglyMeasurable_id
    rw [hmap 0] at this
    simpa using this.symm.trans (integral_id_expMeasure one_pos)
  have hrate : cramerRate (X 0) P = cramerRate id (expMeasure 1) := by
    rw [← cramerRate_id_map hmeas0.aemeasurable, hmap 0]
  exact ⟨inferInstance, hindep, hident, hpos, hX0_int, hmean, hrate⟩

/-- Non-vacuity witness for `tendsto_inv_mul_log_prob_sum_window_gt` on i.i.d. unit exponential
random variables (`Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)`): for `t ∈ (0, 1)`,
`δ ∈ (0, 1)`, and `c ∈ ℝ`, the continuous-speed window decay rate equals `-(1 - t + t * log t)`. -/
theorem tendsto_inv_mul_log_prob_sum_window_gt_expMeasure_one
    {t δ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
    Tendsto
      (fun u : ℝ ↦ u⁻¹ * log (P.real
        {ω | u < ∑ i ∈ Finset.range ⌊t * u⌋₊, ω i ∧
             ∑ i ∈ Finset.range ⌊(1 - δ) * t * u⌋₊, ω i < u - c}))
      atTop (𝓝 (-(1 - t + t * log t))) := by
  obtain ⟨hprob, hindep, hident, hpos, hX0_int, hmean, hrate⟩ := iid_infinitePi_expMeasure_one
  have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht.1
  have h := tendsto_inv_mul_log_prob_sum_window_gt hindep hident hpos hX0_int ht.1
    (by rw [hmean, inv_one]; exact ht.2) hδ c
    (hrate ▸ continuousAt_cramerRate_expMeasure_one ht_inv_pos)
    (by rw [hrate, cramerRate_id_expMeasure_one ht_inv_pos]; exact ENNReal.ofReal_ne_top)
  have hval : -(t * (cramerRate (fun ω : ℕ → ℝ ↦ ω 0)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) t⁻¹).toReal) = -(1 - t + t * log t) := by
    rw [hrate, cramerRate_id_expMeasure_one ht_inv_pos,
      ENNReal.toReal_ofReal (by linarith [Real.log_le_sub_one_of_pos ht_inv_pos]), log_inv]
    field_simp [ht.1.ne']; ring
  rwa [hval] at h

/-- Non-vacuity witness for `tendsto_inv_mul_log_prob_sum_window_lt` on i.i.d. unit exponential
random variables (`Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)`): for `1 < t`, `0 < δ`,
and `c ∈ ℝ`, the continuous-speed window decay rate equals `-(1 - t + t * log t)`. -/
theorem tendsto_inv_mul_log_prob_sum_window_lt_expMeasure_one
    {t δ : ℝ} (ht : 1 < t) (hδ : 0 < δ) (c : ℝ) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
    Tendsto
      (fun u : ℝ ↦ u⁻¹ * log (P.real
        {ω | ∑ i ∈ Finset.range ⌊t * u⌋₊, ω i < u ∧
             u + c < ∑ i ∈ Finset.range ⌊(1 + δ) * t * u⌋₊, ω i}))
      atTop (𝓝 (-(1 - t + t * log t))) := by
  obtain ⟨hprob, hindep, hident, hpos, hX0_int, hmean, hrate⟩ := iid_infinitePi_expMeasure_one
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  have h := tendsto_inv_mul_log_prob_sum_window_lt hindep hident hpos hX0_int
    (by rw [hmean, inv_one]; exact ht) hδ c
    (hrate ▸ continuousAt_cramerRate_expMeasure_one ht_inv_pos)
    (by rw [hrate, cramerRate_id_expMeasure_one ht_inv_pos]; exact ENNReal.ofReal_ne_top)
  have hval : -(t * (cramerRate (fun ω : ℕ → ℝ ↦ ω 0)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) t⁻¹).toReal) = -(1 - t + t * log t) := by
    rw [hrate, cramerRate_id_expMeasure_one ht_inv_pos,
      ENNReal.toReal_ofReal (by linarith [Real.log_le_sub_one_of_pos ht_inv_pos]), log_inv]
    field_simp [ht_pos.ne']; ring
  rwa [hval] at h

end ExponentialWitness

end ProbabilityTheory
