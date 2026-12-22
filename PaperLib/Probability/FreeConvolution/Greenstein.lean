module

public import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic

import PaperLib.Probability.FreeConvolution.VoiculescuTransform
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Greenstein's Analytic Continuation Theorem for Cauchy Transforms

This module proves Greenstein's analytic continuation criterion for the Cauchy transform
`cauchyTransform ν` across a real open interval `(a, b)` in terms of a nonnegative
real-analytic Lebesgue density `p` (`AnalyticOnNhd ℝ p (Ioo a b)`).

## Main declarations

* `ProbabilityTheory.integrable_inv_sub_of_im_ne_zero`: integrability of `t ↦ (z - t)⁻¹`
  against a finite Borel measure on `ℝ` whenever `z.im ≠ 0`.
* `ProbabilityTheory.cauchyTransform_add_measure`: additivity of `cauchyTransform` in the
  measure off the real axis.
* `ProbabilityTheory.eqOn_of_preconnected_of_real_Ioo`: identity principle for complex-analytic
  functions on a preconnected domain agreeing on a real open subinterval.
* `ProbabilityTheory.analyticOnNhd_upperHalfPlane_union`: analytic gluing across `ℂ⁺ ∪ V`.
* `ProbabilityTheory.exists_analyticOnNhd_complex_extension`: conjugation-equivariant complex
  analytic extension of a real-analytic function on an open real interval.
* `ProbabilityTheory.analyticOnNhd_cauchyTransform_compl_Ioo`: analyticity of
  `cauchyTransform (ν.restrict (Ioo c d)ᶜ)` on the open disk with real diameter `(c, d)`.
* `ProbabilityTheory.local_cauchyTransform_extension`: local analytic continuation of
  `cauchyTransform ν` across a real-analytic density interval with the explicit lower-half-plane
  jump formula.
* `ProbabilityTheory.greenstein_cauchyTransform_iff`: `cauchyTransform ν` extends
  analytically across `(a, b)` into `ℂ⁻` iff `ν.restrict (Ioo a b)` has a real-analytic
  Lebesgue density on `(a, b)`.

## References

* Hao-Wei Huang, Jiun-Chau Wang, *Regularity results for free L\'{e}vy processes*,
  arXiv:2203.00421 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open PaperLib.ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal NNReal

/-! ### Greenstein's theorem -/

namespace ProbabilityTheory

private lemma measurable_indicator_of_continuousOn {U : Set ℝ} (hU : IsOpen U) {p : ℝ → ℝ}
    (hp : ContinuousOn p U) : Measurable (U.indicator p) := by
  classical
  intro V hV
  have hpre : U.indicator p ⁻¹' V =
      (Subtype.val '' ((U.domRestrict p) ⁻¹' V)) ∪ (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
    ext x; by_cases hx : x ∈ U <;> by_cases h0 : (0 : ℝ) ∈ V <;> simp [hx, h0, Set.mem_image]
  rw [hpre]
  refine MeasurableSet.union
    ((MeasurableEmbedding.subtypeVal hU.measurableSet).measurableSet_image.mpr
      (hV.preimage (continuousOn_iff_continuous_domRestrict.mp hp).measurable)) ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

private lemma withDensity_ofReal_indicator {U : Set ℝ} (hU : MeasurableSet U) (p : ℝ → ℝ) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (U.indicator p x)) =
      (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  refine Measure.ext fun A hA ↦ ?_
  rw [withDensity_apply _ hA, withDensity_apply _ hA, ← lintegral_indicator hA,
    Measure.restrict_restrict hA, ← lintegral_indicator (hA.inter hU)]
  congr 1; ext x; by_cases hxA : x ∈ A <;> by_cases hxU : x ∈ U <;> simp [hxA, hxU]

private lemma analyticOnNhd_indicator {U : Set ℝ} (hU : IsOpen U) {p : ℝ → ℝ}
    (hp : AnalyticOnNhd ℝ p U) : AnalyticOnNhd ℝ (U.indicator p) U := fun x hx ↦
  (hp x hx).congr (by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (Set.indicator_of_mem hy p).symm)

/-- For a finite Borel measure `ν` on `ℝ` and any `z ∈ ℂ` off the real axis (`z.im ≠ 0`),
the Cauchy kernel `t ↦ (z - t)⁻¹` is `ν`-integrable. -/
theorem integrable_inv_sub_of_im_ne_zero (ν : Measure ℝ) [IsFiniteMeasure ν] {z : ℂ}
    (hz : z.im ≠ 0) : Integrable (fun t : ℝ ↦ (z - (t : ℂ))⁻¹) ν := by
  refine Integrable.of_bound ?_ (|z.im|⁻¹) (ae_of_all ν fun t ↦ ?_)
  · exact (Continuous.inv₀ (continuous_const.sub Complex.continuous_ofReal) fun t h ↦ by
      change z - (t : ℂ) = 0 at h
      have him : (z - (t : ℂ)).im = z.im := by simp
      rw [h, Complex.zero_im] at him
      exact hz him.symm).aestronglyMeasurable
  · rw [norm_inv]
    refine inv_anti₀ (abs_pos.mpr hz) ?_
    simpa [Complex.sub_im, Complex.ofReal_im] using Complex.abs_im_le_norm (z - (t : ℂ))

/-- Identity principle along a real open interval: two functions analytic on a preconnected
subset `U ⊆ ℂ` that agree on `(x₀ - δ, x₀ + δ)` with `δ > 0` and `(x₀ : ℂ) ∈ U` agree on
all of `U`. -/
theorem eqOn_of_preconnected_of_real_Ioo {U : Set ℂ} (hU : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hx₀ : (x₀ : ℂ) ∈ U)
    (hreal : ∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), f (t : ℂ) = g (t : ℂ)) :
    Set.EqOn f g U := by
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hU hx₀ ?_
  rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
  intro ε hε
  let t : ℝ := x₀ + min (ε / 2) (δ / 2)
  have hmin : 0 < min (ε / 2) (δ / 2) := lt_min (half_pos hε) (half_pos hδ)
  refine ⟨(t : ℂ), ?_, ⟨hreal t ⟨by dsimp [t]; linarith [min_le_right (ε / 2) (δ / 2)],
    by dsimp [t]; linarith [min_le_right (ε / 2) (δ / 2)]⟩,
    Complex.ofReal_injective.ne (by dsimp [t]; linarith)⟩⟩
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by dsimp [t]; linarith)]
  dsimp [t]
  linarith [min_le_left (ε / 2) (δ / 2)]

private lemma exists_monotone_Ioo_exhaustion {a b : ℝ} (hab : a < b) :
    ∃ S : ℕ → Set ℝ, Monotone S ∧ Ioo a b = ⋃ n : ℕ, S n ∧
      ∀ n : ℕ, ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧ S n = Ioo c d := by
  let S : ℕ → Set ℝ := fun n ↦
    Ioo (a + (b - a) / (2 * (n + 2 : ℝ))) (b - (b - a) / (2 * (n + 2 : ℝ)))
  refine ⟨S, fun m n hmn x hx ↦ ?_, ?_, fun n ↦ ?_⟩
  · have hpos : (b - a) / (2 * (n + 2 : ℝ)) ≤ (b - a) / (2 * (m + 2 : ℝ)) := by gcongr
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_Ioo, S]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (2 * min (x - a) (b - x)))
      have hmin : 0 < min (x - a) (b - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
      have hpos : (b - a) / (2 * (n + 2 : ℝ)) < min (x - a) (b - x) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : (b - a) / (2 * min (x - a) (b - x)) * (2 * min (x - a) (b - x)) = b - a := by
          field_simp [hmin.ne']
        nlinarith [min_le_left (x - a) (b - x)]
      exact ⟨n, by linarith [min_le_left (x - a) (b - x)],
        by linarith [min_le_right (x - a) (b - x)]⟩
    · rintro ⟨n, hx⟩
      have hpos : 0 < (b - a) / (2 * (n + 2 : ℝ)) := by positivity
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hpos : 0 < (b - a) / (2 * (n + 2 : ℝ)) := by positivity
    have hhalf : (b - a) / (2 * (n + 2 : ℝ)) < (b - a) / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact ⟨_, _, by linarith, by linarith, by linarith, rfl⟩

/-- Gluing of analytic functions on the upper half-plane and an open set `V ⊆ ℂ` that agree
on `V ∩ ℂ⁺`. -/
theorem analyticOnNhd_upperHalfPlane_union {V : Set ℂ} (hV : IsOpen V) {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F UpperHalfPlane.upperHalfPlaneSet) (hG : AnalyticOnNhd ℂ G V)
    (hFG : Set.EqOn G F (V ∩ UpperHalfPlane.upperHalfPlaneSet)) :
    AnalyticOnNhd ℂ (fun z ↦ if 0 < z.im then F z else G z)
      (UpperHalfPlane.upperHalfPlaneSet ∪ V) := by
  intro z hz
  rcases hz with hz_up | hzV
  · refine (hF z hz_up).congr ?_
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz_up] with w hw
    simp [show 0 < w.im from hw]
  · refine (hG z hzV).congr ?_
    filter_upwards [hV.mem_nhds hzV] with w hw
    split_ifs with hw_up
    · exact hFG ⟨hw, hw_up⟩
    · rfl

private lemma glue_balls_analyticOnNhd {S : Set ℝ}
    {r : ∀ x ∈ S, ℝ} (hr : ∀ x (hx : x ∈ S), 0 < r x hx)
    {f : ∀ x ∈ S, ℂ → ℂ}
    (hf : ∀ x (hx : x ∈ S), AnalyticOnNhd ℂ (f x hx) (Metric.ball (x : ℂ) (r x hx)))
    (hoverlap : ∀ x₁ (hx₁ : x₁ ∈ S) x₂ (hx₂ : x₂ ∈ S),
      Set.EqOn (f x₁ hx₁) (f x₂ hx₂)
        (Metric.ball (x₁ : ℂ) (r x₁ hx₁) ∩ Metric.ball (x₂ : ℂ) (r x₂ hx₂))) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ),
      V = (⋃ x, ⋃ (hx : x ∈ S), Metric.ball (x : ℂ) (r x hx)) ∧
      IsOpen V ∧ Complex.ofReal '' S ⊆ V ∧
      Set.MapsTo (starRingEnd ℂ) V V ∧ AnalyticOnNhd ℂ F V ∧
      (∀ x (hx : x ∈ S) {z : ℂ}, z ∈ Metric.ball (x : ℂ) (r x hx) → F z = f x hx z) := by
  classical
  let V : Set ℂ := ⋃ x, ⋃ (hx : x ∈ S), Metric.ball (x : ℂ) (r x hx)
  have hV_open : IsOpen V := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hV_sub : Complex.ofReal '' S ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, Metric.mem_ball_self (hr x hx)⟩⟩
  have hV_symm : Set.MapsTo (starRingEnd ℂ) V V := by
    intro z hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hxI, hzx⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxI, ?_⟩⟩
    rw [Metric.mem_ball, dist_eq_norm] at hzx ⊢
    rwa [← conj_ofReal x, ← map_sub, norm_conj]
  let F : ℂ → ℂ := fun z ↦
    if hz : z ∈ V then
      let x := Classical.choose (Set.mem_iUnion.mp hz)
      have hx := Classical.choose_spec (Set.mem_iUnion.mp hz)
      f x (Classical.choose (Set.mem_iUnion.mp hx)) z
    else 0
  have hF_eq : ∀ x (hx : x ∈ S) {z : ℂ}, z ∈ Metric.ball (x : ℂ) (r x hx) → F z = f x hx z := by
    intro x hx z hz
    have hzV : z ∈ V := Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hz⟩⟩
    dsimp only [F]
    rw [dite_eq_left hzV]
    set x' := Classical.choose (Set.mem_iUnion.mp hzV)
    have hx' := Classical.choose_spec (Set.mem_iUnion.mp hzV)
    exact hoverlap x' (Classical.choose (Set.mem_iUnion.mp hx')) x hx
      ⟨Classical.choose_spec (Set.mem_iUnion.mp hx'), hz⟩
  refine ⟨V, F, rfl, hV_open, hV_sub, hV_symm, ?_, hF_eq⟩
  intro z hz
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hxI, hzx⟩ := Set.mem_iUnion.mp hx
  refine (hf x hxI z hzx).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hzx] with w hw
  exact (hF_eq x hxI hw).symm

/-- Every real-analytic function `p : ℝ → ℝ` on an open interval `(a, b)` admits a
conjugation-equivariant holomorphic extension `p_ext` on a conjugation-invariant open
neighborhood `V ⊆ ℂ` of `Complex.ofReal '' Ioo a b`. -/
theorem exists_analyticOnNhd_complex_extension {a b : ℝ} {p : ℝ → ℝ}
    (hp : AnalyticOnNhd ℝ p (Ioo a b)) :
    ∃ (V : Set ℂ) (p_ext : ℂ → ℂ), IsOpen V ∧
      Complex.ofReal '' Ioo a b ⊆ V ∧ Set.MapsTo (starRingEnd ℂ) V V ∧
      AnalyticOnNhd ℂ p_ext V ∧
      (∀ x ∈ Ioo a b, p_ext (x : ℂ) = (p x : ℂ)) ∧
      (∀ z ∈ V, p_ext (starRingEnd ℂ z) = starRingEnd ℂ (p_ext z)) := by
  classical
  have hloc : ∀ x ∈ Ioo a b, ∃ r : ℝ, 0 < r ∧ ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (Metric.ball (x : ℂ) r) ∧
      (∀ t ∈ Ioo (x - r) (x + r), t ∈ Ioo a b ∧ f (t : ℂ) = (p t : ℂ)) ∧
      (∀ z ∈ Metric.ball (x : ℂ) r, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) := by
    intro x hx
    obtain ⟨q, r, hq⟩ := hp x hx
    obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq.r_pos
    set r₁ : ℝ := min (r₀ : ℝ) (min (x - a) (b - x))
    have hr₁_pos : 0 < r₁ :=
      lt_min (ENNReal.coe_pos.mp hr₀_pos) (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
    set r₁nn : ℝ≥0 := ⟨r₁, hr₁_pos.le⟩
    have hr₁_lt : (r₁nn : ℝ≥0∞) < r :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (min_le_left _ _)) hr₀_lt
    let qC : FormalMultilinearSeries ℂ ℂ ℂ :=
      FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (q.coeff n : ℂ))
    have hsum_r : Summable fun n ↦ ‖q n‖ * r₁ ^ n :=
      q.summable_norm_mul_pow (hr₁_lt.trans_le hq.r_le)
    have hsum_C : Summable fun n ↦ ‖qC n‖ * r₁ ^ n := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr₁_pos.le n)) (fun n ↦ ?_) hsum_r
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr₁_pos.le n)
      have hqC_le : ‖qC n‖ ≤ ‖(q.coeff n : ℂ)‖ := by
        dsimp only [qC, FormalMultilinearSeries.ofScalars]
        rw [norm_smul, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one]
      have hcoeff_le : ‖(q.coeff n : ℂ)‖ ≤ ‖q n‖ := by
        rw [Complex.norm_real, FormalMultilinearSeries.coeff]
        calc ‖(q n) fun _ ↦ 1‖ ≤ ‖q n‖ * ∏ _i : Fin n, ‖(1 : ℝ)‖ := (q n).le_opNorm _
          _ = ‖q n‖ := by simp
      exact hqC_le.trans hcoeff_le
    have hr₁_le_qC : (r₁nn : ℝ≥0∞) ≤ qC.radius := qC.le_radius_of_summable hsum_C
    have hqC_pos : 0 < qC.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hr₁_pos) hr₁_le_qC
    let f : ℂ → ℂ := fun z ↦ qC.sum (z - (x : ℂ))
    refine ⟨r₁, hr₁_pos, f, ?_, ?_, ?_⟩
    · refine (qC.hasFPowerSeriesOnBall hqC_pos).analyticOnNhd.comp
        (analyticOnNhd_id.sub analyticOnNhd_const) fun z hz ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      have hz_nn : ‖z - (x : ℂ)‖₊ < r₁nn := by exact_mod_cast hz
      exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hz_nn) hr₁_le_qC
    · intro t ht
      have htI : t ∈ Ioo a b := by
        have h1 : x - a ≥ r₁ := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : b - x ≥ r₁ := (min_le_right _ _).trans (min_le_right _ _)
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨htI, ?_⟩
      have habs : ‖t - x‖₊ < r₁nn := by
        rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs, abs_lt,
          show (r₁nn : ℝ) = r₁ from rfl]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hball' : t - x ∈ Metric.eball (0 : ℝ) r := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        exact lt_trans (ENNReal.coe_lt_coe.mpr habs) hr₁_lt
      have hhas := hq.hasSum hball'
      rw [show x + (t - x) = t by ring] at hhas
      have hhas' : HasSum (fun n ↦ ((t : ℂ) - x) ^ n * (q.coeff n : ℂ)) (p t : ℂ) := by
        have hcongr : (fun n ↦ ((q n (fun _ ↦ t - x) : ℝ) : ℂ)) =
            (fun n ↦ ((t : ℂ) - x) ^ n * (q.coeff n : ℂ)) := by
          ext n
          have hsmul : q n (fun _ ↦ t - x) = (t - x) ^ n * q.coeff n := by
            rw [FormalMultilinearSeries.coeff]
            have h := (q n).map_smul_univ (fun _ ↦ t - x) 1
            simpa only [Pi.one_apply, smul_eq_mul, mul_one, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin] using h
          rw [hsmul]; push_cast; ring
        rw [← hcongr]
        exact hhas.map Complex.ofRealCLM Complex.continuous_ofReal
      have hhasC : HasSum (fun n ↦ ((t : ℂ) - x) ^ n * (q.coeff n : ℂ)) (f (t : ℂ)) := by
        have hballC : (t : ℂ) - x ∈ Metric.eball (0 : ℂ) qC.radius := by
          rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
          have habsC : ‖(t : ℂ) - x‖₊ < r₁nn := by
            rw [← NNReal.coe_lt_coe, coe_nnNorm, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, abs_lt, show (r₁nn : ℝ) = r₁ from rfl]
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr habsC) hr₁_le_qC
        simpa [f, qC, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq]
          using qC.hasSum hballC
      exact hhasC.unique hhas'
    · intro z hz
      have hzC : z - x ∈ Metric.eball (0 : ℂ) qC.radius := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        have hz_nn : ‖z - (x : ℂ)‖₊ < r₁nn := by exact_mod_cast hz
        exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hz_nn) hr₁_le_qC
      have hconjC : starRingEnd ℂ z - x ∈ Metric.eball (0 : ℂ) qC.radius := by
        rw [← conj_ofReal x, ← map_sub, Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        have hnn : ‖starRingEnd ℂ (z - (x : ℂ))‖₊ = ‖z - (x : ℂ)‖₊ :=
          NNReal.eq (Complex.norm_conj _)
        rw [hnn, ← eNorm_eq_nnNorm, ← edist_zero_right]
        exact Metric.mem_eball.mp hzC
      have h1' : HasSum (fun n ↦ (starRingEnd ℂ z - x) ^ n * (q.coeff n : ℂ))
          (starRingEnd ℂ (f z)) := by
        have hcongr : (fun n ↦ starRingEnd ℂ (qC n (fun _ ↦ z - x))) =
            (fun n ↦ (starRingEnd ℂ z - x) ^ n * (q.coeff n : ℂ)) := by
          ext n; simp [qC, map_mul, map_pow, conj_ofReal, mul_comm]
        rw [← hcongr]
        exact (qC.hasSum hzC).map (starRingEnd ℂ) Complex.continuous_conj
      have h2' : HasSum (fun n ↦ (starRingEnd ℂ z - x) ^ n * (q.coeff n : ℂ))
          (f (starRingEnd ℂ z)) := by
        simpa [f, qC, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
          mul_comm] using qC.hasSum hconjC
      exact h2'.unique h1'
  choose r hr f hf hfp hfconj using hloc
  have hoverlap : ∀ x₁ (hx₁ : x₁ ∈ Ioo a b) x₂ (hx₂ : x₂ ∈ Ioo a b),
      Set.EqOn (f x₁ hx₁) (f x₂ hx₂)
        (Metric.ball (x₁ : ℂ) (r x₁ hx₁) ∩ Metric.ball (x₂ : ℂ) (r x₂ hx₂)) := by
    intro x₁ hx₁ x₂ hx₂
    by_cases hne :
        (Metric.ball (x₁ : ℂ) (r x₁ hx₁) ∩ Metric.ball (x₂ : ℂ) (r x₂ hx₂)).Nonempty
    · obtain ⟨w, hw₁, hw₂⟩ := hne
      rw [Metric.mem_ball, dist_eq_norm] at hw₁ hw₂
      have hwre₁ : |w.re - x₁| < r x₁ hx₁ :=
        (Complex.abs_re_le_norm (w - x₁)).trans_lt (by simpa using hw₁)
      have hwre₂ : |w.re - x₂| < r x₂ hx₂ :=
        (Complex.abs_re_le_norm (w - x₂)).trans_lt (by simpa using hw₂)
      set δ : ℝ := min (r x₁ hx₁ - |w.re - x₁|) (r x₂ hx₂ - |w.re - x₂|)
      have hδ : 0 < δ := lt_min (sub_pos.mpr hwre₁) (sub_pos.mpr hwre₂)
      refine eqOn_of_preconnected_of_real_Ioo
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
        ((hf x₁ hx₁).mono Set.inter_subset_left) ((hf x₂ hx₂).mono Set.inter_subset_right)
        hδ ⟨by simpa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub] using hwre₁,
          by simpa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub] using hwre₂⟩
        fun t ht ↦ ?_
      have hsub_t : ∀ {x rx : ℝ}, δ ≤ rx - |w.re - x| → |t - w.re| < δ →
          t ∈ Ioo (x - rx) (x + rx) :=
        fun {x rx} hrx htw ↦
          let h := abs_lt.mp ((abs_sub_le t w.re x).trans_lt (show |t - w.re| + |w.re - x| < rx by
            linarith))
          ⟨by linarith [h.1], by linarith [h.2]⟩
      have htw : |t - w.re| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [(hfp x₁ hx₁ t (hsub_t (min_le_left _ _) htw)).2,
        (hfp x₂ hx₂ t (hsub_t (min_le_right _ _) htw)).2]
    · exact fun z hz ↦ (hne ⟨z, hz⟩).elim
  obtain ⟨V, p_ext, hV_eq, hV_open, hV_sub, hV_symm, hp_ext_an, hp_ext_loc⟩ :=
    glue_balls_analyticOnNhd hr hf hoverlap
  refine ⟨V, p_ext, hV_open, hV_sub, hV_symm, hp_ext_an, ?_, ?_⟩
  · intro x hx
    rw [hp_ext_loc x hx (Metric.mem_ball_self (hr x hx))]
    exact (hfp x hx x ⟨by linarith [hr x hx], by linarith [hr x hx]⟩).2
  · intro z hz
    rw [hV_eq] at hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hxI, hzx⟩ := Set.mem_iUnion.mp hx
    have hzx' : starRingEnd ℂ z ∈ Metric.ball (x : ℂ) (r x hxI) := by
      rw [Metric.mem_ball, dist_eq_norm] at hzx ⊢
      rwa [← conj_ofReal x, ← map_sub, norm_conj]
    rw [hp_ext_loc x hxI hzx', hp_ext_loc x hxI hzx, hfconj x hxI z hzx]

/-- For a finite Borel measure `ν` on `ℝ` and `c < d`, the Cauchy transform of
`ν.restrict (Ioo c d)ᶜ` is complex-analytic on the open disk with real diameter `(c, d)`. -/
theorem analyticOnNhd_cauchyTransform_compl_Ioo (ν : Measure ℝ) [IsFiniteMeasure ν]
    {c d : ℝ} (hcd : c < d) :
    AnalyticOnNhd ℂ (cauchyTransform (ν.restrict (Ioo c d)ᶜ))
      (Metric.ball (((c + d) / 2 : ℝ) : ℂ) ((d - c) / 2)) := by
  let center : ℝ := (c + d) / 2
  let rad : ℝ := (d - c) / 2
  let μ : Measure ℝ := ν.restrict (Ioo c d)ᶜ
  have hrad : 0 < rad := by dsimp [rad]; linarith
  refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
  intro z₀ hz₀
  rw [Metric.mem_ball, dist_eq_norm] at hz₀
  let δ : ℝ := (rad - ‖z₀ - (center : ℂ)‖) / 2
  have hδ : 0 < δ := by dsimp [center, rad, δ] at hz₀ ⊢; linarith
  have hdist : ∀ t ∉ Ioo c d, ∀ z ∈ Metric.ball z₀ δ, δ ≤ ‖z - (t : ℂ)‖ := by
    intro t ht z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have ht_ge : rad ≤ |t - center| := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
      rcases ht with ht | ht <;> rw [le_abs]
      · right; dsimp [center, rad]; linarith
      · left; dsimp [center, rad]; linarith
    have htc : rad ≤ ‖(t : ℂ) - (center : ℂ)‖ := by
      simpa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using ht_ge
    have hzc : ‖z - (center : ℂ)‖ ≤ δ + ‖z₀ - (center : ℂ)‖ := by
      calc ‖z - (center : ℂ)‖ ≤ ‖z - z₀‖ + ‖z₀ - (center : ℂ)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ + ‖z₀ - (center : ℂ)‖ := add_le_add_left hz.le _
    have htri : ‖(t : ℂ) - (center : ℂ)‖ ≤ ‖z - (t : ℂ)‖ + ‖z - (center : ℂ)‖ := by
      calc ‖(t : ℂ) - (center : ℂ)‖ = ‖((t : ℂ) - z) + (z - (center : ℂ))‖ := by ring_nf
        _ ≤ ‖(t : ℂ) - z‖ + ‖z - (center : ℂ)‖ := norm_add_le _ _
        _ = ‖z - (t : ℂ)‖ + ‖z - (center : ℂ)‖ := by rw [norm_sub_rev]
    dsimp [center, rad, δ] at hzc htc htri ⊢
    linarith
  have hderiv : HasDerivAt (cauchyTransform μ)
      (-∫ t : ℝ, ((z₀ - (t : ℂ)) ^ 2)⁻¹ ∂μ) z₀ := by
    have hF' : ∀ᵐ (t : ℝ) ∂μ, ∀ z ∈ Metric.ball z₀ δ,
        HasDerivAt (fun w : ℂ ↦ (w - (t : ℂ))⁻¹) (-((z - (t : ℂ)) ^ 2)⁻¹) z := by
      dsimp only [μ]
      rw [ae_restrict_iff' (measurableSet_Ioo (a := c) (b := d)).compl]
      refine ae_of_all ν fun t ht z hz ↦ ?_
      have hne : z - (t : ℂ) ≠ 0 := fun h0 ↦ by
        have := hdist t (by simpa using ht) z hz
        rw [h0, norm_zero] at this
        linarith
      refine (((hasDerivAt_id' z).sub_const (t : ℂ)).inv hne).congr_deriv ?_
      field_simp
    have hbound : ∀ᵐ (t : ℝ) ∂μ, ∀ z ∈ Metric.ball z₀ δ,
        ‖-((z - (t : ℂ)) ^ 2)⁻¹‖ ≤ δ⁻¹ ^ 2 := by
      dsimp only [μ]
      rw [ae_restrict_iff' (measurableSet_Ioo (a := c) (b := d)).compl]
      refine ae_of_all ν fun t ht z hz ↦ ?_
      rw [norm_neg, norm_inv, norm_pow, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
        (inv_anti₀ hδ (hdist t (by simpa using ht) z hz)) 2
    have hmeas : ∀ᶠ z in 𝓝 z₀,
        AEStronglyMeasurable (fun t : ℝ ↦ (z - (t : ℂ))⁻¹) μ :=
      Eventually.of_forall fun z ↦
        ((continuous_const.sub Complex.continuous_ofReal).measurable.inv).aestronglyMeasurable
    have hint₀ : Integrable (fun t : ℝ ↦ (z₀ - (t : ℂ))⁻¹) μ := by
      refine Integrable.of_bound
        ((continuous_const.sub Complex.continuous_ofReal).measurable.inv).aestronglyMeasurable
        δ⁻¹ ?_
      dsimp only [μ]
      rw [ae_restrict_iff' (measurableSet_Ioo (a := c) (b := d)).compl]
      refine ae_of_all ν fun t ht ↦ ?_
      rw [norm_inv]
      exact inv_anti₀ hδ (hdist t (by simpa using ht) z₀ (Metric.mem_ball_self hδ))
    have hmeas' :
        AEStronglyMeasurable (fun t : ℝ ↦ -((z₀ - (t : ℂ)) ^ 2)⁻¹) μ :=
      (((continuous_const.sub Complex.continuous_ofReal).measurable.pow_const
        2).inv.neg).aestronglyMeasurable
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z (t : ℝ) ↦ (z - (t : ℂ))⁻¹) (F' := fun z (t : ℝ) ↦ -((z - (t : ℂ)) ^ 2)⁻¹)
      (Metric.ball_mem_nhds z₀ hδ) hmeas hint₀ hmeas' hbound (integrable_const _) hF'
    have heq_ct : (fun w ↦ ∫ t : ℝ, (w - (t : ℂ))⁻¹ ∂μ) = cauchyTransform μ := by
      ext w; exact (cauchyTransform_eq_integral _ _).symm
    rw [heq_ct, integral_neg] at hres
    exact hres.2
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma intervalIntegral_inv_sub_eq_log_sub (c d : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ∫ t in c..d, (z - (t : ℂ))⁻¹ =
      Complex.log (z - (c : ℂ)) - Complex.log ((d : ℂ) - z) -
        if 0 < z.im then Real.pi * I else -(Real.pi * I) := by
  have hderiv : ∀ t ∈ uIcc c d,
      HasDerivAt (fun x : ℝ ↦ -Complex.log (z - (x : ℂ))) (z - (t : ℂ))⁻¹ t := by
    intro t _
    have hmem : z - (t : ℂ) ∈ Complex.slitPlane :=
      Or.inr (by simpa [Complex.sub_im] using hz)
    have hlin : HasDerivAt (fun x : ℝ ↦ z - (x : ℂ)) (-1) t := by
      have h := (hasDerivAt_const t z).sub Complex.ofRealCLM.hasDerivAt
      simpa [Pi.sub_def] using h
    have hd := ((Complex.hasDerivAt_log hmem).comp t hlin).neg
    exact hd.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (z - (t : ℂ))⁻¹) volume c d :=
    (ContinuousOn.inv₀ (continuous_const.sub Complex.continuous_ofReal).continuousOn
      fun t _ h0 ↦ hz (by simpa [Complex.sub_im] using congrArg Complex.im h0)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlog_neg : Complex.log (z - (d : ℂ)) = Complex.log ((d : ℂ) - z) +
      if 0 < z.im then Real.pi * I else -(Real.pi * I) := by
    rw [show z - (d : ℂ) = -((d : ℂ) - z) by ring, Complex.log, Complex.log, norm_neg]
    split_ifs with hpos
    · have him : ((d : ℂ) - z).im < 0 := by simpa using hpos
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
      push_cast
      ring
    · have him : 0 < ((d : ℂ) - z).im := by
        have := lt_or_gt_of_ne hz
        simp [this.resolve_right hpos]
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
      push_cast
      ring
  rw [hlog_neg]
  ring

private lemma analyticOnNhd_intervalIntegral_dslope {p_ext : ℂ → ℂ} {x₀ r₀ R₁ : ℝ}
    (hr₀ : 0 < r₀) (hR₁ : r₀ < R₁)
    (hp : AnalyticOnNhd ℂ p_ext (Metric.closedBall (x₀ : ℂ) R₁)) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ t in (x₀ - r₀)..(x₀ + r₀), dslope p_ext (t : ℂ) z)
      (Metric.ball (x₀ : ℂ) r₀) := by
  let c : ℝ := x₀ - r₀
  let d : ℝ := x₀ + r₀
  have hcd : c ≤ d := by dsimp [c, d]; linarith
  have hR₁_pos : 0 < R₁ := lt_trans hr₀ hR₁
  have hdiff : DifferentiableOn ℂ p_ext (Metric.closedBall (x₀ : ℂ) R₁) := fun w hw ↦
    (hp w hw).differentiableAt.differentiableWithinAt
  have hcint_p : CircleIntegrable p_ext (x₀ : ℂ) R₁ :=
    (hdiff.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hR₁_pos.le
  have hdslope_rep : ∀ t ∈ Icc c d, ∀ z ∈ Metric.ball (x₀ : ℂ) r₀,
      dslope p_ext (t : ℂ) z = (2 * Real.pi * I : ℂ)⁻¹ *
        ∮ ζ in C((x₀ : ℂ), R₁), p_ext ζ / ((ζ - z) * (ζ - (t : ℂ))) := by
    intro t ht z hz
    have ht_ball : (t : ℂ) ∈ Metric.ball (x₀ : ℂ) R₁ := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      dsimp [c, d] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hz_ball : z ∈ Metric.ball (x₀ : ℂ) R₁ :=
      Metric.ball_subset_ball hR₁.le hz
    by_cases hzt : z = (t : ℂ)
    · subst hzt
      rw [dslope_same]
      have hderiv₁ : HasDerivAt (fun w ↦ ∮ ζ in C((x₀ : ℂ), R₁), (ζ - w)⁻¹ • p_ext ζ)
          (∮ ζ in C((x₀ : ℂ), R₁), (ζ - (t : ℂ)) ^ (-2 : ℤ) • p_ext ζ) (t : ℂ) :=
        hasDerivAt_circleIntegral_sub_inv_smul hcint_p (fun hmem ↦ by
          rw [Metric.mem_sphere, abs_of_pos hR₁_pos] at hmem
          rw [Metric.mem_ball] at ht_ball
          linarith)
      have hderiv₂ : HasDerivAt (fun w ↦ ∮ ζ in C((x₀ : ℂ), R₁), (ζ - w)⁻¹ • p_ext ζ)
          ((2 * Real.pi * I : ℂ) * deriv p_ext (t : ℂ)) (t : ℂ) := by
        have hloc : (fun w ↦ ∮ ζ in C((x₀ : ℂ), R₁), (ζ - w)⁻¹ • p_ext ζ) =ᶠ[𝓝 (t : ℂ)]
            fun w ↦ (2 * Real.pi * I : ℂ) * p_ext w := by
          filter_upwards [Metric.isOpen_ball.mem_nhds ht_ball] with w hw
          simpa [smul_eq_mul] using hdiff.circleIntegral_sub_inv_smul hw
        have hdp : HasDerivAt p_ext (deriv p_ext (t : ℂ)) (t : ℂ) :=
          (hp (t : ℂ) (Metric.ball_subset_closedBall ht_ball)).differentiableAt.hasDerivAt
        exact (hdp.const_mul _).congr_of_eventuallyEq hloc
      have heq := hderiv₁.unique hderiv₂
      have heq' : deriv p_ext (t : ℂ) = (2 * Real.pi * I : ℂ)⁻¹ *
          ∮ ζ in C((x₀ : ℂ), R₁), (ζ - (t : ℂ)) ^ (-2 : ℤ) • p_ext ζ := by
        rw [heq]
        field_simp [Complex.two_pi_I_ne_zero]
      rw [heq']
      congr 1
      refine circleIntegral.integral_congr hR₁_pos.le fun ζ _ ↦ ?_
      rw [smul_eq_mul, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      ring
    · rw [dslope_of_ne _ hzt, slope_def_module, smul_eq_mul]
      have hcint_w : ∀ w ∈ Metric.ball (x₀ : ℂ) R₁,
          CircleIntegrable (fun ζ ↦ (ζ - w)⁻¹ • p_ext ζ) (x₀ : ℂ) R₁ := by
        intro w hw
        rw [Metric.mem_ball, dist_eq_norm] at hw
        refine ContinuousOn.circleIntegrable hR₁_pos.le ?_
        refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun ζ hζ h0 ↦ ?_).smul
          (hdiff.continuousOn.mono Metric.sphere_subset_closedBall)
        rw [Metric.mem_sphere, dist_eq_norm] at hζ
        have hζw : ζ = w := sub_eq_zero.mp h0
        rw [hζw] at hζ
        linarith
      have hcz := hdiff.circleIntegral_sub_inv_smul hz_ball
      have hct := hdiff.circleIntegral_sub_inv_smul ht_ball
      have hsub_int : (∮ ζ in C((x₀ : ℂ), R₁), (ζ - z)⁻¹ • p_ext ζ) -
            (∮ ζ in C((x₀ : ℂ), R₁), (ζ - (t : ℂ))⁻¹ • p_ext ζ) =
          ∮ ζ in C((x₀ : ℂ), R₁), (z - (t : ℂ)) * (p_ext ζ / ((ζ - z) * (ζ - (t : ℂ)))) := by
        rw [← circleIntegral.integral_sub (hcint_w z hz_ball) (hcint_w (t : ℂ) ht_ball)]
        refine circleIntegral.integral_congr hR₁_pos.le fun ζ hζ ↦ ?_
        rw [Metric.mem_sphere, dist_eq_norm] at hζ
        rw [Metric.mem_ball, dist_eq_norm] at hz_ball ht_ball
        have hζz : ζ - z ≠ 0 := fun h0 ↦ by rw [sub_eq_zero.mp h0] at hζ; linarith
        have hζt : ζ - (t : ℂ) ≠ 0 := fun h0 ↦ by rw [sub_eq_zero.mp h0] at hζ; linarith
        rw [smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      have hconst_mul :
          ∮ ζ in C((x₀ : ℂ), R₁), (z - (t : ℂ)) * (p_ext ζ / ((ζ - z) * (ζ - (t : ℂ)))) =
            (z - (t : ℂ)) * ∮ ζ in C((x₀ : ℂ), R₁), p_ext ζ / ((ζ - z) * (ζ - (t : ℂ))) := by
        simp
      have h2pi : (2 * Real.pi * I : ℂ) * (p_ext z - p_ext (t : ℂ)) =
          (z - (t : ℂ)) * ∮ ζ in C((x₀ : ℂ), R₁), p_ext ζ / ((ζ - z) * (ζ - (t : ℂ))) := by
        rw [mul_sub, ← smul_eq_mul (2 * Real.pi * I : ℂ), ← smul_eq_mul (2 * Real.pi * I : ℂ),
          ← hcz, ← hct, hsub_int, hconst_mul]
      calc (z - (t : ℂ))⁻¹ * (p_ext z - p_ext (t : ℂ))
          = ((2 * Real.pi * I : ℂ) * (z - (t : ℂ)))⁻¹ *
              ((2 * Real.pi * I : ℂ) * (p_ext z - p_ext (t : ℂ))) := by
            field_simp [Complex.two_pi_I_ne_zero, sub_ne_zero.mpr hzt]
        _ = (2 * Real.pi * I : ℂ)⁻¹ *
              ∮ ζ in C((x₀ : ℂ), R₁), p_ext ζ / ((ζ - z) * (ζ - (t : ℂ))) := by
            rw [h2pi]
            field_simp [Complex.two_pi_I_ne_zero, sub_ne_zero.mpr hzt]
  let φ : ℂ → ℂ := fun ζ ↦ (2 * Real.pi * I : ℂ)⁻¹ * p_ext ζ * ∫ t in c..d, (ζ - (t : ℂ))⁻¹
  have hdist_st : ∀ ζ ∈ Metric.sphere (x₀ : ℂ) R₁, ∀ t ∈ Icc c d,
      R₁ - r₀ ≤ ‖ζ - (t : ℂ)‖ := by
    intro ζ hζ t ht
    rw [Metric.mem_sphere, dist_eq_norm] at hζ
    have ht_le : ‖(t : ℂ) - (x₀ : ℂ)‖ ≤ r₀ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      dsimp [c, d] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htri : ‖ζ - (x₀ : ℂ)‖ ≤ ‖ζ - (t : ℂ)‖ + ‖(t : ℂ) - (x₀ : ℂ)‖ := by
      calc ‖ζ - (x₀ : ℂ)‖ = ‖(ζ - (t : ℂ)) + ((t : ℂ) - (x₀ : ℂ))‖ := by ring_nf
        _ ≤ ‖ζ - (t : ℂ)‖ + ‖(t : ℂ) - (x₀ : ℂ)‖ := norm_add_le _ _
    linarith
  have hcint_φ : CircleIntegrable φ (x₀ : ℂ) R₁ := by
    refine ContinuousOn.circleIntegrable hR₁_pos.le ?_
    have hcont_int : ContinuousOn (fun ζ ↦ ∫ t in c..d, (ζ - (t : ℂ))⁻¹)
        (Metric.sphere (x₀ : ℂ) R₁) := by
      rw [continuousOn_iff_continuous_domRestrict]
      simp_rw [intervalIntegral.integral_of_le hcd]
      refine continuous_of_dominated
        (bound := fun _ : ℝ ↦ (R₁ - r₀)⁻¹) (fun ζ ↦ ?_) (fun ζ ↦ ?_)
        (integrable_const _) ?_
      · exact ((continuous_const.sub Complex.continuous_ofReal).measurable.inv).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Ioc]
        refine ae_of_all _ fun t ht ↦ ?_
        rw [norm_inv]
        exact inv_anti₀ (sub_pos.mpr hR₁) (hdist_st ζ.val ζ.property t (Ioc_subset_Icc_self ht))
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          continuous_iff_continuousAt.mpr fun ζ ↦ ?_
        have hne : ζ.val - (t : ℂ) ≠ 0 := fun h0 ↦ by
          have := hdist_st ζ.val ζ.property t (Ioc_subset_Icc_self ht)
          rw [h0, norm_zero] at this
          linarith
        exact (continuous_subtypeVal.sub continuous_const).continuousAt.inv₀ hne
    exact ((continuousOn_const.mul (hdiff.continuousOn.mono Metric.sphere_subset_closedBall)).mul
      hcont_int)
  refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
  have heq_G : ∀ z ∈ Metric.ball (x₀ : ℂ) r₀,
      (∫ t in c..d, dslope p_ext (t : ℂ) z) = ∮ ζ in C((x₀ : ℂ), R₁), (ζ - z)⁻¹ • φ ζ := by
    intro z hz
    have hcongr_t : ∫ t in c..d, dslope p_ext (t : ℂ) z =
        ∫ t in c..d, (2 * Real.pi * I : ℂ)⁻¹ *
          ∮ ζ in C((x₀ : ℂ), R₁), p_ext ζ / ((ζ - z) * (ζ - (t : ℂ))) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hcd] at ht
      exact hdslope_rep t ht z hz
    rw [hcongr_t, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hcd]
    simp_rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    let g : ℝ → ℝ → ℂ := fun t θ ↦
      deriv (circleMap (x₀ : ℂ) R₁) θ •
        (p_ext (circleMap (x₀ : ℂ) R₁ θ) /
          ((circleMap (x₀ : ℂ) R₁ θ - z) * (circleMap (x₀ : ℂ) R₁ θ - (t : ℂ))))
    have hg_cont : ContinuousOn (Function.uncurry g) (Icc c d ×ˢ Icc 0 (2 * Real.pi)) := by
      have hmap : Continuous (fun θ : ℝ ↦ circleMap (x₀ : ℂ) R₁ θ) :=
        continuous_circleMap (x₀ : ℂ) R₁
      have hdmap : Continuous (fun θ : ℝ ↦ deriv (circleMap (x₀ : ℂ) R₁) θ) := by
        simp_rw [deriv_circleMap]
        fun_prop
      have hne_z : ∀ θ : ℝ, circleMap (x₀ : ℂ) R₁ θ - z ≠ 0 := fun θ h0 ↦ by
        have hs := circleMap_mem_sphere (x₀ : ℂ) hR₁_pos.le θ
        rw [Metric.mem_sphere, dist_eq_norm, sub_eq_zero.mp h0] at hs
        rw [Metric.mem_ball, dist_eq_norm] at hz
        linarith
      have hne_t : ∀ p : ℝ × ℝ, p ∈ Icc c d ×ˢ Icc 0 (2 * Real.pi) →
          circleMap (x₀ : ℂ) R₁ p.2 - (p.1 : ℂ) ≠ 0 := fun p hp h0 ↦ by
        have hs := circleMap_mem_sphere (x₀ : ℂ) hR₁_pos.le p.2
        have := hdist_st (circleMap (x₀ : ℂ) R₁ p.2) hs p.1 hp.1
        rw [h0, norm_zero] at this
        linarith
      have hp_comp : Continuous (fun θ : ℝ ↦ p_ext (circleMap (x₀ : ℂ) R₁ θ)) :=
        hdiff.continuousOn.comp_continuous hmap fun θ ↦
          Metric.sphere_subset_closedBall (circleMap_mem_sphere (x₀ : ℂ) hR₁_pos.le θ)
      have hg_eq : Function.uncurry g = fun p : ℝ × ℝ ↦
          (deriv (circleMap (x₀ : ℂ) R₁) p.2 * p_ext (circleMap (x₀ : ℂ) R₁ p.2)) /
            ((circleMap (x₀ : ℂ) R₁ p.2 - z) * (circleMap (x₀ : ℂ) R₁ p.2 - (p.1 : ℂ))) := by
        ext ⟨t, θ⟩; simp only [Function.uncurry_apply_pair, g, smul_eq_mul, mul_div_assoc]
      rw [hg_eq]
      exact ContinuousOn.div
        ((hdmap.comp continuous_snd).mul (hp_comp.comp continuous_snd)).continuousOn
        (((hmap.comp continuous_snd).sub continuous_const).mul
          ((hmap.comp continuous_snd).sub
            (Complex.continuous_ofReal.comp continuous_fst))).continuousOn
        fun p hp ↦ mul_ne_zero (hne_z p.2) (hne_t p hp)
    have hg_int : Integrable (Function.uncurry g)
        ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
      have hint_on : IntegrableOn (Function.uncurry g) (Ioc c d ×ˢ Ioc 0 (2 * Real.pi))
          (volume.prod volume) :=
        (hg_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      simpa only [IntegrableOn, Measure.prod_restrict] using hint_on
    rw [MeasureTheory.integral_integral_swap hg_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    have hpull : ∫ t in Ioc c d, g t θ =
        (deriv (circleMap (x₀ : ℂ) R₁) θ * p_ext (circleMap (x₀ : ℂ) R₁ θ) *
          (circleMap (x₀ : ℂ) R₁ θ - z)⁻¹) *
          ∫ t in Ioc c d, (circleMap (x₀ : ℂ) R₁ θ - (t : ℂ))⁻¹ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      dsimp only [g]
      rw [smul_eq_mul, div_eq_mul_inv, mul_inv]
      ring
    rw [hpull, ← intervalIntegral.integral_of_le hcd]
    dsimp only [φ]
    rw [smul_eq_mul]
    ring
  intro z hz
  have hnot : z ∉ Metric.sphere (x₀ : ℂ) |R₁| := by
    rw [Metric.mem_sphere, dist_eq_norm, abs_of_pos hR₁_pos]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hd := hasDerivAt_circleIntegral_sub_inv_smul hcint_φ hnot
  have hcongr : (fun w ↦ ∮ ζ in C((x₀ : ℂ), R₁), (ζ - w)⁻¹ • φ ζ) =ᶠ[𝓝 z]
      fun w ↦ ∫ t in c..d, dslope p_ext (t : ℂ) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact (heq_G w hw).symm
  exact (hd.congr_of_eventuallyEq hcongr.symm).differentiableAt.differentiableWithinAt

/-- Additivity of the Cauchy transform in the measure off the real axis:
`cauchyTransform (μ₁ + μ₂) z = cauchyTransform μ₁ z + cauchyTransform μ₂ z` whenever
`z.im ≠ 0`. -/
theorem cauchyTransform_add_measure {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {z : ℂ} (hz : z.im ≠ 0) :
    cauchyTransform (μ₁ + μ₂) z = cauchyTransform μ₁ z + cauchyTransform μ₂ z := by
  rw [cauchyTransform_eq_integral, cauchyTransform_eq_integral, cauchyTransform_eq_integral]
  exact integral_add_measure (integrable_inv_sub_of_im_ne_zero μ₁ hz)
    (integrable_inv_sub_of_im_ne_zero μ₂ hz)

/-- Local analytic continuation of `cauchyTransform ν` across a real-analytic density
interval `(a, b)` around a point `x₀ ∈ (a, b)`: given a conjugation-equivariant holomorphic
extension `p_ext` of the nonnegative real-analytic density `p` on an open set `V ∋ x₀`,
`cauchyTransform ν` continues analytically to a disk `Metric.ball (x₀ : ℂ) r₀ ⊆ V` and
satisfies `G_loc z = conj (cauchyTransform ν (conj z)) - 2 * π * I * p_ext z` for `z.im < 0`. -/
theorem local_cauchyTransform_extension {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a b : ℝ} {p : ℝ → ℝ} {V : Set ℂ} {p_ext : ℂ → ℂ}
    (hp_an : AnalyticOnNhd ℝ p (Ioo a b))
    (hp_nn : ∀ x ∈ Ioo a b, 0 ≤ p x)
    (hp_ext_an : AnalyticOnNhd ℂ p_ext V)
    (hp_ext_eq : ∀ x ∈ Ioo a b, p_ext (x : ℂ) = (p x : ℂ))
    (hp_ext_conj : ∀ z ∈ V, p_ext (starRingEnd ℂ z) = starRingEnd ℂ (p_ext z))
    (hν : ν.restrict (Ioo a b) = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) (hx₀V : (x₀ : ℂ) ∈ V) (hV : IsOpen V) :
    ∃ r₀ > (0 : ℝ), ∃ G_loc : ℂ → ℂ,
      Metric.ball (x₀ : ℂ) r₀ ⊆ V ∧
      Ioo (x₀ - r₀) (x₀ + r₀) ⊆ Ioo a b ∧
      AnalyticOnNhd ℂ G_loc (Metric.ball (x₀ : ℂ) r₀) ∧
      Set.EqOn G_loc (cauchyTransform ν)
        (Metric.ball (x₀ : ℂ) r₀ ∩ UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) r₀, z.im < 0 →
        G_loc z = starRingEnd ℂ (cauchyTransform ν (starRingEnd ℂ z)) -
          2 * Real.pi * I * p_ext z) := by
  obtain ⟨R, hR, hballV⟩ := Metric.isOpen_iff.mp hV (x₀ : ℂ) hx₀V
  set r₀ : ℝ := min (R / 3) (min (x₀ - a) (b - x₀)) / 2
  have hr₀ : 0 < r₀ := by
    have h1 : 0 < R / 3 := by linarith
    have h2 : 0 < min (x₀ - a) (b - x₀) := lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2])
    positivity
  set R₁ : ℝ := 2 * r₀
  have hR₁_lt : r₀ < R₁ := by dsimp [R₁]; linarith
  have hR₁_le_R : R₁ < R := by
    have hle : r₀ ≤ R / 6 := by
      have : min (R / 3) (min (x₀ - a) (b - x₀)) ≤ R / 3 := min_le_left _ _
      dsimp [r₀]
      linarith
    dsimp [R₁]
    linarith
  have hclosedV : Metric.closedBall (x₀ : ℂ) R₁ ⊆ V :=
    (Metric.closedBall_subset_ball hR₁_le_R).trans hballV
  let c : ℝ := x₀ - r₀
  let d : ℝ := x₀ + r₀
  have hcd : c < d := by dsimp [c, d]; linarith
  have hIcc_sub : Icc c d ⊆ Ioo a b := fun t ht ↦ by
    have hle₁ : r₀ ≤ (x₀ - a) / 2 := by
      have := (min_le_right (R / 3) (min (x₀ - a) (b - x₀))).trans (min_le_left _ _)
      dsimp [r₀]; linarith
    have hle₂ : r₀ ≤ (b - x₀) / 2 := by
      have := (min_le_right (R / 3) (min (x₀ - a) (b - x₀))).trans (min_le_right _ _)
      dsimp [r₀]; linarith
    dsimp [c, d] at ht
    exact ⟨by linarith [ht.1, hx₀.1], by linarith [ht.2, hx₀.2]⟩
  have hIoo_sub : Ioo c d ⊆ Ioo a b := Set.Ioo_subset_Icc_self.trans hIcc_sub
  have hp_mem : AnalyticOnNhd ℂ p_ext (Metric.closedBall (x₀ : ℂ) R₁) :=
    hp_ext_an.mono hclosedV
  have hcint_dslope := analyticOnNhd_intervalIntegral_dslope hr₀ hR₁_lt hp_mem
  have hct_compl : AnalyticOnNhd ℂ (cauchyTransform (ν.restrict (Ioo c d)ᶜ))
      (Metric.ball (x₀ : ℂ) r₀) := by
    convert analyticOnNhd_cauchyTransform_compl_Ioo ν hcd using 2
    · dsimp [c, d]; ring_nf
    · dsimp [c, d]; ring_nf
  let G_loc : ℂ → ℂ := fun z ↦
    cauchyTransform (ν.restrict (Ioo c d)ᶜ) z -
      (∫ t in c..d, dslope p_ext (t : ℂ) z) +
      p_ext z * (Complex.log (z - (c : ℂ)) - Complex.log ((d : ℂ) - z) - Real.pi * I)
  have hball_sub_V : Metric.ball (x₀ : ℂ) r₀ ⊆ V :=
    (Metric.ball_subset_ball hR₁_lt.le).trans (Metric.ball_subset_closedBall.trans hclosedV)
  have hre_bounds : ∀ z ∈ Metric.ball (x₀ : ℂ) r₀, c < z.re ∧ z.re < d := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : |z.re - x₀| ≤ ‖z - (x₀ : ℂ)‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (x₀ : ℂ))
    have h2 := abs_lt.mp (lt_of_le_of_lt h1 hz)
    dsimp [c, d]
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hG_an : AnalyticOnNhd ℂ G_loc (Metric.ball (x₀ : ℂ) r₀) := by
    have hlog_an : AnalyticOnNhd ℂ
        (fun z ↦ Complex.log (z - (c : ℂ)) - Complex.log ((d : ℂ) - z) - Real.pi * I)
        (Metric.ball (x₀ : ℂ) r₀) := by
      refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
      intro z hz
      have hre := hre_bounds z hz
      have hslit₁ : z - (c : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hre.1])
      have hslit₂ : (d : ℂ) - z ∈ Complex.slitPlane := Or.inl (by simp [hre.2])
      exact (((Complex.differentiableAt_log hslit₁).comp z
        (differentiableAt_id.sub_const _)).sub
        ((Complex.differentiableAt_log hslit₂).comp z
        ((differentiableAt_const _).sub differentiableAt_id))).sub_const _
        |>.differentiableWithinAt
    exact (hct_compl.sub hcint_dslope).add ((hp_ext_an.mono hball_sub_V).mul hlog_an)
  have hG_upper : Set.EqOn G_loc (cauchyTransform ν)
      (Metric.ball (x₀ : ℂ) r₀ ∩ UpperHalfPlane.upperHalfPlaneSet) := by
    intro z hz
    have hz_ball : z ∈ Metric.ball (x₀ : ℂ) r₀ := hz.1
    have hzim : 0 < z.im := hz.2
    have hsplit : ν = ν.restrict (Ioo c d)ᶜ + ν.restrict (Ioo c d) := by
      rw [add_comm]
      exact (Measure.restrict_add_restrict_compl measurableSet_Ioo).symm
    have hct_split : cauchyTransform ν z =
        cauchyTransform (ν.restrict (Ioo c d)ᶜ) z + cauchyTransform (ν.restrict (Ioo c d)) z := by
      conv_lhs => rw [hsplit]
      exact cauchyTransform_add_measure hzim.ne'
    have hν_cd : ν.restrict (Ioo c d) =
        (volume.restrict (Ioo c d)).withDensity
          (fun x ↦ ENNReal.ofReal ((Ioo a b).indicator p x)) := by
      calc ν.restrict (Ioo c d)
          = ν.restrict (Ioo c d ∩ Ioo a b) := by rw [Set.inter_eq_left.mpr hIoo_sub]
        _ = (ν.restrict (Ioo a b)).restrict (Ioo c d) :=
            (Measure.restrict_restrict (measurableSet_Ioo (a := c) (b := d))).symm
        _ = (volume.restrict (Ioo c d)).withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
            rw [hν, restrict_withDensity measurableSet_Ioo]
        _ = _ := withDensity_congr_ae (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            rw [Set.indicator_of_mem (hIoo_sub hx)])
    have hp_meas : Measurable (fun x ↦ ENNReal.ofReal ((Ioo a b).indicator p x)) :=
      (measurable_indicator_of_continuousOn isOpen_Ioo hp_an.continuousOn).ennreal_ofReal
    have hct_cd : cauchyTransform (ν.restrict (Ioo c d)) z =
        ∫ t in c..d, p_ext (t : ℂ) * (z - (t : ℂ))⁻¹ := by
      rw [cauchyTransform_eq_integral, hν_cd,
        integral_withDensity_eq_integral_toReal_smul hp_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      rw [intervalIntegral.integral_of_le hcd.le, ← integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have htI : t ∈ Ioo a b := hIcc_sub (Ioc_subset_Icc_self ht)
      rw [Set.indicator_of_mem htI, ENNReal.toReal_ofReal (hp_nn t htI),
        hp_ext_eq t htI, Complex.real_smul]
    have hint₁ : IntervalIntegrable (fun t : ℝ ↦ dslope p_ext (t : ℂ) z) volume c d := by
      have hcont : ContinuousOn (fun t : ℝ ↦ dslope p_ext (t : ℂ) z) (Icc c d) := by
        have hcongr : Set.EqOn (fun t : ℝ ↦ dslope p_ext (t : ℂ) z)
            (fun t : ℝ ↦ (z - (t : ℂ))⁻¹ * (p_ext z - p_ext (t : ℂ))) (Icc c d) := by
          intro t _
          dsimp only
          have hne : z ≠ (t : ℂ) := fun h0 ↦ hzim.ne' (by simp [h0])
          rw [dslope_of_ne _ hne, slope_def_module, smul_eq_mul]
        refine ContinuousOn.congr ?_ hcongr
        have hp_c : ContinuousOn (fun t : ℝ ↦ p_ext (t : ℂ)) (Icc c d) :=
          (hp_ext_an.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦
            hclosedV (Metric.ball_subset_closedBall (Metric.mem_ball.mpr (by
              rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                abs_lt]
              dsimp [c, d] at ht
              dsimp [R₁]
              exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))))
        refine ContinuousOn.mul (ContinuousOn.inv₀
          (continuousOn_const.sub Complex.continuous_ofReal.continuousOn) fun t _ h0 ↦
            hzim.ne' (by simpa [Complex.sub_im] using congrArg Complex.im h0))
          (continuousOn_const.sub hp_c)
      exact (hcont.mono (by rw [Set.uIcc_of_le hcd.le])).intervalIntegrable
    have hint₂ : IntervalIntegrable (fun t : ℝ ↦ p_ext z * (z - (t : ℂ))⁻¹) volume c d :=
      (ContinuousOn.mul continuousOn_const
        (ContinuousOn.inv₀ (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
          fun t _ h0 ↦ hzim.ne'
            (by simpa [Complex.sub_im] using congrArg Complex.im h0))).intervalIntegrable
    have hcd_eq : ∫ t in c..d, p_ext (t : ℂ) * (z - (t : ℂ))⁻¹ =
        -(∫ t in c..d, dslope p_ext (t : ℂ) z) +
          p_ext z * ∫ t in c..d, (z - (t : ℂ))⁻¹ := by
      have hadd := (intervalIntegral.integral_add hint₁.neg hint₂).symm
      dsimp only [Pi.neg_apply] at hadd
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg, hadd]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hne : z ≠ (t : ℂ) := fun h0 ↦ hzim.ne' (by simp [h0])
      rw [dslope_of_ne _ hne, slope_def_module, smul_eq_mul]
      ring
    rw [intervalIntegral_inv_sub_eq_log_sub c d hzim.ne'] at hcd_eq
    split_ifs at hcd_eq
    rw [hct_split, hct_cd, hcd_eq]
    dsimp only [G_loc]
    ring
  refine ⟨r₀, hr₀, G_loc, hball_sub_V, hIoo_sub, hG_an, hG_upper, ?_⟩
  intro z hz_ball hzim
  let w : ℂ := starRingEnd ℂ z
  have hw_ball : w ∈ Metric.ball (x₀ : ℂ) r₀ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball ⊢
    rw [← conj_ofReal x₀, ← map_sub, norm_conj]
    exact hz_ball
  have hwim : 0 < w.im := by simpa [w] using neg_pos.mpr hzim
  have hGw : cauchyTransform ν w = G_loc w := (hG_upper ⟨hw_ball, hwim⟩).symm
  have hct_conj : starRingEnd ℂ (cauchyTransform (ν.restrict (Ioo c d)ᶜ) w) =
      cauchyTransform (ν.restrict (Ioo c d)ᶜ) z := by
    rw [show w = starRingEnd ℂ z from rfl, cauchyTransform_conj, starRingEnd_self_apply]
  have hdslope_conj : starRingEnd ℂ (∫ t in c..d, dslope p_ext (t : ℂ) w) =
      ∫ t in c..d, dslope p_ext (t : ℂ) z := by
    rw [intervalIntegral.integral_of_le hcd.le, intervalIntegral.integral_of_le hcd.le,
      ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have htI : t ∈ Ioo a b := hIcc_sub (Ioc_subset_Icc_self ht)
    have hnw : w ≠ (t : ℂ) := fun h0 ↦ hwim.ne' (by simp [h0])
    have hnz : z ≠ (t : ℂ) := fun h0 ↦ hzim.ne' (by simp [h0])
    rw [dslope_of_ne _ hnw, dslope_of_ne _ hnz, slope_def_module, slope_def_module, smul_eq_mul,
      smul_eq_mul, map_mul, map_inv₀, map_sub, map_sub, starRingEnd_self_apply, conj_ofReal,
      hp_ext_eq t htI, conj_ofReal, ← hp_ext_eq t htI, hp_ext_conj z (hball_sub_V hz_ball),
      starRingEnd_self_apply]
  have hlog_conj₁ : starRingEnd ℂ (Complex.log (w - (c : ℂ))) = Complex.log (z - (c : ℂ)) := by
    rw [← Complex.log_conj _ (fun h ↦ by simp [Complex.arg_eq_pi_iff] at h; linarith [h.2, hwim]),
      map_sub, starRingEnd_self_apply, conj_ofReal]
  have hlog_conj₂ : starRingEnd ℂ (Complex.log ((d : ℂ) - w)) = Complex.log ((d : ℂ) - z) := by
    rw [← Complex.log_conj _ (fun h ↦ by simp [Complex.arg_eq_pi_iff] at h; linarith [h.2, hwim]),
      map_sub, starRingEnd_self_apply, conj_ofReal]
  rw [hGw]
  dsimp only [G_loc]
  rw [map_add, map_sub, map_mul, map_sub, map_sub, hct_conj, hdslope_conj,
    hp_ext_conj z (hball_sub_V hz_ball), hlog_conj₁, hlog_conj₂, map_mul, conj_ofReal,
    Complex.conj_I, starRingEnd_self_apply]
  ring

/-- **Greenstein's analytic continuation theorem for the Cauchy transform**:
for a finite Borel measure `ν` on `ℝ` and `a < b`, `cauchyTransform ν` continues analytically
from `ℂ⁺` across `(a, b)` if and only if `ν.restrict (Ioo a b)` is Lebesgue absolutely
continuous with a nonnegative real-analytic density on `(a, b)`. -/
theorem greenstein_cauchyTransform_iff (ν : Measure ℝ) [IsFiniteMeasure ν] {a b : ℝ}
    (hab : a < b) :
    (∃ U : Set ℂ, ∃ G_ext : ℂ → ℂ, IsOpen U ∧
        UpperHalfPlane.upperHalfPlaneSet ∪ (Complex.ofReal '' Ioo a b) ⊆ U ∧
        AnalyticOnNhd ℂ G_ext U ∧
        Set.EqOn G_ext (cauchyTransform ν) UpperHalfPlane.upperHalfPlaneSet) ↔
      (∃ p : ℝ → ℝ, AnalyticOnNhd ℝ p (Ioo a b) ∧ (∀ x ∈ Ioo a b, 0 ≤ p x) ∧
        ν.restrict (Ioo a b) = volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  constructor
  · rintro ⟨U, G_ext, hU, hsub, hG_an, heq⟩
    let p₀ : ℝ → ℝ := fun x ↦ -(G_ext (x : ℂ)).im / Real.pi
    let p : ℝ → ℝ := (Ioo a b).indicator p₀
    have hp₀_an : AnalyticOnNhd ℝ p₀ (Ioo a b) := by
      intro x hx
      have hxU : (x : ℂ) ∈ U := hsub (Or.inr ⟨x, hx, rfl⟩)
      have hG_real : AnalyticAt ℝ (fun t : ℝ ↦ (G_ext (t : ℂ)).im) x :=
        (Complex.imCLM.analyticAt _).comp
          ((hG_an (x : ℂ) hxU).restrictScalars.comp (Complex.ofRealCLM.analyticAt x))
      exact hG_real.neg.div analyticAt_const Real.pi_ne_zero
    have hp_an : AnalyticOnNhd ℝ p (Ioo a b) :=
      analyticOnNhd_indicator isOpen_Ioo hp₀_an
    have harg_lim : ∀ x : ℝ, Tendsto (fun η : ℝ ↦ (x : ℂ) + (η : ℂ) * I) (𝓝[>] 0) (𝓝 (x : ℂ)) :=
      fun x ↦ by
        have hη : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using tendsto_const_nhds.add (hη.mul tendsto_const_nhds)
    have hp_nn : ∀ x ∈ Ioo a b, 0 ≤ p x := by
      intro x hx
      dsimp only [p]
      rw [Set.indicator_of_mem hx]
      have hxU : (x : ℂ) ∈ U := hsub (Or.inr ⟨x, hx, rfl⟩)
      have hlim : Tendsto (fun η : ℝ ↦ -(G_ext ((x : ℂ) + (η : ℂ) * I)).im / Real.pi)
          (𝓝[>] 0) (𝓝 (p₀ x)) :=
        ((Complex.continuous_im.continuousAt.tendsto.comp
          ((hG_an (x : ℂ) hxU).continuousAt.tendsto.comp (harg_lim x))).neg).div_const Real.pi
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hz : ((x : ℂ) + (η : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hη
      rw [heq hz, im_cauchyTransform, neg_neg]
      exact div_nonneg (integral_nonneg fun t ↦
        div_nonneg (by simpa using (show 0 < η from hη).le) (by positivity)) Real.pi_pos.le
    have h_atom : ∀ x ∈ Ioo a b, ν {x} = 0 := by
      intro x hx
      rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
      have hlim1 := tendsto_mul_im_resolventTransform (μ := ν) x
      have hxU : (x : ℂ) ∈ U := hsub (Or.inr ⟨x, hx, rfl⟩)
      have hlim2 : Tendsto (fun η : ℝ ↦ η * -(G_ext ((x : ℂ) + (η : ℂ) * I)).im)
          (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have h2 := (Complex.continuous_im.continuousAt.tendsto.comp
          ((hG_an (x : ℂ) hxU).continuousAt.tendsto.comp (harg_lim x))).neg
        simpa using h1.mul h2
      have hcongr : (fun η : ℝ ↦ η * (resolventTransform ν ((x : ℂ) + (η : ℂ) * I)).im) =ᶠ[𝓝[>] 0]
          fun η : ℝ ↦ η * -(G_ext ((x : ℂ) + (η : ℂ) * I)).im := by
        filter_upwards [self_mem_nhdsWithin] with η hη
        have hz : ((x : ℂ) + (η : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hη
        rw [heq hz, cauchyTransform_def, Complex.neg_im, neg_neg]
      exact tendsto_nhds_unique hlim1 (hlim2.congr' hcongr.symm)
    have h_Ioo : ∀ c d : ℝ, a < c → c < d → d < b →
        ν.real (Ioo c d) = ∫ x in c..d, p x := by
      intro c d hac hcd hdb
      have hinv := tendsto_intervalIntegral_im_resolventTransform (μ := ν) hcd
      have hca : ν.real {c} = 0 := by
        simp [Measure.real_def, h_atom c ⟨hac, hcd.trans hdb⟩]
      have hda : ν.real {d} = 0 := by
        simp [Measure.real_def, h_atom d ⟨hac.trans hcd, hdb⟩]
      rw [hca, hda, add_zero, zero_div, add_zero] at hinv
      have hK_sub : Complex.ofReal '' Icc c d ⊆ U := by
        rintro _ ⟨x, hx, rfl⟩
        exact hsub (Or.inr ⟨x, ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩, rfl⟩)
      obtain ⟨δ, hδ, hthick⟩ :=
        (isCompact_Icc.image Complex.continuous_ofReal).exists_cthickening_subset_open hU hK_sub
      have hK_cont : ContinuousOn G_ext (Icc c d ×ℂ Icc 0 δ) := by
        refine hG_an.continuousOn.mono fun z hz ↦ hthick ?_
        have hmem : (z.re : ℂ) ∈ Complex.ofReal '' Icc c d := ⟨z.re, hz.1, rfl⟩
        refine Metric.mem_cthickening_iff.mpr ?_
        refine (Metric.infEDist_le_edist_of_mem hmem).trans ?_
        have hdist : dist z (z.re : ℂ) = |z.im| := by
          rw [Complex.dist_eq, show z - (z.re : ℂ) = (z.im : ℂ) * I by
            apply Complex.ext <;> simp, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs]
        rw [edist_dist, hdist, abs_of_nonneg hz.2.1]
        exact ENNReal.ofReal_le_ofReal hz.2.2
      obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hK_cont
      have hdom : Tendsto (fun η : ℝ ↦ Real.pi⁻¹ * ∫ x in c..d, -(G_ext ((x : ℂ) + (η : ℂ) * I)).im)
          (𝓝[>] 0) (𝓝 (∫ x in c..d, p x)) := by
        have hcongr_p : ∫ x in c..d, p x =
            Real.pi⁻¹ * ∫ x in c..d, -(G_ext (x : ℂ)).im := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le hcd.le] at hx
          have hxI : x ∈ Ioo a b := ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
          simp [p, p₀, Set.indicator_of_mem hxI, div_eq_inv_mul]
        rw [hcongr_p]
        refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_).const_mul Real.pi⁻¹
        · filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
          refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
          have hsub_K : ∀ x ∈ uIoc c d, ((x : ℂ) + (η : ℂ) * I) ∈ Icc c d ×ℂ Icc 0 δ :=
            fun x hx ↦ by
            rw [Set.uIoc_of_le hcd.le] at hx
            exact ⟨by simpa using Ioc_subset_Icc_self hx, by simpa using ⟨hη.1.le, hη.2.le⟩⟩
          exact (Complex.continuous_im.comp_continuousOn
            (hK_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
              hsub_K)).neg
        · filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
          refine ae_of_all _ fun x hx ↦ ?_
          rw [Set.uIoc_of_le hcd.le] at hx
          have hx_mem : ((x : ℂ) + (η : ℂ) * I) ∈ (Icc c d ×ℂ Icc 0 δ : Set ℂ) :=
            ⟨by simpa using Ioc_subset_Icc_self hx, by simpa using ⟨hη.1.le, hη.2.le⟩⟩
          calc ‖-(G_ext ((x : ℂ) + (η : ℂ) * I)).im‖
              = |(G_ext ((x : ℂ) + (η : ℂ) * I)).im| := by rw [Real.norm_eq_abs, abs_neg]
            _ ≤ ‖G_ext ((x : ℂ) + (η : ℂ) * I)‖ := Complex.abs_im_le_norm _
            _ ≤ M := hM _ hx_mem
        · refine ae_of_all _ fun x hx ↦ ?_
          rw [Set.uIoc_of_le hcd.le] at hx
          have hxU : (x : ℂ) ∈ U := hsub (Or.inr ⟨x, ⟨hac.trans hx.1, hx.2.trans_lt hdb⟩, rfl⟩)
          exact (Complex.continuous_im.continuousAt.tendsto.comp
            ((hG_an (x : ℂ) hxU).continuousAt.tendsto.comp (harg_lim x))).neg
      have hcongr_int :
          (fun η : ℝ ↦ Real.pi⁻¹ * ∫ x in c..d, (resolventTransform ν ((x : ℂ) + (η : ℂ) * I)).im)
            =ᶠ[𝓝[>] 0]
          fun η : ℝ ↦ Real.pi⁻¹ * ∫ x in c..d, -(G_ext ((x : ℂ) + (η : ℂ) * I)).im := by
        filter_upwards [self_mem_nhdsWithin] with η hη
        congr 1
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hz : ((x : ℂ) + (η : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hη
        rw [heq hz, cauchyTransform_def, Complex.neg_im, neg_neg]
      exact tendsto_nhds_unique hinv (hdom.congr' hcongr_int.symm)
    have hint_Ioo : ∀ c d : ℝ, a < c → c < d → d < b →
        ν (Ioo c d) = ∫⁻ x in Ioo c d, ENNReal.ofReal (p x) := by
      intro c d hac hcd hdb
      have hcont_cd : ContinuousOn p (Icc c d) :=
        hp_an.continuousOn.mono fun x hx ↦ ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
      have hint_eq : ENNReal.ofReal (∫ x in c..d, p x) =
          ∫⁻ x in Ioo c d, ENNReal.ofReal (p x) := by
        rw [intervalIntegral.integral_of_le hcd.le,
          ofReal_integral_eq_lintegral_ofReal
            ((hcont_cd.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
              hp_nn x ⟨hac.trans hx.1, hx.2.trans_lt hdb⟩)]
        exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
      rw [← hint_eq, ← h_Ioo c d hac hcd hdb, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hres_cd : ∀ c d : ℝ, a < c → c < d → d < b →
        ν.restrict (Ioo c d) =
          (volume.restrict (Ioo c d)).withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
      intro c d hac hcd hdb
      refine Measure.ext_of_Iic _ _ fun t ↦ ?_
      rw [Measure.restrict_apply measurableSet_Iic, withDensity_apply _ measurableSet_Iic]
      rcases le_or_gt t c with htc | hct
      · have hemp : Iic t ∩ Ioo c d = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
          linarith [Set.mem_Iic.mp hx.1, (Set.mem_Ioo.mp hx.2).1]
        simp [hemp]
      · rcases lt_or_ge t d with htd | hdt
        · have hsub_eq : ν (Iic t ∩ Ioo c d) = ν (Ioo c t) := by
            have hset : Iic t ∩ Ioo c d = Ioo c t ∪ {t} := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_union,
                Set.mem_singleton_iff]
              constructor
              · intro ⟨hxt, hcx, _⟩
                rcases eq_or_lt_of_le hxt with rfl | hlt
                · exact Or.inr rfl
                · exact Or.inl ⟨hcx, hlt⟩
              · rintro (⟨hcx, hxt⟩ | rfl)
                · exact ⟨hxt.le, hcx, hxt.trans htd⟩
                · exact ⟨le_rfl, hct, htd⟩
            rw [hset, measure_union (by simp) (measurableSet_singleton t),
              h_atom t ⟨hac.trans hct, htd.trans hdb⟩, add_zero]
          have hvol_eq : ∫⁻ x in Iic t, ENNReal.ofReal (p x) ∂(volume.restrict (Ioo c d)) =
              ∫⁻ x in Ioo c t, ENNReal.ofReal (p x) := by
            rw [Measure.restrict_restrict measurableSet_Iic,
              show Iic t ∩ Ioo c d = Ioc c t from by
                ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
                exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt htd⟩⟩]
            exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
          rw [hsub_eq, hvol_eq, hint_Ioo c t hac hct (htd.trans hdb)]
        · have hset : Iic t ∩ Ioo c d = Ioo c d :=
            Set.inter_eq_right.mpr fun x hx ↦ hx.2.le.trans hdt
          have hvol_eq : ∫⁻ x in Iic t, ENNReal.ofReal (p x) ∂(volume.restrict (Ioo c d)) =
              ∫⁻ x in Ioo c d, ENNReal.ofReal (p x) := by
            rw [Measure.restrict_restrict measurableSet_Iic, hset]
          rw [hset, hvol_eq, hint_Ioo c d hac hcd hdb]
    refine ⟨p, hp_an, hp_nn, ?_⟩
    have hp_wd_eq : volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) =
        (volume.restrict (Ioo a b)).withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
      rw [withDensity_ofReal_indicator measurableSet_Ioo p₀]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [p, hx]
    obtain ⟨S, hmono, hIoo_eq, hS_cd⟩ := exists_monotone_Ioo_exhaustion hab
    refine Measure.ext fun A hA ↦ ?_
    have hA_mono : Monotone fun n ↦ A ∩ S n := fun m n hmn ↦
      Set.inter_subset_inter_right A (hmono hmn)
    have hA_eq_union : A ∩ Ioo a b = ⋃ n : ℕ, A ∩ S n := by rw [hIoo_eq, Set.inter_iUnion]
    have hLHS : ν.restrict (Ioo a b) A = ⨆ n : ℕ, ν.restrict (S n) A := by
      rw [Measure.restrict_apply hA, hA_eq_union, hA_mono.measure_iUnion]
      simp_rw [← Measure.restrict_apply hA]
    have hRHS : ((volume.restrict (Ioo a b)).withDensity (fun x ↦ ENNReal.ofReal (p x))) A =
        ⨆ n : ℕ, ((volume.restrict (S n)).withDensity (fun x ↦ ENNReal.ofReal (p x))) A := by
      have hA_eq :
          ((volume.restrict (Ioo a b)).withDensity (fun x ↦ ENNReal.ofReal (p x))) A =
          ((volume.restrict (Ioo a b)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
            (A ∩ Ioo a b) := by
        rw [withDensity_apply _ hA, withDensity_apply _ (hA.inter measurableSet_Ioo)]
        change ∫⁻ x, ENNReal.ofReal (p x) ∂((volume.restrict (Ioo a b)).restrict A) =
          ∫⁻ x, ENNReal.ofReal (p x) ∂((volume.restrict (Ioo a b)).restrict (A ∩ Ioo a b))
        rw [Measure.restrict_restrict hA, Measure.restrict_restrict (hA.inter measurableSet_Ioo),
          Set.inter_assoc, Set.inter_self]
      rw [hA_eq, hA_eq_union, hA_mono.measure_iUnion]
      congr 1
      ext n
      obtain ⟨c, d, hac, hcd, hdb, hSn⟩ := hS_cd n
      have hSn_meas : MeasurableSet (S n) := by rw [hSn]; exact measurableSet_Ioo
      have hSn_sub : S n ⊆ Ioo a b := by
        rw [hSn]; exact fun x hx ↦ ⟨hac.trans hx.1, hx.2.trans hdb⟩
      rw [withDensity_apply _ (hA.inter hSn_meas), withDensity_apply _ hA]
      change ∫⁻ x, ENNReal.ofReal (p x) ∂((volume.restrict (Ioo a b)).restrict (A ∩ S n)) =
        ∫⁻ x, ENNReal.ofReal (p x) ∂((volume.restrict (S n)).restrict A)
      rw [Measure.restrict_restrict (hA.inter hSn_meas), Measure.restrict_restrict hA,
        Set.inter_eq_left.mpr (Set.inter_subset_right.trans hSn_sub)]
    rw [hp_wd_eq, hLHS, hRHS]
    congr 1
    ext n
    obtain ⟨c, d, hac, hcd, hdb, hSn⟩ := hS_cd n
    rw [hSn, hres_cd c d hac hcd hdb]
  · rintro ⟨p, hp_an, hp_nn, hν⟩
    obtain ⟨V, p_ext, hV_open, hV_sub, _, hp_ext_an, hp_ext_eq, hp_ext_conj⟩ :=
      exists_analyticOnNhd_complex_extension hp_an
    have hloc : ∀ x₀ ∈ Ioo a b, ∃ r₀ > (0 : ℝ), ∃ G_loc : ℂ → ℂ,
        AnalyticOnNhd ℂ G_loc (Metric.ball (x₀ : ℂ) r₀) ∧
        Set.EqOn G_loc (cauchyTransform ν)
          (Metric.ball (x₀ : ℂ) r₀ ∩ UpperHalfPlane.upperHalfPlaneSet) := by
      intro x₀ hx₀
      obtain ⟨r₀, hr₀, G_loc, _, _, hGan, hGup, _⟩ :=
        local_cauchyTransform_extension hp_an hp_nn hp_ext_an hp_ext_eq hp_ext_conj hν
          hx₀ (hV_sub ⟨x₀, hx₀, rfl⟩) hV_open
      exact ⟨r₀, hr₀, G_loc, hGan, hGup⟩
    choose r hr G_loc hGan hGup using hloc
    have hoverlap : ∀ x₁ (hx₁ : x₁ ∈ Ioo a b) x₂ (hx₂ : x₂ ∈ Ioo a b),
        Set.EqOn (G_loc x₁ hx₁) (G_loc x₂ hx₂)
          (Metric.ball (x₁ : ℂ) (r x₁ hx₁) ∩ Metric.ball (x₂ : ℂ) (r x₂ hx₂)) := by
      intro x₁ hx₁ x₂ hx₂
      by_cases hne :
          (Metric.ball (x₁ : ℂ) (r x₁ hx₁) ∩ Metric.ball (x₂ : ℂ) (r x₂ hx₂)).Nonempty
      · obtain ⟨w, hw₁, hw₂⟩ := hne
        rw [Metric.mem_ball, dist_eq_norm] at hw₁ hw₂
        have hwre₁ : |w.re - x₁| < r x₁ hx₁ :=
          (Complex.abs_re_le_norm (w - x₁)).trans_lt (by simpa using hw₁)
        have hwre₂ : |w.re - x₂| < r x₂ hx₂ :=
          (Complex.abs_re_le_norm (w - x₂)).trans_lt (by simpa using hw₂)
        let δ : ℝ := min (r x₁ hx₁ - |w.re - x₁|) (r x₂ hx₂ - |w.re - x₂|)
        have hδ : 0 < δ := lt_min (sub_pos.mpr hwre₁) (sub_pos.mpr hwre₂)
        let z_up : ℂ := (w.re : ℂ) + ((δ / 2 : ℝ) : ℂ) * I
        have hz_bound : ∀ {x rx : ℝ}, |w.re - x| + δ / 2 < rx →
            z_up ∈ Metric.ball (x : ℂ) rx := fun {x rx} hrx ↦ by
          rw [Metric.mem_ball, dist_eq_norm,
            show z_up - (x : ℂ) = ((w.re - x : ℝ) : ℂ) + ((δ / 2 : ℝ) : ℂ) * I by
              dsimp [z_up]; push_cast; ring]
          calc ‖((w.re - x : ℝ) : ℂ) + ((δ / 2 : ℝ) : ℂ) * I‖
              ≤ ‖((w.re - x : ℝ) : ℂ)‖ + ‖((δ / 2 : ℝ) : ℂ) * I‖ := norm_add_le _ _
            _ = |w.re - x| + δ / 2 := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                  Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
            _ < rx := hrx
        have hz_mem : z_up ∈ Metric.ball (x₁ : ℂ) (r x₁ hx₁) ∩ Metric.ball (x₂ : ℂ) (r x₂ hx₂) :=
          ⟨hz_bound (by linarith [min_le_left (r x₁ hx₁ - |w.re - x₁|) (r x₂ hx₂ - |w.re - x₂|)]),
           hz_bound (by linarith [min_le_right (r x₁ hx₁ - |w.re - x₁|) (r x₂ hx₂ - |w.re - x₂|)])⟩
        refine ((hGan x₁ hx₁).mono Set.inter_subset_left).eqOn_of_preconnected_of_frequently_eq
          ((hGan x₂ hx₂).mono Set.inter_subset_right)
          ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hz_mem ?_
        have hop : (Metric.ball (x₁ : ℂ) (r x₁ hx₁) ∩ Metric.ball (x₂ : ℂ) (r x₂ hx₂) ∩
            UpperHalfPlane.upperHalfPlaneSet) ∈ 𝓝 z_up :=
          ((Metric.isOpen_ball.inter Metric.isOpen_ball).inter
            UpperHalfPlane.isOpen_upperHalfPlaneSet).mem_nhds ⟨hz_mem, by simp [z_up, half_pos hδ]⟩
        refine (Filter.Eventually.frequently (mem_nhdsWithin_of_mem_nhds hop)).mono
          fun z hz ↦ (hGup x₁ hx₁ ⟨hz.1.1, hz.2⟩).trans (hGup x₂ hx₂ ⟨hz.1.2, hz.2⟩).symm
      · exact fun z hz ↦ (hne ⟨z, hz⟩).elim
    obtain ⟨V₀, G_V, hV₀_eq, hV₀_open, hV₀_sub, _, hG_V_an, hG_V_loc⟩ :=
      glue_balls_analyticOnNhd hr hGan hoverlap
    have hG_V_up : Set.EqOn G_V (cauchyTransform ν) (V₀ ∩ UpperHalfPlane.upperHalfPlaneSet) := by
      intro z hz
      have hzV : z ∈ V₀ := hz.1
      rw [hV₀_eq] at hzV
      obtain ⟨x₀, hx₀⟩ := Set.mem_iUnion.mp hzV
      obtain ⟨hx₀I, hzx₀⟩ := Set.mem_iUnion.mp hx₀
      rw [hG_V_loc x₀ hx₀I hzx₀]
      exact hGup x₀ hx₀I ⟨hzx₀, hz.2⟩
    have hct_an : AnalyticOnNhd ℂ (cauchyTransform ν) UpperHalfPlane.upperHalfPlaneSet :=
      differentiableOn_cauchyTransform.analyticOnNhd
        UpperHalfPlane.isOpen_upperHalfPlaneSet
    refine ⟨UpperHalfPlane.upperHalfPlaneSet ∪ V₀,
      fun z ↦ if 0 < z.im then cauchyTransform ν z else G_V z,
      UpperHalfPlane.isOpen_upperHalfPlaneSet.union hV₀_open,
      Set.union_subset_union_right _ hV₀_sub,
      analyticOnNhd_upperHalfPlane_union hV₀_open hct_an hG_V_an hG_V_up,
      fun z hz ↦ by simp [show 0 < z.im from hz]⟩

end ProbabilityTheory
