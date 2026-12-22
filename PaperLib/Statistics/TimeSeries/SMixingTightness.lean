module

public import PaperLib.Statistics.TimeSeries.SMixingEmpirical
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Fourth-Moment Kolmogorov–Smirnov Bounds and $\sqrt{n}$-Tightness under $S$-Mixing

This module establishes bounded-density Lipschitz regularity of cumulative distribution functions,
left-ray and dyadic quantile-chaining fourth-moment bounds and $\sqrt{n}$-tightness for the
time-series empirical Kolmogorov distance under Berkes–Hörmann–Schauer $S$-mixing ($A > 4$),
distribution-free fourth-moment and $\sqrt{n}$-tightness bounds for i.i.d. empirical distributions
via quantile reduction, and non-degenerate causal AR(1) marginal regularity and tightness witnesses.

## Main declarations

- `ProbabilityTheory.abs_cdf_sub_le_of_le_smul_volume`,
  `ProbabilityTheory.abs_cdf_sub_le_of_withDensity_le`,
  `ProbabilityTheory.abs_cdf_sub_le_rpow_one_of_withDensity_le`.
- `ProbabilityTheory.exists_fourth_moment_tsEmpiricalCdf_leftRay_bound`,
  `ProbabilityTheory.exists_fourth_moment_kolmogorovCdfDist_tsEmpiricalCdf_bound`,
  `ProbabilityTheory.isTight_le_sqrt_mul_kolmogorovCdfDist_tsEmpiricalCdf`,
  `ProbabilityTheory.isTight_sqrt_mul_kolmogorovCdfDist_tsEmpiricalCdf`.
- `ProbabilityTheory.exists_fourth_moment_kolmogorovSmirnovDist_iid`,
  `ProbabilityTheory.isTight_le_sqrt_mul_kolmogorovCdfDist_empiricalCdfOfFintype`,
  `ProbabilityTheory.isTight_sqrt_mul_kolmogorovCdfDist_empiricalCdfOfFintype`.
- `ProbabilityTheory.abs_cdf_ar1Process_uniform_sub_le`,
  `ProbabilityTheory.cdf_ar1Process_uniform_eq_on_Icc`,
  `ProbabilityTheory.exists_nontrivial_sMixing_tightness_witness`.

## References

* Nadezhda Gribkova, Mengqi Wang, Ričardas Zitikis, *Fundamentals of non-parametric statistical
  inference for integrated quantiles*, arXiv:2501.17722 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Bounded-Density Lipschitz Regularity of Cumulative Distribution Functions -/

section BoundedDensityCdf

/-- If a Borel probability measure $\nu$ on $\mathbb{R}$ is dominated by $c \cdot \mathrm{Leb}$
(`ENNReal.ofReal c • volume`), then `cdf ν` is $c$-Lipschitz on $\mathbb{R}$. -/
theorem abs_cdf_sub_le_of_le_smul_volume (ν : Measure ℝ) [IsProbabilityMeasure ν] {c : ℝ}
    (hν : ν ≤ ENNReal.ofReal c • (volume : Measure ℝ)) (x y : ℝ) :
    |cdf ν x - cdf ν y| ≤ c * |x - y| := by
  have hc : 0 ≤ c := by
    by_contra! hc_neg
    have huniv : ν Set.univ ≤ 0 := by simpa [ENNReal.ofReal_of_nonpos hc_neg.le] using hν Set.univ
    exact one_ne_zero (le_bot_iff.mp (by rwa [measure_univ] at huniv))
  have hle_ord {a b : ℝ} (hab : a ≤ b) : cdf ν b - cdf ν a ≤ c * (b - a) := by
    rw [← ν.measureReal_Ioc_eq_cdf_sub hab, Measure.real]
    have hm : ν (Set.Ioc a b) ≤ ENNReal.ofReal (c * (b - a)) := (hν (Set.Ioc a b)).trans_eq
      (by rw [smul_apply, smul_eq_mul, Real.volume_Ioc, ← ENNReal.ofReal_mul hc])
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hc (sub_nonneg.mpr hab)))
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_cdf ν hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle_ord hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (monotone_cdf ν hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hle_ord hxy

/-- A Borel probability measure $\nu$ on $\mathbb{R}$ with Lebesgue density bounded above by $c$
has a $c$-Lipschitz cumulative distribution function on $\mathbb{R}$. -/
theorem abs_cdf_sub_le_of_withDensity_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} {c : ℝ} (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf : ∀ x : ℝ, f x ≤ c) (x y : ℝ) : |cdf ν x - cdf ν y| ≤ c * |x - y| := by
  refine abs_cdf_sub_le_of_le_smul_volume ν (Measure.le_iff.mpr fun s hs ↦ ?_) x y
  rw [hν, withDensity_apply _ hs, smul_apply, smul_eq_mul]
  exact (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hf z)).trans_eq
    (by rw [lintegral_const, Measure.restrict_apply_univ])

/-- Exponent-$1$ `Real.rpow` form of `abs_cdf_sub_le_of_withDensity_le` for $\theta = 1$. -/
theorem abs_cdf_sub_le_rpow_one_of_withDensity_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} {c : ℝ} (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf : ∀ x : ℝ, f x ≤ c) (x y : ℝ) : |cdf ν x - cdf ν y| ≤ c * |x - y| ^ (1 : ℝ) := by
  rw [Real.rpow_one]; exact abs_cdf_sub_le_of_withDensity_le ν hν hf x y

end BoundedDensityCdf

/-! ### 2. Left-Ray and Dyadic Chaining Fourth-Moment Bounds and $\sqrt{n}$-Tightness -/

section SMixingKolmogorovTightness

private lemma pow_four_le_of_abs_le {x c : ℝ} (h : |x| ≤ c) : x ^ 4 ≤ c ^ 4 := by
  rw [← abs_of_nonneg (by positivity : 0 ≤ x ^ 4), abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) h 4

private lemma continuous_of_abs_sub_le_rpow {G : ℝ → ℝ} {c θ : ℝ} (hθ : 0 < θ)
    (hG : ∀ x y : ℝ, |G x - G y| ≤ c * |x - y| ^ θ) : Continuous G := by
  rw [continuous_iff_continuousAt]; intro y; rw [Metric.continuousAt_iff]; intro ε hε
  by_cases hc : c ≤ 0
  · refine ⟨1, zero_lt_one, fun {x} _ ↦ ?_⟩; rw [Real.dist_eq]
    exact ((hG x y).trans (mul_nonpos_of_nonpos_of_nonneg hc (by positivity))).trans_lt hε
  · push Not at hc; let δ : ℝ := (ε / (2 * c)) ^ (1 / θ)
    refine ⟨δ, Real.rpow_pos_of_pos (by positivity) _, fun {x} hx ↦ ?_⟩; rw [Real.dist_eq] at hx ⊢
    have hδθ : δ ^ θ = ε / (2 * c) := by
      dsimp only [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.ne', Real.rpow_one]
    exact (hG x y).trans_lt (((mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (abs_nonneg _) hx.le hθ.le).trans_eq hδθ) hc.le).trans_eq
        (by field_simp [hc.ne'])).trans_lt (half_lt_self hε))

private lemma measurable_tsEmpiricalCdf_eval {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, Measurable (X t)) (n : ℕ) (x : ℝ) :
    Measurable (fun ω ↦ tsEmpiricalCdf X n ω x) := by
  simp_rw [tsEmpiricalCdf_apply]; exact measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
    (measurable_const.indicator measurableSet_Iic).comp (hmeas t))

private lemma fourth_moment_leftRay_of_strip_quarter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, Measurable (X t))
    {A C₄ : ℝ} (hA : 4 < A) (hC₄ : 0 ≤ C₄)
    (hquarter : ∀ (n : ℕ), 1 ≤ n → ∀ (a b : ℝ),
      (4 * (n : ℝ))⁻¹ ≤ cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a →
      ∫ ω, (√(n : ℝ) * ((tsEmpiricalCdf X n ω b - tsEmpiricalCdf X n ω a) -
          (cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a))) ^ 4 ∂μ ≤
        C₄ * (cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a) ^ (2 - 3 / A))
    {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : (2 * (n : ℝ))⁻¹ ≤ cdf (μ.map (X 0)) b) :
    ∫ ω, (√(n : ℝ) * (tsEmpiricalCdf X n ω b - cdf (μ.map (X 0)) b)) ^ 4 ∂μ ≤
      C₄ * (cdf (μ.map (X 0)) b) ^ (2 - 3 / A) := by
  let Q : Measure ℝ := μ.map (X 0); change (2 * (n : ℝ))⁻¹ ≤ cdf Q b at hb
  have _hQ : IsProbabilityMeasure Q := ⟨by rw [Measure.map_apply (hmeas 0) .univ]; simp⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp_nn : 0 ≤ 2 - 3 / A := by
    have : 3 / A ≤ 1 := (div_le_one (by linarith : 0 < A)).mpr (by linarith); linarith
  let f (m : ℕ) (ω : Ω) : ℝ := (√(n : ℝ) *
    ((tsEmpiricalCdf X n ω b - tsEmpiricalCdf X n ω (-(m : ℝ))) - (cdf Q b - cdf Q (-(m : ℝ))))) ^ 4
  let g (ω : Ω) : ℝ := (√(n : ℝ) * (tsEmpiricalCdf X n ω b - cdf Q b)) ^ 4
  have hf_meas (m : ℕ) : AEStronglyMeasurable (f m) μ :=
    ((measurable_const.mul (((measurable_tsEmpiricalCdf_eval hmeas n b).sub
      (measurable_tsEmpiricalCdf_eval hmeas n (-(m : ℝ)))).sub measurable_const)).pow_const
        4).aestronglyMeasurable
  have hf_bdd (m : ℕ) : ∀ᵐ ω ∂μ, ‖f m ω‖ ≤ (2 * √(n : ℝ)) ^ 4 := Eventually.of_forall fun ω ↦ by
    have hF := isCdf_tsEmpiricalCdf X hn ω
    have h1 := hF.mem_Icc b; have h2 := hF.mem_Icc (-(m : ℝ))
    have hdiff : |((tsEmpiricalCdf X n ω b - tsEmpiricalCdf X n ω (-(m : ℝ))) -
        (cdf Q b - cdf Q (-(m : ℝ))))| ≤ 2 :=
      abs_le.mpr ⟨by linarith [h1.1, h2.2, cdf_le_one Q b, cdf_nonneg Q (-(m : ℝ))],
        by linarith [h1.2, h2.1, cdf_nonneg Q b, cdf_le_one Q (-(m : ℝ))]⟩
    dsimp only [f]; rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg (n : ℝ))]) 4
  have hneg_bot : Tendsto (fun m : ℕ ↦ -(m : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hf_lim : ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ f m ω) atTop (𝓝 (g ω)) :=
    Eventually.of_forall fun ω ↦ by
    have hF_lim := (isCdf_tsEmpiricalCdf X hn ω).tendsto_atBot.comp hneg_bot
    have hQ_lim := (tendsto_cdf_atBot Q).comp hneg_bot
    simpa [f, g] using ((((tendsto_const_nhds (x := tsEmpiricalCdf X n ω b)).sub hF_lim).sub
      ((tendsto_const_nhds (x := cdf Q b)).sub hQ_lim)).const_mul (√(n : ℝ))).pow 4
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence
    (fun _ : Ω ↦ (2 * √(n : ℝ)) ^ 4) hf_meas (integrable_const _) hf_bdd hf_lim) ?_
  filter_upwards [((tendsto_cdf_atBot Q).comp hneg_bot).eventually
    (gt_mem_nhds (by positivity : 0 < (4 * (n : ℝ))⁻¹))] with m hm
  dsimp only [Function.comp_apply] at hm
  have h4n : (4 * (n : ℝ))⁻¹ ≤ cdf Q b - cdf Q (-(m : ℝ)) := by
    have : (2 * (n : ℝ))⁻¹ - (4 * (n : ℝ))⁻¹ = (4 * (n : ℝ))⁻¹ := by field_simp [hn_pos.ne']; ring
    linarith
  exact (hquarter n hn (-(m : ℝ)) b h4n).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    ((by positivity : 0 ≤ (4 * (n : ℝ))⁻¹).trans h4n) (sub_le_self _ (cdf_nonneg Q _)) hexp_nn) hC₄)

/-- Uniform left-ray fourth-moment bound under Berkes–Hörmann–Schauer $S$-mixing ($A > 4$)
whenever $(2 n)^{-1} \le F(b)$. -/
theorem exists_fourth_moment_tsEmpiricalCdf_leftRay_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {δ : ℕ → ℝ} {θ c A : ℝ}
    (hθ : 0 < θ) (hc : 0 < c) (hA : 4 < A) (hstat : IsIntStationary X μ)
    (hholder : ∀ x y : ℝ, |cdf (μ.map (X 0)) x - cdf (μ.map (X 0)) y| ≤ c * |x - y| ^ θ)
    (hmix : IsSMixingWith X μ (fun m : ℕ ↦ (m : ℝ) ^ (-A / θ)) δ)
    (hδ_bigO : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ b : ℝ, (2 * (n : ℝ))⁻¹ ≤ cdf (μ.map (X 0)) b →
      ∫ ω, (√(n : ℝ) * (tsEmpiricalCdf X n ω b - cdf (μ.map (X 0)) b)) ^ 4 ∂μ ≤
        C₄ * (cdf (μ.map (X 0)) b) ^ (2 - 3 / A) := by
  obtain ⟨Υ, hfam⟩ := hmix
  obtain ⟨C₄, hC₄, hquarter⟩ := exists_fourth_moment_tsEmpiricalCdf_strip_bound_quarter
    hθ hc hA hstat hholder ⟨Υ, hfam⟩ hδ_bigO
  exact ⟨C₄, hC₄, fun n hn b hb ↦
    fourth_moment_leftRay_of_strip_quarter hfam.measurable_process hA hC₄ hquarter hn hb⟩

private noncomputable def dyadicDiff (F G : ℝ → ℝ) (q : ℕ → ℝ) (L ℓ i : ℕ) : ℝ :=
  if i = 0 then F (q (2 ^ (L - ℓ))) - G (q (2 ^ (L - ℓ)))
  else (F (q ((2 * i + 1) * 2 ^ (L - ℓ))) - F (q ((2 * i) * 2 ^ (L - ℓ)))) -
    (G (q ((2 * i + 1) * 2 ^ (L - ℓ))) - G (q ((2 * i) * 2 ^ (L - ℓ))))

private noncomputable def dyadicLevelNorm (F G : ℝ → ℝ) (q : ℕ → ℝ) (L ℓ : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (2 ^ (ℓ - 1)), (dyadicDiff F G q L ℓ i) ^ 4) ^ ((1 : ℝ) / 4)

private lemma dyadicLevelNorm_nonneg (F G : ℝ → ℝ) (q : ℕ → ℝ) (L ℓ : ℕ) :
    0 ≤ dyadicLevelNorm F G q L ℓ :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _

private lemma abs_dyadicDiff_le_dyadicLevelNorm (F G : ℝ → ℝ) (q : ℕ → ℝ) (L ℓ : ℕ)
    {i : ℕ} (hi : i < 2 ^ (ℓ - 1)) : |dyadicDiff F G q L ℓ i| ≤ dyadicLevelNorm F G q L ℓ := by
  have hsingle : (dyadicDiff F G q L ℓ i) ^ 4 ≤
      ∑ j ∈ Finset.range (2 ^ (ℓ - 1)), (dyadicDiff F G q L ℓ j) ^ 4 :=
    Finset.single_le_sum (f := fun j ↦ (dyadicDiff F G q L ℓ j) ^ 4)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hi)
  have h4 : (dyadicDiff F G q L ℓ i) ^ 4 = |dyadicDiff F G q L ℓ i| ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← abs_of_nonneg (by positivity : 0 ≤ (dyadicDiff F G q L ℓ i) ^ 4), abs_pow]
  have habs : |dyadicDiff F G q L ℓ i| = ((dyadicDiff F G q L ℓ i) ^ 4) ^ ((1 : ℝ) / 4) := by
    rw [h4, ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (by norm_num), Real.rpow_one]
  rw [habs, dyadicLevelNorm]; exact Real.rpow_le_rpow (by positivity) hsingle (by positivity)

private lemma abs_knot_sub_le_sum_dyadicLevelNorm (F G : ℝ → ℝ) (q : ℕ → ℝ) {L : ℕ} :
    ∀ m : ℕ, 1 ≤ m → m ≤ L → ∀ j : ℕ, 1 ≤ j → j < 2 ^ m →
      |F (q (j * 2 ^ (L - m))) - G (q (j * 2 ^ (L - m)))| ≤
        ∑ ℓ ∈ Finset.Icc 1 m, dyadicLevelNorm F G q L ℓ := by
  intro m; induction m with
  | zero => intro hm; omega
  | succ m ih =>
      intro _ hmL j hj1 hj_lt; by_cases hm0 : m = 0
      · subst hm0; obtain rfl : j = 1 := by omega
        simpa [dyadicDiff] using abs_dyadicDiff_le_dyadicLevelNorm F G q L 1 (i := 0) (by simp)
      · have hm1 : 1 ≤ m := by omega
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
        · have hi_lt : i < 2 ^ m := by rw [pow_succ'] at hj_lt; omega
          rw [show (2 * i) * 2 ^ (L - (m + 1)) = i * 2 ^ (L - m) by
            rw [show L - m = (L - (m + 1)) + 1 by omega, pow_succ']; ring]
          exact (ih hm1 (by omega) i (by omega) hi_lt).trans
            (le_add_of_nonneg_left (dyadicLevelNorm_nonneg F G q L (m + 1)))
        · have hi_lt : i < 2 ^ m := by rw [pow_succ'] at hj_lt; omega
          by_cases hi0 : i = 0
          · subst hi0; simp only [mul_zero, zero_add, one_mul]
            have hle1 : |F (q (2 ^ (L - (m + 1)))) - G (q (2 ^ (L - (m + 1))))| ≤
                dyadicLevelNorm F G q L (m + 1) := by
              simpa [dyadicDiff] using
                abs_dyadicDiff_le_dyadicLevelNorm F G q L (m + 1) (i := 0) (by positivity)
            linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.Icc 1 m) ↦
              dyadicLevelNorm_nonneg F G q L k]
          · have hmul : (2 * i) * 2 ^ (L - (m + 1)) = i * 2 ^ (L - m) := by
              rw [show L - m = (L - (m + 1)) + 1 by omega, pow_succ']; ring
            have hd : dyadicDiff F G q L (m + 1) i =
                (F (q ((2 * i + 1) * 2 ^ (L - (m + 1)))) -
                  G (q ((2 * i + 1) * 2 ^ (L - (m + 1))))) -
                (F (q (i * 2 ^ (L - m))) - G (q (i * 2 ^ (L - m)))) := by
              simp only [dyadicDiff, hi0, ↓reduceIte, hmul]; ring
            have htri := abs_add_le (F (q (i * 2 ^ (L - m))) - G (q (i * 2 ^ (L - m))))
              (dyadicDiff F G q L (m + 1) i)
            rw [hd, add_sub_cancel, ← hd] at htri
            linarith [ih hm1 (by omega) i (by omega) hi_lt,
              abs_dyadicDiff_le_dyadicLevelNorm F G q L (m + 1) (i := i) (by simpa using hi_lt)]

private lemma kolmogorovCdfDist_le_dyadic {F G : ℝ → ℝ}
    (hF_mono : Monotone F) (hF_Icc : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (hG : IsCdf G) (hG_cont : Continuous G) {L : ℕ} (hL : 1 ≤ L) :
    kolmogorovCdfDist F G ≤ ((2 : ℝ) ^ L)⁻¹ + ∑ ℓ ∈ Finset.Icc 1 L,
      dyadicLevelNorm F G (fun k ↦ genInvCdf G ((k : ℝ) / (2 : ℝ) ^ L)) L ℓ := by
  let N : ℕ := 2 ^ L
  have hN2 : 2 ≤ N := (show 2 = 2 ^ 1 by ring) ▸ Nat.pow_le_pow_right (by omega) hL
  let q : ℕ → ℝ := fun k ↦ genInvCdf G ((k : ℝ) / (2 : ℝ) ^ L)
  let S : ℝ := ∑ ℓ ∈ Finset.Icc 1 L, dyadicLevelNorm F G q L ℓ
  have hN_cast : (2 : ℝ) ^ L = (N : ℝ) := by simp [N]
  have hG_knot : ∀ k : ℕ, 1 ≤ k → k < N → G (q k) = (k : ℝ) / (2 : ℝ) ^ L := fun k hk1 hkN ↦
    hG.apply_genInvCdf hG_cont (div_pos (by exact_mod_cast (by omega : 0 < k)) (by positivity))
      ((div_lt_one (by positivity)).mpr (by rw [hN_cast]; exact_mod_cast hkN))
  have hknot_err : ∀ k : ℕ, 1 ≤ k → k < N → |F (q k) - G (q k)| ≤ S := fun k hk1 hkN ↦ by
    simpa [Nat.sub_self, pow_zero, mul_one, S] using
      abs_knot_sub_le_sum_dyadicLevelNorm F G q L hL le_rfl k hk1 hkN
  rw [kolmogorovCdfDist_le_iff (bddAbove_range_abs_sub_of_Icc hF_Icc hG.mem_Icc)]; intro x
  rcases lt_or_ge x (q 1) with hx1 | hx1
  · have hGq1 : G (q 1) = ((2 : ℝ) ^ L)⁻¹ := by simpa [one_div] using hG_knot 1 le_rfl (by omega)
    have herr1 := abs_le.mp (hknot_err 1 le_rfl (by omega)); rw [hGq1] at herr1
    exact abs_le.mpr ⟨by linarith [(hF_Icc x).1, (hG.monotone hx1.le).trans_eq hGq1],
      by linarith [hF_mono hx1.le, hG.nonneg x]⟩
  · rcases le_or_gt (q (N - 1)) x with hxN | hxN
    · have hGq : G (q (N - 1)) = 1 - ((2 : ℝ) ^ L)⁻¹ := by
        rw [hG_knot (N - 1) (by omega) (by omega), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
          ← hN_cast]; field_simp [show (2 : ℝ) ^ L ≠ 0 by positivity]
      have herr := abs_le.mp (hknot_err (N - 1) (by omega) (by omega)); rw [hGq] at herr
      exact abs_le.mpr ⟨by linarith [hF_mono hxN, hG.le_one x],
        by linarith [(hF_Icc x).2, hGq ▸ hG.monotone hxN]⟩
    · let s := (Finset.Ico 1 N).filter fun j ↦ q j ≤ x
      have hne : s.Nonempty :=
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hx1⟩⟩
      let k := s.max' hne
      have hk_mem : k ∈ s := Finset.max'_mem s hne
      rw [Finset.mem_filter, Finset.mem_Ico] at hk_mem; obtain ⟨⟨hk1, hkN⟩, hqk⟩ := hk_mem
      have hkNm1 : k < N - 1 := by
        by_contra hge; exact not_le_of_gt hxN ((show k = N - 1 by omega) ▸ hqk)
      have hqk1 : x < q (k + 1) := by
        by_contra! hle; exact Nat.not_succ_le_self k (Finset.le_max' s (k + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hle⟩))
      have hGk := hG_knot k hk1 hkN; have hGk1 := hG_knot (k + 1) (by omega) (by omega)
      have hstep : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L - (k : ℝ) / (2 : ℝ) ^ L = ((2 : ℝ) ^ L)⁻¹ := by
        push_cast; field_simp [show (2 : ℝ) ^ L ≠ 0 by positivity]; ring
      have herr_k := abs_le.mp (hknot_err k hk1 hkN); rw [hGk] at herr_k
      have herr_k1 := abs_le.mp (hknot_err (k + 1) (by omega) (by omega)); rw [hGk1] at herr_k1
      exact abs_le.mpr ⟨by linarith [hF_mono hqk, (hG.monotone hqk1.le).trans_eq hGk1],
        by linarith [hF_mono hqk1.le, hGk ▸ hG.monotone hqk]⟩

private lemma fourth_moment_le_of_le_one_add_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} {U : Ω → ℝ}
    {f : ι → Ω → ℝ} {b : ι → ℝ} (hU_meas : Measurable U) (hU_nn : ∀ ω, 0 ≤ U ω)
    (hf_mem : ∀ i ∈ s, MemLp (f i) 4 μ) (hb_nn : ∀ i ∈ s, 0 ≤ b i)
    (hf_int : ∀ i ∈ s, ∫ ω, (f i ω) ^ 4 ∂μ ≤ (b i) ^ 4)
    (hpt : ∀ ω, U ω ≤ 1 + ∑ i ∈ s, f i ω) : ∫ ω, (U ω) ^ 4 ∂μ ≤ (1 + ∑ i ∈ s, b i) ^ 4 := by
  let V : Ω → ℝ := fun ω ↦ 1 + ∑ i ∈ s, f i ω
  have hsum_mem : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 4 μ := by
    simpa only [Finset.sum_apply] using memLp_finsetSum s hf_mem
  have hUV_le : ∀ ω, ‖U ω‖ ≤ V ω := fun ω ↦ by rw [Real.norm_of_nonneg (hU_nn ω)]; exact hpt ω
  have hU_mem : MemLp U 4 μ := ((memLp_const (1 : ℝ)).add hsum_mem).mono'
    hU_meas.aestronglyMeasurable (Eventually.of_forall hUV_le)
  have hnorm_pow4 (g : Ω → ℝ) : (fun ω ↦ ‖g ω‖ ^ ((4 : ℝ≥0∞).toReal)) = fun ω ↦ (g ω) ^ 4 := by
    ext ω; rw [ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, ← abs_of_nonneg (by positivity : 0 ≤ (g ω) ^ 4), abs_pow]
  have hf_lp : ∀ i ∈ s, eLpNorm (f i) 4 μ ≤ ENNReal.ofReal (b i) := fun i hi ↦ by
    rw [(hf_mem i hi).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      hnorm_pow4, ENNReal.toReal_ofNat]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ by positivity) (hf_int i hi) (by positivity)).trans_eq ?_)
    rw [← Real.rpow_natCast (b i) 4, ← Real.rpow_mul (hb_nn i hi)]; norm_num
  have hU_lp : eLpNorm U 4 μ ≤ ENNReal.ofReal (1 + ∑ i ∈ s, b i) := by
    calc eLpNorm U 4 μ
        ≤ eLpNorm V 4 μ := eLpNorm_mono hU_meas.aestronglyMeasurable
            fun ω ↦ (hUV_le ω).trans (le_abs_self _)
      _ ≤ eLpNorm (fun _ : Ω ↦ (1 : ℝ)) 4 μ + eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) 4 μ :=
          eLpNorm_add_le (by norm_num)
      _ ≤ 1 + ∑ i ∈ s, eLpNorm (f i) 4 μ := by
          rw [eLpNorm_const' (1 : ℝ) (by norm_num) (by norm_num), measure_univ]
          simp only [eNorm_one, ENNReal.one_rpow, mul_one]; refine add_le_add le_rfl ?_
          have hsum_fn : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i :=
            funext fun ω ↦ (Finset.sum_apply ω s f).symm
          rw [hsum_fn]; exact eLpNorm_sum_le (p := 4) (by norm_num)
      _ ≤ ENNReal.ofReal 1 + ∑ i ∈ s, ENNReal.ofReal (b i) := by
          rw [ENNReal.ofReal_one]; exact add_le_add le_rfl (Finset.sum_le_sum hf_lp)
      _ = ENNReal.ofReal (1 + ∑ i ∈ s, b i) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ hb_nn i hi),
            ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg hb_nn)]
  rw [hU_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hnorm_pow4, ENNReal.toReal_ofNat] at hU_lp
  have hreal : (∫ ω, (U ω) ^ 4 ∂μ) ^ (4 : ℝ)⁻¹ ≤ 1 + ∑ i ∈ s, b i := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_lp
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
      ENNReal.toReal_ofReal (add_nonneg zero_le_one (Finset.sum_nonneg hb_nn))] at this
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) hreal 4
  rwa [← Real.rpow_natCast _ 4, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    show (4 : ℝ)⁻¹ * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hpow

private lemma dyadicDiff_meas_and_bdd {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    (hmeas : ∀ t : ℤ, Measurable (X t)) (Q : Measure ℝ)
    {n : ℕ} (hn : 1 ≤ n) (q : ℕ → ℝ) (L ℓ i : ℕ) :
    Measurable (fun ω ↦ dyadicDiff (tsEmpiricalCdf X n ω) (cdf Q) q L ℓ i) ∧
      ∀ ω, |dyadicDiff (tsEmpiricalCdf X n ω) (cdf Q) q L ℓ i| ≤ 2 := by
  constructor
  · by_cases hi : i = 0 <;> simp only [dyadicDiff, hi, ↓reduceIte]
    · exact (measurable_tsEmpiricalCdf_eval hmeas n _).sub measurable_const
    · exact ((measurable_tsEmpiricalCdf_eval hmeas n _).sub
        (measurable_tsEmpiricalCdf_eval hmeas n _)).sub measurable_const
  · intro ω; have hF := isCdf_tsEmpiricalCdf X hn ω
    by_cases hi : i = 0 <;> simp only [dyadicDiff, hi, ↓reduceIte]
    · have h1 := hF.mem_Icc (q (2 ^ (L - ℓ)))
      exact abs_le.mpr ⟨by linarith [h1.1, cdf_le_one Q (q (2 ^ (L - ℓ)))],
        by linarith [h1.2, cdf_nonneg Q (q (2 ^ (L - ℓ)))]⟩
    · have h1 := hF.mem_Icc (q ((2 * i + 1) * 2 ^ (L - ℓ)))
      have h2 := hF.mem_Icc (q ((2 * i) * 2 ^ (L - ℓ)))
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [h1.1, h2.2, cdf_le_one Q (q ((2 * i + 1) * 2 ^ (L - ℓ))),
          cdf_nonneg Q (q ((2 * i) * 2 ^ (L - ℓ)))]
      · linarith [h1.2, h2.1, cdf_nonneg Q (q ((2 * i + 1) * 2 ^ (L - ℓ))),
          cdf_le_one Q (q ((2 * i) * 2 ^ (L - ℓ)))]

private lemma fourth_moment_dyadicLevelNorm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, Measurable (X t))
    {A C₄ : ℝ} (hA : 4 < A) (hC₄ : 0 ≤ C₄)
    (hquarter : ∀ (n : ℕ), 1 ≤ n → ∀ (a b : ℝ),
      (4 * (n : ℝ))⁻¹ ≤ cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a →
      ∫ ω, (√(n : ℝ) * ((tsEmpiricalCdf X n ω b - tsEmpiricalCdf X n ω a) -
          (cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a))) ^ 4 ∂μ ≤
        C₄ * (cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a) ^ (2 - 3 / A))
    {n L ℓ : ℕ} (hn : 1 ≤ n) (hpowL_le : 2 ^ L ≤ 2 * n)
    (hG_knot : ∀ k : ℕ, 1 ≤ k → k < 2 ^ L →
      cdf (μ.map (X 0)) (genInvCdf (cdf (μ.map (X 0))) ((k : ℝ) / (2 : ℝ) ^ L)) =
        (k : ℝ) / (2 : ℝ) ^ L) (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ L) :
    ∫ ω, (√(n : ℝ) * dyadicLevelNorm (tsEmpiricalCdf X n ω) (cdf (μ.map (X 0)))
        (fun k ↦ genInvCdf (cdf (μ.map (X 0))) ((k : ℝ) / (2 : ℝ) ^ L)) L ℓ) ^ 4 ∂μ ≤
      (C₄ ^ ((1 : ℝ) / 4) * ((2 : ℝ) ^ (-(1 - 3 / A) / 4)) ^ ℓ) ^ 4 := by
  let Q : Measure ℝ := μ.map (X 0)
  have _hQ : IsProbabilityMeasure Q := ⟨by rw [Measure.map_apply (hmeas 0) .univ]; simp⟩
  let q : ℕ → ℝ := fun k ↦ genInvCdf (cdf Q) ((k : ℝ) / (2 : ℝ) ^ L)
  have hmass_lb : (2 * (n : ℝ))⁻¹ ≤ ((2 : ℝ) ^ ℓ)⁻¹ := inv_anti₀ (by positivity)
    (by exact_mod_cast (Nat.pow_le_pow_right (by omega) hℓL).trans hpowL_le)
  have hf4_eq (ω : Ω) : (√(n : ℝ) * dyadicLevelNorm (tsEmpiricalCdf X n ω) (cdf Q) q L ℓ) ^ 4 =
      ∑ i ∈ Finset.range (2 ^ (ℓ - 1)),
        (√(n : ℝ) * dyadicDiff (tsEmpiricalCdf X n ω) (cdf Q) q L ℓ i) ^ 4 := by
    dsimp only [dyadicLevelNorm]
    rw [mul_pow, ← Real.rpow_natCast (_ ^ ((1 : ℝ) / 4)) 4,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      show (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_pow _ _ 4).symm
  have hterm_int (i : ℕ) : Integrable
      (fun ω ↦ (√(n : ℝ) * dyadicDiff (tsEmpiricalCdf X n ω) (cdf Q) q L ℓ i) ^ 4) μ := by
    obtain ⟨hm, hbdd⟩ := dyadicDiff_meas_and_bdd hmeas Q hn q L ℓ i
    refine (integrable_const ((2 * √(n : ℝ)) ^ 4)).mono'
      (((measurable_const.mul hm).pow_const 4).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
    nlinarith [pow_four_le_of_abs_le (hbdd ω), pow_nonneg (Real.sqrt_nonneg (n : ℝ)) 4]
  have h2L_real : (2 : ℝ) ^ L = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (L - ℓ) := by
    rw [← pow_add, Nat.add_sub_of_le hℓL]
  have hterm_le (i : ℕ) (hi : i ∈ Finset.range (2 ^ (ℓ - 1))) :
      ∫ ω, (√(n : ℝ) * dyadicDiff (tsEmpiricalCdf X n ω) (cdf Q) q L ℓ i) ^ 4 ∂μ ≤
        C₄ * (((2 : ℝ) ^ ℓ)⁻¹) ^ (2 - 3 / A) := by
    have hi_lt : i < 2 ^ (ℓ - 1) := Finset.mem_range.mp hi
    by_cases hi0 : i = 0
    · subst hi0; simp only [dyadicDiff, ↓reduceIte]
      have hcdf_eq : cdf Q (q (2 ^ (L - ℓ))) = ((2 : ℝ) ^ ℓ)⁻¹ := by
        rw [hG_knot (2 ^ (L - ℓ)) Nat.one_le_two_pow
          (Nat.pow_lt_pow_right one_lt_two (by omega)), h2L_real]; push_cast; field_simp
      exact (fourth_moment_leftRay_of_strip_quarter hmeas hA hC₄ hquarter hn
        (hmass_lb.trans_eq hcdf_eq.symm)).trans_eq (by rw [hcdf_eq])
    · simp only [dyadicDiff, hi0, ↓reduceIte]
      have h2i1_lt : 2 * i + 1 < 2 ^ ℓ := by
        have : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hℓ1, pow_succ']
        omega
      have hk2_lt : (2 * i + 1) * 2 ^ (L - ℓ) < 2 ^ L := by
        rw [show 2 ^ L = 2 ^ ℓ * 2 ^ (L - ℓ) by rw [← pow_add, Nat.add_sub_of_le hℓL]]
        exact Nat.mul_lt_mul_of_pos_right h2i1_lt (Nat.two_pow_pos _)
      have hcdf_diff : cdf Q (q ((2 * i + 1) * 2 ^ (L - ℓ))) -
          cdf Q (q ((2 * i) * 2 ^ (L - ℓ))) = ((2 : ℝ) ^ ℓ)⁻¹ := by
        rw [hG_knot _ (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) hk2_lt,
          hG_knot _ (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
            ((Nat.mul_le_mul_right _ (by omega : 2 * i ≤ 2 * i + 1)).trans_lt hk2_lt), h2L_real]
        push_cast; field_simp; ring
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      exact (hquarter n hn _ _ (((inv_anti₀ (by positivity)
        (by linarith : 2 * (n : ℝ) ≤ 4 * (n : ℝ))).trans hmass_lb).trans_eq
          hcdf_diff.symm)).trans_eq (by rw [hcdf_diff])
  have hb4_eq : (C₄ ^ ((1 : ℝ) / 4) * ((2 : ℝ) ^ (-(1 - 3 / A) / 4)) ^ ℓ) ^ 4 =
      C₄ * ((2 : ℝ) ^ ℓ * (((2 : ℝ) ^ ℓ)⁻¹) ^ (2 - 3 / A)) := by
    rw [mul_pow, ← Real.rpow_natCast (C₄ ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hC₄,
      show (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]; congr 1
    have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    rw [← pow_mul, ← Real.rpow_natCast _ (ℓ * 4), ← Real.rpow_mul zero_le_two,
      show -(1 - 3 / A) / 4 * ((ℓ * 4 : ℕ) : ℝ) = -(ℓ : ℝ) * (1 - 3 / A) by push_cast; ring]
    symm; rw [Real.inv_rpow h2ℓ_pos.le, ← Real.rpow_neg h2ℓ_pos.le,
      show (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (ℓ : ℝ) by rw [Real.rpow_natCast],
      ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
  calc ∫ ω, (√(n : ℝ) * dyadicLevelNorm (tsEmpiricalCdf X n ω) (cdf Q) q L ℓ) ^ 4 ∂μ
      = ∑ i ∈ Finset.range (2 ^ (ℓ - 1)),
          ∫ ω, (√(n : ℝ) * dyadicDiff (tsEmpiricalCdf X n ω) (cdf Q) q L ℓ i) ^ 4 ∂μ := by
        simp_rw [hf4_eq]; exact integral_finsetSum _ fun i _ ↦ hterm_int i
    _ ≤ ∑ _ ∈ Finset.range (2 ^ (ℓ - 1)), C₄ * (((2 : ℝ) ^ ℓ)⁻¹) ^ (2 - 3 / A) :=
        Finset.sum_le_sum hterm_le
    _ = ((2 : ℝ) ^ (ℓ - 1)) * (C₄ * (((2 : ℝ) ^ ℓ)⁻¹) ^ (2 - 3 / A)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ C₄ * ((2 : ℝ) ^ ℓ * (((2 : ℝ) ^ ℓ)⁻¹) ^ (2 - 3 / A)) := by
        have hle_pow : (2 : ℝ) ^ (ℓ - 1) ≤ (2 : ℝ) ^ ℓ := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.sub_le ℓ 1)
        nlinarith [(by positivity : 0 ≤ C₄ * (((2 : ℝ) ^ ℓ)⁻¹) ^ (2 - 3 / A))]
    _ = (C₄ ^ ((1 : ℝ) / 4) * ((2 : ℝ) ^ (-(1 - 3 / A) / 4)) ^ ℓ) ^ 4 := hb4_eq.symm

/-- Uniform fourth-moment Kolmogorov distance bound for `tsEmpiricalCdf` under
Berkes–Hörmann–Schauer $S$-mixing ($A > 4$) and $\theta$-Hölder marginal CDFs. -/
theorem exists_fourth_moment_kolmogorovCdfDist_tsEmpiricalCdf_bound {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    {δ : ℕ → ℝ} {θ c A : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hA : 4 < A)
    (hstat : IsIntStationary X μ)
    (hholder : ∀ x y : ℝ, |cdf (μ.map (X 0)) x - cdf (μ.map (X 0)) y| ≤ c * |x - y| ^ θ)
    (hmix : IsSMixingWith X μ (fun m : ℕ ↦ (m : ℝ) ^ (-A / θ)) δ)
    (hδ_bigO : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    ∃ K₄ : ℝ, 0 ≤ K₄ ∧ ∀ (n : ℕ), 1 ≤ n →
      ∫ ω, (√(n : ℝ) *
        kolmogorovCdfDist (tsEmpiricalCdf X n ω) (cdf (μ.map (X 0)))) ^ 4 ∂μ ≤ K₄ := by
  obtain ⟨Υ, hfam⟩ := hmix
  obtain ⟨C₄, hC₄, hquarter⟩ := exists_fourth_moment_tsEmpiricalCdf_strip_bound_quarter
    hθ hc hA hstat hholder ⟨Υ, hfam⟩ hδ_bigO
  have hα_pos : 0 < 1 - 3 / A := by
    have : 3 / A < 1 := (div_lt_one (by linarith : 0 < A)).mpr (by linarith); linarith
  let r : ℝ := (2 : ℝ) ^ (-(1 - 3 / A) / 4)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine ⟨(1 + C₄ ^ ((1 : ℝ) / 4) * (1 - r)⁻¹) ^ 4, by positivity, fun n hn ↦ ?_⟩
  let Q : Measure ℝ := μ.map (X 0)
  have _hQ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (hfam.measurable_process 0) .univ]; simp⟩
  have hQ_cont : Continuous (cdf Q) := continuous_of_abs_sub_le_rpow hθ hholder
  let L : ℕ := Nat.log 2 (2 * n)
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le one_lt_two (by omega)
  have hpowL_le : 2 ^ L ≤ 2 * n := Nat.pow_log_le_self 2 (by omega)
  have hn_le_2L : (n : ℝ) ≤ (2 : ℝ) ^ L := by
    have hlt : 2 * n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two (2 * n)
    have hn_lt : n < 2 ^ L := by rw [pow_succ'] at hlt; omega
    exact_mod_cast hn_lt.le
  let q : ℕ → ℝ := fun k ↦ genInvCdf (cdf Q) ((k : ℝ) / (2 : ℝ) ^ L)
  have hG_knot : ∀ k : ℕ, 1 ≤ k → k < 2 ^ L → cdf Q (q k) = (k : ℝ) / (2 : ℝ) ^ L :=
    fun k hk1 hkN ↦ (isCdf_cdf Q).apply_genInvCdf hQ_cont
      (div_pos (by exact_mod_cast (by omega : 0 < k)) (by positivity))
      ((div_lt_one (by positivity)).mpr (by exact_mod_cast hkN))
  let U (ω : Ω) : ℝ := √(n : ℝ) * kolmogorovCdfDist (tsEmpiricalCdf X n ω) (cdf Q)
  have hU_meas : Measurable U :=
    measurable_const.mul (measurable_kolmogorovCdfDist_tsEmpiricalCdf hfam.measurable_process hn Q)
  have hU_nn (ω : Ω) : 0 ≤ U ω := mul_nonneg (Real.sqrt_nonneg _)
    (by rw [kolmogorovCdfDist_def]; exact Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; positivity))
  let f (ℓ : ℕ) (ω : Ω) : ℝ := √(n : ℝ) * dyadicLevelNorm (tsEmpiricalCdf X n ω) (cdf Q) q L ℓ
  let b (ℓ : ℕ) : ℝ := C₄ ^ ((1 : ℝ) / 4) * r ^ ℓ
  have hb_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ b ℓ := fun _ _ ↦ by positivity
  have hf_mem : ∀ ℓ ∈ Finset.Icc 1 L, MemLp (f ℓ) 4 μ := fun ℓ _ ↦ by
    have hm : Measurable (f ℓ) := measurable_const.mul ((Finset.measurable_sum _ fun i _ ↦
      ((dyadicDiff_meas_and_bdd hfam.measurable_process Q hn q L ℓ i).1).pow_const 4).pow_const
        ((1 : ℝ) / 4))
    refine MemLp.of_bound hm.aestronglyMeasurable
      (√(n : ℝ) * (((2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ 4) ^ ((1 : ℝ) / 4))
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [f]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (dyadicLevelNorm_nonneg _ _ _ _ _))]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      ?_ (by positivity)) (Real.sqrt_nonneg _)
    exact (Finset.sum_le_sum fun i _ ↦ pow_four_le_of_abs_le
      ((dyadicDiff_meas_and_bdd hfam.measurable_process Q hn q L ℓ i).2 ω)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat])
  have hf_int : ∀ ℓ ∈ Finset.Icc 1 L, ∫ ω, (f ℓ ω) ^ 4 ∂μ ≤ (b ℓ) ^ 4 := fun ℓ hℓ ↦
    fourth_moment_dyadicLevelNorm_le hfam.measurable_process hA hC₄ hquarter hn hpowL_le hG_knot
      (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2
  have hpt (ω : Ω) : U ω ≤ 1 + ∑ ℓ ∈ Finset.Icc 1 L, f ℓ ω := by
    have hF := isCdf_tsEmpiricalCdf X hn ω
    have hmul := mul_le_mul_of_nonneg_left
      (kolmogorovCdfDist_le_dyadic hF.monotone hF.mem_Icc (isCdf_cdf Q) hQ_cont hL1)
      (Real.sqrt_nonneg (n : ℝ))
    rw [mul_add, Finset.mul_sum] at hmul
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt_le : √(n : ℝ) ≤ (n : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2)).trans_eq (Real.sqrt_sq hn_pos.le)
    have hhead : √(n : ℝ) * ((2 : ℝ) ^ L)⁻¹ ≤ 1 :=
      (mul_le_mul hsqrt_le (inv_anti₀ hn_pos hn_le_2L) (by positivity) hn_pos.le).trans_eq
        (mul_inv_cancel₀ hn_pos.ne')
    dsimp only [U, f] at hmul ⊢; linarith
  have hmain := fourth_moment_le_of_le_one_add_sum hU_meas hU_nn hf_mem hb_nn hf_int hpt
  have hgeom : ∑ ℓ ∈ Finset.Icc 1 L, b ℓ ≤ C₄ ^ ((1 : ℝ) / 4) * (1 - r)⁻¹ := by
    have hsub : Finset.Icc 1 L ⊆ Finset.range (L + 1) := fun k hk ↦
      Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega)
    have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
    have hsum_r : ∑ ℓ ∈ Finset.range (L + 1), r ^ ℓ ≤ (1 - r)⁻¹ := by
      have hle1 : (1 - r) * ∑ ℓ ∈ Finset.range (L + 1), r ^ ℓ ≤ 1 := by
        linarith [geom_sum_mul_neg r (L + 1), pow_nonneg hr_pos.le (L + 1)]
      exact (le_of_eq (by field_simp [h1mr.ne'])).trans
        ((mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr h1mr.le)).trans_eq (mul_one _))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      ((by dsimp only [b]; rw [← Finset.mul_sum] :
        ∑ ℓ ∈ Finset.range (L + 1), b ℓ = C₄ ^ ((1 : ℝ) / 4) * ∑ ℓ ∈ Finset.range (L + 1), r ^ ℓ)
        ▸ mul_le_mul_of_nonneg_left hsum_r (by positivity))
  exact hmain.trans (pow_le_pow_left₀
    (add_nonneg zero_le_one (Finset.sum_nonneg hb_nn)) (by linarith) 4)

private lemma tight_of_fourth_moment_bound {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {K : ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_nn : ∀ i ω, 0 ≤ Y i ω)
    (hY_bdd : ∀ i, ∃ B : ℝ, ∀ ω, Y i ω ≤ B) (hY_le : ∀ i, ∫ ω, (Y i ω) ^ 4 ∂μ ≤ K)
    {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 < M ∧ ∀ i, μ.real {ω | M ≤ Y i ω} < ε := by
  let M : ℝ := max 1 ((K + 1) / ε)
  have hM1 : 1 ≤ M := le_max_left _ _; have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  refine ⟨M, hM_pos, fun i ↦ ?_⟩
  obtain ⟨B, hB⟩ := hY_bdd i
  have hY_int : Integrable (fun ω ↦ (Y i ω) ^ 4) μ :=
    (integrable_const ((max 0 B) ^ 4)).mono' (((hY_meas i).pow_const 4).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (hY_nn i ω) ((hB ω).trans (le_max_right 0 B)) 4)
  have hset : {ω | M ≤ Y i ω} = {ω | M ^ 4 ≤ (Y i ω) ^ 4} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ pow_le_pow_left₀ hM_pos.le h 4,
      fun h ↦ le_of_pow_le_pow_left₀ (by omega) (hY_nn i ω) h⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω ↦ (Y i ω) ^ 4) (Eventually.of_forall fun _ ↦ by positivity) hY_int (M ^ 4)
  rw [← hset] at hmarkov
  have hK_lt : K < M ^ 4 * ε := by
    have hmul := mul_le_mul_of_nonneg_right
      ((le_max_right 1 ((K + 1) / ε)).trans (le_self_pow₀ hM1 (by norm_num : (4 : ℕ) ≠ 0))) hε.le
    rw [div_mul_cancel₀ _ hε.ne'] at hmul; linarith
  exact lt_of_mul_lt_mul_left ((hmarkov.trans (hY_le i)).trans_lt hK_lt) (pow_pos hM_pos 4).le

/-- Non-strict (`M ≤ ...`) $\sqrt{n}$-tightness of the time-series empirical Kolmogorov distance
under Berkes–Hörmann–Schauer $S$-mixing ($A > 4$). -/
theorem isTight_le_sqrt_mul_kolmogorovCdfDist_tsEmpiricalCdf {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    {δ : ℕ → ℝ} {θ c A : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hA : 4 < A)
    (hstat : IsIntStationary X μ)
    (hholder : ∀ x y : ℝ, |cdf (μ.map (X 0)) x - cdf (μ.map (X 0)) y| ≤ c * |x - y| ^ θ)
    (hmix : IsSMixingWith X μ (fun m : ℕ ↦ (m : ℝ) ^ (-A / θ)) δ)
    (hδ_bigO : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ), 1 ≤ n → μ.real {ω | M ≤ √(n : ℝ) *
      kolmogorovCdfDist (tsEmpiricalCdf X n ω) (cdf (μ.map (X 0)))} < ε := by
  obtain ⟨Υ, hfam⟩ := hmix
  obtain ⟨K₄, _, hbound⟩ := exists_fourth_moment_kolmogorovCdfDist_tsEmpiricalCdf_bound
    hθ hc hA hstat hholder ⟨Υ, hfam⟩ hδ_bigO
  let Q : Measure ℝ := μ.map (X 0)
  have _hQ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (hfam.measurable_process 0) .univ]; simp⟩
  let Y (n : {n : ℕ // 1 ≤ n}) (ω : Ω) : ℝ :=
    √(n.val : ℝ) * kolmogorovCdfDist (tsEmpiricalCdf X n.val ω) (cdf Q)
  have hY_meas (n : {n : ℕ // 1 ≤ n}) : Measurable (Y n) := measurable_const.mul
    (measurable_kolmogorovCdfDist_tsEmpiricalCdf hfam.measurable_process n.property Q)
  have hY_nn (n : {n : ℕ // 1 ≤ n}) (ω : Ω) : 0 ≤ Y n ω := mul_nonneg (Real.sqrt_nonneg _)
    (by rw [kolmogorovCdfDist_def]; exact Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; positivity))
  have hY_bdd (n : {n : ℕ // 1 ≤ n}) : ∃ B : ℝ, ∀ ω, Y n ω ≤ B := ⟨√(n.val : ℝ), fun ω ↦ by
    have hF := isCdf_tsEmpiricalCdf X n.property ω
    have hd1 : kolmogorovCdfDist (tsEmpiricalCdf X n.val ω) (cdf Q) ≤ 1 := by
      rw [kolmogorovCdfDist_le_iff (bddAbove_range_abs_sub_of_Icc hF.mem_Icc (isCdf_cdf Q).mem_Icc)]
      exact fun x ↦ abs_le.mpr ⟨by linarith [(hF.mem_Icc x).1, cdf_le_one Q x],
        by linarith [(hF.mem_Icc x).2, cdf_nonneg Q x]⟩
    exact (mul_le_mul_of_nonneg_left hd1 (Real.sqrt_nonneg _)).trans_eq (mul_one _)⟩
  obtain ⟨M, hM, htight⟩ :=
    tight_of_fourth_moment_bound hY_meas hY_nn hY_bdd (fun n ↦ hbound n.val n.property) hε
  exact ⟨M, hM, fun n hn ↦ htight ⟨n, hn⟩⟩

/-- Strict (`M < ...`) $\sqrt{n}$-tightness of the time-series empirical Kolmogorov distance under
Berkes–Hörmann–Schauer $S$-mixing ($A > 4$). -/
theorem isTight_sqrt_mul_kolmogorovCdfDist_tsEmpiricalCdf {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    {δ : ℕ → ℝ} {θ c A : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hA : 4 < A)
    (hstat : IsIntStationary X μ)
    (hholder : ∀ x y : ℝ, |cdf (μ.map (X 0)) x - cdf (μ.map (X 0)) y| ≤ c * |x - y| ^ θ)
    (hmix : IsSMixingWith X μ (fun m : ℕ ↦ (m : ℝ) ^ (-A / θ)) δ)
    (hδ_bigO : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ), 1 ≤ n → μ.real {ω | M < √(n : ℝ) *
      kolmogorovCdfDist (tsEmpiricalCdf X n ω) (cdf (μ.map (X 0)))} < ε := by
  obtain ⟨M, hM, htight⟩ := isTight_le_sqrt_mul_kolmogorovCdfDist_tsEmpiricalCdf
    hθ hc hA hstat hholder hmix hδ_bigO ε hε
  refine ⟨M, hM, fun n hn ↦ (measureReal_mono ?_).trans_lt (htight n hn)⟩
  intro ω h; rw [Set.mem_ofPred_eq] at h ⊢; exact h.le

end SMixingKolmogorovTightness

/-! ### 3. Distribution-Free i.i.d. Kolmogorov–Smirnov Fourth-Moment and $\sqrt{n}$-Tightness -/

section DistributionFreeIID

private lemma isProbabilityMeasure_volume_restrict_Ioo :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩

private lemma cdf_volume_restrict_Ioo_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    cdf (volume.restrict (Set.Ioo (0 : ℝ) 1)) p = p := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Ioo
  rw [cdf_eq_real, Measure.real, Measure.restrict_apply measurableSet_Iic]
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · have hempty : Set.Iic (0 : ℝ) ∩ Set.Ioo 0 1 = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false]; intro ⟨h1, h2, _⟩; linarith
    simp [hempty]
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · have h1 : Set.Iic (1 : ℝ) ∩ Set.Ioo 0 1 = Set.Ioo 0 1 :=
        Set.inter_eq_right.mpr fun _ hz ↦ hz.2.le
      rw [h1, Real.volume_Ioo]; simp
    · have h2 : Set.Iic p ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 p := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hp1⟩⟩
      rw [h2, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hp0.le]

private lemma kolmogorovSmirnovDist_quantile_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) {u : κ → ℝ} (hu : ∀ i : κ, u i ∈ Set.Ioo (0 : ℝ) 1) :
    kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Q.quantile (u i)) : Measure ℝ) Q ≤
    kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  let ν₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_Ioo
  rw [kolmogorovSmirnovDist_le_iff]; intro x
  have heq_emp : cdf (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i ↦ Q.quantile (u i)) : Measure ℝ) x =
      cdf (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) (cdf Q x) := by
    rw [← empiricalCdfOfFintype_def, ← empiricalCdfOfFintype_def,
      empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff := Q.quantile_le_iff (hu i).1 (hu i).2 (x := x)
    by_cases h : u i ≤ cdf Q x <;> [simp [Set.indicator, h, hiff.mpr h];
      simp [Set.indicator, h, mt hiff.mp h]]
  rw [show cdf (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i ↦ Q.quantile (u i)) : Measure ℝ) x - cdf Q x =
      cdf (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) (cdf Q x) -
        cdf ν₀ (cdf Q x) by
    rw [heq_emp, cdf_volume_restrict_Ioo_of_mem_Icc ⟨cdf_nonneg Q x, cdf_le_one Q x⟩]]
  exact abs_cdf_sub_le_kolmogorovSmirnovDist _ ν₀ (cdf Q x)

/-- Universal distribution-free fourth-moment Kolmogorov–Smirnov bound for arbitrary i.i.d.
finite samples on $\mathbb{R}$. -/
theorem exists_fourth_moment_kolmogorovSmirnovDist_iid :
    ∃ K_ks : ℝ, 0 ≤ K_ks ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Q : Measure ℝ) [IsProbabilityMeasure Q] {n : ℕ} (hn : 1 ≤ n) (X : Fin n → Ω → ℝ),
        (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, μ.map (X i) = Q) →
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        ∫ ω, (√(n : ℝ) * kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q) ^ 4
          ∂μ ≤ K_ks := by
  let ν₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _hν₀ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_Ioo
  let μ₀ : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ ν₀)
  let U : ℤ → (ℤ → ℝ) → ℝ := fun t ω ↦ ω t
  have hU_meas : ∀ t : ℤ, Measurable (U t) := fun t ↦ measurable_pi_apply t
  have hU_indep : iIndepFun U μ₀ := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ ν₀)
  have hU_map : ∀ t : ℤ, μ₀.map (U t) = ν₀ :=
    fun t ↦ (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ν₀) t).map_eq
  have hU_stat : IsIntStationary U μ₀ := isIntStationary_of_iIndepFun_identDistrib hU_indep
    fun t ↦ ⟨(hU_meas t).aemeasurable, (hU_meas 0).aemeasurable, by rw [hU_map t, hU_map 0]⟩
  have hU_holder : ∀ x y : ℝ,
      |cdf (μ₀.map (U 0)) x - cdf (μ₀.map (U 0)) y| ≤ (1 : ℝ) * |x - y| ^ (1 : ℝ) := fun x y ↦ by
    rw [hU_map 0, Real.rpow_one]; exact abs_cdf_sub_le_of_le_smul_volume ν₀
      (by simpa using Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Set.Ioo 0 1)) x y
  have hU_mix : IsSMixingWith U μ₀ (fun m : ℕ ↦ (m : ℝ) ^ (-(8 : ℝ) / (1 : ℝ)))
      (fun _ : ℕ ↦ (0 : ℝ)) := by
    refine ⟨fun _ ↦ U, hU_meas,
      ⟨fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _, fun _ _ ↦ le_rfl⟩,
      ⟨?_, tendsto_const_nhds⟩, fun _ _ ↦ hU_meas, fun m hm t ↦ ?_, fun r I m hI _ hsep ↦ ?_⟩
    · exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 8)).comp
        tendsto_natCast_atTop_atTop).congr fun m ↦ by simp [Function.comp_apply]
    · have hpos : 0 < (m : ℝ) ^ (-(8 : ℝ) / (1 : ℝ)) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
      have hempty : {ω : ℤ → ℝ | (m : ℝ) ^ (-(8 : ℝ) / (1 : ℝ)) ≤ |U t ω - U t ω|} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; intro ω hω
        simp only [Set.mem_ofPred_eq, sub_self, abs_zero] at hω; linarith
      rw [hempty]; simp
    · let J : Fin r → Finset ℤ := fun i ↦ (hI i).finite.toFinset
      have hdisj : Pairwise (Disjoint on J) := fun i j hij ↦ by
        have hd := disjoint_of_zero_lt_intSetDist
          ((by positivity : (0 : ℕ∞) ≤ ((m i + m j : ℕ) : ℕ∞)).trans_lt (hsep hij))
        rw [Function.onFun, Finset.disjoint_left]; intro z hzi hzj
        exact Set.disjoint_left.mp hd ((hI i).finite.mem_toFinset.mp hzi)
          ((hI j).finite.mem_toFinset.mp hzj)
      let g : ∀ i : Fin r, (J i → ℝ) → (I i → ℝ) :=
        fun i v t ↦ v ⟨t.val, (hI i).finite.mem_toFinset.mpr t.property⟩
      exact (hU_indep.finsets_comp (fun s ↦ (hU_meas s).aemeasurable) J hdisj).comp g fun i ↦
        measurable_pi_iff.mpr fun t ↦
          measurable_pi_apply (⟨t.val, (hI i).finite.mem_toFinset.mpr t.property⟩ : J i)
  obtain ⟨K_ks, hK_nn, hK_bound⟩ := exists_fourth_moment_kolmogorovCdfDist_tsEmpiricalCdf_bound
    (θ := 1) (c := 1) (A := 8) zero_lt_one zero_lt_one (by norm_num) hU_stat hU_holder hU_mix
    (Asymptotics.isBigO_zero _ _)
  refine ⟨K_ks, hK_nn, fun {Ω} _ μ _ Q _ {n} hn X hX hindep hmap ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let gQ (x : Fin n → ℝ) : ℝ :=
    (√(n : ℝ) * kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q) ^ 4
  let gU (u : Fin n → ℝ) : ℝ :=
    (√(n : ℝ) * kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) ν₀) ^ 4
  have hgQ_meas : Measurable gQ := (measurable_const.mul
    (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q)).pow_const 4
  have hgU_meas : Measurable gU := (measurable_const.mul
    (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype ν₀)).pow_const 4
  have hX_pi : μ.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi (fun _ : Fin n ↦ Q) := by
    rw [hindep.map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)]; simp_rw [hmap]
  have hint_X : ∫ ω, gQ (fun i ↦ X i ω) ∂μ = ∫ x, gQ x ∂(Measure.pi fun _ : Fin n ↦ Q) := by
    rw [← hX_pi, integral_map (measurable_pi_iff.mpr hX).aemeasurable hgQ_meas.aestronglyMeasurable]
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun u i ↦ Q.quantile (u i)
  have hΨ_meas : Measurable Ψ :=
    measurable_pi_iff.mpr fun i ↦ Q.measurable_quantile.comp (measurable_pi_apply i)
  have hΨ_pi : (Measure.pi fun _ : Fin n ↦ ν₀).map Ψ = Measure.pi (fun _ : Fin n ↦ Q) := by
    have hindΨ : iIndepFun (fun (i : Fin n) (u : Fin n → ℝ) ↦ Q.quantile (u i))
        (Measure.pi fun _ : Fin n ↦ ν₀) :=
      iIndepFun_pi (fun _ ↦ Q.measurable_quantile.aemeasurable)
    refine (hindΨ.map_fun_eq_pi_map
      (fun i ↦ (Q.measurable_quantile.comp (measurable_pi_apply i)).aemeasurable)).trans ?_
    congr 1; funext i
    have heval := (measurePreserving_eval (fun _ : Fin n ↦ ν₀) i).map_eq
    change (Measure.pi fun _ : Fin n ↦ ν₀).map (Q.quantile ∘ Function.eval i) = Q
    rw [← Measure.map_map Q.measurable_quantile (measurable_pi_apply i), heval]
    exact Q.map_quantile_volume_Ioo
  have hae_Ioo : ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ ν₀), ∀ i : Fin n, u i ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro i
    have heval := (measurePreserving_eval (fun _ : Fin n ↦ ν₀) i).map_eq
    have hmem : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ ν₀).map (Function.eval i),
        z ∈ Set.Ioo (0 : ℝ) 1 := heval.symm ▸ ae_restrict_mem measurableSet_Ioo
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioo).mp hmem
  have hgU_int : Integrable gU (Measure.pi fun _ : Fin n ↦ ν₀) := by
    refine (integrable_const ((√(n : ℝ)) ^ 4)).mono' hgU_meas.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    dsimp only [gU]; rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (kolmogorovSmirnovDist_nonneg _ _))
      ((mul_le_mul_of_nonneg_left (kolmogorovSmirnovDist_le_one _ _)
        (Real.sqrt_nonneg _)).trans_eq (mul_one _)) 4
  have hint_Q_le : ∫ x, gQ x ∂(Measure.pi fun _ : Fin n ↦ Q) ≤
      ∫ u, gU u ∂(Measure.pi fun _ : Fin n ↦ ν₀) := by
    rw [← hΨ_pi, integral_map hΨ_meas.aemeasurable hgQ_meas.aestronglyMeasurable]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by dsimp only [gQ]; positivity)
      hgU_int ?_
    filter_upwards [hae_Ioo] with u hu; dsimp only [gQ, gU, Function.comp_apply, Ψ]
    exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (kolmogorovSmirnovDist_nonneg _ _))
      (mul_le_mul_of_nonneg_left (kolmogorovSmirnovDist_quantile_le Q hu) (Real.sqrt_nonneg _)) 4
  let Φ : (ℤ → ℝ) → (Fin n → ℝ) := fun ω i ↦ U ((i.val : ℤ) + 1) ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun i ↦ hU_meas ((i.val : ℤ) + 1)
  have hΦ_pi : μ₀.map Φ = Measure.pi (fun _ : Fin n ↦ ν₀) := by
    have hindΦ : iIndepFun (fun (i : Fin n) ω ↦ U ((i.val : ℤ) + 1) ω) μ₀ :=
      hU_indep.precomp (fun i j h ↦ Fin.ext (by omega))
    refine (hindΦ.map_fun_eq_pi_map
      (fun (i : Fin n) ↦ (hU_meas ((i.val : ℤ) + 1)).aemeasurable)).trans ?_; simp_rw [hU_map]
  have hint_U : ∫ u, gU u ∂(Measure.pi fun _ : Fin n ↦ ν₀) ≤ K_ks := by
    rw [← hΦ_pi, integral_map hΦ_meas.aemeasurable hgU_meas.aestronglyMeasurable]
    have hcongr : (fun ω ↦ gU (Φ ω)) = fun ω ↦
        (√(n : ℝ) * kolmogorovCdfDist (tsEmpiricalCdf U n ω) (cdf (μ₀.map (U 0)))) ^ 4 := by
      funext ω; simp only [gU, Φ, hU_map 0, tsEmpiricalCdf_eq_empiricalCdfOfFintype U hn ω,
        empiricalCdfOfFintype_def, kolmogorovCdfDist_cdf]
    rw [hcongr]; exact hK_bound n hn
  exact (le_of_eq hint_X).trans (hint_Q_le.trans hint_U)

/-- Non-strict (`M ≤ ...`) distribution-free $\sqrt{n}$-tightness of `empiricalCdfOfFintype` for
any i.i.d. real sequence. -/
theorem isTight_le_sqrt_mul_kolmogorovCdfDist_empiricalCdfOfFintype {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, Measurable (X i)) (hindep : iIndepFun X μ)
    (hmap : ∀ i : ℕ, μ.map (X i) = Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (hn : 1 ≤ n), have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      μ.real {ω | M ≤ √(n : ℝ) * kolmogorovCdfDist
        (empiricalCdfOfFintype (fun i : Fin n ↦ X i.val ω)) (cdf Q)} < ε := by
  obtain ⟨K_ks, _, hK_bound⟩ := exists_fourth_moment_kolmogorovSmirnovDist_iid
  let Y (n : {n : ℕ // 1 ≤ n}) (ω : Ω) : ℝ :=
    have : Nonempty (Fin n.val) := ⟨⟨0, n.property⟩⟩
    √(n.val : ℝ) * kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n.val ↦ X i.val ω) : Measure ℝ) Q
  have hY_meas (n : {n : ℕ // 1 ≤ n}) : Measurable (Y n) := by
    have : Nonempty (Fin n.val) := ⟨⟨0, n.property⟩⟩
    exact measurable_const.mul ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q).comp
      (measurable_pi_iff.mpr fun i : Fin n.val ↦ hX i.val))
  have hY_nn (n : {n : ℕ // 1 ≤ n}) (ω : Ω) : 0 ≤ Y n ω := by
    have : Nonempty (Fin n.val) := ⟨⟨0, n.property⟩⟩
    exact mul_nonneg (Real.sqrt_nonneg _) (kolmogorovSmirnovDist_nonneg _ _)
  have hY_bdd (n : {n : ℕ // 1 ≤ n}) : ∃ B : ℝ, ∀ ω, Y n ω ≤ B := ⟨√(n.val : ℝ), fun ω ↦ by
    have : Nonempty (Fin n.val) := ⟨⟨0, n.property⟩⟩
    exact (mul_le_mul_of_nonneg_left (kolmogorovSmirnovDist_le_one _ _)
      (Real.sqrt_nonneg _)).trans_eq (mul_one _)⟩
  have hY_le (n : {n : ℕ // 1 ≤ n}) : ∫ ω, (Y n ω) ^ 4 ∂μ ≤ K_ks :=
    hK_bound μ Q n.property (fun i : Fin n.val ↦ X i.val) (fun i ↦ hX i.val)
      (hindep.precomp Fin.val_injective) (fun i ↦ hmap i.val)
  obtain ⟨M, hM, htight⟩ := tight_of_fourth_moment_bound hY_meas hY_nn hY_bdd hY_le hε
  refine ⟨M, hM, fun n hn ↦ ?_⟩; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Y, empiricalCdfOfFintype_def, kolmogorovCdfDist_cdf] using htight ⟨n, hn⟩

/-- Strict (`M < ...`) distribution-free $\sqrt{n}$-tightness of `empiricalCdfOfFintype` for any
i.i.d. real sequence. -/
theorem isTight_sqrt_mul_kolmogorovCdfDist_empiricalCdfOfFintype {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, Measurable (X i)) (hindep : iIndepFun X μ)
    (hmap : ∀ i : ℕ, μ.map (X i) = Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (hn : 1 ≤ n), have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      μ.real {ω | M < √(n : ℝ) * kolmogorovCdfDist
        (empiricalCdfOfFintype (fun i : Fin n ↦ X i.val ω)) (cdf Q)} < ε := by
  obtain ⟨M, hM, htight⟩ := isTight_le_sqrt_mul_kolmogorovCdfDist_empiricalCdfOfFintype
    hX hindep hmap ε hε
  refine ⟨M, hM, fun n hn ↦ ?_⟩; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (measureReal_mono ?_).trans_lt (htight n hn)
  intro ω h; rw [Set.mem_ofPred_eq] at h ⊢; exact h.le

end DistributionFreeIID

/-! ### 4. Causal AR(1) Marginal Regularity and Non-Degenerate Tightness Witness -/

section CausalAR1MarginalAndWitness

private lemma indepFun_ar1Process_neg_one_innovation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (φ : ℝ) {ε : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, Measurable (ε t))
    (hindep : iIndepFun ε μ) : IndepFun (ar1Process φ ε (-1)) (ε 0) μ := by
  let S : Set ℤ := Set.Iic (-1); let T : Set ℤ := {0}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]; intro z hz h0
    simp only [S, T, Set.mem_Iic, Set.mem_singleton_iff] at hz h0; omega
  let g₁ : (S → ℝ) → ℝ := fun v ↦ ∑' k : ℕ, φ ^ k * v ⟨-1 - (k : ℤ), by simp [S]⟩
  let g₂ : (T → ℝ) → ℝ := fun v ↦ v ⟨0, rfl⟩
  have hg₁ : Measurable g₁ := Measurable.tsum fun k ↦
    measurable_const.mul (measurable_pi_apply (⟨-1 - (k : ℤ), by simp [S]⟩ : S))
  exact (hindep.indepFun_set S T hST hmeas).comp hg₁ (measurable_pi_apply (⟨0, rfl⟩ : T))

private lemma uniform_ar1_basics {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, Measurable (ε t))
    (hmap : ∀ t : ℤ, μ.map (ε t) = TauCeti.Probability.uniformMeasure (-1) 1) :
    (∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ) ∧ ∫ ω, ε 0 ω ∂μ = 0 ∧
      MemLp (ε 0) 2 μ ∧ (∀ t : ℤ, ∀ᵐ ω ∂μ, |ε t ω| ≤ 1) := by
  have hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) μ μ :=
    fun t ↦ ⟨(hmeas t).aemeasurable, (hmeas 0).aemeasurable, by rw [hmap t, hmap 0]⟩
  have hae_abs : ∀ t : ℤ, ∀ᵐ ω ∂μ, |ε t ω| ≤ 1 := fun t ↦ by
    have hmem : ∀ᵐ x ∂(μ.map (ε t)), x ∈ Set.Ioc (-1 : ℝ) 1 :=
      (hmap t).symm ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    filter_upwards [(ae_map_iff (hmeas t).aemeasurable measurableSet_Ioc).mp hmem] with ω hω
    exact abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
  have hmean0 : ∫ ω, ε 0 ω ∂μ = 0 := by
    have h : ∫ x, x ∂(μ.map (ε 0)) = ∫ ω, ε 0 ω ∂μ :=
      integral_map (hmeas 0).aemeasurable aestronglyMeasurable_id
    rw [hmap 0, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)] at h
    simpa using h.symm
  exact ⟨hident, hmean0, MemLp.of_bound (hmeas 0).aestronglyMeasurable 1
    (by filter_upwards [hae_abs 0] with ω hω; rwa [Real.norm_eq_abs]), hae_abs⟩

/-- For a causal AR(1) process $X = \mathrm{ar1Process}(\varphi, \varepsilon)$ with $|\varphi| < 1$
driven by i.i.d. $\mathrm{Uniform}[-1, 1]$ innovations, `cdf (μ.map (X 0))` is
$\frac{1}{2}$-Lipschitz on $\mathbb{R}$. -/
theorem abs_cdf_ar1Process_uniform_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : ℝ} (hφ : |φ| < 1)
    {ε : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, Measurable (ε t)) (hindep : iIndepFun ε μ)
    (hmap : ∀ t : ℤ, μ.map (ε t) = TauCeti.Probability.uniformMeasure (-1) 1) (x y : ℝ) :
    |cdf (μ.map (ar1Process φ ε 0)) x - cdf (μ.map (ar1Process φ ε 0)) y| ≤
      (1 / 2 : ℝ) * |x - y| := by
  obtain ⟨hident, hmean0, hmem0, _⟩ := uniform_ar1_basics hmeas hmap
  let Y : Ω → ℝ := fun ω ↦ φ * ar1Process φ ε (-1) ω
  have hY_meas : Measurable Y := measurable_const.mul (measurable_ar1Process hmeas (-1))
  have hindYZ : IndepFun Y (ε 0) μ := (indepFun_ar1Process_neg_one_innovation φ hmeas hindep).comp
    (measurable_const.mul measurable_id) measurable_id
  have hae_rec : ar1Process φ ε 0 =ᵐ[μ] fun ω ↦ Y ω + ε 0 ω := by
    simpa only [zero_sub] using ar1Process_ae_eq_mul_add hφ hindep hident hmean0 hmem0 0
  have _hQ : IsProbabilityMeasure (μ.map (ar1Process φ ε 0)) :=
    ⟨by rw [Measure.map_apply (measurable_ar1Process hmeas 0) .univ]; simp⟩
  have hU_le (s : Set ℝ) :
      TauCeti.Probability.uniformMeasure (-1) 1 s ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume s := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, smul_apply, smul_eq_mul,
      show (1 : ℝ) - (-1) = 2 by ring, ← ENNReal.ofReal_inv_of_pos zero_lt_two, inv_eq_one_div]
    exact mul_le_mul le_rfl (Measure.restrict_le_self (μ := volume) (s := Set.Ioc (-1) 1) s)
      (by positivity) (by positivity)
  refine abs_cdf_sub_le_of_le_smul_volume _ (Measure.le_iff.mpr fun s hs ↦ ?_) x y
  rw [Measure.map_congr hae_rec,
    show (fun ω ↦ Y ω + ε 0 ω) = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (fun ω ↦ (Y ω, ε 0 ω)) from rfl,
    ← Measure.map_map measurable_add (hY_meas.prodMk (hmeas 0)),
    hindYZ.map_prod_eq_prod_map_map hY_meas.aemeasurable (hmeas 0).aemeasurable, hmap 0,
    Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs),
    smul_apply, smul_eq_mul]
  have _hμY : IsProbabilityMeasure (μ.map Y) := ⟨by rw [Measure.map_apply hY_meas .univ]; simp⟩
  refine (lintegral_mono fun u ↦ hU_le _).trans_eq ?_
  have hpre (u : ℝ) : Prod.mk u ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) =
      (fun z : ℝ ↦ u + z) ⁻¹' s := rfl
  simp_rw [hpre, measure_preimage_add]; rw [lintegral_const, measure_univ, mul_one]

/-- When $|\varphi| \le 1 / 3$ and the innovations $\varepsilon_t$ are i.i.d.
$\mathrm{Uniform}[-1, 1]$, `cdf (μ.map (ar1Process φ ε 0))` equals $(x + 1) / 2$ on
$[-1 / 2, 1 / 2]$. -/
theorem cdf_ar1Process_uniform_eq_on_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : ℝ} (hφ : |φ| ≤ 1 / 3)
    {ε : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, Measurable (ε t)) (hindep : iIndepFun ε μ)
    (hmap : ∀ t : ℤ, μ.map (ε t) = TauCeti.Probability.uniformMeasure (-1) 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    cdf (μ.map (ar1Process φ ε 0)) x = (x + 1) / 2 := by
  have hφ_lt : |φ| < 1 := by linarith
  obtain ⟨hident, hmean0, hmem0, hae_abs⟩ := uniform_ar1_basics hmeas hmap
  let Y : Ω → ℝ := fun ω ↦ φ * ar1Process φ ε (-1) ω
  have hY_meas : Measurable Y := measurable_const.mul (measurable_ar1Process hmeas (-1))
  have hindYZ : IndepFun Y (ε 0) μ := (indepFun_ar1Process_neg_one_innovation φ hmeas hindep).comp
    (measurable_const.mul measurable_id) measurable_id
  have hae_rec : ar1Process φ ε 0 =ᵐ[μ] fun ω ↦ Y ω + ε 0 ω := by
    simpa only [zero_sub] using ar1Process_ae_eq_mul_add hφ_lt hindep hident hmean0 hmem0 0
  have hae_Y_le : ∀ᵐ ω ∂μ, |Y ω| ≤ 1 / 2 := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ hae_abs (-1 - (k : ℤ))] with ω hω
    have hsumm_geo : Summable (fun k : ℕ ↦ |φ| ^ k) :=
      summable_geometric_of_lt_one (abs_nonneg φ) hφ_lt
    have hterm_le (k : ℕ) : ‖φ ^ k * ε (-1 - (k : ℤ)) ω‖ ≤ |φ| ^ k := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact (mul_le_mul_of_nonneg_left (hω k) (pow_nonneg (abs_nonneg φ) k)).trans_eq (mul_one _)
    have hsumm_f := hsumm_geo.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    have hX_le : |ar1Process φ ε (-1) ω| ≤ (1 - |φ|)⁻¹ := by
      rw [ar1Process_apply, ← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hsumm_f).trans
        ((Summable.tsum_le_tsum hterm_le hsumm_f hsumm_geo).trans_eq
          (tsum_geometric_of_lt_one (abs_nonneg φ) hφ_lt))
    dsimp only [Y]; rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hX_le (abs_nonneg φ)).trans
      (by rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith)
  have hY_mean : ∫ ω, Y ω ∂μ = 0 := by
    have hwn : IsWhiteNoise ε (Var[ε 0; μ]) μ :=
      ⟨fun t ↦ (hident t).memLp_iff.mpr hmem0, fun t ↦ (hident t).integral_eq.trans hmean0,
       fun t ↦ (hident t).variance_eq,
       fun t s hts ↦ (hindep.indepFun hts).covariance_eq_zero
         ((hident t).memLp_iff.mpr hmem0) ((hident s).memLp_iff.mpr hmem0)⟩
    have hsumm : Summable (fun k : ℕ ↦ |φ ^ k|) := by
      simpa only [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) hφ_lt
    dsimp only [Y]; rw [integral_const_mul, ar1Process_eq_causalLinearProcess,
      hwn.integral_causalLinearProcess_eq_zero hsumm (-1), mul_zero]
  let μY : Measure ℝ := μ.map Y; let U₁ : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have _hμY : IsProbabilityMeasure μY := ⟨by rw [Measure.map_apply hY_meas .univ]; simp⟩
  have _hU₁ : IsProbabilityMeasure U₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hae_μY : ∀ᵐ y ∂μY, |y| ≤ 1 / 2 := (ae_map_iff hY_meas.aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)).mpr hae_Y_le
  have hμY_id_int : Integrable (fun y : ℝ ↦ y) μY :=
    (integrable_const (1 / 2 : ℝ)).mono' measurable_id.aestronglyMeasurable
      (by filter_upwards [hae_μY] with y hy; rwa [Real.norm_eq_abs])
  have hμY_mean : ∫ y, y ∂μY = 0 :=
    (integral_map hY_meas.aemeasurable aestronglyMeasurable_id).trans hY_mean
  let g (p : ℝ × ℝ) : ℝ := (Set.Iic x).indicator (1 : ℝ → ℝ) (p.1 + p.2)
  have hg_meas : Measurable g := (measurable_const.indicator measurableSet_Iic).comp measurable_add
  have hg_int : Integrable g (μY.prod U₁) :=
    (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by by_cases hp : p.1 + p.2 ≤ x <;> simp [g, hp])
  have hcdf_int : cdf (μ.map (ar1Process φ ε 0)) x = ∫ p, g p ∂(μY.prod U₁) := by
    have hsum_m : Measurable (fun ω ↦ Y ω + ε 0 ω) := hY_meas.add (hmeas 0)
    rw [Measure.map_congr hae_rec]
    have _hsum : IsProbabilityMeasure (μ.map (fun ω ↦ Y ω + ε 0 ω)) :=
      ⟨by rw [Measure.map_apply hsum_m .univ]; simp⟩
    have hInd_m : Measurable ((Set.Iic x).indicator (1 : ℝ → ℝ)) :=
      measurable_const.indicator measurableSet_Iic
    rw [cdf_eq_real, ← integral_indicator_one (s := Set.Iic x) measurableSet_Iic,
      integral_map hsum_m.aemeasurable hInd_m.aestronglyMeasurable]
    have hprod := hindYZ.map_prod_eq_prod_map_map hY_meas.aemeasurable (hmeas 0).aemeasurable
    rw [hmap 0] at hprod; change ∫ ω, g (Y ω, ε 0 ω) ∂μ = ∫ p, g p ∂(μY.prod U₁)
    rw [← hprod, integral_map (hY_meas.prodMk (hmeas 0)).aemeasurable hg_meas.aestronglyMeasurable]
  have hinner_eq (y : ℝ) : ∫ z, g (y, z) ∂U₁ = cdf U₁ (x - y) := by
    have hpre : (fun z : ℝ ↦ g (y, z)) = (Set.Iic (x - y)).indicator (1 : ℝ → ℝ) := by
      ext z; dsimp only [g]; by_cases h : z ≤ x - y <;>
        [simp [Set.indicator, h, (by linarith : y + z ≤ x)];
         simp [Set.indicator, h, (by linarith : ¬ (y + z ≤ x))]]
    rw [hpre, integral_indicator_one measurableSet_Iic, ← cdf_eq_real]
  have hcdf_U₁_affine {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) : cdf U₁ u = (u + 1) / 2 := by
    rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num : (-1 : ℝ) < 1) u]
    split_ifs with h1 h2 <;> [rw [le_antisymm h1 hu1]; rw [le_antisymm hu2 h2]; skip] <;> ring
  rw [hcdf_int, integral_prod _ hg_int]
  have hae_slice : (fun y ↦ ∫ z, g (y, z) ∂U₁) =ᵐ[μY] fun y ↦ (x + 1) / 2 - (1 / 2) * y := by
    filter_upwards [hae_μY] with y hy; have hy' := abs_le.mp hy
    rw [hinner_eq, hcdf_U₁_affine (by linarith [hx.1, hy'.2]) (by linarith [hx.2, hy'.1])]; ring
  rw [integral_congr_ae hae_slice,
    integral_sub (integrable_const ((x + 1) / 2)) (hμY_id_int.const_mul (1 / 2)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hμY_mean]; ring

/-- Non-degenerate causal AR(1) $S$-mixing tightness witness on a `[Nontrivial]` probability
space: for $|\varphi| \le 1 / 3$, `ar1Process φ ε` driven by i.i.d. $\mathrm{Uniform}[-1, 1]$
innovations is strictly stationary, polynomially $S$-mixing with rate $m^{-8}$, has
$\frac{1}{2}$-Lipschitz marginal CDF equal to $(x + 1) / 2$ on $[-1 / 2, 1 / 2]$, and has
$\sqrt{n}$-tight empirical Kolmogorov distance. -/
theorem exists_nontrivial_sMixing_tightness_witness {φ : ℝ} (hφ : |φ| ≤ 1 / 3) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ε : ℤ → Ω → ℝ) (δ : ℕ → ℝ),
      IsIntStationary (ar1Process φ ε) μ ∧
        IsSMixingWith (ar1Process φ ε) μ (fun m : ℕ ↦ (m : ℝ) ^ (-8 : ℝ)) δ ∧
        (δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-8 : ℝ)) ∧
        (∀ x y : ℝ, |cdf (μ.map (ar1Process φ ε 0)) x - cdf (μ.map (ar1Process φ ε 0)) y| ≤
          (1 / 2 : ℝ) * |x - y| ^ (1 : ℝ)) ∧
        (∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), cdf (μ.map (ar1Process φ ε 0)) x = (x + 1) / 2) ∧
        (∀ ε_tol : ℝ, 0 < ε_tol → ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n →
          μ.real {ω | M ≤ √(n : ℝ) * kolmogorovCdfDist
            (tsEmpiricalCdf (ar1Process φ ε) n ω) (cdf (μ.map (ar1Process φ ε 0)))} < ε_tol) := by
  have hφ_lt : |φ| < 1 := by linarith
  let U₁ : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have _hU₁ : IsProbabilityMeasure U₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let μ : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ U₁)
  let ε : ℤ → (ℤ → ℝ) → ℝ := fun t ω ↦ ω t
  have hmeas : ∀ t : ℤ, Measurable (ε t) := fun t ↦ measurable_pi_apply t
  have hindep : iIndepFun ε μ := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ U₁)
  have hmap : ∀ t : ℤ, μ.map (ε t) = U₁ :=
    fun t ↦ (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ U₁) t).map_eq
  obtain ⟨hident, hmean0, hmem0, _⟩ := uniform_ar1_basics hmeas hmap
  have hstat : IsIntStationary (ar1Process φ ε) μ := isIntStationary_ar1Process hmeas hindep hident
  let δ : ℕ → ℝ := fun m ↦
    φ ^ (2 * (m + 1)) / ((m : ℝ) ^ (-8 : ℝ)) ^ 2 * (Var[ε 0; μ] / (1 - φ ^ 2))
  have hmix : IsSMixingWith (ar1Process φ ε) μ (fun m : ℕ ↦ (m : ℝ) ^ (-8 : ℝ)) δ :=
    isSMixingWith_ar1Process_rpow hφ_lt hmeas hindep hident hmean0 hmem0 (by norm_num)
  have hδ_bigO : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-8 : ℝ) :=
    isBigO_ar1_sMixingDelta_rpow hφ_lt 8 (Var[ε 0; μ] / (1 - φ ^ 2)) 8
  have hholder : ∀ x y : ℝ,
      |cdf (μ.map (ar1Process φ ε 0)) x - cdf (μ.map (ar1Process φ ε 0)) y| ≤
        (1 / 2 : ℝ) * |x - y| ^ (1 : ℝ) := fun x y ↦ by
    rw [Real.rpow_one]; exact abs_cdf_ar1Process_uniform_sub_le hφ_lt hmeas hindep hmap x y
  have htight : ∀ ε_tol : ℝ, 0 < ε_tol → ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n →
      μ.real {ω | M ≤ √(n : ℝ) * kolmogorovCdfDist
        (tsEmpiricalCdf (ar1Process φ ε) n ω) (cdf (μ.map (ar1Process φ ε 0)))} < ε_tol :=
    fun ε_tol hε_tol ↦ isTight_le_sqrt_mul_kolmogorovCdfDist_tsEmpiricalCdf
      (θ := 1) (c := 1 / 2) (A := 8) zero_lt_one (by norm_num) (by norm_num)
      hstat hholder (by simpa only [div_one] using hmix) hδ_bigO ε_tol hε_tol
  exact ⟨ℤ → ℝ, inferInstance, inferInstance, μ, inferInstance, ε, δ, hstat, hmix, hδ_bigO,
    hholder, fun x hx ↦ cdf_ar1Process_uniform_eq_on_Icc hφ hmeas hindep hmap hx, htight⟩

end CausalAR1MarginalAndWitness

end ProbabilityTheory
