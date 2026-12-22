module

public import PaperLib.Statistics.HighDimensional.MEstimator.SystemBeta

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Reduced 1D Convex Profile for High-Dimensional M-Estimator Systems

Defines the reduced one-dimensional profile
`mEstimatorProfile ρ F γ α = mEstimatorSaddle ρ F γ α (mEstimatorSaddleBeta ρ F γ α)`
for normalized convex `1`-Lipschitz losses `ρ` uniquely minimized at `0`, establishing:
1. A uniform positive lower bound `β_min ≤ mEstimatorSaddleBeta ρ F γ α` for small `α > 0`
   under nondegeneracy `0 < (F {w ≠ 0}).toReal`.
2. Convexity and continuous differentiability (`HasDerivAt`) of `mEstimatorProfile ρ F γ` on
   `(0, ∞)` with derivative equal to the partial derivative `∂_α Ψ(α, β*(α))`.
3. Existence of `α₀ > 0` with `mEstimatorProfile ρ F γ α₀ < 0` under the subdifferential-distance
   condition `∃ δ > 0, ∀ lam > 0, 1 - γ + δ ≤ 𝔼[subdiffDistSq ρ G W lam]`.

## Main declarations

* `ProbabilityTheory.mEstimatorProfile`, `ProbabilityTheory.mEstimatorProfile_def`.
* `ProbabilityTheory.exists_mEstimatorSaddleBeta_lower_bound`.
* `ProbabilityTheory.convexOn_mEstimatorProfile`,
  `ProbabilityTheory.hasDerivAt_mEstimatorProfile`.
* `ProbabilityTheory.exists_alpha_mEstimatorProfile_neg`.

## Formalization notes

None.

## References

* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Reduced one-dimensional convex profile
`g(α) = Ψ(α, β*(α)) = sup_{β > 0} mEstimatorSaddle ρ F γ α β`. -/
def mEstimatorProfile (ρ : ℝ → ℝ) (F : Measure ℝ) (γ α : ℝ) : ℝ :=
  mEstimatorSaddle ρ F γ α (mEstimatorSaddleBeta ρ F γ α)

/-- Definitional unfolding of `mEstimatorProfile`. -/
theorem mEstimatorProfile_def (ρ : ℝ → ℝ) (F : Measure ℝ) (γ α : ℝ) :
    mEstimatorProfile ρ F γ α = mEstimatorSaddle ρ F γ α (mEstimatorSaddleBeta ρ F γ α) := by rfl

/-- Uniform positive lower bound on `mEstimatorSaddleBeta ρ F γ α` for small `α > 0` whenever
`0 < (F {w : ℝ | w ≠ 0}).toReal`. -/
theorem exists_mEstimatorSaddleBeta_lower_bound {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith 1 ρ) (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hW : 0 < (F {w : ℝ | w ≠ 0}).toReal)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ α₁ > (0 : ℝ), ∃ β_min > (0 : ℝ),
      ∀ α : ℝ, 0 < α → α ≤ α₁ → β_min ≤ mEstimatorSaddleBeta ρ F γ α := by
  have hunion : {w : ℝ | w ≠ 0} = ⋃ n : ℕ, {w : ℝ | 2 / (n + 1 : ℝ) ≤ |w|} := by
    ext w; simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hw
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / |w|)
      refine ⟨n, ?_⟩
      have hpos : 0 < |w| := abs_pos.2 hw
      rw [div_le_iff₀ (by positivity)]
      have h1 : 2 < |w| * (n : ℝ) := (div_lt_iff₀ hpos).1 hn |>.trans_eq (mul_comm _ _)
      linarith
    · rintro ⟨n, hn⟩ hw
      rw [hw, abs_zero] at hn
      linarith [show (0 : ℝ) < 2 / (n + 1 : ℝ) by positivity]
  have hex_n : ∃ n : ℕ, 0 < (F {w : ℝ | 2 / (n + 1 : ℝ) ≤ |w|}).toReal := by
    by_contra hall; push Not at hall
    have hzero : ∀ n : ℕ, F {w : ℝ | 2 / (n + 1 : ℝ) ≤ |w|} = 0 := fun n ↦
      (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm (hall n) ENNReal.toReal_nonneg) |>.resolve_right
        (measure_ne_top F _)
    have hF0 : F {w : ℝ | w ≠ 0} = 0 := by
      rw [hunion]; exact measure_iUnion_null hzero
    rw [hF0, ENNReal.toReal_zero] at hW; exact lt_irrefl 0 hW
  obtain ⟨n₀, hq₀⟩ := hex_n
  set ε := 1 / (n₀ + 1 : ℝ)
  have hε : 0 < ε := by positivity
  set q₀ := (F {w : ℝ | 2 * ε ≤ |w|}).toReal
  have hq₀' : 0 < q₀ := by
    have heq : 2 * ε = 2 / (n₀ + 1 : ℝ) := by dsimp only [ε]; ring
    simpa only [q₀, heq] using hq₀
  set c_ε := min (derivWithin ρ (Ioi (ε / 2)) (ε / 2)) (-derivWithin ρ (Iio (-(ε / 2))) (-(ε / 2)))
  have hc_ε : 0 < c_ε := by
    have h1 : 0 < derivWithin ρ (Ioi (ε / 2)) (ε / 2) := by
      have hsl := hconv.slope_le_leftDeriv_of_mem_interior (mem_univ 0)
        (by simp : ε / 2 ∈ interior univ) (half_pos hε)
      have hlr := hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp : ε / 2 ∈ interior univ)
      rw [slope_def_field, sub_zero] at hsl
      exact (div_pos (sub_pos.2 (hmin (ε / 2) (half_pos hε).ne')) (half_pos hε)).trans_le
        (hsl.trans hlr)
    have h2 : derivWithin ρ (Iio (-(ε / 2))) (-(ε / 2)) < 0 := by
      have hsl := hconv.rightDeriv_le_slope_of_mem_interior
        (by simp : -(ε / 2) ∈ interior univ) (mem_univ 0) (by linarith)
      have hlr := hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp : -(ε / 2) ∈ interior univ)
      rw [slope_def_field, zero_sub, neg_neg] at hsl
      exact (hlr.trans hsl).trans_lt (div_neg_of_neg_of_pos
        (sub_neg.2 (hmin (-(ε / 2)) (neg_ne_zero.2 (half_pos hε).ne'))) (half_pos hε))
    exact lt_min h1 (neg_pos.2 h2)
  have hres_lb : ∀ {x κ : ℝ}, 0 < κ → ε ≤ |x| →
      min (ε / 2) (κ * c_ε) ≤ |x - scalarProx (fun u ↦ κ * ρ u) x| := by
    intro x κ hκ hx
    set p := scalarProx (fun u ↦ κ * ρ u) x
    have hsub : (x - p) / κ ∈ {s : ℝ | ∀ v : ℝ, ρ v ≥ ρ p + s * (v - p)} := fun v ↦ by
      have hsub0 := sub_scalarProx_mem_subdifferential (hconv.smul hκ.le) x v
      simp only [smul_eq_mul] at hsub0
      have h0 := div_le_div_of_nonneg_right hsub0 hκ.le
      have ha : (κ * ρ p + (x - p) * (v - p)) / κ = ρ p + (x - p) / κ * (v - p) := by
        field_simp [hκ.ne']
      have hb : κ * ρ v / κ = ρ v := mul_div_cancel_left₀ _ hκ.ne'
      linarith
    rw [scalar_subdifferential_eq_Icc hconv p] at hsub
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx
      rcases le_or_gt p (ε / 2) with hp | hp
      · exact (min_le_left _ _).trans ((by linarith : ε / 2 ≤ x - p).trans (le_abs_self _))
      · have hsl : derivWithin ρ (Ioi (ε / 2)) (ε / 2) ≤ derivWithin ρ (Iio p) p :=
          (hconv.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ p) hp).trans
            (hconv.slope_le_leftDeriv_of_mem_interior (mem_univ (ε / 2)) (by simp) hp)
        have hge : c_ε ≤ (x - p) / κ := (min_le_left _ _).trans (hsl.trans hsub.1)
        have hge' : κ * c_ε ≤ x - p := by
          have := mul_le_mul_of_nonneg_left hge hκ.le; rwa [mul_div_cancel₀ _ hκ.ne'] at this
        exact (min_le_right _ _).trans (hge'.trans (le_abs_self _))
    · rw [abs_of_neg hx0] at hx
      rcases le_or_gt (-(ε / 2)) p with hp | hp
      · exact (min_le_left _ _).trans
          ((by linarith : ε / 2 ≤ -(x - p)).trans (neg_le_abs _))
      · have hsl : derivWithin ρ (Ioi p) p ≤ derivWithin ρ (Iio (-(ε / 2))) (-(ε / 2)) :=
          (hconv.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ (-(ε / 2))) hp).trans
            (hconv.slope_le_leftDeriv_of_mem_interior (mem_univ p) (by simp) hp)
        have hmin_r : c_ε ≤ -derivWithin ρ (Iio (-(ε / 2))) (-(ε / 2)) := min_le_right _ _
        have hle : (x - p) / κ ≤ -c_ε := hsub.2.trans (hsl.trans (by linarith))
        have hle' : κ * c_ε ≤ -(x - p) := by
          have := mul_le_mul_of_nonneg_left hle hκ.le; rw [mul_div_cancel₀ _ hκ.ne'] at this
          linarith
        exact (min_le_right _ _).trans (hle'.trans (neg_le_abs _))
  obtain ⟨Mz, hMz_pos, hMz_tail⟩ := nonempty_absQuantile_set (gaussianReal 0 1)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hMz_prob : (1 / 2 : ℝ) ≤ (gaussianReal 0 1).real {z : ℝ | |z| ≤ Mz} := by
    have h1 : {z : ℝ | |z| ≤ Mz}ᶜ ⊆ {z : ℝ | Mz ≤ |z|} := fun z hz ↦ by
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hz ⊢; exact hz.le
    have h2 : (gaussianReal 0 1).real {z : ℝ | |z| ≤ Mz}ᶜ ≤ 1 / 2 :=
      (measureReal_mono h1 (measure_ne_top _ _)).trans hMz_tail
    linarith [probReal_add_probReal_compl (μ := gaussianReal 0 1) (s := {z : ℝ | |z| ≤ Mz})
      (isClosed_le continuous_abs continuous_const).measurableSet]
  set α₁ := min (ε / Mz) (ε * √(q₀ / (2 * γ)) / 4)
  set β_min := c_ε * √(q₀ / (2 * γ))
  refine ⟨α₁, by positivity, β_min, by positivity, fun α hα hα_le ↦ ?_⟩
  obtain ⟨hβ_pos, -, hβ_eq, -, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hα
  set β := mEstimatorSaddleBeta ρ F γ α
  set κ := α / β
  have hκ_pos : 0 < κ := div_pos hα hβ_pos
  let E : Set (ℝ × ℝ) := {z : ℝ | |z| ≤ Mz} ×ˢ {w : ℝ | 2 * ε ≤ |w|}
  have hE_meas : MeasurableSet E :=
    (isClosed_le continuous_abs continuous_const).measurableSet.prod
      (isClosed_le continuous_const continuous_abs).measurableSet
  have hE_prob : q₀ / 2 ≤ ((gaussianReal 0 1).prod F).real E := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    have h1 : (1 / 2 : ℝ) ≤ ((gaussianReal 0 1) {z : ℝ | |z| ≤ Mz}).toReal := hMz_prob
    nlinarith
  have hmin_le : ((min (ε / 2) (κ * c_ε)) ^ 2) * (q₀ / 2) ≤ α ^ 2 * γ := by
    rw [← hβ_eq, mEstimatorResSqInt_def]
    have hi := integrable_sq_sub_scalarProx zero_le_one hκ_pos.le hconv hLip F α
    have hmono := integral_mono ((integrable_const ((min (ε / 2) (κ * c_ε)) ^ 2)).indicator hE_meas)
      hi fun p ↦ by
        by_cases hp : p ∈ E
        · rw [indicator_of_mem hp]
          have hαz : |α * p.1| ≤ ε := by
            rw [abs_mul, abs_of_pos hα]
            have h1 : α ≤ ε / Mz := hα_le.trans (min_le_left _ _)
            calc α * |p.1| ≤ (ε / Mz) * Mz := mul_le_mul h1 hp.1 (abs_nonneg _) (by positivity)
              _ = ε := div_mul_cancel₀ ε hMz_pos.ne'
          have hax : ε ≤ |α * p.1 + p.2| := by
            have h2 : 2 * ε ≤ |p.2| := hp.2
            have htri : |p.2| ≤ |α * p.1 + p.2| + |α * p.1| := by
              calc |p.2| = |(α * p.1 + p.2) - α * p.1| := by ring_nf
                _ ≤ |α * p.1 + p.2| + |α * p.1| := abs_sub _ _
            linarith
          rw [← sq_abs (_ - _)]
          exact pow_le_pow_left₀ (by positivity) (hres_lb hκ_pos hax) 2
        · rw [indicator_of_notMem hp]; exact sq_nonneg _
    rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm] at hmono
    exact (mul_le_mul_of_nonneg_left hE_prob (sq_nonneg _)).trans hmono
  have hcase : κ * c_ε ≤ ε / 2 := by
    by_contra hgt; push Not at hgt
    rw [min_eq_left hgt.le] at hmin_le
    have hα_bd : α ≤ ε * √(q₀ / (2 * γ)) / 4 := hα_le.trans (min_le_right _ _)
    have hsq : α ^ 2 ≤ ε ^ 2 * (q₀ / (2 * γ)) / 16 := by
      have := pow_le_pow_left₀ hα.le hα_bd 2
      rwa [div_pow, mul_pow, Real.sq_sqrt (by positivity),
        show (4 : ℝ) ^ 2 = 16 by norm_num] at this
    have hmul : α ^ 2 * γ ≤ ε ^ 2 * q₀ / 32 := by
      have := mul_le_mul_of_nonneg_right hsq hγ0.le
      have halg : ε ^ 2 * (q₀ / (2 * γ)) / 16 * γ = ε ^ 2 * q₀ / 32 := by
        field_simp [hγ0.ne']; ring
      linarith
    have hleft : (ε / 2) ^ 2 * (q₀ / 2) = ε ^ 2 * q₀ / 8 := by ring
    nlinarith [mul_pos (sq_pos_of_pos hε) hq₀']
  rw [min_eq_right hcase] at hmin_le
  have hβ_sq : β_min ^ 2 ≤ β ^ 2 := by
    have h1 : (α / β * c_ε) ^ 2 * (q₀ / 2) ≤ α ^ 2 * γ := hmin_le
    have h2 : β_min ^ 2 = c_ε ^ 2 * (q₀ / (2 * γ)) := by
      dsimp only [β_min]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [h2]
    have h3 : (α / β * c_ε) ^ 2 * (q₀ / 2) = α ^ 2 * (c_ε ^ 2 * (q₀ / 2)) / β ^ 2 := by ring
    rw [h3, div_le_iff₀ (sq_pos_of_pos hβ_pos)] at h1
    have h4 : c_ε ^ 2 * (q₀ / 2) ≤ γ * β ^ 2 := by
      have h1' : α ^ 2 * (c_ε ^ 2 * (q₀ / 2)) ≤ α ^ 2 * (γ * β ^ 2) := by linarith
      exact le_of_mul_le_mul_left h1' (sq_pos_of_pos hα)
    have h5 := div_le_div_of_nonneg_right h4 hγ0.le
    have ha : c_ε ^ 2 * (q₀ / 2) / γ = c_ε ^ 2 * (q₀ / (2 * γ)) := by field_simp [hγ0.ne']
    have hb : γ * β ^ 2 / γ = β ^ 2 := mul_div_cancel_left₀ _ hγ0.ne'
    linarith
  exact le_of_sq_le_sq hβ_sq hβ_pos.le

/-- Convexity of `mEstimatorProfile ρ F γ` on `(0, ∞)`. -/
theorem convexOn_mEstimatorProfile {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith 1 ρ) (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (F : Measure ℝ) [IsProbabilityMeasure F] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ConvexOn ℝ (Ioi 0) (mEstimatorProfile ρ F γ) := by
  refine ⟨convex_Ioi 0, fun α₁ hα₁ α₂ hα₂ a b ha hb hab ↦ ?_⟩
  have hα₁' : 0 < α₁ := hα₁
  have hα₂' : 0 < α₂ := hα₂
  have hα : 0 < a * α₁ + b * α₂ := by
    rcases eq_or_lt_of_le hb with rfl | hb'
    · have ha1 : a = 1 := by linarith
      simpa [ha1] using hα₁'
    · nlinarith
  obtain ⟨hβ_pos, -, -, -, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hα
  obtain ⟨-, -, -, -, hmax₁⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hα₁'
  obtain ⟨-, -, -, -, hmax₂⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hα₂'
  set β := mEstimatorSaddleBeta ρ F γ (a * α₁ + b * α₂)
  have hc := (convexOn_mEstimatorSaddle_alpha (γ := γ) zero_le_one hβ_pos hconv hLip F).2
    hα₁ hα₂ ha hb hab
  simp only [mEstimatorProfile_def, smul_eq_mul] at hc ⊢
  nlinarith [hmax₁ β hβ_pos, hmax₂ β hβ_pos]

/-- Envelope theorem (`HasDerivAt`) for `mEstimatorProfile ρ F γ` on `(0, ∞)`. -/
theorem hasDerivAt_mEstimatorProfile {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith 1 ρ) (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (F : Measure ℝ) [IsProbabilityMeasure F] {γ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hα : 0 < α) :
    HasDerivAt (mEstimatorProfile ρ F γ)
      (deriv (fun α' ↦ mEstimatorSaddle ρ F γ α' (mEstimatorSaddleBeta ρ F γ α)) α) α := by
  let D : ℝ → ℝ := fun α' ↦
    deriv (fun u ↦ mEstimatorSaddle ρ F γ u (mEstimatorSaddleBeta ρ F γ α')) α'
  have hD_eq : ∀ α' > (0 : ℝ), D α' =
      (mEstimatorSaddleBeta ρ F γ α' / α') * (∫ p : ℝ × ℝ,
          ((α' * p.1 + p.2) - scalarProx (fun u ↦ (α' / mEstimatorSaddleBeta ρ F γ α') * ρ u)
            (α' * p.1 + p.2)) * p.1 ∂((gaussianReal 0 1).prod F)) -
      mEstimatorSaddleBeta ρ F γ α' * γ := by
    intro α' hα'
    obtain ⟨hβ_pos, -, hβ_eq, -, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hα'
    dsimp only [D]
    rw [(hasDerivAt_mEstimatorSaddle_alpha zero_le_one hα' hβ_pos hconv hLip F).deriv]
    rw [← mEstimatorResSqInt_def, hβ_eq]; field_simp [hα'.ne']; ring
  have hD_cont : ContinuousAt D α := by
    have hcont_β : ContinuousAt (mEstimatorSaddleBeta ρ F γ) α :=
      (continuousOn_mEstimatorSaddleBeta hconv hLip hmin F hγ0 hγ1).continuousAt (Ioi_mem_nhds hα)
    obtain ⟨hβ_pos, -, -, -, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hα
    let I₁ : ℝ → ℝ := fun α' ↦ ∫ p : ℝ × ℝ,
      ((α' * p.1 + p.2) - scalarProx (fun u ↦ (α' / mEstimatorSaddleBeta ρ F γ α') * ρ u)
        (α' * p.1 + p.2)) * p.1 ∂((gaussianReal 0 1).prod F)
    have hI₁_cont : ContinuousAt I₁ α := by
      have hnbd : {α' : ℝ | α / 2 < α' ∧ α' < 2 * α ∧
          mEstimatorSaddleBeta ρ F γ α / 2 < mEstimatorSaddleBeta ρ F γ α'} ∈ 𝓝 α :=
        Filter.inter_mem (Ioi_mem_nhds (half_lt_self hα))
          (Filter.inter_mem (Iio_mem_nhds (by linarith))
            (hcont_β.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hβ_pos))))
      refine continuousAt_of_dominated
        (bound := fun p : ℝ × ℝ ↦ (2 * α / (mEstimatorSaddleBeta ρ F γ α / 2)) * |p.1|) ?_ ?_
        (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).comp_fst F).const_mul _) ?_
      · filter_upwards [hnbd] with α' ⟨h1, _, h3⟩
        have hκ' : 0 < α' / mEstimatorSaddleBeta ρ F γ α' := div_pos (by linarith) (by linarith)
        exact (((lipschitzWith_id_sub_scalarProx
          (by simpa [smul_eq_mul] using hconv.smul hκ'.le)).continuous.comp
          ((continuous_const.mul continuous_fst).add continuous_snd)).mul
          continuous_fst).aestronglyMeasurable
      · filter_upwards [hnbd] with α' ⟨h1, h2, h3⟩
        have hκ' : 0 < α' / mEstimatorSaddleBeta ρ F γ α' := div_pos (by linarith) (by linarith)
        refine ae_of_all _ fun p ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hr := abs_sub_scalarProx_mul_le hκ'.le zero_le_one hconv hLip (α' * p.1 + p.2)
        rw [mul_one] at hr
        have hκ_le : α' / mEstimatorSaddleBeta ρ F γ α' ≤
            2 * α / (mEstimatorSaddleBeta ρ F γ α / 2) :=
          div_le_div₀ (by positivity) h2.le (half_pos hβ_pos) h3.le
        exact mul_le_mul_of_nonneg_right (hr.trans hκ_le) (abs_nonneg p.1)
      · refine ae_of_all _ fun p ↦ ?_
        have hcont_κ : ContinuousAt (fun α' ↦ α' / mEstimatorSaddleBeta ρ F γ α') α :=
          continuousAt_id.div hcont_β hβ_pos.ne'
        have hcont_r : ContinuousAt (fun α' ↦
            (α' * p.1 + p.2) - scalarProx (fun u ↦ (α' / mEstimatorSaddleBeta ρ F γ α') * ρ u)
              (α' * p.1 + p.2)) α := by
          rw [Metric.continuousAt_iff]
          intro ε hε
          have hev_pos := hcont_κ.eventually (Ioi_mem_nhds (div_pos hα hβ_pos))
          obtain ⟨δ₁, hδ₁, hκ_ball⟩ := Metric.continuousAt_iff.1 hcont_κ (ε / 2) (half_pos hε)
          obtain ⟨δ₂, hδ₂, hpos_ball⟩ := Metric.mem_nhds_iff.1 hev_pos
          refine ⟨min (min δ₁ δ₂) (ε / (2 * (|p.1| + 1))), by positivity, fun α' hα' ↦ ?_⟩
          have h1 : dist α' α < δ₁ := hα'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          have h2 : dist α' α < δ₂ := hα'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
          have h3 : dist α' α < ε / (2 * (|p.1| + 1)) := hα'.trans_le (min_le_right _ _)
          have hκ'_pos : 0 < α' / mEstimatorSaddleBeta ρ F γ α' := hpos_ball h2
          have hκ_dist : |α' / mEstimatorSaddleBeta ρ F γ α' -
              α / mEstimatorSaddleBeta ρ F γ α| < ε / 2 := by
            simpa [Real.dist_eq] using hκ_ball h1
          rw [Real.dist_eq] at h3 ⊢
          have ha : |((α' * p.1 + p.2) -
                scalarProx (fun u ↦ (α' / mEstimatorSaddleBeta ρ F γ α') * ρ u)
                  (α' * p.1 + p.2)) -
              ((α * p.1 + p.2) -
                scalarProx (fun u ↦ (α' / mEstimatorSaddleBeta ρ F γ α') * ρ u)
                  (α * p.1 + p.2))| ≤ |α' - α| * |p.1| := by
            have h0 := (lipschitzWith_id_sub_scalarProx
              (by simpa [smul_eq_mul] using hconv.smul hκ'_pos.le)).dist_le_mul
              (α' * p.1 + p.2) (α * p.1 + p.2)
            simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h0
            rwa [show (α' * p.1 + p.2) - (α * p.1 + p.2) = (α' - α) * p.1 by ring, abs_mul] at h0
          have hb : |scalarProx (fun u ↦ (α / mEstimatorSaddleBeta ρ F γ α) * ρ u)
                (α * p.1 + p.2) -
              scalarProx (fun u ↦ (α' / mEstimatorSaddleBeta ρ F γ α') * ρ u)
                (α * p.1 + p.2)| ≤
              |α' / mEstimatorSaddleBeta ρ F γ α' - α / mEstimatorSaddleBeta ρ F γ α| := by
            have h0 := abs_scalarProx_sub_scalarProx_le zero_le_one (div_pos hα hβ_pos) hκ'_pos
              hconv hLip (α * p.1 + p.2)
            rwa [mul_one, abs_sub_comm (α / mEstimatorSaddleBeta ρ F γ α)] at h0
          have ha_lt : |α' - α| * |p.1| < ε / 2 := by
            have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * (|p.1| + 1))).1 h3
            nlinarith [abs_nonneg (α' - α), abs_nonneg p.1]
          calc _ = |(((α' * p.1 + p.2) -
                  scalarProx (fun u ↦ (α' / mEstimatorSaddleBeta ρ F γ α') * ρ u)
                    (α' * p.1 + p.2)) -
                ((α * p.1 + p.2) -
                  scalarProx (fun u ↦ (α' / mEstimatorSaddleBeta ρ F γ α') * ρ u)
                    (α * p.1 + p.2))) +
                (scalarProx (fun u ↦ (α / mEstimatorSaddleBeta ρ F γ α) * ρ u) (α * p.1 + p.2) -
                scalarProx (fun u ↦ (α' / mEstimatorSaddleBeta ρ F γ α') * ρ u)
                  (α * p.1 + p.2))| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
            _ ≤ |α' - α| * |p.1| +
                |α' / mEstimatorSaddleBeta ρ F γ α' - α / mEstimatorSaddleBeta ρ F γ α| :=
              add_le_add ha hb
            _ < ε / 2 + ε / 2 := add_lt_add ha_lt hκ_dist
            _ = ε := add_halves ε
        exact hcont_r.mul continuousAt_const
    have hcont_rhs : ContinuousAt (fun α' ↦
        (mEstimatorSaddleBeta ρ F γ α' / α') * I₁ α' - mEstimatorSaddleBeta ρ F γ α' * γ) α :=
      ((hcont_β.div continuousAt_id hα.ne').mul hI₁_cont).sub (hcont_β.mul continuousAt_const)
    exact hcont_rhs.congr
      (Filter.eventually_of_mem (Ioi_mem_nhds hα) fun α' hα' ↦ (hD_eq α' hα').symm)
  have hsubgrad : ∀ α₁ > (0 : ℝ), ∀ α₂ > (0 : ℝ),
      mEstimatorProfile ρ F γ α₁ + D α₁ * (α₂ - α₁) ≤ mEstimatorProfile ρ F γ α₂ := by
    intro α₁ hα₁ α₂ hα₂
    obtain ⟨hβ₁, -, -, -, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hα₁
    obtain ⟨-, -, -, -, hmax₂⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hα₂
    have hcv := convexOn_mEstimatorSaddle_alpha (γ := γ) zero_le_one hβ₁ hconv hLip F
    have hd := hasDerivAt_mEstimatorSaddle_alpha (γ := γ) zero_le_one hα₁ hβ₁ hconv hLip F
    have htan : mEstimatorSaddle ρ F γ α₁ (mEstimatorSaddleBeta ρ F γ α₁) + D α₁ * (α₂ - α₁) ≤
        mEstimatorSaddle ρ F γ α₂ (mEstimatorSaddleBeta ρ F γ α₁) := by
      rcases lt_trichotomy α₂ α₁ with hlt | rfl | hgt
      · have hd' : HasDerivAt (fun α' ↦ mEstimatorSaddle ρ F γ α' (mEstimatorSaddleBeta ρ F γ α₁))
            (D α₁) α₁ := by
          change HasDerivAt _ (deriv _ α₁) α₁
          rw [hd.deriv]; exact hd
        have hsl := hcv.slope_le_of_hasDerivAt hα₂ hα₁ hlt hd'
        rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at hsl
        linarith
      · simp
      · have hsl := hcv.deriv_le_slope hα₁ hα₂ hgt hd.differentiableAt
        rw [slope_def_field, le_div_iff₀ (sub_pos.2 hgt)] at hsl
        dsimp only [D]; linarith
    exact htan.trans (hmax₂ (mEstimatorSaddleBeta ρ F γ α₁) hβ₁)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have htend_D : Tendsto (fun t : ℝ ↦ D (α + t)) (𝓝[≠] 0) (𝓝 (D α)) := by
    have h1 : ContinuousAt (fun t : ℝ ↦ D (α + t)) 0 :=
      (by simpa only [add_zero] using hD_cont : ContinuousAt D (α + 0)).comp
        (continuous_const.add continuous_id).continuousAt
    simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun t ↦ min (D α) (D (α + t))) (h := fun t ↦ max (D α) (D (α + t)))
    (by have h := (tendsto_const_nhds (x := D α)).min htend_D; rwa [min_self] at h)
    (by have h := (tendsto_const_nhds (x := D α)).max htend_D; rwa [max_self] at h) ?_ ?_
  all_goals
    have hmem : Ioo (-(α / 2)) (α / 2) \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
      sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds (by linarith) (by linarith)) {0}
    filter_upwards [hmem] with t ht
    have ht_ne : t ≠ 0 := ht.2
    have hat : 0 < α + t := by linarith [ht.1.1]
    have h1 := hsubgrad α hα (α + t) hat
    have h2 := hsubgrad (α + t) hat α hα
    simp only [add_sub_cancel_left, sub_add_cancel_left, mul_neg] at h1 h2
    simp only [smul_eq_mul]
    rcases lt_or_gt_of_ne ht_ne with hneg | hpos
    · have ha : D (α + t) ≤
          t⁻¹ * (mEstimatorProfile ρ F γ (α + t) - mEstimatorProfile ρ F γ α) := by
        have := mul_le_mul_of_nonpos_left (by linarith :
          mEstimatorProfile ρ F γ (α + t) - mEstimatorProfile ρ F γ α ≤ t * D (α + t))
          (inv_neg_iff.2 hneg).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at this
      have hb : t⁻¹ * (mEstimatorProfile ρ F γ (α + t) - mEstimatorProfile ρ F γ α) ≤ D α := by
        have := mul_le_mul_of_nonpos_left (by linarith :
          t * D α ≤ mEstimatorProfile ρ F γ (α + t) - mEstimatorProfile ρ F γ α)
          (inv_neg_iff.2 hneg).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at this
      first | exact (min_le_right _ _).trans ha | exact hb.trans (le_max_left _ _)
    · have ha : D α ≤ t⁻¹ * (mEstimatorProfile ρ F γ (α + t) - mEstimatorProfile ρ F γ α) := by
        have := mul_le_mul_of_nonneg_left (by linarith :
          t * D α ≤ mEstimatorProfile ρ F γ (α + t) - mEstimatorProfile ρ F γ α)
          (inv_pos.2 hpos).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at this
      have hb : t⁻¹ * (mEstimatorProfile ρ F γ (α + t) - mEstimatorProfile ρ F γ α) ≤
          D (α + t) := by
        have := mul_le_mul_of_nonneg_left (by linarith :
          mEstimatorProfile ρ F γ (α + t) - mEstimatorProfile ρ F γ α ≤ t * D (α + t))
          (inv_pos.2 hpos).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at this
      first | exact (min_le_left _ _).trans ha | exact hb.trans (le_max_right _ _)

/-- Existence of `α₀ > 0` with `mEstimatorProfile ρ F γ α₀ < 0` under the nondegeneracy and
subdifferential-distance hypotheses. -/
theorem exists_alpha_mEstimatorProfile_neg {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith 1 ρ) (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hW : 0 < (F {w : ℝ | w ≠ 0}).toReal)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdom : ∃ δ > (0 : ℝ), ∀ lam > (0 : ℝ),
      1 - γ + δ ≤ ∫ p : ℝ × ℝ, subdiffDistSq ρ p.1 p.2 lam ∂((gaussianReal 0 1).prod F)) :
    ∃ α₀ > (0 : ℝ), mEstimatorProfile ρ F γ α₀ < 0 := by
  obtain ⟨δ, hδ, hdom_apply⟩ := hdom
  obtain ⟨α₁, hα₁, β_min, hβ_min, hβ_lb⟩ :=
    exists_mEstimatorSaddleBeta_lower_bound hconv hLip hmin F hW hγ0 hγ1
  let α_seq : ℕ → ℝ := fun k ↦ α₁ / (k + 1 : ℝ)
  let β_seq : ℕ → ℝ := fun k ↦ mEstimatorSaddleBeta ρ F γ (α_seq k)
  have hβ_mem : ∀ k : ℕ, β_seq k ∈ Icc β_min (1 / √γ) := fun k ↦ by
    have hαk : 0 < α_seq k := by dsimp only [α_seq]; positivity
    have hαk_le : α_seq k ≤ α₁ := div_le_self hα₁.le (by linarith : (1 : ℝ) ≤ k + 1)
    obtain ⟨-, hhi, -, -, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hαk
    exact ⟨hβ_lb (α_seq k) hαk hαk_le, hhi⟩
  obtain ⟨β₀, hβ₀_mem, φ, hφ_mono, hβ_tend⟩ := isCompact_Icc.tendsto_subseq hβ_mem
  have hβ₀_pos : 0 < β₀ := hβ_min.trans_le hβ₀_mem.1
  have hα_tend : Tendsto (fun j ↦ α_seq (φ j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ α₁ / (k + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h1.comp hφ_mono.tendsto_atTop
  let sStar : ℝ × ℝ → ℝ := fun p ↦
    max (derivWithin ρ (Iio p.2) p.2) (min (derivWithin ρ (Ioi p.2) p.2) (β₀ * p.1))
  let uStar : ℝ × ℝ → ℝ := fun p ↦ p.1 - sStar p / β₀
  have hm_l : Measurable (fun w : ℝ ↦ derivWithin ρ (Iio w) w) :=
    Monotone.measurable fun x y hxy ↦ hconv.monotoneOn_leftDeriv (by simp) (by simp) hxy
  have hm_r : Measurable (fun w : ℝ ↦ derivWithin ρ (Ioi w) w) :=
    Monotone.measurable fun x y hxy ↦ hconv.monotoneOn_rightDeriv (by simp) (by simp) hxy
  have hm_s : Measurable sStar :=
    (hm_l.comp measurable_snd).max
      ((hm_r.comp measurable_snd).min (measurable_const.mul measurable_fst))
  have hm_u : Measurable uStar := measurable_fst.sub (hm_s.div_const β₀)
  have hs_mem : ∀ p : ℝ × ℝ,
      sStar p ∈ Icc (derivWithin ρ (Iio p.2) p.2) (derivWithin ρ (Ioi p.2) p.2) :=
    fun p ↦ ⟨le_max_left _ _, max_le (hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
      (min_le_left _ _)⟩
  have hs_abs : ∀ p : ℝ × ℝ, |sStar p| ≤ 1 := fun p ↦ by
    have hmem : sStar p ∈ {s : ℝ | ∀ u : ℝ, ρ u ≥ ρ p.2 + s * (u - p.2)} := by
      rw [scalar_subdifferential_eq_Icc hconv p.2]; exact hs_mem p
    exact abs_le_of_mem_scalar_subdifferential zero_le_one hLip hmem
  let μ := (gaussianReal 0 1).prod F
  let U : ℕ → ℝ × ℝ → ℝ := fun j p ↦
    (ρ (p.2 + α_seq (φ j) * uStar p) - ρ p.2) / α_seq (φ j) +
      (β_seq (φ j) / 2) * (uStar p - p.1) ^ 2
  let Ulim : ℝ × ℝ → ℝ := fun p ↦ (β₀ / 2) * (p.1 ^ 2 - subdiffDistSq ρ p.1 p.2 (1 / β₀))
  let bnd : ℝ × ℝ → ℝ := fun p ↦ |p.1| + 1 / β₀ + (1 / (2 * √γ)) * (1 / β₀) ^ 2
  have hbnd_int : Integrable bnd μ :=
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).comp_fst F).add (integrable_const _)
      |>.add (integrable_const _)
  have hU_meas : ∀ j : ℕ, AEStronglyMeasurable (U j) μ := fun j ↦ by
    have hρ_cont : Continuous ρ := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
    exact ((((hρ_cont.measurable.comp (measurable_snd.add (measurable_const.mul hm_u))).sub
      (hρ_cont.measurable.comp measurable_snd)).div_const _).add
      (measurable_const.mul ((hm_u.sub measurable_fst).pow_const 2))).aestronglyMeasurable
  have hU_bd : ∀ j : ℕ, ∀ᵐ p ∂μ, ‖U j p‖ ≤ bnd p := fun j ↦ ae_of_all _ fun p ↦ by
    dsimp only [U, bnd]
    have hαj : 0 < α_seq (φ j) := by dsimp only [α_seq]; positivity
    have h1 : |(ρ (p.2 + α_seq (φ j) * uStar p) - ρ p.2) / α_seq (φ j)| ≤ |p.1| + 1 / β₀ := by
      rw [abs_div, abs_of_pos hαj, div_le_iff₀ hαj]
      have hlip := hLip.dist_le_mul (p.2 + α_seq (φ j) * uStar p) p.2
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_cancel_left, abs_mul,
        abs_of_pos hαj] at hlip
      have hu : |uStar p| ≤ |p.1| + 1 / β₀ := by
        dsimp only [uStar]
        have hsb : |sStar p / β₀| ≤ 1 / β₀ := by
          rw [abs_div, abs_of_pos hβ₀_pos]
          exact div_le_div_of_nonneg_right (hs_abs p) hβ₀_pos.le
        exact (abs_sub _ _).trans (add_le_add le_rfl hsb)
      calc |ρ (p.2 + α_seq (φ j) * uStar p) - ρ p.2|
          ≤ α_seq (φ j) * |uStar p| := hlip
        _ ≤ α_seq (φ j) * (|p.1| + 1 / β₀) := mul_le_mul_of_nonneg_left hu hαj.le
        _ = (|p.1| + 1 / β₀) * α_seq (φ j) := mul_comm _ _
    have h2 : |(β_seq (φ j) / 2) * (uStar p - p.1) ^ 2| ≤ (1 / (2 * √γ)) * (1 / β₀) ^ 2 := by
      have hβj_pos : 0 < β_seq (φ j) := hβ_min.trans_le (hβ_mem (φ j)).1
      have hβj_le : β_seq (φ j) ≤ 1 / √γ := (hβ_mem (φ j)).2
      rw [abs_of_nonneg (by positivity)]
      have hup : (uStar p - p.1) ^ 2 ≤ (1 / β₀) ^ 2 := by
        rw [show uStar p - p.1 = -(sStar p / β₀) by dsimp only [uStar]; ring, neg_sq,
          ← sq_abs (sStar p / β₀), abs_div, abs_of_pos hβ₀_pos]
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (hs_abs p) hβ₀_pos.le) 2
      have hb2 : β_seq (φ j) / 2 ≤ 1 / (2 * √γ) := by
        have := div_le_div_of_nonneg_right hβj_le (by norm_num : (0 : ℝ) ≤ 2)
        rwa [show 1 / √γ / 2 = 1 / (2 * √γ) by ring] at this
      exact mul_le_mul hb2 hup (sq_nonneg _) (by positivity)
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hU_tend : Tendsto (fun j ↦ ∫ p, U j p ∂μ) atTop (𝓝 (∫ p, Ulim p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence bnd hU_meas hbnd_int hU_bd ?_
    refine ae_of_all _ fun p ↦ ?_
    have hterm1 : Tendsto (fun j ↦ (ρ (p.2 + α_seq (φ j) * uStar p) - ρ p.2) / α_seq (φ j))
        atTop (𝓝 (sStar p * uStar p)) := by
      rcases lt_trichotomy (uStar p) 0 with hneg | hzero | hpos
      · have hs_eq : sStar p = derivWithin ρ (Iio p.2) p.2 := by
          have hlt : β₀ * p.1 < sStar p := by
            have h1 : p.1 < sStar p / β₀ := by dsimp only [uStar] at hneg; linarith
            have := mul_lt_mul_of_pos_left h1 hβ₀_pos
            rwa [mul_div_cancel₀ _ hβ₀_pos.ne'] at this
          by_contra hne
          have heq : sStar p = min (derivWithin ρ (Ioi p.2) p.2) (β₀ * p.1) :=
            max_eq_right_of_lt (by
              by_contra hle; push Not at hle
              exact hne (max_eq_left hle))
          linarith [min_le_right (derivWithin ρ (Ioi p.2) p.2) (β₀ * p.1)]
        have hhd := (hconv.differentiableWithinAt_Iio_of_mem_interior
          (by simp : p.2 ∈ interior univ)).hasDerivWithinAt
        have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hhd
        have hcomp : Tendsto (fun j ↦ p.2 + α_seq (φ j) * uStar p) atTop
            (𝓝[Iio p.2 \ {p.2}] p.2) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun j ↦ ?_)
          · simpa using tendsto_const_nhds.add (hα_tend.mul_const (uStar p))
          · have hαj : 0 < α_seq (φ j) := by dsimp only [α_seq]; positivity
            have hlt : p.2 + α_seq (φ j) * uStar p < p.2 := by nlinarith
            exact ⟨hlt, hlt.ne⟩
        have ht := (hslope.comp hcomp).mul_const (uStar p)
        rw [hs_eq]
        refine ht.congr fun j ↦ ?_
        have hαj : 0 < α_seq (φ j) := by dsimp only [α_seq]; positivity
        simp only [Function.comp_def, slope_def_field, add_sub_cancel_left]
        field_simp [hαj.ne', hneg.ne]
      · simp [hzero]
      · have hs_eq : sStar p = derivWithin ρ (Ioi p.2) p.2 := by
          have hgt : sStar p < β₀ * p.1 := by
            have h1 : sStar p / β₀ < p.1 := by dsimp only [uStar] at hpos; linarith
            have := mul_lt_mul_of_pos_left h1 hβ₀_pos
            rwa [mul_div_cancel₀ _ hβ₀_pos.ne'] at this
          have hle : derivWithin ρ (Ioi p.2) p.2 ≤ β₀ * p.1 := by
            by_contra hlt; push Not at hlt
            have h1 : min (derivWithin ρ (Ioi p.2) p.2) (β₀ * p.1) = β₀ * p.1 :=
              min_eq_right hlt.le
            linarith [le_max_right (derivWithin ρ (Iio p.2) p.2)
              (min (derivWithin ρ (Ioi p.2) p.2) (β₀ * p.1))]
          have h2 : min (derivWithin ρ (Ioi p.2) p.2) (β₀ * p.1) =
              derivWithin ρ (Ioi p.2) p.2 := min_eq_left hle
          exact (max_eq_right ((hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp)).trans_eq
            h2.symm)).trans h2
        have hhd := (hconv.differentiableWithinAt_Ioi_of_mem_interior
          (by simp : p.2 ∈ interior univ)).hasDerivWithinAt
        have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hhd
        have hcomp : Tendsto (fun j ↦ p.2 + α_seq (φ j) * uStar p) atTop
            (𝓝[Ioi p.2 \ {p.2}] p.2) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun j ↦ ?_)
          · simpa using tendsto_const_nhds.add (hα_tend.mul_const (uStar p))
          · have hαj : 0 < α_seq (φ j) := by dsimp only [α_seq]; positivity
            have hgt : p.2 < p.2 + α_seq (φ j) * uStar p := by nlinarith
            exact ⟨hgt, hgt.ne'⟩
        have ht := (hslope.comp hcomp).mul_const (uStar p)
        rw [hs_eq]
        refine ht.congr fun j ↦ ?_
        have hαj : 0 < α_seq (φ j) := by dsimp only [α_seq]; positivity
        simp only [Function.comp_def, slope_def_field, add_sub_cancel_left]
        field_simp [hαj.ne', hpos.ne']
    have hterm2 : Tendsto (fun j ↦ (β_seq (φ j) / 2) * (uStar p - p.1) ^ 2) atTop
        (𝓝 ((β₀ / 2) * (uStar p - p.1) ^ 2)) :=
      (hβ_tend.div_const 2).mul_const _
    have halg : sStar p * uStar p + (β₀ / 2) * (uStar p - p.1) ^ 2 = Ulim p := by
      dsimp only [Ulim, uStar]
      rw [subdiffDistSq_eq_of_convexOn hconv (by positivity)]
      have hproj : max ((1 / β₀) * derivWithin ρ (Iio p.2) p.2)
          (min ((1 / β₀) * derivWithin ρ (Ioi p.2) p.2) p.1) = sStar p / β₀ := by
        dsimp only [sStar]
        have h1 : p.1 = (1 / β₀) * (β₀ * p.1) := by field_simp [hβ₀_pos.ne']
        nth_rw 1 [h1]
        rw [← mul_min_of_nonneg _ _ (by positivity : 0 ≤ 1 / β₀),
          ← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 1 / β₀), one_div, inv_mul_eq_div]
      rw [hproj]; field_simp [hβ₀_pos.ne']; ring
    exact halg ▸ hterm1.add hterm2
  have hlim_le : (∫ p, Ulim p ∂μ) - β₀ * γ / 2 ≤ -(β₀ * δ / 2) := by
    have hsq_g : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) μ :=
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).comp_fst F
    have hsd_int := integrable_subdiffDistSq zero_le_one (by positivity : 0 ≤ 1 / β₀) hconv hLip F
    have heq : (∫ p, Ulim p ∂μ) = (β₀ / 2) * (1 - ∫ p, subdiffDistSq ρ p.1 p.2 (1 / β₀) ∂μ) := by
      dsimp only [Ulim]
      rw [integral_const_mul, integral_sub hsq_g hsd_int, integral_prod _ hsq_g]
      have h1 : ∫ z : ℝ, (∫ _ : ℝ, z ^ 2 ∂F) ∂(gaussianReal 0 1) = 1 := by
        simp [integral_const, TauCeti.Probability.integral_sq_gaussianReal 0 1]
      rw [h1]
    rw [heq]
    have hdom1 := hdom_apply (1 / β₀) (by positivity)
    nlinarith
  have htend_full : Tendsto (fun j ↦ (∫ p, U j p ∂μ) - β_seq (φ j) * γ / 2) atTop
      (𝓝 ((∫ p, Ulim p ∂μ) - β₀ * γ / 2)) :=
    hU_tend.sub ((hβ_tend.mul_const γ).div_const 2)
  have hlim_neg : (∫ p, Ulim p ∂μ) - β₀ * γ / 2 < 0 :=
    hlim_le.trans_lt (by nlinarith)
  obtain ⟨j, hj⟩ := (htend_full.eventually (Iio_mem_nhds hlim_neg)).exists
  refine ⟨α_seq (φ j), by dsimp only [α_seq]; positivity, ?_⟩
  have hαj : 0 < α_seq (φ j) := by dsimp only [α_seq]; positivity
  have hβj : 0 < β_seq (φ j) := hβ_min.trans_le (hβ_mem (φ j)).1
  have hdiv_le : mEstimatorProfile ρ F γ (α_seq (φ j)) / α_seq (φ j) ≤
      (∫ p, U j p ∂μ) - β_seq (φ j) * γ / 2 := by
    rw [mEstimatorProfile_def, mEstimatorSaddle_def]
    have h1 : ((∫ p, (moreauEnvelope ρ (α_seq (φ j) / β_seq (φ j))
        (α_seq (φ j) * p.1 + p.2) - ρ p.2) ∂μ) - α_seq (φ j) * β_seq (φ j) * γ / 2) /
        α_seq (φ j) =
        (∫ p, (moreauEnvelope ρ (α_seq (φ j) / β_seq (φ j))
          (α_seq (φ j) * p.1 + p.2) - ρ p.2) / α_seq (φ j) ∂μ) - β_seq (φ j) * γ / 2 := by
      rw [sub_div, integral_div]; field_simp [hαj.ne']
    rw [h1]
    have hi_l := (integrable_moreauEnvelope_sub zero_le_one hαj hβj hconv hLip F).div_const
      (α_seq (φ j))
    have hi_r : Integrable (U j) μ := hbnd_int.mono' (hU_meas j) (hU_bd j)
    have hmono := integral_mono hi_l hi_r fun p ↦ by
      have hle := moreauEnvelope_le (div_pos hαj hβj) hconv (α_seq (φ j) * p.1 + p.2)
        (p.2 + α_seq (φ j) * uStar p)
      have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right hle (ρ p.2)) hαj.le
      dsimp only [U]
      have halg : (α_seq (φ j) * p.1 + p.2 - (p.2 + α_seq (φ j) * uStar p)) ^ 2 /
          (2 * (α_seq (φ j) / β_seq (φ j))) / α_seq (φ j) =
          (β_seq (φ j) / 2) * (uStar p - p.1) ^ 2 := by
        field_simp [hαj.ne', hβj.ne']; ring
      rw [add_sub_right_comm, add_div, halg] at hdiv
      exact hdiv
    linarith
  have hneg : mEstimatorProfile ρ F γ (α_seq (φ j)) / α_seq (φ j) < 0 := hdiv_le.trans_lt hj
  exact (div_neg_iff.1 hneg).resolve_left (fun h ↦ by linarith [h.2]) |>.1

end ProbabilityTheory

end

end
