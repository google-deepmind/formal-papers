module

public import PaperLib.Analysis.Prestarlike.TwoPoleMerging

import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Ruscheweyh's Convolution Multiplier Theorem on the Unit Disc

Proves the Herglotz exponential–logarithmic representation of `Complex.IsStarlikeOfOrder α`,
Hurwitz approximation via finitely supported measures on `Circle`, and Ruscheweyh's disc
convolution multiplier and closure theorems:

- Nonvanishing `dslope (hadamardProd f g) 0 z ≠ 0` (`Complex.dslope_hadamardProd_ne_zero`).
- Ruscheweyh's half-plane convolution multiplier theorem
  (`Complex.re_dslope_hadamardProd_mul_div_gt`,
  `Complex.re_mul_sub_dslope_hadamardProd_mul_div_gt`,
  `Complex.re_dslope_hadamardProd_mul_div_gt_of_gt`).
- Hadamard action `IsPrestarlikeOfOrder α f → IsStarlikeOfOrder α g → IsStarlikeOfOrder α
  (hadamardProd f g)` (`Complex.IsPrestarlikeOfOrder.hadamardProd_isStarlikeOfOrder`) and
  Hadamard closure `IsPrestarlikeOfOrder.hadamardProd`.
- Order monotonicity `IsStarlikeOfOrder.mono`, `IsPrestarlikeOfOrder.mono`, and
  `IsUniversallyPrestarlikeOfOrder.mono` for `α ≤ α' < 1`, together with strict separation and
  closure witnesses.

## Main declarations

- `Complex.IsStarlikeOfOrder.exists_measure_circle_dslope_eq_exp`: Herglotz
  exponential–logarithmic representation of `dslope g 0` for `g ∈ Complex.IsStarlikeOfOrder α`.
- `Complex.IsPrestarlikeOfOrder.hadamardEval_one_sub_mul_dslope_ne_zero`: nonvanishing of
  `hadamardEval f z (fun w ↦ dslope g 0 w * (1 - w₀ * w) * (1 - x₀ * w)⁻¹)` for
  `w₀, x₀ ∈ Metric.closedBall 0 1`.
- `Complex.dslope_hadamardProd_ne_zero`: nonvanishing of `dslope (hadamardProd f g) 0` on
  `Metric.ball 0 1` for `f ∈ IsPrestarlikeOfOrder α` and `g ∈ IsStarlikeOfOrder α`.
- `Complex.re_dslope_hadamardProd_mul_div_gt`,
  `Complex.re_mul_sub_dslope_hadamardProd_mul_div_gt`,
  `Complex.re_dslope_hadamardProd_mul_div_gt_of_gt`: Ruscheweyh's disc multiplier theorem for
  holomorphic half-plane multipliers `h` on `Metric.ball 0 1`.
- `Complex.IsPrestarlikeOfOrder.hadamardProd_isStarlikeOfOrder`: Hadamard action
  `IsPrestarlikeOfOrder α f → IsStarlikeOfOrder α g → IsStarlikeOfOrder α (hadamardProd f g)`.
- `Complex.IsPrestarlikeOfOrder.hadamardProd`: Hadamard convolution closure of
  `Complex.IsPrestarlikeOfOrder α`.
- `Complex.IsStarlikeOfOrder.mono`, `Complex.IsPrestarlikeOfOrder.mono`,
  `Complex.IsUniversallyPrestarlikeOfOrder.mono`: monotonicity in the order parameter `α`.
- `Complex.exists_isPrestarlikeOfOrder_zero_hadamardProd_witness`,
  `Complex.not_isStarlikeOfOrder_hadamardProd_add_two_mul_sq`,
  `Complex.exists_isPrestarlikeOfOrder_mono_strict_witness`: non-vacuity and sharpness witnesses.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### 1. Herglotz exponential–logarithmic representation of `IsStarlikeOfOrder` -/

section HerglotzStarlike

private lemma one_sub_conj_circle_mem_slitPlane (ζ : Circle) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - starRingEnd ℂ (ζ : ℂ) * z ∈ slitPlane := by
  refine one_sub_mem_slitPlane_of_norm_lt_one ?_
  rw [norm_mul, norm_conj, Circle.norm_coe, one_mul]
  exact mem_ball_zero_iff.mp hz

private lemma continuous_log_one_sub_conj_circle {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Continuous (fun ζ : Circle ↦ Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * w)) :=
  continuous_iff_continuousAt.mpr fun ζ ↦
    ContinuousAt.comp (f := fun ξ : Circle ↦ 1 - starRingEnd ℂ (ξ : ℂ) * w) (g := Complex.log)
      (continuousAt_clog (one_sub_conj_circle_mem_slitPlane ζ hw))
      (by fun_prop : Continuous fun ξ : Circle ↦ 1 - starRingEnd ℂ (ξ : ℂ) * w).continuousAt

private lemma hasDerivAt_integral_log_circle (μ : Measure Circle) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * w) ∂μ)
      (-(∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) * (1 - starRingEnd ℂ (ζ : ℂ) * z)⁻¹ ∂μ)) z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let m : ℝ := (1 - ‖z‖) / 2
  have hm : 0 < m := by dsimp [m]; linarith
  have hsub_ball : Metric.ball z m ⊆ Metric.ball (0 : ℂ) ((1 + ‖z‖) / 2) := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    have hwz : ‖w - z‖ < m := by rwa [← dist_eq_norm]
    have htri := norm_add_le (w - z) z; rw [sub_add_cancel] at htri; dsimp [m] at hwz; linarith
  have hlow (w : ℂ) (hw : w ∈ Metric.ball z m) (ζ : Circle) :
      m ≤ ‖1 - starRingEnd ℂ (ζ : ℂ) * w‖ := by
    have hw_lt : ‖w‖ < (1 + ‖z‖) / 2 := mem_ball_zero_iff.mp (hsub_ball hw)
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (ζ : ℂ) * w)
    rw [norm_one, norm_mul, norm_conj, Circle.norm_coe, one_mul] at htri; dsimp [m]; linarith
  have hcont_inv : Continuous (fun ζ : Circle ↦
      -(starRingEnd ℂ (ζ : ℂ) * (1 - starRingEnd ℂ (ζ : ℂ) * z)⁻¹)) :=
    ((continuous_conj.comp continuous_subtypeVal).mul <|
      Continuous.inv₀ (by fun_prop : Continuous fun ξ : Circle ↦ 1 - starRingEnd ℂ (ξ : ℂ) * z)
        fun ζ ↦ slitPlane_ne_zero (one_sub_conj_circle_mem_slitPlane ζ hz)).neg
  simpa [integral_neg] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (ζ : Circle) ↦ Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * w))
    (F' := fun (w : ℂ) (ζ : Circle) ↦ -(starRingEnd ℂ (ζ : ℂ) * (1 - starRingEnd ℂ (ζ : ℂ) * w)⁻¹))
    (bound := fun _ : Circle ↦ m⁻¹) (μ := μ) (Metric.ball_mem_nhds z hm)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z hm) fun w hw ↦
      (continuous_log_one_sub_conj_circle
        (Metric.ball_subset_ball (by linarith) (hsub_ball hw))).aestronglyMeasurable)
    ((continuous_log_one_sub_conj_circle hz).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    hcont_inv.aestronglyMeasurable
    (ae_of_all _ fun ζ w hw ↦ by
      rw [norm_neg, norm_mul, norm_conj, Circle.norm_coe, one_mul, norm_inv]
      exact inv_anti₀ hm (hlow w hw ζ))
    (integrable_const _)
    (ae_of_all _ fun ζ w hw ↦ by
      have hwb : w ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by linarith) (hsub_ball hw)
      have hs : HasDerivAt (fun u : ℂ ↦ 1 - starRingEnd ℂ (ζ : ℂ) * u)
          (-starRingEnd ℂ (ζ : ℂ)) w := by
        simpa using ((hasDerivAt_id' w).const_mul (starRingEnd ℂ (ζ : ℂ))).const_sub (1 : ℂ)
      exact (hs.clog (one_sub_conj_circle_mem_slitPlane ζ hwb)).congr_deriv (by ring))).2

/-- **Herglotz exponential–logarithmic representation of $\mathcal{S}_\alpha$**: for every
`g ∈ Complex.IsStarlikeOfOrder α`, there exists a Borel probability measure `μ` on `Circle` such
that `dslope g 0 z = exp (-(2 * (1 - α)) * ∫ ζ : Circle, log (1 - conj ζ * z) ∂μ)` for all
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsStarlikeOfOrder.exists_measure_circle_dslope_eq_exp {α : ℝ} {g : ℂ → ℂ}
    (hg : IsStarlikeOfOrder α g) :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z =
        Complex.exp (-((2 * (1 - α) : ℝ) : ℂ) *
          ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z) ∂μ) := by
  have hα : α < 1 := hg.lt_one; let c : ℝ := 2 * (1 - α)
  obtain ⟨μ, hprob, hherg⟩ :=
    exists_isProbabilityMeasure_herglotzTransform_eq hg.isNormalizedCaratheodory
  refine ⟨μ, hprob, fun z hz ↦ ?_⟩
  let G : ℂ → ℂ := dslope g 0
  let H : ℂ → ℂ := fun w ↦
    Complex.exp (-(c : ℂ) * ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * w) ∂μ)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg.1.1
  have hH_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt H ((c : ℂ) *
      (∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) * (1 - starRingEnd ℂ (ζ : ℂ) * w)⁻¹ ∂μ) * H w) w :=
    fun w hw ↦
      (((hasDerivAt_integral_log_circle μ hw).const_mul (-(c : ℂ))).cexp).congr_deriv (by ring)
  have hherg_id : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (2 : ℂ) * w * ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) * (1 - starRingEnd ℂ (ζ : ℂ) * w)⁻¹ ∂μ =
        μ.herglotzTransform w - 1 := fun w hw ↦ by
    rw [herglotzTransform_eq_integral_conj, mul_assoc, ← integral_const_mul, ← integral_const_mul]
    have hcont1 : Continuous (fun ζ : Circle ↦
        (1 + w * starRingEnd ℂ (ζ : ℂ)) / (1 - w * starRingEnd ℂ (ζ : ℂ))) :=
      (by fun_prop : Continuous fun ζ : Circle ↦ 1 + w * starRingEnd ℂ (ζ : ℂ)).div
        (by fun_prop : Continuous fun ζ : Circle ↦ 1 - w * starRingEnd ℂ (ζ : ℂ)) fun ζ ↦ by
          rw [mul_comm w]; exact slitPlane_ne_zero (one_sub_conj_circle_mem_slitPlane ζ hw)
    have hint1 : Integrable (fun ζ : Circle ↦ (1 + w * starRingEnd ℂ (ζ : ℂ)) /
        (1 - w * starRingEnd ℂ (ζ : ℂ))) μ :=
      hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show (∫ ζ : Circle, (1 + w * starRingEnd ℂ (ζ : ℂ)) /
        (1 - w * starRingEnd ℂ (ζ : ℂ)) ∂μ) - 1 =
        ∫ ζ : Circle, ((1 + w * starRingEnd ℂ (ζ : ℂ)) /
          (1 - w * starRingEnd ℂ (ζ : ℂ)) - 1) ∂μ by
      rw [integral_sub hint1 (integrable_const _)]; simp]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    have hne := slitPlane_ne_zero (one_sub_conj_circle_mem_slitPlane ζ hw)
    have hne' : 1 - w * starRingEnd ℂ (ζ : ℂ) ≠ 0 := by rwa [mul_comm]
    dsimp only; field_simp [hne, hne']; ring
  have hGH_diff : DifferentiableOn ℂ (fun w ↦ G w / H w) (Metric.ball 0 1) :=
    hG_diff.div (fun w hw ↦ (hH_deriv w hw).differentiableAt.differentiableWithinAt)
      fun _ _ ↦ Complex.exp_ne_zero _
  have hGH_deriv_zero : Set.EqOn (deriv (fun w ↦ G w / H w)) 0 (Metric.ball 0 1) := by
    refine ((hGH_diff.deriv isOpen_ball).analyticOnNhd
      isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) ?_
    refine Filter.Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)),
      self_mem_nhdsWithin] with w hw hw0
    rw [((hG_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.fun_div
      (hH_deriv w hw) (Complex.exp_ne_zero _)).deriv]
    have h1α_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hα).ne'
    have hlog_eq : logDerivNormalized g w - 1 =
        ((1 - α : ℝ) : ℂ) * (μ.herglotzTransform w - 1) := by
      have h1 := (div_eq_iff h1α_ne).mp (hherg w hw); push_cast at h1 ⊢; linear_combination h1
    have hw_dG : w * deriv G w = ((1 - α : ℝ) : ℂ) * (μ.herglotzTransform w - 1) * G w := by
      rw [logDerivNormalized_def] at hlog_eq; change 1 + w * deriv G w / G w - 1 = _ at hlog_eq
      rwa [add_sub_cancel_left, div_eq_iff (hg.2.1 w hw)] at hlog_eq
    have hc_eq : (c : ℂ) = 2 * ((1 - α : ℝ) : ℂ) := by dsimp [c]; push_cast; ring
    have hnum : w * (deriv G w * H w - G w * ((c : ℂ) *
        (∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) * (1 - starRingEnd ℂ (ζ : ℂ) * w)⁻¹ ∂μ) * H w)) =
        0 := by
      rw [hc_eq]; linear_combination H w * hw_dG - ((1 - α : ℝ) : ℂ) * G w * H w * hherg_id w hw
    rw [(mul_eq_zero.mp hnum).resolve_left hw0, zero_div]; rfl
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    hGH_diff hGH_deriv_zero hz (mem_ball_self one_pos)
  have hG0 : G 0 = 1 := by simp [G, dslope_same, hg.1.2.2]
  have hH0 : H 0 = 1 := by simp [H]
  rw [hG0, hH0, div_one] at hconst
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hconst

end HerglotzStarlike

/-! ### 2. Discrete pole approximation on `Circle` and Hurwitz nonvanishing -/

section DiscreteApproximation

private lemma exists_finitelySupported_seq_tendsto_circle (μ : Measure Circle)
    [IsProbabilityMeasure μ] :
    ∃ (S : ℕ → Finset Circle) (w : ℕ → Circle → ℝ),
      (∀ n, (S n).Nonempty) ∧ (∀ n, ∀ ζ ∈ S n, 0 < w n ζ) ∧ (∀ n, ∑ ζ ∈ S n, w n ζ = 1) ∧
      ∃ ν : ℕ → ProbabilityMeasure Circle,
        (∀ n, (ν n : Measure Circle) = ∑ ζ ∈ S n, ENNReal.ofReal (w n ζ) • Measure.dirac ζ) ∧
        Tendsto ν atTop (𝓝 ⟨μ, inferInstance⟩) := by
  classical
  have hmom : TauCeti.HasFiniteMoment 1 μ := by
    rw [TauCeti.hasFiniteMoment_def]
    refine ⟨1, MemLp.of_eNorm_bound
      (continuous_edist.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (C := ENNReal.ofReal 2) (by finiteness) (ae_of_all _ fun ζ ↦ ?_)⟩
    simp only [eNorm_eq_self, edist_dist]
    have hdist : dist (1 : Circle) ζ ≤ 2 := by
      change dist ((1 : Circle) : ℂ) (ζ : ℂ) ≤ 2; rw [dist_eq_norm, Circle.coe_one]
      calc ‖(1 : ℂ) - (ζ : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(ζ : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, Circle.norm_coe]; norm_num
    exact ENNReal.ofReal_le_ofReal hdist
  have hstep (n : ℕ) :
      ∃ (Sn : Finset Circle) (wn : Circle → ℝ) (νn : ProbabilityMeasure Circle),
        Sn.Nonempty ∧ (∀ ζ ∈ Sn, 0 < wn ζ) ∧ (∑ ζ ∈ Sn, wn ζ = 1) ∧
        (νn : Measure Circle) = ∑ ζ ∈ Sn, ENNReal.ofReal (wn ζ) • Measure.dirac ζ ∧
        TauCeti.wassersteinEDist 1 μ (νn : Measure Circle) <
          ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
    let δ : ℝ := ((n + 1 : ℝ)⁻¹) ^ 2 / 6
    obtain ⟨T, m, -, hmpos, hW⟩ := TauCeti.exists_natWeights_wassersteinEDist_le
      (TopologicalSpace.denseRange_denseSeq Circle) le_rfl (by simp) hmom (by positivity : 0 < δ)
    let Sn : Finset Circle := T.filter fun ζ ↦ 0 < m ζ
    have hsum_eq : ∑ ζ ∈ Sn, m ζ = ∑ ζ ∈ T, m ζ :=
      Finset.sum_subset (Finset.filter_subset _ _) fun ζ hζT hζS ↦ by simpa [Sn, hζT] using hζS
    have hSn_pos : 0 < ∑ ζ ∈ Sn, m ζ := hsum_eq.symm ▸ hmpos
    have hSn_ne : Sn.Nonempty := Finset.nonempty_of_ne_empty fun he ↦ by simp [he] at hSn_pos
    let M : ℝ := (∑ ζ ∈ Sn, m ζ : ℕ); have hM_pos : 0 < M := Nat.cast_pos.mpr hSn_pos
    let wn : Circle → ℝ := fun ζ ↦ (m ζ : ℝ) / M
    have hwn_pos : ∀ ζ ∈ Sn, 0 < wn ζ := fun ζ hζ ↦
      div_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hζ).2) hM_pos
    have hwn_sum : ∑ ζ ∈ Sn, wn ζ = 1 := by
      dsimp [wn]; rw [← Finset.sum_div, ← Nat.cast_sum, div_self hM_pos.ne']
    let μn : Measure Circle :=
      (∑ ζ ∈ T, (m ζ : ℝ≥0∞))⁻¹ • ∑ ζ ∈ T, (m ζ : ℝ≥0∞) • Measure.dirac ζ
    have hμn_eq : μn = ∑ ζ ∈ Sn, ENNReal.ofReal (wn ζ) • Measure.dirac ζ := by
      have hsum_dirac : ∑ ζ ∈ T, (m ζ : ℝ≥0∞) • Measure.dirac ζ =
          ∑ ζ ∈ Sn, (m ζ : ℝ≥0∞) • Measure.dirac ζ :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun ζ hζT hζS ↦ by
          have h0 : m ζ = 0 := by simpa [Sn, hζT] using hζS
          simp [h0]).symm
      dsimp only [μn]; rw [hsum_dirac, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      rw [smul_smul]; congr 1
      rw [show (∑ ξ ∈ T, (m ξ : ℝ≥0∞)) = ENNReal.ofReal M by
        rw [← Nat.cast_sum, ← hsum_eq, ← ENNReal.ofReal_natCast],
        ← ENNReal.ofReal_natCast (m ζ), ← ENNReal.ofReal_inv_of_pos hM_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)]
      dsimp [wn]; ring_nf
    have hsum_univ : (∑ ζ ∈ Sn, ENNReal.ofReal (wn ζ) • Measure.dirac ζ) Set.univ =
        ∑ ζ ∈ Sn, ENNReal.ofReal (wn ζ) := by
      induction Sn using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_apply, ih, smul_apply,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
          smul_eq_mul, mul_one, Finset.sum_insert ha]
    have hμn_prob : IsProbabilityMeasure μn := ⟨by
      rw [hμn_eq, hsum_univ, ← ENNReal.ofReal_sum_of_nonneg fun ζ hζ ↦ (hwn_pos ζ hζ).le,
        hwn_sum, ENNReal.ofReal_one]⟩
    refine ⟨Sn, wn, ⟨μn, hμn_prob⟩, hSn_ne, hwn_pos, hwn_sum, hμn_eq, ?_⟩
    have hlt : 3 * δ < ((n + 1 : ℝ)⁻¹) ^ 2 := by
      dsimp [δ]; have : 0 < ((n + 1 : ℝ)⁻¹) ^ 2 := by positivity
      linarith
    calc TauCeti.wassersteinEDist 1 μ μn
        ≤ ENNReal.ofReal (3 * δ) := hW
      _ < ENNReal.ofReal (((n + 1 : ℝ)⁻¹) ^ 2) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hlt
      _ = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
          rw [sq, ENNReal.ofReal_mul (by positivity)]
  choose S w ν hSne hw_pos hw_sum hν_eq hW using hstep
  refine ⟨S, w, hSne, hw_pos, hw_sum, ν, hν_eq, ?_⟩
  have hLP_tend : Tendsto (fun n ↦ LevyProkhorov.ofMeasure (ν n)) atTop
      (𝓝 (LevyProkhorov.ofMeasure (⟨μ, inferInstance⟩ : ProbabilityMeasure Circle))) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn1_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    have hW_symm : TauCeti.wassersteinEDist 1 (ν n : Measure Circle) μ <
        ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist 1 (ν n : Measure Circle) μ]; exact hW n
    have hLP := TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self
      measurable_edist le_rfl hW_symm
    rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
    refine (ENNReal.toReal_mono (by finiteness) hLP).trans_lt ?_
    rw [ENNReal.toReal_ofReal hn1_pos.le]
    have h1 : 2 / ε < (n + 1 : ℝ) := hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
    have h2 : (n + 1 : ℝ)⁻¹ < ε / 2 := (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by
      have := (div_lt_iff₀ hε).mp h1; linarith)
    linarith
  exact LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hLP_tend

private lemma integral_finset_sum_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : Finset Circle) (w : Circle → ℝ) (hw : ∀ ζ ∈ S, 0 ≤ w ζ)
    (f : Circle → E) :
    ∫ ζ : Circle, f ζ ∂(∑ ξ ∈ S, ENNReal.ofReal (w ξ) • Measure.dirac ξ) =
      ∑ ζ ∈ S, w ζ • f ζ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hw_a : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hw_s : ∀ ζ ∈ s, 0 ≤ w ζ := fun ζ hζ ↦ hw ζ (Finset.mem_insert_of_mem hζ)
    have hint_a : Integrable f (ENNReal.ofReal (w a) • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hint_s : Integrable f (∑ ξ ∈ s, ENNReal.ofReal (w ξ) • Measure.dirac ξ) := by
      clear ih ha hw_a hw
      induction s using Finset.induction with
      | empty => simp
      | insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
          (iht fun ζ hζ ↦ hw_s ζ (Finset.mem_insert_of_mem hζ))
    rw [Finset.sum_insert ha, integral_add_measure hint_a hint_s, ih hw_s, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal hw_a, Finset.sum_insert ha]

private lemma norm_log_one_sub_conj_circle_le (ζ : Circle) {z : ℂ} {s : ℝ}
    (hs1 : s < 1) (hz : z ∈ Metric.closedBall (0 : ℂ) s) :
    ‖Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z)‖ ≤ Real.log ((1 + s) / (1 - s)) + Real.pi := by
  have hzs : ‖z‖ ≤ s := mem_closedBall_zero_iff.mp hz
  have hs0 : 0 ≤ s := (norm_nonneg z).trans hzs; have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hw_low : 1 - s ≤ ‖1 - starRingEnd ℂ (ζ : ℂ) * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (ζ : ℂ) * z)
    rw [norm_one, norm_mul, norm_conj, Circle.norm_coe, one_mul] at htri; linarith
  have hw_high : ‖1 - starRingEnd ℂ (ζ : ℂ) * z‖ ≤ 1 + s := by
    have htri := norm_sub_le (1 : ℂ) (starRingEnd ℂ (ζ : ℂ) * z)
    rw [norm_one, norm_mul, norm_conj, Circle.norm_coe, one_mul] at htri; linarith
  have habs_log : |Real.log ‖1 - starRingEnd ℂ (ζ : ℂ) * z‖| ≤ Real.log ((1 + s) / (1 - s)) := by
    rw [abs_le]; constructor
    · have h1 := Real.log_le_log h1s hw_low
      have h2 : -Real.log ((1 + s) / (1 - s)) ≤ Real.log (1 - s) := by
        rw [Real.log_div (by linarith) h1s.ne', neg_sub, sub_le_self_iff]
        exact Real.log_nonneg (show 1 ≤ 1 + s by linarith)
      linarith
    · refine (Real.log_le_log (h1s.trans_le hw_low) hw_high).trans ?_
      rw [Real.log_div (by linarith) h1s.ne']; linarith [Real.log_nonpos h1s.le (by linarith)]
  calc ‖Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z)‖
      ≤ |(Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z)).re| +
          |(Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z)).im| := norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖1 - starRingEnd ℂ (ζ : ℂ) * z‖| + |(1 - starRingEnd ℂ (ζ : ℂ) * z).arg| := by
        rw [log_re, log_im]
    _ ≤ Real.log ((1 + s) / (1 - s)) + Real.pi := add_le_add habs_log (abs_arg_le_pi _)

private lemma exists_closedBall_subset_ball {K : Set ℂ} (hKU : K ⊆ Metric.ball (0 : ℂ) 1)
    (hK : IsCompact K) : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ K ⊆ Metric.closedBall (0 : ℂ) s := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, zero_lt_one, empty_subset _⟩
  · obtain ⟨z₁, hz₁K, hz₁max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    exact ⟨‖z₁‖, norm_nonneg z₁, mem_ball_zero_iff.mp (hKU hz₁K),
      fun u hu ↦ mem_closedBall_zero_iff.mpr (hz₁max hu)⟩

private lemma tendstoLocallyUniformlyOn_exp_integral_log_circle
    {ν : ℕ → ProbabilityMeasure Circle} {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hν : Tendsto ν atTop (𝓝 ⟨μ, inferInstance⟩)) {c : ℝ} (hc : 0 ≤ c) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ Complex.exp (-(c : ℂ) *
        ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z) ∂(ν n : Measure Circle)))
      (fun z ↦ Complex.exp (-(c : ℂ) *
        ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z) ∂μ))
      atTop (Metric.ball 0 1) := by
  let F : ℕ → ℂ → ℂ := fun n z ↦ Complex.exp (-(c : ℂ) *
    ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z) ∂(ν n : Measure Circle))
  let F₀ : ℂ → ℂ := fun z ↦ Complex.exp (-(c : ℂ) *
    ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z) ∂μ)
  have hF_diff (n : ℕ) : DifferentiableOn ℂ (F n) (Metric.ball 0 1) := fun z hz ↦
    (((hasDerivAt_integral_log_circle (ν n : Measure Circle) hz).const_mul
      (-(c : ℂ))).cexp).differentiableAt.differentiableWithinAt
  have hlocbdd : TauCeti.IsLocallyBoundedOn F (Metric.ball 0 1) := by
    refine TauCeti.isLocallyBoundedOn_def.mpr fun K hKU hK ↦ ?_
    obtain ⟨s, -, hs1, hKs⟩ := exists_closedBall_subset_ball hKU hK
    let B : ℝ := c * (Real.log ((1 + s) / (1 - s)) + Real.pi)
    refine ⟨Real.exp B, fun n z hzK ↦ ?_⟩
    dsimp only [F]; rw [norm_exp]; refine Real.exp_le_exp.mpr ?_
    calc (-(c : ℂ) * ∫ ζ : Circle,
            Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z) ∂(ν n : Measure Circle)).re
        ≤ ‖-(c : ℂ) * ∫ ζ : Circle,
            Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z) ∂(ν n : Measure Circle)‖ := re_le_norm _
      _ = c * ‖∫ ζ : Circle,
            Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z) ∂(ν n : Measure Circle)‖ := by
          rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hc]
      _ ≤ c * ((ν n : Measure Circle).real Set.univ * (Real.log ((1 + s) / (1 - s)) + Real.pi)) :=
          mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le_const (ae_of_all _ fun ζ ↦
            norm_log_one_sub_conj_circle_le ζ hs1 (hKs hzK))).trans_eq (mul_comm _ _)) hc
      _ = B := by rw [probReal_univ, one_mul]
  have hequi := hlocbdd.equicontinuousOn isOpen_ball hF_diff
  have hpt (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) : Tendsto (fun n ↦ F n z) atTop (𝓝 (F₀ z)) := by
    let bcf : BoundedContinuousFunction Circle ℂ :=
      BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_log_one_sub_conj_circle hz)
        (Real.log ((1 + ‖z‖) / (1 - ‖z‖)) + Real.pi) fun ζ ↦ norm_log_one_sub_conj_circle_le ζ
          (mem_ball_zero_iff.mp hz) (mem_closedBall_zero_iff.mpr le_rfl)
    have hint_tend : Tendsto
        (fun n ↦ ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z) ∂(ν n : Measure Circle))
        atTop (𝓝 (∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * z) ∂μ)) := by
      simpa only [bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        ProbabilityMeasure.coe_mk] using
        (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hν bcf
    exact (Complex.continuous_exp.tendsto _).comp (hint_tend.const_mul (-(c : ℂ)))
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKU hK; have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hunif := (((equicontinuous_restrict_iff _).mpr (hequi.mono hKU)).tendsto_uniformFun_iff_pi
    atTop _).mpr (tendsto_pi_nhds.mpr fun z ↦ hpt z.val (hKU z.property))
  rw [UniformFun.tendsto_iff_tendstoUniformly] at hunif
  rwa [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]

private lemma tendstoLocallyUniformlyOn_rescaled_kernel
    {ν : ℕ → ProbabilityMeasure Circle} {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hν : Tendsto ν atTop (𝓝 ⟨μ, inferInstance⟩)) {c : ℝ} (hc : 0 < c)
    {rseq pseq : ℕ → ℝ} (hr_pos : ∀ n, 0 < rseq n) (hr_lt1 : ∀ n, rseq n < 1)
    (hr_tend : Tendsto rseq atTop (𝓝 1)) (hp_pos : ∀ n, 0 < pseq n)
    (hp_tend : Tendsto pseq atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn
      (fun n w ↦ Complex.exp (-((c * (1 - pseq n) : ℝ) : ℂ) *
        ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * ((rseq n : ℂ) * w))
          ∂(ν n : Measure Circle)))
      (fun w ↦ Complex.exp (-(c : ℂ) *
        ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * w) ∂μ))
      atTop (Metric.ball 0 1) := by
  let K0 : ℂ → ℂ := fun w ↦
    Complex.exp (-(c : ℂ) * ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * w) ∂μ)
  have hK0_diff : DifferentiableOn ℂ K0 (Metric.ball 0 1) := fun w hw ↦
    (((hasDerivAt_integral_log_circle μ hw).const_mul (-(c : ℂ))).cexp).differentiableAt
      |>.differentiableWithinAt
  let Kn_unscaled : ℕ → ℂ → ℂ := fun n w ↦ Complex.exp (-(c : ℂ) *
    ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * ((rseq n : ℂ) * w))
      ∂(ν n : Measure Circle))
  let Kn : ℕ → ℂ → ℂ := fun n w ↦ Complex.exp (-((c * (1 - pseq n) : ℝ) : ℂ) *
    ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * ((rseq n : ℂ) * w))
      ∂(ν n : Measure Circle))
  have hK_unif := tendstoLocallyUniformlyOn_exp_integral_log_circle hν hc.le
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKU hK; obtain ⟨s, hs0, hs1, hKs⟩ := exists_closedBall_subset_ball hKU hK
  have hs_pos : 0 < s + 1 := by linarith
  have hK0_unif : UniformContinuousOn K0 (Metric.closedBall 0 s) :=
    (isCompact_closedBall (0 : ℂ) s).uniformContinuousOn_of_continuous
      (hK0_diff.continuousOn.mono (Metric.closedBall_subset_ball hs1))
  have hFn_unif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall 0 s)).mp (hK_unif.mono (Metric.closedBall_subset_ball hs1))
  let B : ℝ := c * (Real.log ((1 + s) / (1 - s)) + Real.pi)
  have hpB_tend : Tendsto (fun n ↦ pseq n * B) atTop (𝓝 0) := by
    simpa using hp_tend.mul_const B
  have hexp_lip : Tendsto (fun n ↦ Real.exp B * (2 * (pseq n * B))) atTop (𝓝 0) := by
    simpa using (hpB_tend.const_mul 2).const_mul (Real.exp B)
  have hpB_ev : ∀ᶠ n in atTop, pseq n * B ≤ 1 :=
    (hpB_tend.eventually (gt_mem_nhds one_pos)).mono fun _ hn ↦ hn.le
  rw [Metric.tendstoUniformlyOn_iff] at hFn_unif ⊢
  rw [Metric.uniformContinuousOn_iff] at hK0_unif
  intro ε hε; obtain ⟨δ, hδ, hK0_mod⟩ := hK0_unif (ε / 3) (by positivity)
  have hr_ev : ∀ᶠ n in atTop, |1 - rseq n| < δ / (s + 1) := by
    have h1 : Tendsto (fun n ↦ |(1 : ℝ) - rseq n|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hr_tend).abs
    exact h1.eventually (gt_mem_nhds (div_pos hδ hs_pos))
  filter_upwards [hFn_unif (ε / 3) (by positivity), hr_ev, hpB_ev,
    hexp_lip.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))] with n hFn hrn hpB hlip u huK
  have hus : ‖u‖ ≤ s := mem_closedBall_zero_iff.mp (hKs huK)
  have hru_s : (rseq n : ℂ) * u ∈ Metric.closedBall (0 : ℂ) s := by
    rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (hr_pos n).le]
    exact (mul_le_of_le_one_left (norm_nonneg u) (hr_lt1 n).le).trans hus
  have hdist_ru : dist u ((rseq n : ℂ) * u) < δ := by
    rw [dist_eq_norm, show u - (rseq n : ℂ) * u = ((1 - rseq n : ℝ) : ℂ) * u by push_cast; ring,
      norm_mul, norm_real, Real.norm_eq_abs]
    calc |1 - rseq n| * ‖u‖ ≤ |1 - rseq n| * s := mul_le_mul_of_nonneg_left hus (abs_nonneg _)
      _ < (δ / (s + 1)) * (s + 1) := mul_lt_mul'' hrn (by linarith) (abs_nonneg _) hs0
      _ = δ := div_mul_cancel₀ δ hs_pos.ne'
  let I_n : ℂ := ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * ((rseq n : ℂ) * u))
    ∂(ν n : Measure Circle)
  have hI_norm : ‖I_n‖ ≤ Real.log ((1 + s) / (1 - s)) + Real.pi := by
    have hbd := norm_integral_le_of_norm_le_const (μ := (ν n : Measure Circle))
      (ae_of_all _ fun ζ ↦ norm_log_one_sub_conj_circle_le ζ hs1 hru_s)
    rwa [probReal_univ, mul_one] at hbd
  have hKn_diff_unscaled : dist (Kn n u) (Kn_unscaled n u) < ε / 3 := by
    rw [dist_eq_norm]
    have hfac : Kn n u - Kn_unscaled n u =
        Kn_unscaled n u * (Complex.exp (((c * pseq n : ℝ) : ℂ) * I_n) - 1) := by
      have hsum_arg : -((c * (1 - pseq n) : ℝ) : ℂ) * I_n =
          -(c : ℂ) * I_n + ((c * pseq n : ℝ) : ℂ) * I_n := by push_cast; ring
      change Complex.exp (-((c * (1 - pseq n) : ℝ) : ℂ) * I_n) - Complex.exp (-(c : ℂ) * I_n) = _
      rw [hsum_arg, Complex.exp_add]; ring
    rw [hfac, norm_mul]
    have hnorm1 : ‖Kn_unscaled n u‖ ≤ Real.exp B := by
      change ‖Complex.exp (-(c : ℂ) * I_n)‖ ≤ Real.exp B
      rw [norm_exp]; refine Real.exp_le_exp.mpr ((re_le_norm _).trans ?_)
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left hI_norm hc.le
    have harg_le : ‖((c * pseq n : ℝ) : ℂ) * I_n‖ ≤ pseq n * B := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (mul_nonneg hc.le (hp_pos n).le)]
      calc (c * pseq n) * ‖I_n‖ ≤ (c * pseq n) * (Real.log ((1 + s) / (1 - s)) + Real.pi) :=
            mul_le_mul_of_nonneg_left hI_norm (mul_nonneg hc.le (hp_pos n).le)
        _ = pseq n * B := by dsimp [B]; ring
    have hnorm2 : ‖Complex.exp (((c * pseq n : ℝ) : ℂ) * I_n) - 1‖ ≤ 2 * (pseq n * B) :=
      (Complex.norm_exp_sub_one_le (harg_le.trans hpB)).trans
        (mul_le_mul_of_nonneg_left harg_le zero_le_two)
    exact (mul_le_mul hnorm1 hnorm2 (norm_nonneg _) (Real.exp_pos B).le).trans_lt hlip
  calc dist (K0 u) (Kn n u)
      ≤ dist (K0 u) (K0 ((rseq n : ℂ) * u)) +
          (dist (K0 ((rseq n : ℂ) * u)) (Kn_unscaled n u) + dist (Kn_unscaled n u) (Kn n u)) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := by
        rw [dist_comm (Kn_unscaled n u) (Kn n u)]
        exact add_lt_add (hK0_mod u (hKs huK) ((rseq n : ℂ) * u) hru_s hdist_ru)
          (add_lt_add (hFn ((rseq n : ℂ) * u) hru_s) hKn_diff_unscaled)
    _ = ε := by ring

private lemma tendstoLocallyUniformlyOn_pole_factor {c : ℝ} (hc : 0 < c)
    {w₀ x₀ : ℂ} (hx₀ : x₀ ∈ Metric.closedBall (0 : ℂ) 1)
    {rseq pseq : ℕ → ℝ} (hr_pos : ∀ n, 0 < rseq n) (hr_lt1 : ∀ n, rseq n < 1)
    (hr_tend : Tendsto rseq atTop (𝓝 1)) (hp_pos : ∀ n, 0 < pseq n)
    (hp_lt1 : ∀ n, pseq n < 1) (hp_tend : Tendsto pseq atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn
      (fun n w ↦ (1 - w₀ * w) * (1 - ((rseq n : ℂ) * x₀) * w) ^ (-((c * pseq n + 1 : ℝ) : ℂ)))
      (fun w ↦ (1 - w₀ * w) * (1 - x₀ * w)⁻¹) atTop (Metric.ball 0 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKU hK; obtain ⟨s, -, hs1, hKs⟩ := exists_closedBall_subset_ball hKU hK
  let Φ : (ℝ × ℝ) × ℂ → ℂ := fun p ↦
    (1 - w₀ * p.2) * (1 - ((p.1.1 : ℂ) * x₀) * p.2) ^ (-((p.1.2 + 1 : ℝ) : ℂ))
  let Pset : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) c
  have hΦ_cont : ContinuousOn Φ (Pset ×ˢ Metric.closedBall (0 : ℂ) s) := by
    have hlin : ContinuousOn (fun p : (ℝ × ℝ) × ℂ ↦ 1 - w₀ * p.2)
        (Pset ×ˢ Metric.closedBall (0 : ℂ) s) :=
      continuousOn_const.sub (continuousOn_const.mul continuousOn_snd)
    have hbase : ContinuousOn (fun p : (ℝ × ℝ) × ℂ ↦ 1 - ((p.1.1 : ℂ) * x₀) * p.2)
        (Pset ×ˢ Metric.closedBall (0 : ℂ) s) :=
      continuousOn_const.sub (((continuous_ofReal.comp
        (continuous_fst.comp continuous_fst)).continuousOn.mul continuousOn_const).mul
          continuousOn_snd)
    have hexp : ContinuousOn (fun p : (ℝ × ℝ) × ℂ ↦ -((p.1.2 + 1 : ℝ) : ℂ))
        (Pset ×ˢ Metric.closedBall (0 : ℂ) s) :=
      (((continuous_ofReal.comp ((continuous_snd.comp continuous_fst).add
        continuous_const))).neg).continuousOn
    refine hlin.mul (hbase.cpow hexp fun p hp ↦ ?_)
    refine one_sub_mem_slitPlane_of_norm_lt_one ?_
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hp.1.1.1]
    have h1 : p.1.1 * ‖x₀‖ ≤ 1 := by
      nlinarith [hp.1.1.1, hp.1.1.2, norm_nonneg x₀, mem_closedBall_zero_iff.mp hx₀]
    exact (mul_le_mul h1 (mem_closedBall_zero_iff.mp hp.2) (norm_nonneg p.2) zero_le_one).trans_lt
      (by linarith)
  have hunif_Φ := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_closedBall 0 s)).uniformContinuousOn_of_continuous hΦ_cont
  rw [Metric.uniformContinuousOn_iff] at hunif_Φ; rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε; obtain ⟨δ, hδ, hΦ_mod⟩ := hunif_Φ ε hε
  have hp_tend' : Tendsto (fun n : ℕ ↦ (rseq n, c * pseq n)) atTop (𝓝 (1, 0)) :=
    hr_tend.prodMk_nhds (by simpa using hp_tend.const_mul c)
  filter_upwards [hp_tend'.eventually (Metric.ball_mem_nhds (1, 0) hδ)] with n hpn u huK
  have hp_mem : (rseq n, c * pseq n) ∈ Pset :=
    ⟨⟨(hr_pos n).le, (hr_lt1 n).le⟩,
      ⟨mul_nonneg hc.le (hp_pos n).le, mul_le_of_le_one_right hc.le (hp_lt1 n).le⟩⟩
  have hp0_mem : ((1 : ℝ), (0 : ℝ)) ∈ Pset := ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, hc.le⟩⟩
  have hdist_p : dist (((1 : ℝ), (0 : ℝ)), u) ((rseq n, c * pseq n), u) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]; exact Metric.mem_ball.mp hpn
  simpa [Φ, cpow_neg_one] using
    hΦ_mod ((1, 0), u) ⟨hp0_mem, hKs huK⟩ ((rseq n, c * pseq n), u) ⟨hp_mem, hKs huK⟩ hdist_p

private lemma hadamardEval_apply_zero {φ h : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : deriv φ 0 = 1)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 1) :
    hadamardEval φ 0 h = 1 := by
  have hsum := hasSum_hadamardEval hφ hh (mem_ball_self one_pos)
  have hfin : HasSum (fun m : ℕ ↦ taylorCoeffZero φ (m + 1) * taylorCoeffZero h m * (0 : ℂ) ^ m)
      (∑ m ∈ Finset.range 1, taylorCoeffZero φ (m + 1) * taylorCoeffZero h m * (0 : ℂ) ^ m) :=
    hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      simp [zero_pow (show m ≠ 0 from fun h ↦ by subst h; simp at hm)]
  simpa [Finset.sum_range_one, taylorCoeffZero_one, taylorCoeffZero_zero, hφ0, hh0] using
    hsum.unique hfin

/-- Single linear-rational pole test for `f ∈ IsPrestarlikeOfOrder α` and `g ∈ IsStarlikeOfOrder α`:
for every `w₀ ∈ Metric.closedBall 0 1` and `x₀ ∈ Metric.closedBall 0 1`, the Hadamard evaluation
`hadamardEval f z (fun w ↦ dslope g 0 w * (1 - w₀ * w) * (1 - x₀ * w)⁻¹)` is nonvanishing on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsPrestarlikeOfOrder.hadamardEval_one_sub_mul_dslope_ne_zero {α : ℝ} {f g : ℂ → ℂ}
    (hf : IsPrestarlikeOfOrder α f) (hg : IsStarlikeOfOrder α g)
    {w₀ x₀ : ℂ} (hw₀ : w₀ ∈ Metric.closedBall (0 : ℂ) 1)
    (hx₀ : x₀ ∈ Metric.closedBall (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hadamardEval f z (fun w ↦ dslope g 0 w * (1 - w₀ * w) * (1 - x₀ * w)⁻¹) ≠ 0 := by
  classical
  have hα : α < 1 := hf.lt_one; let c : ℝ := 2 * (1 - α)
  have hc : 0 < c := by dsimp [c]; linarith
  have hf_c : IsPrestarlikeOfOrder (1 - c / 2) f := by
    rwa [show 1 - c / 2 = α by dsimp [c]; ring]
  obtain ⟨μ, _, hg_exp⟩ := hg.exists_measure_circle_dslope_eq_exp
  obtain ⟨S, wt, _, hwt_pos, hwt_sum, ν, hν_eq, hν_tend⟩ :=
    exists_finitelySupported_seq_tendsto_circle μ
  let rseq : ℕ → ℝ := fun n ↦ 1 - (2 * (n + 1 : ℝ))⁻¹
  have hr_pos (n : ℕ) : 0 < rseq n := by
    dsimp [rseq]; linarith [inv_anti₀ two_pos (by linarith : (2 : ℝ) ≤ 2 * (n + 1 : ℝ))]
  have hr_lt1 (n : ℕ) : rseq n < 1 := by
    dsimp [rseq]; linarith [show (0 : ℝ) < (2 * (n + 1 : ℝ))⁻¹ by positivity]
  have hr_tend : Tendsto rseq atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos
    simpa [rseq] using tendsto_const_nhds.sub h1.inv_tendsto_atTop
  let pseq : ℕ → ℝ := fun n ↦ (n + 2 : ℝ)⁻¹
  have hp_pos (n : ℕ) : 0 < pseq n := by dsimp [pseq]; positivity
  have hp_lt1 (n : ℕ) : pseq n < 1 := by dsimp [pseq]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hp_tend : Tendsto pseq atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).inv_tendsto_atTop
  let K0 : ℂ → ℂ := fun w ↦
    Complex.exp (-(c : ℂ) * ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * w) ∂μ)
  have hK0_diff : DifferentiableOn ℂ K0 (Metric.ball 0 1) := fun w hw ↦
    (((hasDerivAt_integral_log_circle μ hw).const_mul (-(c : ℂ))).cexp).differentiableAt
      |>.differentiableWithinAt
  let Kn : ℕ → ℂ → ℂ := fun n w ↦ Complex.exp (-((c * (1 - pseq n) : ℝ) : ℂ) *
    ∫ ζ : Circle, Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * ((rseq n : ℂ) * w))
      ∂(ν n : Measure Circle))
  have hKn_prod (n : ℕ) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      Kn n w = ∏ ζ ∈ S n, (1 - ((rseq n : ℂ) * starRingEnd ℂ (ζ : ℂ)) * w) ^
        (-((c * (1 - pseq n) * wt n ζ : ℝ) : ℂ)) := by
    dsimp only [Kn]
    rw [hν_eq n, integral_finset_sum_dirac (S n) (wt n) (fun ζ hζ ↦ (hwt_pos n ζ hζ).le)]
    have hsum_mul : -((c * (1 - pseq n) : ℝ) : ℂ) * ∑ ζ ∈ S n, wt n ζ •
        Complex.log (1 - starRingEnd ℂ (ζ : ℂ) * ((rseq n : ℂ) * w)) =
        ∑ ζ ∈ S n, (-((c * (1 - pseq n) * wt n ζ : ℝ) : ℂ)) *
          Complex.log (1 - ((rseq n : ℂ) * starRingEnd ℂ (ζ : ℂ)) * w) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      rw [Complex.real_smul]; push_cast; ring_nf
    rw [hsum_mul, Complex.exp_sum]; refine Finset.prod_congr rfl fun ζ _ ↦ ?_
    have hnorm : ‖((rseq n : ℂ) * starRingEnd ℂ (ζ : ℂ)) * w‖ < 1 := by
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (hr_pos n).le, norm_conj,
        Circle.norm_coe, mul_one]
      linarith [mul_le_of_le_one_left (norm_nonneg w) (hr_lt1 n).le, mem_ball_zero_iff.mp hw]
    have hne := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hnorm)
    rw [cpow_def_of_ne_zero hne, mul_comm (Complex.log _)]
  let Facn : ℕ → ℂ → ℂ := fun n w ↦
    (1 - w₀ * w) * (1 - ((rseq n : ℂ) * x₀) * w) ^ (-((c * pseq n + 1 : ℝ) : ℂ))
  let Fac0 : ℂ → ℂ := fun w ↦ (1 - w₀ * w) * (1 - x₀ * w)⁻¹
  let Hn : ℕ → ℂ → ℂ := fun n w ↦ Kn n w * Facn n w; let H₀ : ℂ → ℂ := fun w ↦ K0 w * Fac0 w
  have hFac0_diff : DifferentiableOn ℂ Fac0 (Metric.ball 0 1) :=
    ((differentiableOn_const 1).sub (differentiableOn_id.const_mul w₀)).mul <|
      (differentiableOn_one_sub_mul_cpow 1 (mem_closedBall_zero_iff.mp hx₀)).congr fun _ _ ↦ by
        simp [cpow_neg_one]
  have hHn_conv : TendstoLocallyUniformlyOn Hn H₀ atTop (Metric.ball 0 1) :=
    (tendstoLocallyUniformlyOn_rescaled_kernel hν_tend hc hr_pos hr_lt1 hr_tend hp_pos hp_tend).mul₀
      (tendstoLocallyUniformlyOn_pole_factor hc hx₀ hr_pos hr_lt1 hr_tend hp_pos hp_lt1 hp_tend)
      hK0_diff.continuousOn hFac0_diff.continuousOn
  have hHn_diff (n : ℕ) : DifferentiableOn ℂ (Hn n) (Metric.ball 0 1) := by
    have hKn_d : DifferentiableOn ℂ (Kn n) (Metric.ball 0 1) := fun w hw ↦ by
      have hru : (rseq n : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (hr_pos n).le]
        exact (mul_le_of_le_one_left (norm_nonneg w) (hr_lt1 n).le).trans_lt
          (mem_ball_zero_iff.mp hw)
      have hd1 := (hasDerivAt_integral_log_circle (ν n : Measure Circle) hru).comp w
        ((hasDerivAt_id' w).const_mul (rseq n : ℂ))
      exact ((hd1.const_mul (-((c * (1 - pseq n) : ℝ) : ℂ))).cexp).differentiableAt
        |>.differentiableWithinAt
    have hrx₀ : ‖(rseq n : ℂ) * x₀‖ ≤ 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (hr_pos n).le]
      nlinarith [hr_pos n, hr_lt1 n, norm_nonneg x₀, mem_closedBall_zero_iff.mp hx₀]
    exact hKn_d.mul <| (((differentiableOn_const 1).sub (differentiableOn_id.const_mul w₀)).mul
      (differentiableOn_one_sub_mul_cpow (c * pseq n + 1) hrx₀))
  have hH₀_diff : DifferentiableOn ℂ H₀ (Metric.ball 0 1) := hK0_diff.mul hFac0_diff
  let Fn : ℕ → ℂ → ℂ := fun n u ↦ hadamardEval f u (Hn n)
  let F₀ : ℂ → ℂ := fun u ↦ hadamardEval f u H₀
  have hFn_conv := tendstoLocallyUniformlyOn_hadamardEval hf.1.1 hf.1.2.1
    (Eventually.of_forall hHn_diff) hH₀_diff hHn_conv
  have hFn_diff (n : ℕ) : DifferentiableOn ℂ (Fn n) (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      (differentiableOn_hadamardProd hf.1.1 (differentiableOn_id.mul (hHn_diff n)))
  have hFn_ne (n : ℕ) : ∀ u ∈ Metric.ball (0 : ℂ) 1, Fn n u ≠ 0 := fun u hu ↦ by
    let ev := (Fintype.equivFin ↥(S n)).symm; let a₀ : ℝ := c * pseq n
    have ha₀_pos : 0 < a₀ := mul_pos hc (hp_pos n)
    let a : Fin (Fintype.card ↥(S n)) → ℝ := fun i ↦ c * (1 - pseq n) * wt n (ev i).val
    have ha_pos : ∀ i, 0 < a i := fun i ↦
      mul_pos (mul_pos hc (sub_pos.mpr (hp_lt1 n))) (hwt_pos n (ev i).val (ev i).property)
    have hsum_a : a₀ + ∑ i, a i = c := by
      have hsum_wt : ∑ i, wt n (ev i).val = 1 :=
          (Equiv.sum_comp ev fun y : ↥(S n) ↦ wt n y.val).trans
        ((Finset.sum_coe_sort (S n) (wt n)).trans (hwt_sum n))
      have hsum_eq : ∑ i, a i = (c * (1 - pseq n)) * ∑ i, wt n (ev i).val := by
        simpa [a] using (Finset.mul_sum Finset.univ (fun i ↦ wt n (ev i).val) (c * (1 -
            pseq n))).symm
      rw [hsum_eq, hsum_wt, mul_one]; dsimp only [a₀]; ring
    let x₀' : ℂ := (rseq n : ℂ) * x₀
    have hx₀' : x₀' ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; dsimp [x₀']
      rw [norm_mul, norm_real, Real.norm_of_nonneg (hr_pos n).le]
      exact (mul_le_of_le_one_right (hr_pos n).le (mem_closedBall_zero_iff.mp hx₀)).trans_lt
        (hr_lt1 n)
    let x : Fin (Fintype.card ↥(S n)) → ℂ := fun i ↦ (rseq n : ℂ) * starRingEnd ℂ ((ev i).val : ℂ)
    have hx : ∀ i, x i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
      rw [mem_ball_zero_iff]; dsimp [x]
      rw [norm_mul, norm_real, Real.norm_of_nonneg (hr_pos n).le, norm_conj, Circle.norm_coe,
        mul_one]
      exact hr_lt1 n
    have hne := hf_c.hadamardEval_finprod_pole_ne_zero ha₀_pos ha_pos hsum_a hx₀' hx hu hw₀
    refine fun h0 ↦ hne ((hadamardEval_congr fun w hw ↦ ?_).symm.trans h0)
    dsimp only [Hn, Facn, a₀, x₀', a, x]; rw [hKn_prod n hw]
    let term : Circle → ℂ := fun ζ ↦
      (1 - (rseq n : ℂ) * starRingEnd ℂ (ζ : ℂ) * w) ^
        (-((c * (1 - pseq n) * wt n ζ : ℝ) : ℂ))
    have hprod_eq : ∏ i, term (ev i).val = ∏ ζ ∈ S n, term ζ :=
      (Equiv.prod_comp ev fun y : ↥(S n) ↦ term y.val).trans (Finset.prod_coe_sort (S n) term)
    dsimp only [term] at hprod_eq; rw [hprod_eq]; ring
  have hF₀_at_0 : F₀ 0 = 1 := hadamardEval_apply_zero hf.1.1 hf.1.2.2
    (hK0_diff.mul hFac0_diff) (by simp [H₀, K0, Fac0])
  have hF₀_nc : ¬ ∀ u ∈ Metric.ball (0 : ℂ) 1, F₀ u = 0 :=
    fun hall ↦ one_ne_zero (hF₀_at_0.symm.trans (hall 0 (mem_ball_self one_pos)))
  have hF₀_ne := TauCeti.hurwitz_forall_ne isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (Eventually.of_forall hFn_diff) hFn_conv (Eventually.of_forall hFn_ne).frequently hF₀_nc z hz
  refine fun h0 ↦ hF₀_ne ((hadamardEval_congr fun w hw ↦ ?_).trans h0)
  change K0 w * Fac0 w = _
  dsimp only [K0, Fac0, c]; rw [hg_exp w hw]; ring

end DiscreteApproximation

/-! ### 3. Ruscheweyh's multiplier theorem, Hadamard closure, and order monotonicity -/

section MultiplierAndClosure

private lemma id_mul_dslope {g : ℂ → ℂ} (hg0 : g 0 = 0) (w : ℂ) : w * dslope g 0 w = g w := by
  have h := sub_smul_dslope g 0 w; rwa [sub_zero, smul_eq_mul, hg0, sub_zero] at h

private lemma hadamardEval_linear {φ : ℂ → ℂ} (h₁ h₂ : ℂ → ℂ) (a b : ℂ)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hh₁ : DifferentiableOn ℂ h₁ (Metric.ball 0 1))
    (hh₂ : DifferentiableOn ℂ h₂ (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hadamardEval φ z (fun w ↦ a * h₁ w + b * h₂ w) =
      a * hadamardEval φ z h₁ + b * hadamardEval φ z h₂ := by
  have h1 := hadamardEval_add hφ (hh₁.const_mul a) (hh₂.const_mul b) hz
  rw [h1, hadamardEval_const_mul a hφ hh₁ hz, hadamardEval_const_mul b hφ hh₂ hz]

private lemma hadamardProd_congr_ball {f h₁ h₂ : ℂ → ℂ} (heq : Set.EqOn h₁ h₂ (Metric.ball 0 1)) :
    Set.EqOn (hadamardProd f h₁) (hadamardProd f h₂) (Metric.ball 0 1) := fun z _ ↦ by
  have h0 : hadamardProd f h₁ = hadamardProd f h₂ := by
    ext w; rw [hadamardProd_apply, hadamardProd_apply]; congr 1 with n
    rw [taylorCoeffZero_def h₁, taylorCoeffZero_def h₂,
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq]
  rw [h0]

/-- **Nonvanishing of `dslope (hadamardProd f g) 0`**: for `f ∈ IsPrestarlikeOfOrder α` and
`g ∈ IsStarlikeOfOrder α`, `dslope (hadamardProd f g) 0 z ≠ 0` for all `z ∈ Metric.ball (0 : ℂ) 1`.
-/
theorem dslope_hadamardProd_ne_zero {α : ℝ} {f g : ℂ → ℂ}
    (hf : IsPrestarlikeOfOrder α f) (hg : IsStarlikeOfOrder α g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (hadamardProd f g) 0 z ≠ 0 := by
  have hne := hf.hadamardEval_one_sub_mul_dslope_ne_zero hg (w₀ := 0) (x₀ := 0)
    (mem_closedBall_self zero_le_one) (mem_closedBall_self zero_le_one) hz
  have hd : hadamardEval f z (fun w ↦ dslope g 0 w * (1 - 0 * w) * (1 - 0 * w)⁻¹) =
      dslope (hadamardProd f g) 0 z := by
    rw [hadamardEval_apply]; congr 2; ext w
    simp only [zero_mul, sub_zero, inv_one, mul_one]; exact id_mul_dslope hg.1.2.1 w
  exact fun h0 ↦ hne (hd.trans h0)

private lemma re_hadamardEval_cayley_pos {α : ℝ} {f g : ℂ → ℂ}
    (hf : IsPrestarlikeOfOrder α f) (hg : IsStarlikeOfOrder α g) (ζ : Circle)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (hadamardEval f z
        (fun w ↦ dslope g 0 w * ((1 + w * starRingEnd ℂ (ζ : ℂ)) /
          (1 - w * starRingEnd ℂ (ζ : ℂ)))) /
      dslope (hadamardProd f g) 0 z).re := by
  let Kζ : ℂ → ℂ := fun w ↦ (1 + w * starRingEnd ℂ (ζ : ℂ)) / (1 - w * starRingEnd ℂ (ζ : ℂ))
  have hK_diff : DifferentiableOn ℂ Kζ (Metric.ball 0 1) :=
    ((differentiableOn_const 1).add (differentiableOn_id.mul_const _)).div
      ((differentiableOn_const 1).sub (differentiableOn_id.mul_const _)) fun w hw ↦ by
        rw [mul_comm]; exact slitPlane_ne_zero (one_sub_conj_circle_mem_slitPlane ζ hw)
  have hd_g : DifferentiableOn ℂ (dslope g 0) (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg.1.1
  let N : ℂ → ℂ := fun u ↦ hadamardEval f u (fun w ↦ dslope g 0 w * Kζ w)
  let D : ℂ → ℂ := fun u ↦ dslope (hadamardProd f g) 0 u
  have hN_diff : DifferentiableOn ℂ N (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      (differentiableOn_hadamardProd hf.1.1 (differentiableOn_id.mul (hd_g.mul hK_diff)))
  have hD_diff : DifferentiableOn ℂ D (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      (differentiableOn_hadamardProd hf.1.1 hg.1.1)
  have hD_ne : ∀ u ∈ Metric.ball (0 : ℂ) 1, D u ≠ 0 :=
    fun u hu ↦ dslope_hadamardProd_ne_zero hf hg hu
  let Q : ℂ → ℂ := fun u ↦ N u / D u
  have hQ_cont : ContinuousOn (fun u ↦ (Q u).re) (Metric.ball 0 1) :=
    continuous_re.comp_continuousOn (hN_diff.div hD_diff hD_ne).continuousOn
  have hQ0 : (Q 0).re = 1 := by
    have hN0 : N 0 = 1 := hadamardEval_apply_zero hf.1.1 hf.1.2.2 (hd_g.mul hK_diff)
      (by simp [Kζ, dslope_same, hg.1.2.2])
    have hD0 : D 0 = 1 := by simp [D, dslope_same, (hf.1.hadamardProd hg.1).2.2]
    simp [Q, hN0, hD0]
  have hQ_re_ne_zero : ∀ u ∈ Metric.ball (0 : ℂ) 1, (Q u).re ≠ 0 := by
    intro u hu hre0; let s : ℝ := (Q u).im
    have hQu : Q u = (s : ℂ) * I := by apply Complex.ext <;> simp [s, hre0]
    have hD_eval : D u = hadamardEval f u (dslope g 0) := by
      rw [hadamardEval_apply]
      have hmul : (fun w ↦ w * dslope g 0 w) = g := funext (id_mul_dslope hg.1.2.1)
      rw [hmul]
    have hlin : hadamardEval f u (fun w ↦ dslope g 0 w * (Kζ w - (s : ℂ) * I)) = 0 := by
      have h1 : (1 : ℂ) * N u + (-(s : ℂ) * I) * D u = 0 := by
        have hND : N u = Q u * D u := (div_mul_cancel₀ (N u) (hD_ne u hu)).symm
        rw [hND, hQu]; ring
      rw [hD_eval, ← hadamardEval_linear (fun w ↦ dslope g 0 w * Kζ w) (dslope g 0) (1 : ℂ)
        (-(s : ℂ) * I) hf.1.1 (hd_g.mul hK_diff) hd_g hu] at h1
      exact (hadamardEval_congr fun w _ ↦ by ring).trans h1
    have h1is_ne : (1 : ℂ) - (s : ℂ) * I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this
    let w₀ : ℂ := -(((1 : ℂ) + (s : ℂ) * I) / ((1 : ℂ) - (s : ℂ) * I)) * starRingEnd ℂ (ζ : ℂ)
    have hw₀_norm : ‖w₀‖ = 1 := by
      have hconj : starRingEnd ℂ ((1 : ℂ) + (s : ℂ) * I) = (1 : ℂ) - (s : ℂ) * I := by
        simp [sub_eq_add_neg]
      have hnum_ne : (1 : ℂ) + (s : ℂ) * I ≠ 0 :=
        fun h0 ↦ h1is_ne (by rw [← hconj, h0, map_zero])
      dsimp only [w₀]
      rw [norm_mul, norm_neg, norm_div, ← hconj, norm_conj,
        div_self (norm_ne_zero_iff.mpr hnum_ne), norm_conj, Circle.norm_coe, mul_one]
    let T : ℂ → ℂ := fun w ↦ dslope g 0 w * (1 - w₀ * w) * (1 - starRingEnd ℂ (ζ : ℂ) * w)⁻¹
    have hT_diff : DifferentiableOn ℂ T (Metric.ball 0 1) :=
      (hd_g.mul ((differentiableOn_const 1).sub (differentiableOn_id.const_mul w₀))).mul <|
        (((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul _)).inv fun w hw ↦
          slitPlane_ne_zero (one_sub_conj_circle_mem_slitPlane ζ hw))
    have hker : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        dslope g 0 w * (Kζ w - (s : ℂ) * I) = ((1 : ℂ) - (s : ℂ) * I) * T w := fun w hw ↦ by
      have hden_ne := slitPlane_ne_zero (one_sub_conj_circle_mem_slitPlane ζ hw)
      dsimp only [Kζ, w₀, T]; rw [mul_comm w (starRingEnd ℂ (ζ : ℂ))]
      field_simp [hden_ne, h1is_ne]; ring
    have hmul_zero : ((1 : ℂ) - (s : ℂ) * I) * hadamardEval f u T = 0 := by
      rw [← hadamardEval_const_mul ((1 : ℂ) - (s : ℂ) * I) hf.1.1 hT_diff hu]
      exact (hadamardEval_congr fun w hw ↦ (hker w hw).symm).trans hlin
    exact hf.hadamardEval_one_sub_mul_dslope_ne_zero hg (mem_closedBall_zero_iff.mpr hw₀_norm.le)
      (by rw [mem_closedBall_zero_iff, norm_conj, Circle.norm_coe]) hu
      ((mul_eq_zero.mp hmul_zero).resolve_left h1is_ne)
  by_contra hle; push Not at hle
  obtain ⟨v, hv, hv0⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value hz
    (mem_ball_self one_pos) hQ_cont ⟨hle, by linarith [hQ0]⟩
  exact hQ_re_ne_zero v hv hv0

/-- **Ruscheweyh's disc convolution multiplier theorem**: for `f ∈ IsPrestarlikeOfOrder α`,
`g ∈ IsStarlikeOfOrder α`, and `h` holomorphic on `Metric.ball (0 : ℂ) 1` satisfying
`0 < (h w).re` for all `w ∈ Metric.ball (0 : ℂ) 1`, the ratio
`dslope (hadamardProd f (fun w ↦ g w * h w)) 0 z / dslope (hadamardProd f g) 0 z` has strictly
positive real part on `Metric.ball (0 : ℂ) 1`. -/
theorem re_dslope_hadamardProd_mul_div_gt {α : ℝ} {f g h : ℂ → ℂ}
    (hf : IsPrestarlikeOfOrder α f) (hg : IsStarlikeOfOrder α g)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (h w).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (dslope (hadamardProd f (fun w ↦ g w * h w)) 0 z /
      dslope (hadamardProd f g) 0 z).re := by
  have ha0 : 0 < (h 0).re := hh_re 0 (mem_ball_self one_pos)
  let a₀ : ℝ := (h 0).re; let b₀ : ℝ := (h 0).im
  let h₀ : ℂ → ℂ := fun w ↦ (a₀ : ℂ)⁻¹ * (h w - (b₀ : ℂ) * I)
  have hh₀_diff : DifferentiableOn ℂ h₀ (Metric.ball 0 1) :=
    ((hh.sub (differentiableOn_const _)).const_mul _)
  have hh₀_cara : IsNormalizedCaratheodory h₀ := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    refine ⟨⟨hh₀_diff, fun w hw ↦ ?_⟩, ?_⟩
    · dsimp only [h₀]
      rw [← ofReal_inv, re_ofReal_mul, show (h w - (b₀ : ℂ) * I).re = (h w).re by simp]
      exact (mul_pos (inv_pos.mpr ha0) (hh_re w hw)).le
    · dsimp only [h₀, a₀, b₀]
      have hsplit : h 0 - ((h 0).im : ℂ) * I = ((h 0).re : ℂ) := by apply Complex.ext <;> simp
      rw [hsplit, inv_mul_cancel₀ (ofReal_ne_zero.mpr ha0.ne')]
  obtain ⟨σ, _, hσ_rep⟩ := exists_isProbabilityMeasure_herglotzTransform_eq hh₀_cara
  have hd_g : DifferentiableOn ℂ (dslope g 0) (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg.1.1
  let Hζ : Circle → ℂ → ℂ := fun ζ w ↦
    dslope g 0 w * ((1 + w * starRingEnd ℂ (ζ : ℂ)) / (1 - w * starRingEnd ℂ (ζ : ℂ)))
  have hHζ_diff (ζ : Circle) : DifferentiableOn ℂ (Hζ ζ) (Metric.ball 0 1) :=
    hd_g.mul <| ((differentiableOn_const 1).add (differentiableOn_id.mul_const _)).div
      ((differentiableOn_const 1).sub (differentiableOn_id.mul_const _)) fun w hw ↦ by
        rw [mul_comm]; exact slitPlane_ne_zero (one_sub_conj_circle_mem_slitPlane ζ hw)
  have hint_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ∫ ζ : Circle, Hζ ζ w ∂σ = dslope g 0 w * h₀ w := fun w hw ↦ by
    dsimp only [Hζ]
    rw [integral_const_mul, ← herglotzTransform_eq_integral_conj σ w, ← hσ_rep w hw]
  have hInt_diff : DifferentiableOn ℂ (fun w ↦ ∫ ζ : Circle, Hζ ζ w ∂σ) (Metric.ball 0 1) :=
    (hd_g.mul hh₀_diff).congr fun w hw ↦ hint_eq w hw
  let r : ℝ := (‖z‖ + 1) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  let Sdom : Set (Circle × ℂ) := Set.univ ×ˢ Metric.sphere (0 : ℂ) r
  have hHζ_contOn : ContinuousOn (fun p : Circle × ℂ ↦ Hζ p.1 p.2) Sdom := by
    have hsp_ball : ∀ u ∈ Metric.sphere (0 : ℂ) r, u ∈ Metric.ball (0 : ℂ) 1 := fun u hu ↦ by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hu]; exact hr1
    have hconj_cont : ContinuousOn (fun p : Circle × ℂ ↦ starRingEnd ℂ (p.1 : ℂ)) Sdom :=
      ((continuous_conj.comp continuous_subtypeVal).comp continuous_fst).continuousOn
    have hd_comp : ContinuousOn (fun p : Circle × ℂ ↦ dslope g 0 p.2) Sdom :=
      hd_g.continuousOn.comp continuousOn_snd (fun p hp ↦ hsp_ball p.2 hp.2)
    refine hd_comp.mul <|
      (continuousOn_const.add (continuousOn_snd.mul hconj_cont)).div
      (continuousOn_const.sub (continuousOn_snd.mul hconj_cont)) fun p hp ↦ by
        rw [mul_comm]
        exact slitPlane_ne_zero (one_sub_conj_circle_mem_slitPlane p.1 (hsp_ball p.2 hp.2))
  have hHζ_cont : Continuous (fun p : Circle × Metric.sphere (0 : ℂ) r ↦ Hζ p.1 p.2) :=
    hHζ_contOn.comp_continuous (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      fun p ↦ ⟨Set.mem_univ p.1, p.2.property⟩
  have heval_h₀ : hadamardEval f z (fun w ↦ dslope g 0 w * h₀ w) =
      ∫ ζ : Circle, hadamardEval f z (Hζ ζ) ∂σ :=
    (hadamardEval_congr fun w hw ↦ (hint_eq w hw).symm).trans
      (hadamardEval_integral_circle hf.1.1 hf.1.2.1 σ hHζ_diff hInt_diff hz hHζ_cont)
  let D : ℂ := dslope (hadamardProd f g) 0 z
  have hD_ne : D ≠ 0 := dslope_hadamardProd_ne_zero hf hg hz
  let Rζ : Circle → ℂ := fun ζ ↦ hadamardEval f z (Hζ ζ) / D
  have hRζ_cont : Continuous Rζ := by
    rw [← continuousOn_univ]
    exact (continuousOn_hadamardEval_compact hf.1.1 hf.1.2.1 hz isCompact_univ
      (fun ζ _ ↦ hHζ_diff ζ) hHζ_contOn).div_const D
  have hRζ_int : Integrable Rζ σ :=
    hRζ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨ζ₀, _, hζ₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_re.comp hRζ_cont).continuousOn
  have hint_pos : 0 < (hadamardEval f z (fun w ↦ dslope g 0 w * h₀ w) / D).re := by
    rw [heval_h₀, ← integral_div]; change 0 < (∫ ζ : Circle, Rζ ζ ∂σ).re
    rw [show (∫ ζ : Circle, Rζ ζ ∂σ).re = ∫ ζ : Circle, (Rζ ζ).re ∂σ by
      simpa using (Complex.reCLM.integral_comp_comm hRζ_int).symm]
    have hle : ∫ _ : Circle, (Rζ ζ₀).re ∂σ ≤ ∫ ζ : Circle, (Rζ ζ).re ∂σ :=
      integral_mono (integrable_const _) hRζ_int.re fun ζ ↦ hζ₀_min (mem_univ ζ)
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact (re_hadamardEval_cayley_pos hf hg ζ₀ hz).trans_le hle
  have hgh_decomp : dslope (hadamardProd f (fun w ↦ g w * h w)) 0 z / D =
      (a₀ : ℂ) * (hadamardEval f z (fun w ↦ dslope g 0 w * h₀ w) / D) + (b₀ : ℂ) * I := by
    have hD_eval : D = hadamardEval f z (dslope g 0) := by
      rw [hadamardEval_apply]
      have hmul : (fun w ↦ w * dslope g 0 w) = g := funext (id_mul_dslope hg.1.2.1)
      rw [hmul]
    have hN_eval : dslope (hadamardProd f (fun w ↦ g w * h w)) 0 z =
        hadamardEval f z (fun w ↦ dslope g 0 w * h w) := by
      rw [hadamardEval_apply]; congr 2; ext w; rw [← mul_assoc, id_mul_dslope hg.1.2.1 w]
    have hh_lin : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        dslope g 0 w * h w = (a₀ : ℂ) * (dslope g 0 w * h₀ w) + ((b₀ : ℂ) * I) * dslope g 0 w :=
      fun w _ ↦ by
        dsimp only [h₀]; have ha0_ne : (a₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha0.ne'
        field_simp [ha0_ne]; ring
    rw [hN_eval, hadamardEval_congr hh_lin,
      hadamardEval_linear (fun w ↦ dslope g 0 w * h₀ w) (dslope g 0) (a₀ : ℂ) ((b₀ : ℂ) * I)
        hf.1.1 (hd_g.mul hh₀_diff) hd_g hz, ← hD_eval]
    field_simp [hD_ne]
  rw [hgh_decomp, add_re, re_ofReal_mul, show ((b₀ : ℂ) * I).re = 0 by simp, add_zero]
  exact mul_pos ha0 hint_pos

/-- Rotated and shifted half-plane form of Ruscheweyh's disc convolution multiplier theorem: if
`0 < (η * (h w - β)).re` for all `w ∈ Metric.ball (0 : ℂ) 1`, then
`0 < (η * (dslope (hadamardProd f (fun w ↦ g w * h w)) 0 z / dslope (hadamardProd f g) 0 z - β)).re`
for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_mul_sub_dslope_hadamardProd_mul_div_gt {α β : ℝ} {η : ℂ} {f g h : ℂ → ℂ}
    (hf : IsPrestarlikeOfOrder α f) (hg : IsStarlikeOfOrder α g)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_gt : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (η * (h w - (β : ℂ))).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (η * (dslope (hadamardProd f (fun w ↦ g w * h w)) 0 z /
      dslope (hadamardProd f g) 0 z - (β : ℂ))).re := by
  let h' : ℂ → ℂ := fun w ↦ η * (h w - (β : ℂ))
  have hh'_diff : DifferentiableOn ℂ h' (Metric.ball 0 1) :=
    (hh.sub (differentiableOn_const _)).const_mul η
  have hpos := re_dslope_hadamardProd_mul_div_gt hf hg hh'_diff hh_gt hz
  have hd_g : DifferentiableOn ℂ (dslope g 0) (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg.1.1
  have he1 : dslope (hadamardProd f (fun w ↦ g w * h' w)) 0 z =
      hadamardEval f z (fun w ↦ η * (dslope g 0 w * h w) + (-(η * (β : ℂ))) * dslope g 0 w) := by
    rw [hadamardEval_apply]; congr 2; ext w
    calc g w * (η * (h w - (β : ℂ))) = (w * dslope g 0 w) * (η * (h w - (β : ℂ))) := by
            rw [id_mul_dslope hg.1.2.1 w]
      _ = w * (η * (dslope g 0 w * h w) + (-(η * (β : ℂ))) * dslope g 0 w) := by ring
  have he2 : dslope (hadamardProd f (fun w ↦ g w * h w)) 0 z =
      hadamardEval f z (fun w ↦ dslope g 0 w * h w) := by
    rw [hadamardEval_apply]; congr 2; ext w; rw [← mul_assoc, id_mul_dslope hg.1.2.1 w]
  have he3 : dslope (hadamardProd f g) 0 z = hadamardEval f z (dslope g 0) := by
    rw [hadamardEval_apply]
    have hmul : (fun w ↦ w * dslope g 0 w) = g := funext (id_mul_dslope hg.1.2.1)
    rw [hmul]
  have hN' : dslope (hadamardProd f (fun w ↦ g w * h' w)) 0 z =
      η * (dslope (hadamardProd f (fun w ↦ g w * h w)) 0 z -
        (β : ℂ) * dslope (hadamardProd f g) 0 z) := by
    rw [he1, hadamardEval_linear (fun w ↦ dslope g 0 w * h w) (dslope g 0) η (-(η * (β : ℂ)))
      hf.1.1 (hd_g.mul hh) hd_g hz, ← he2, ← he3]; ring
  have hD_ne := dslope_hadamardProd_ne_zero hf hg hz
  have hquot : dslope (hadamardProd f (fun w ↦ g w * h' w)) 0 z / dslope (hadamardProd f g) 0 z =
      η * (dslope (hadamardProd f (fun w ↦ g w * h w)) 0 z /
        dslope (hadamardProd f g) 0 z - (β : ℂ)) := by
    rw [hN']; field_simp [hD_ne]
  rwa [hquot] at hpos

/-- Shifted half-plane form of Ruscheweyh's disc convolution multiplier theorem: if
`β < (h w).re` for all `w ∈ Metric.ball (0 : ℂ) 1`, then
`β < (dslope (hadamardProd f (fun w ↦ g w * h w)) 0 z / dslope (hadamardProd f g) 0 z).re`
for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_dslope_hadamardProd_mul_div_gt_of_gt {α β : ℝ} {f g h : ℂ → ℂ}
    (hf : IsPrestarlikeOfOrder α f) (hg : IsStarlikeOfOrder α g)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_gt : ∀ w ∈ Metric.ball (0 : ℂ) 1, β < (h w).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    β < (dslope (hadamardProd f (fun w ↦ g w * h w)) 0 z /
      dslope (hadamardProd f g) 0 z).re := by
  have hpos := re_mul_sub_dslope_hadamardProd_mul_div_gt (η := 1) hf hg hh (fun w hw ↦ by
    simpa only [one_mul, sub_re, ofReal_re, sub_pos] using hh_gt w hw) hz
  simpa only [one_mul, sub_re, ofReal_re, sub_pos] using hpos

private lemma hadamardProd_mul_deriv_eq {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hadamardProd f (fun w ↦ w * deriv g w) z = z * deriv (hadamardProd f g) z := by
  have h1 : hadamardProd f (fun w ↦ w * deriv g w) z = hadamardProd f (ruscheweyhOp 2 g) z :=
    hadamardProd_congr_ball (ruscheweyhOp_two_eqOn hg).symm hz
  have h2 : hadamardProd f (ruscheweyhOp 2 g) z = ruscheweyhOp 2 (hadamardProd f g) z := by
    rw [hadamardProd_comm f (ruscheweyhOp 2 g), ← ruscheweyhOp_hadamardProd_eqOn 2 hg hf hz,
      hadamardProd_comm g f]
  rw [h1, h2, ruscheweyhOp_two_eqOn (differentiableOn_hadamardProd hf hg) hz]

private lemma dslope_mul_deriv_eq {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hF0 : F 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hne : dslope F 0 z ≠ 0) :
    dslope (fun w ↦ w * deriv F w) 0 z / dslope F 0 z = logDerivNormalized F z := by
  have hd_F : DifferentiableOn ℂ (dslope F 0) (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hF
  have hderiv_F : deriv F z = dslope F 0 z + z * deriv (dslope F 0) z := by
    have hd := ((hasDerivAt_id' z).fun_mul
      ((hd_F.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)).deriv
    have hcongr : deriv F z = deriv (fun u ↦ u * dslope F 0 u) z :=
      congrArg (fun φ ↦ deriv φ z) (funext fun u ↦ (id_mul_dslope hF0 u).symm)
    rw [hcongr, hd]; ring
  have hdslope_wF' : dslope (fun w ↦ w * deriv F w) 0 z = deriv F z := by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same]
      have hF'_diff : DifferentiableAt ℂ (deriv F) 0 :=
        (hF.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      simpa using ((hasDerivAt_id' (0 : ℂ)).fun_mul hF'_diff.hasDerivAt).deriv
    · rw [dslope_of_ne _ hz0, slope_def_field]; simp [mul_div_cancel_left₀ _ hz0]
  rw [hdslope_wF', hderiv_F, logDerivNormalized_def]; field_simp [hne]

private lemma dslope_eqOn_of_eqOn_ball {F G : ℂ → ℂ}
    (heq : Set.EqOn F G (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope F 0 z = dslope G 0 z := by
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same, dslope_same,
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
      heq hz, heq (mem_ball_self one_pos)]

private lemma isStarlikeOfOrder_hadamardProd_of_le {α α' : ℝ} {f g : ℂ → ℂ}
    (hle : α ≤ α') (hf : IsPrestarlikeOfOrder α f) (hg_α' : IsStarlikeOfOrder α' g) :
    IsStarlikeOfOrder α' (hadamardProd f g) := by
  have hg_α : IsStarlikeOfOrder α g :=
    ⟨hg_α'.1, hg_α'.2.1, fun z hz ↦ hle.trans_lt (hg_α'.2.2 z hz)⟩
  have hfg_norm : IsNormalizedHolomorphicOn (Metric.ball 0 1) (hadamardProd f g) :=
    hf.1.hadamardProd hg_α'.1
  have hfg_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (hadamardProd f g) 0 z ≠ 0 :=
    fun z hz ↦ dslope_hadamardProd_ne_zero hf hg_α hz
  refine ⟨hfg_norm, hfg_ne, fun z hz ↦ ?_⟩
  let h : ℂ → ℂ := logDerivNormalized g
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos) hg_α'.1.1 hg_α'.2.1
  have hpos := re_dslope_hadamardProd_mul_div_gt_of_gt hf hg_α hh_diff hg_α'.2.2 hz
  have hgh_eq : Set.EqOn (fun w ↦ g w * h w) (fun w ↦ w * deriv g w) (Metric.ball 0 1) :=
    fun w hw ↦ by
      by_cases hw0 : w = 0
      · subst hw0; simp [h, hg_α'.1.2.1]
      · have hgw_ne : g w ≠ 0 := fun h0 ↦ by
          have hd0 := hg_α'.2.1 w hw
          rw [dslope_of_ne _ hw0, slope_def_field, hg_α'.1.2.1, sub_zero, sub_zero, h0,
            zero_div] at hd0
          exact hd0 rfl
        dsimp only [h]
        rw [logDerivNormalized_eq_mul_deriv_div
          (hg_α'.1.1.differentiableAt (isOpen_ball.mem_nhds hw)) hg_α'.1.2.1 hw0 hgw_ne]
        exact mul_div_cancel₀ _ hgw_ne
  have hhad_eq : Set.EqOn (hadamardProd f (fun w ↦ g w * h w))
      (fun u ↦ u * deriv (hadamardProd f g) u) (Metric.ball 0 1) := fun u hu ↦
    (hadamardProd_congr_ball hgh_eq hu).trans (hadamardProd_mul_deriv_eq hf.1.1 hg_α'.1.1 hu)
  have hdslope_eq : dslope (hadamardProd f (fun w ↦ g w * h w)) 0 z =
      dslope (fun u ↦ u * deriv (hadamardProd f g) u) 0 z := dslope_eqOn_of_eqOn_ball hhad_eq hz
  rwa [hdslope_eq, dslope_mul_deriv_eq hfg_norm.1 hfg_norm.2.1 hz (hfg_ne z hz)] at hpos

/-- **Hadamard action $\mathcal{R}_\alpha \odot \mathcal{S}_\alpha \subseteq \mathcal{S}_\alpha$**:
if `f ∈ IsPrestarlikeOfOrder α` and `g ∈ IsStarlikeOfOrder α`, then
`hadamardProd f g ∈ IsStarlikeOfOrder α`. -/
theorem IsPrestarlikeOfOrder.hadamardProd_isStarlikeOfOrder {α : ℝ} {f g : ℂ → ℂ}
    (hf : IsPrestarlikeOfOrder α f) (hg : IsStarlikeOfOrder α g) :
    IsStarlikeOfOrder α (hadamardProd f g) :=
  isStarlikeOfOrder_hadamardProd_of_le le_rfl hf hg

/-- **Hadamard convolution closure of `IsPrestarlikeOfOrder α`**: if
`f, g ∈ IsPrestarlikeOfOrder α`, then `hadamardProd f g ∈ IsPrestarlikeOfOrder α`. -/
theorem IsPrestarlikeOfOrder.hadamardProd {α : ℝ} {f g : ℂ → ℂ}
    (hf : IsPrestarlikeOfOrder α f) (hg : IsPrestarlikeOfOrder α g) :
    IsPrestarlikeOfOrder α (Complex.hadamardProd f g) := by
  let c : ℝ := 2 * (1 - α); refine ⟨hf.1.hadamardProd hg.1, ?_⟩
  have heq : Set.EqOn (Complex.hadamardProd f (ruscheweyhOp c g))
      (ruscheweyhOp c (Complex.hadamardProd f g)) (Metric.ball 0 1) := fun z hz ↦ by
    rw [hadamardProd_comm f (ruscheweyhOp c g),
      ← ruscheweyhOp_hadamardProd_eqOn c hg.1.1 hf.1.1 hz, hadamardProd_comm g f]
  exact (hf.hadamardProd_isStarlikeOfOrder hg.2).congr heq

/-- Order monotonicity for `IsStarlikeOfOrder`: if `α' ≤ α` and `g ∈ IsStarlikeOfOrder α`, then
`g ∈ IsStarlikeOfOrder α'`. -/
theorem IsStarlikeOfOrder.mono {α α' : ℝ} {g : ℂ → ℂ}
    (hg : IsStarlikeOfOrder α g) (hle : α' ≤ α) : IsStarlikeOfOrder α' g :=
  ⟨hg.1, hg.2.1, fun z hz ↦ hle.trans_lt (hg.2.2 z hz)⟩

/-- **Order monotonicity for `IsPrestarlikeOfOrder`** ($\mathcal{R}_\alpha \subseteq
\mathcal{R}_{\alpha'}$ for $\alpha \le \alpha' < 1$): if `f ∈ IsPrestarlikeOfOrder α`,
`α ≤ α'`, and `α' < 1`, then `f ∈ IsPrestarlikeOfOrder α'`. -/
theorem IsPrestarlikeOfOrder.mono {α α' : ℝ} {f : ℂ → ℂ}
    (hf : IsPrestarlikeOfOrder α f) (hle : α ≤ α') (hα' : α' < 1) :
    IsPrestarlikeOfOrder α' f := by
  let c' : ℝ := 2 * (1 - α')
  have hstar := isStarlikeOfOrder_hadamardProd_of_le hle hf (isStarlikeOfOrder_ruscheweyhKernel hα')
  refine ⟨hf.1, ?_⟩
  have hcomm : ruscheweyhOp c' f = Complex.hadamardProd f (ruscheweyhKernel c') :=
    Complex.hadamardProd_comm (ruscheweyhKernel c') f
  rwa [show 2 * (1 - α') = c' from rfl, hcomm]

/-- **Order monotonicity for `IsUniversallyPrestarlikeOfOrder`**
($\mathcal{R}_\alpha^{(\mathrm{u})} \subseteq \mathcal{R}_{\alpha'}^{(\mathrm{u})}$ for
$\alpha \le \alpha' < 1$). -/
theorem IsUniversallyPrestarlikeOfOrder.mono {α α' : ℝ} {f : ℂ → ℂ}
    (hf : IsUniversallyPrestarlikeOfOrder α f) (hle : α ≤ α') (hα' : α' < 1) :
    IsUniversallyPrestarlikeOfOrder α' f :=
  ⟨hf.1, fun t ht γ hγ hγt ↦ (hf.2 t ht γ hγ hγt).mono hle hα'⟩

end MultiplierAndClosure

/-! ### 4. Positive and negative witnesses -/

section Witnesses

private lemma dslope_add_mul_sq (a : ℂ) :
    dslope (fun z : ℂ ↦ z + a * z ^ 2) 0 = fun z ↦ 1 + a * z := by
  ext z; by_cases hz : z = 0
  · subst hz; rw [dslope_same]
    exact (((hasDerivAt_id' (0 : ℂ)).fun_add
      (((hasDerivAt_id' (0 : ℂ)).pow 2).const_mul a)).deriv).trans (by simp)
  · rw [dslope_of_ne _ hz, slope_def_field]; field_simp [hz]; ring

/-- Non-vacuity witness: `ruscheweyhKernel 1` (`z ↦ z (1 - z)⁻¹`) satisfies Hadamard self-closure
in `IsPrestarlikeOfOrder 0` and is distinct from `id`. -/
theorem exists_isPrestarlikeOfOrder_zero_hadamardProd_witness :
    ∃ f : ℂ → ℂ, IsPrestarlikeOfOrder 0 f ∧
      IsPrestarlikeOfOrder 0 (Complex.hadamardProd f f) ∧
      f (1 / 2 : ℂ) ≠ (1 / 2 : ℂ) := by
  refine ⟨ruscheweyhKernel 1, isPrestarlikeOfOrder_ruscheweyhKernel_one zero_lt_one, ?_, ?_⟩
  · exact (isPrestarlikeOfOrder_ruscheweyhKernel_one zero_lt_one).hadamardProd
      (isPrestarlikeOfOrder_ruscheweyhKernel_one zero_lt_one)
  · rw [ruscheweyhKernel_apply, ofReal_one, cpow_neg_one]; norm_num

/-- Sharpness witness for Hadamard action: convolving `ruscheweyhKernel 1` with `z ↦ z + 2 z^2`
leaves `IsStarlikeOfOrder α` for every `α : ℝ`. -/
theorem not_isStarlikeOfOrder_hadamardProd_add_two_mul_sq (α : ℝ) :
    ¬ IsStarlikeOfOrder α
      (Complex.hadamardProd (ruscheweyhKernel 1) (fun z : ℂ ↦ z + 2 * z ^ 2)) :=
  fun hs ↦ not_isStarlikeOfOrder_add_two_mul_sq α <| hs.congr <| by
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z + 2 * z ^ 2) (Metric.ball 0 1) :=
      differentiableOn_id.add ((differentiableOn_const 2).mul (differentiableOn_id.pow 2))
    exact ruscheweyhOp_one_eqOn hdiff (by simp)

/-- Strict separation witness for `IsPrestarlikeOfOrder.mono`: `z ↦ z + (1 / 3) * z ^ 2` belongs
to `IsPrestarlikeOfOrder (1 / 2)` but not to `IsPrestarlikeOfOrder 0`. -/
theorem exists_isPrestarlikeOfOrder_mono_strict_witness :
    ∃ f : ℂ → ℂ, IsPrestarlikeOfOrder (1 / 2) f ∧ ¬ IsPrestarlikeOfOrder 0 f := by
  let f : ℂ → ℂ := fun z ↦ z + (1 / 3 : ℂ) * z ^ 2; refine ⟨f, ?_, ?_⟩
  · rw [isPrestarlikeOfOrder_half_iff]
    have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
      differentiableOn_id.add ((differentiableOn_const _).mul (differentiableOn_id.pow 2))
    have hf_deriv : ∀ w : ℂ, deriv f w = 1 + (2 / 3 : ℂ) * w := fun w ↦
      (((hasDerivAt_id' w).fun_add
        (((hasDerivAt_id' w).pow 2).const_mul (1 / 3 : ℂ))).deriv).trans (by ring)
    have hf_norm : IsNormalizedHolomorphicOn (Metric.ball 0 1) f :=
      ⟨hf_diff, by simp [f], by simp [hf_deriv]⟩
    have hd : dslope f 0 = fun w : ℂ ↦ 1 + (1 / 3 : ℂ) * w := dslope_add_mul_sq (1 / 3)
    have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz h0 ↦ by
      rw [hd] at h0
      have h1 : ‖(1 / 3 : ℂ) * z‖ = 1 := by
        have : (1 / 3 : ℂ) * z = -1 := by linear_combination h0
        rw [this, norm_neg, norm_one]
      have h2 : ‖(1 / 3 : ℂ) * z‖ < 1 / 3 := by
        rw [norm_mul, norm_div, norm_one, norm_ofNat]; nlinarith [mem_ball_zero_iff.mp hz]
      linarith
    refine ⟨hf_norm, hne, fun z hz ↦ ?_⟩
    have hd' : deriv (dslope f 0) z = (1 / 3 : ℂ) := by
      rw [hd]
      exact (((hasDerivAt_id' z).const_mul (1 / 3 : ℂ)).const_add (1 : ℂ)).deriv.trans (by ring)
    rw [logDerivNormalized_def, hd', hd]; dsimp only
    have hden : (1 : ℂ) + (1 / 3 : ℂ) * z ≠ 0 := by simpa [hd] using hne z hz
    have hid : 2 * (1 + z * (1 / 3 : ℂ) / (1 + (1 / 3 : ℂ) * z)) - 1 =
        (1 + z) / (1 + (1 / 3 : ℂ) * z) := by
      rw [eq_div_iff hden, sub_mul, mul_assoc, add_mul, div_mul_cancel₀ _ hden]; ring
    have hconj : (1 + z) / (1 + (1 / 3 : ℂ) * z) =
        ((1 + z) * starRingEnd ℂ (1 + (1 / 3 : ℂ) * z)) /
          ((normSq (1 + (1 / 3 : ℂ) * z) : ℝ) : ℂ) := by
      rw [div_eq_div_iff hden (ofReal_ne_zero.mpr (normSq_pos.mpr hden).ne'),
        mul_assoc, mul_comm (starRingEnd ℂ _), mul_conj]
    have hnum : 0 < ((1 + z) * starRingEnd ℂ (1 + (1 / 3 : ℂ) * z)).re := by
      have hz1 : z.re * z.re + z.im * z.im < 1 := by
        have h := sq_lt_sq' (by linarith [norm_nonneg z]) (mem_ball_zero_iff.mp hz)
        rw [one_pow, ← normSq_eq_norm_sq, normSq_apply] at h; exact h
      have hre : ((1 + z) * starRingEnd ℂ (1 + (1 / 3 : ℂ) * z)).re =
          1 + (4 / 3 : ℝ) * z.re + (1 / 3 : ℝ) * (z.re * z.re + z.im * z.im) := by
        simp only [mul_re, add_re, one_re, div_ofNat_re, mul_im, add_im, one_im, div_ofNat_im,
          conj_re, conj_im]; ring
      have hre_ge : (-1 : ℝ) < z.re := by
        have := (abs_le.mp (abs_re_le_norm z)).1; linarith [mem_ball_zero_iff.mp hz]
      have hsq : (0 : ℝ) ≤ z.re * z.re + z.im * z.im :=
        add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      rw [hre]; nlinarith
    have hpos_re : 0 < (2 * (1 + z * (1 / 3 : ℂ) / (1 + (1 / 3 : ℂ) * z)) - 1).re := by
      rw [hid, hconj, div_ofReal_re]; exact div_pos hnum (normSq_pos.mpr hden)
    rw [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] at hpos_re; linarith
  · intro hp; have hs := hp.2; rw [show (2 : ℝ) * (1 - 0) = 2 by norm_num] at hs
    have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
      differentiableOn_id.add ((differentiableOn_const _).mul (differentiableOn_id.pow 2))
    have hderiv : ∀ w : ℂ, deriv f w = 1 + (2 / 3 : ℂ) * w := fun w ↦
      (((hasDerivAt_id' w).fun_add
        (((hasDerivAt_id' w).pow 2).const_mul (1 / 3 : ℂ))).deriv).trans (by ring)
    have hR2 : Set.EqOn (ruscheweyhOp 2 f) (fun w ↦ w + (2 / 3 : ℂ) * w ^ 2) (Metric.ball 0 1) :=
      fun w hw ↦ (ruscheweyhOp_two_eqOn hf_diff hw).trans (by dsimp only; rw [hderiv w]; ring)
    have hlt := (hs.congr hR2).2.2 (-3 / 4 : ℂ) (by rw [mem_ball_zero_iff]; norm_num)
    have hd := dslope_add_mul_sq (2 / 3)
    have hd' : deriv (dslope (fun w : ℂ ↦ w + (2 / 3 : ℂ) * w ^ 2) 0) (-3 / 4 : ℂ) =
        (2 / 3 : ℂ) := by
      rw [hd]
      exact (((hasDerivAt_id' (-3 / 4 : ℂ)).const_mul (2 / 3 : ℂ)).const_add (1 : ℂ)).deriv.trans
        (by ring)
    rw [logDerivNormalized_def, hd', hd] at hlt; norm_num at hlt

end Witnesses

end Complex

end
