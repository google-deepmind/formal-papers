module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.Prestarlike.StieltjesClass

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz

/-!
# Stieltjes Hadamard Continuation, Jack's Lemma, and Ruscheweyh Duality

Develops convolution and duality machinery on `Metric.ball (0 : ℂ) 1` and
$\mathbb{\Lambda} = \mathbb{C} \setminus [1, \infty)$:

1. **Stieltjes–Hadamard continuation**: for `f` holomorphic on `Complex.slitPlaneOne` and finite
   Borel measure `η` on `unitInterval`, `Complex.stieltjesHadamard f η` analytically continues
   `hadamardProd f (fun w ↦ w * unitStieltjesTransform η w)` to `Complex.slitPlaneOne`, giving
   unique holomorphic continuation of `hadamardProd f g` when `InUnitStieltjesClass (dslope g 0)`.
2. **Jack's Lemma and the Marx–Strohhäcker half-plane bound**: boundary derivative positivity at
   maximum modulus (`Complex.jacks_lemma`) and `1 / 2 < (dslope f 0 z).re` for every
   `f ∈ IsStarlikeOfOrder (1 / 2)`.
3. **Ruscheweyh duality kernel**: `Complex.ruscheweyhDualKernel` and the exact circle-duality
   characterization of `Complex.IsPrestarlikeOfOrder α` for all `α < 1`.
4. **Order-scaling squaring equivalence**: `Complex.isStarlikeOfOrder_iff_mul_dslope_sq` and
   `IsStarlikeOfOrder (1 / 2) f ↔ IsStarlikeOfOrder 0 (fun z ↦ z * dslope f 0 z ^ 2)`.

## Main declarations

- `Complex.stieltjesHadamard`, `Complex.hasDerivAt_stieltjesHadamard`,
  `Complex.differentiableOn_stieltjesHadamard`, `Complex.analyticOnNhd_stieltjesHadamard`,
  `Complex.isNormalizedHolomorphicOn_stieltjesHadamard`,
  `Complex.stieltjesHadamard_eqOn_hadamardProd`,
  `Complex.existsUnique_continuation_hadamardProd_of_inUnitStieltjesClass`.
- `Complex.jacks_lemma`, `Complex.IsStarlikeOfOrder.one_half_lt_re_dslope`,
  `Complex.IsStarlikeOfOrder.isNormalizedCaratheodory_two_mul_dslope_sub_one`.
- `Complex.ruscheweyhDualKernel`, `Complex.ruscheweyhDualKernel_hadamardProd_eqOn`,
  `Complex.isNormalizedHolomorphicOn_slitPlaneOne_ruscheweyhDualKernel`,
  `Complex.isPrestarlikeOfOrder_iff_forall_circle_dslope_ne_zero`,
  `Complex.isStarlikeOfOrder_half_iff_forall_circle_dslope_ne_zero`.
- `Complex.logDerivNormalized_mul_dslope_sq`, `Complex.isStarlikeOfOrder_iff_mul_dslope_sq`,
  `Complex.isStarlikeOfOrder_half_iff_sq_div_id_isStarlikeOfOrder_zero`,
  `Complex.not_isStarlikeOfOrder_half_ruscheweyhKernel_two`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### 1. Stieltjes–Hadamard continuation on `slitPlaneOne` -/

section StieltjesHadamard

private lemma mul_unitInterval_mem_slitPlaneOne {w : ℂ} (hw : w ∈ slitPlaneOne)
    (x : unitInterval) : w * (x : ℝ) ∈ slitPlaneOne := by
  simpa [Complex.real_smul, mul_comm] using
    starConvex_zero_slitPlaneOne hw (sub_nonneg.mpr x.property.2) x.property.1 (sub_add_cancel 1
        (x : ℝ))

private lemma exists_closedBall_mul_unitInterval_subset_slitPlaneOne {w₀ : ℂ}
    (hw₀ : w₀ ∈ slitPlaneOne) :
    ∃ δ > 0, ∀ w ∈ Metric.closedBall w₀ δ, ∀ x : unitInterval, w * (x : ℝ) ∈ slitPlaneOne := by
  let Φ : ℂ × unitInterval → ℂ := fun p ↦ p.1 * (p.2 : ℝ)
  have hΦ : Continuous Φ :=
    continuous_fst.mul (continuous_ofReal.comp (continuous_subtypeVal.comp continuous_snd))
  have hsub : ({w₀} : Set ℂ) ×ˢ (Set.univ : Set unitInterval) ⊆ Φ ⁻¹' slitPlaneOne := by
    rintro ⟨w, x⟩ ⟨hw, _⟩; rw [Set.mem_singleton_iff] at hw; subst hw
    exact mul_unitInterval_mem_slitPlaneOne hw₀ x
  obtain ⟨U, V, hU_open, _, hw₀U, hV_univ, hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_slitPlaneOne.preimage hΦ) hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open w₀ (by simpa using hw₀U)
  exact ⟨ε / 2, half_pos hε, fun w hw x ↦ @hUV (w, x)
    (Set.mem_prod.mpr ⟨hball (Metric.closedBall_subset_ball (half_lt_self hε) hw),
      hV_univ (Set.mem_univ x)⟩)⟩

/-- The Stieltjes–Hadamard integral transform `w ↦ ∫ x : unitInterval, w * dslope f 0 (w * x) ∂η`.
-/
def stieltjesHadamard (f : ℂ → ℂ) (η : Measure unitInterval) (w : ℂ) : ℂ :=
  ∫ x : unitInterval, w * dslope f 0 (w * (x : ℝ)) ∂η

theorem stieltjesHadamard_def (f : ℂ → ℂ) (η : Measure unitInterval) :
    stieltjesHadamard f η = fun w ↦ ∫ x : unitInterval, w * dslope f 0 (w * (x : ℝ)) ∂η := rfl

@[simp, grind =] theorem stieltjesHadamard_apply (f : ℂ → ℂ) (η : Measure unitInterval) (w : ℂ) :
    stieltjesHadamard f η w = ∫ x : unitInterval, w * dslope f 0 (w * (x : ℝ)) ∂η := rfl

theorem stieltjesHadamard_zero (f : ℂ → ℂ) (η : Measure unitInterval) :
    stieltjesHadamard f η 0 = 0 := by simp [stieltjesHadamard_apply]

/-- Pulling the factor `w` outside the Bochner integral in `Complex.stieltjesHadamard`. -/
theorem stieltjesHadamard_eq_mul_integral (f : ℂ → ℂ) (η : Measure unitInterval) (w : ℂ) :
    stieltjesHadamard f η w = w * ∫ x : unitInterval, dslope f 0 (w * (x : ℝ)) ∂η := by
  rw [stieltjesHadamard_apply, integral_const_mul]

/-- Evaluating `Complex.stieltjesHadamard` at `δ_0` yields `w ↦ w * deriv f 0`. -/
theorem stieltjesHadamard_dirac_zero (f : ℂ → ℂ) (w : ℂ) :
    stieltjesHadamard f (Measure.dirac 0) w = w * deriv f 0 := by simp [stieltjesHadamard_apply]

/-- Evaluating `Complex.stieltjesHadamard` at `δ_1` recovers `f` when `f 0 = 0`. -/
theorem stieltjesHadamard_dirac_one {f : ℂ → ℂ} (hf0 : f 0 = 0) (w : ℂ) :
    stieltjesHadamard f (Measure.dirac 1) w = f w := by
  rw [stieltjesHadamard_apply, integral_dirac]
  have hs := sub_smul_dslope f 0 w
  rw [sub_zero, smul_eq_mul, hf0, sub_zero] at hs; simpa using hs

/-- Differentiation under the integral sign for `Complex.stieltjesHadamard` on `slitPlaneOne`. -/
theorem hasDerivAt_stieltjesHadamard {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlaneOne)
    (η : Measure unitInterval) [IsFiniteMeasure η] {w : ℂ} (hw : w ∈ slitPlaneOne) :
    HasDerivAt (stieltjesHadamard f η)
      (∫ x : unitInterval,
        (dslope f 0 (w * (x : ℝ)) + w * (x : ℝ) * deriv (dslope f 0) (w * (x : ℝ))) ∂η) w := by
  have hg_diff := (differentiableOn_dslope (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne)).mpr
    hf
  have hg'_diff := hg_diff.deriv isOpen_slitPlaneOne
  obtain ⟨δ, hδ, hclosed⟩ := exists_closedBall_mul_unitInterval_subset_slitPlaneOne hw
  let F : ℂ → unitInterval → ℂ := fun u x ↦ u * dslope f 0 (u * (x : ℝ))
  let F' : ℂ → unitInterval → ℂ := fun u x ↦
    dslope f 0 (u * (x : ℝ)) + u * (x : ℝ) * deriv (dslope f 0) (u * (x : ℝ))
  let K : Set (ℂ × unitInterval) := Metric.closedBall w δ ×ˢ Set.univ
  let Φ : ℂ × unitInterval → ℂ := fun p ↦ p.1 * (p.2 : ℝ)
  have hΦ : Continuous Φ :=
    continuous_fst.mul (continuous_ofReal.comp (continuous_subtypeVal.comp continuous_snd))
  have hΦ_maps : Set.MapsTo Φ K slitPlaneOne := fun p hp ↦ hclosed p.1 hp.1 p.2
  have hF'_K : ContinuousOn (fun p : ℂ × unitInterval ↦ F' p.1 p.2) K :=
    (hg_diff.continuousOn.comp hΦ.continuousOn hΦ_maps).add
      (hΦ.continuousOn.mul (hg'_diff.continuousOn.comp hΦ.continuousOn hΦ_maps))
  obtain ⟨M, hM⟩ := (((isCompact_closedBall w δ).prod isCompact_univ).image_of_continuousOn
    hF'_K.norm).bddAbove
  have hF_cont (u : ℂ) (hu : u ∈ Metric.ball w δ) : Continuous (F u) :=
    continuous_const.mul (hg_diff.continuousOn.comp_continuous
      (continuous_const.mul (continuous_ofReal.comp continuous_subtypeVal)) fun x ↦
        hclosed u (Metric.ball_subset_closedBall hu) x)
  have hmul_w : Continuous (fun x : unitInterval ↦ w * (x : ℝ)) :=
    continuous_const.mul (continuous_ofReal.comp continuous_subtypeVal)
  have hw_mem : ∀ x : unitInterval, w * (x : ℝ) ∈ slitPlaneOne :=
    fun x ↦ hclosed w (Metric.mem_closedBall_self hδ.le) x
  have hF'_w : Continuous (F' w) := (hg_diff.continuousOn.comp_continuous hmul_w hw_mem).add
    (hmul_w.mul (hg'_diff.continuousOn.comp_continuous hmul_w hw_mem))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ : unitInterval ↦ M) (μ := η) (Metric.ball_mem_nhds w hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w hδ) fun u hu ↦
      (hF_cont u hu).aestronglyMeasurable)
    ((hF_cont w (Metric.mem_ball_self hδ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    hF'_w.aestronglyMeasurable
    (ae_of_all _ fun x u hu ↦ hM ⟨(u, x), ⟨Metric.ball_subset_closedBall hu, trivial⟩, rfl⟩)
    (integrable_const M)
    (ae_of_all _ fun x u hu ↦ by
      have hux := hclosed u (Metric.ball_subset_closedBall hu) x
      have hdg := (hg_diff.differentiableAt (isOpen_slitPlaneOne.mem_nhds hux)).hasDerivAt
      have hmul : HasDerivAt (fun v : ℂ ↦ v * (x : ℝ)) (x : ℝ) u := by
        simpa using (hasDerivAt_id' u).mul_const ((x : ℝ) : ℂ)
      exact ((hasDerivAt_id' u).fun_mul (hdg.comp u hmul)).congr_deriv (by
        change 1 * dslope f 0 (u * (x : ℝ)) + u * (deriv (dslope f 0) (u * (x : ℝ)) * (x : ℝ)) =
          dslope f 0 (u * (x : ℝ)) + u * (x : ℝ) * deriv (dslope f 0) (u * (x : ℝ))
        ring))).2

/-- `Complex.stieltjesHadamard f η` is complex differentiable on `Complex.slitPlaneOne`. -/
theorem differentiableOn_stieltjesHadamard {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlaneOne)
    (η : Measure unitInterval) [IsFiniteMeasure η] :
    DifferentiableOn ℂ (stieltjesHadamard f η) slitPlaneOne := fun _ hw ↦
  (hasDerivAt_stieltjesHadamard hf η hw).differentiableAt.differentiableWithinAt

/-- `Complex.stieltjesHadamard f η` is complex analytic on `Complex.slitPlaneOne`. -/
theorem analyticOnNhd_stieltjesHadamard {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlaneOne)
    (η : Measure unitInterval) [IsFiniteMeasure η] :
    AnalyticOnNhd ℂ (stieltjesHadamard f η) slitPlaneOne :=
  (differentiableOn_stieltjesHadamard hf η).analyticOnNhd isOpen_slitPlaneOne

/-- Derivative at `0` of `Complex.stieltjesHadamard f η`. -/
theorem deriv_stieltjesHadamard_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlaneOne)
    (η : Measure unitInterval) [IsFiniteMeasure η] :
    deriv (stieltjesHadamard f η) 0 = (η.real Set.univ : ℂ) * deriv f 0 := by
  rw [(hasDerivAt_stieltjesHadamard hf η zero_mem_slitPlaneOne).deriv]; simp [Complex.real_smul]

/-- Closure of `IsNormalizedHolomorphicOn slitPlaneOne` under `Complex.stieltjesHadamard` against
any probability measure on `unitInterval`. -/
theorem isNormalizedHolomorphicOn_stieltjesHadamard {f : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn slitPlaneOne f)
    (η : Measure unitInterval) [IsProbabilityMeasure η] :
    IsNormalizedHolomorphicOn slitPlaneOne (stieltjesHadamard f η) :=
  ⟨differentiableOn_stieltjesHadamard hf.1 η, stieltjesHadamard_zero f η, by
    rw [deriv_stieltjesHadamard_zero hf.1 η, hf.2.2]; simp⟩

private lemma hasSum_dslope_taylorCoeffZero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * z ^ n) (dslope f 0 z) := by
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * (0 : ℂ) ^ n)
        (∑ n ∈ Finset.range 1, taylorCoeffZero f (n + 1) * (0 : ℂ) ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        have hpos : n ≠ 0 := fun h ↦ by subst h; simp at hn
        simp [zero_pow hpos]
    simpa [dslope_same, taylorCoeffZero_one] using h0
  · have h := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hf hz)
    simp only [Finset.sum_range_one, taylorCoeffZero_zero, hf0, zero_mul, sub_zero] at h
    rw [dslope_of_ne _ hz0, slope_def_field, hf0, sub_zero, sub_zero]
    exact (h.div_const z).congr_fun fun n ↦ by
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hz0]

/-- On `Metric.ball (0 : ℂ) 1`, `Complex.stieltjesHadamard f η` agrees with the Hadamard product
`hadamardProd f (fun w ↦ w * unitStieltjesTransform η w)`. -/
theorem stieltjesHadamard_eqOn_hadamardProd {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlaneOne)
    (hf0 : f 0 = 0) (η : Measure unitInterval) [IsFiniteMeasure η] :
    Set.EqOn (stieltjesHadamard f η)
      (hadamardProd f (fun w ↦ w * unitStieltjesTransform η w)) (Metric.ball 0 1) := by
  let G : ℂ → ℂ := fun w ↦ w * unitStieltjesTransform η w
  have hf_ball := hf.mono ball_zero_one_subset_slitPlaneOne
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := differentiableOn_id.mul
    ((differentiableOn_unitStieltjesTransform η).mono ball_zero_one_subset_slitPlaneOne)
  have hG_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (match n with
        | 0 => (0 : ℂ)
        | k + 1 => ((∫ x : unitInterval, (x : ℝ) ^ k ∂η : ℝ) : ℂ)) * w ^ n) (G w) := fun w hw ↦
    (hasSum_nat_add_iff' 1).mp (by
      simpa [Finset.sum_range_one, G, pow_succ, mul_comm, mul_left_comm, mul_assoc] using
        (hasSum_unitStieltjesTransform_ball η hw).mul_left w)
  have hG_coeff_zero : taylorCoeffZero G 0 = 0 := taylorCoeffZero_eq_of_hasSum_on_ball hG_sum 0
  have hG_coeff_succ (n : ℕ) :
      taylorCoeffZero G (n + 1) = ((∫ x : unitInterval, (x : ℝ) ^ n ∂η : ℝ) : ℂ) :=
    taylorCoeffZero_eq_of_hasSum_on_ball hG_sum (n + 1)
  have hd_diff := (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
    hf_ball
  have hd_coeff (n : ℕ) : taylorCoeffZero (dslope f 0) n = taylorCoeffZero f (n + 1) :=
    taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hw ↦ hasSum_dslope_taylorCoeffZero hf_ball hf0 hw) n
  intro w hw
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ * ‖w‖ ^ n) := by
    have hlt := (show (‖w‖₊ : ℝ≥0∞) < 1 by exact_mod_cast hw1).trans_le
      (hasFPowerSeriesOnBall_taylorCoeffZero hd_diff).r_le
    simpa [FormalMultilinearSeries.ofScalars_norm, hd_coeff] using
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero (dslope f 0))).summable_norm_mul_pow hlt
  have hint (n : ℕ) :
      Integrable (fun x : unitInterval ↦ taylorCoeffZero f (n + 1) * (w * (x : ℝ)) ^ n) η :=
    (continuous_const.mul ((continuous_const.mul
      (continuous_ofReal.comp continuous_subtypeVal)).pow n)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hbound : Summable (fun n : ℕ ↦
      ∫ x : unitInterval, ‖taylorCoeffZero f (n + 1) * (w * (x : ℝ)) ^ n‖ ∂η) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hnorm_sum.mul_left (η.real Set.univ))
    refine (integral_mono (hint n).norm (integrable_const (‖taylorCoeffZero f (n + 1)‖ * ‖w‖ ^ n))
      fun x ↦ ?_).trans_eq (by simp [integral_const, smul_eq_mul])
    dsimp only
    rw [norm_mul, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg x.property.1, mul_pow, ←
        mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg w) n))
      (pow_le_one₀ x.property.1 x.property.2)
  have hswap := hasSum_integral_of_summable_integral_norm hint hbound
  have htsum_eq : (∫ x : unitInterval,
      ∑' n : ℕ, taylorCoeffZero f (n + 1) * (w * (x : ℝ)) ^ n ∂η) =
      ∫ x : unitInterval, dslope f 0 (w * (x : ℝ)) ∂η :=
    integral_congr_ae (ae_of_all _ fun x ↦ (hasSum_dslope_taylorCoeffZero hf_ball hf0 (by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg x.property.1]
      exact (mul_le_of_le_one_right (norm_nonneg w) x.property.2).trans_lt hw1)).tsum_eq)
  rw [htsum_eq] at hswap
  have hmul_sum : HasSum (fun n : ℕ ↦
      taylorCoeffZero f (n + 1) * taylorCoeffZero G (n + 1) * w ^ (n + 1))
      (stieltjesHadamard f η w) := by
    rw [stieltjesHadamard_eq_mul_integral]
    refine (hswap.mul_left w).congr_fun fun n ↦ ?_
    have hfn : (fun x : unitInterval ↦ taylorCoeffZero f (n + 1) * (w * (x : ℝ)) ^ n) =
        fun x : unitInterval ↦ (taylorCoeffZero f (n + 1) * w ^ n) * (((x : ℝ) ^ n : ℝ) : ℂ) := by
      ext x; rw [mul_pow, ofReal_pow]; ring
    rw [hfn, integral_const_mul, integral_complex_ofReal, hG_coeff_succ n, pow_succ]; ring
  have hhad := (hasSum_nat_add_iff' 1).mpr (hasSum_hadamardProd hf_ball hG_diff hw)
  simp only [Finset.sum_range_one, hG_coeff_zero, mul_zero, zero_mul, sub_zero] at hhad
  exact hmul_sum.unique hhad

/-- **Unique holomorphic continuation of Stieltjes–Hadamard products on `slitPlaneOne`**: if
`f, g ∈ IsNormalizedHolomorphicOn slitPlaneOne` and `InUnitStieltjesClass (dslope g 0)`, then
`hadamardProd f g` admits a unique holomorphic continuation to `Complex.slitPlaneOne`, which
moreover belongs to `IsNormalizedHolomorphicOn slitPlaneOne`. -/
theorem existsUnique_continuation_hadamardProd_of_inUnitStieltjesClass {f g : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn slitPlaneOne f)
    (hg : IsNormalizedHolomorphicOn slitPlaneOne g)
    (hT : InUnitStieltjesClass (dslope g 0)) :
    ∃ H : ℂ → ℂ, IsNormalizedHolomorphicOn slitPlaneOne H ∧
      Set.EqOn H (hadamardProd f g) (Metric.ball 0 1) ∧
      ∀ H' : ℂ → ℂ, DifferentiableOn ℂ H' slitPlaneOne →
        Set.EqOn H' (hadamardProd f g) (Metric.ball 0 1) →
        Set.EqOn H' H slitPlaneOne := by
  obtain ⟨η, hprob, hEq⟩ := hT
  have hEq_g : Set.EqOn g (fun w ↦ w * unitStieltjesTransform η w) (Metric.ball 0 1) :=
    fun w hw ↦ by
      have hs := sub_smul_dslope g 0 w
      rw [sub_zero, smul_eq_mul, hg.2.1, sub_zero] at hs
      rw [← hs, hEq (ball_zero_one_subset_slitPlaneOne hw)]
  have hhad_eq : Set.EqOn (hadamardProd f (fun w ↦ w * unitStieltjesTransform η w))
      (hadamardProd f g) (Metric.ball 0 1) := fun w _ ↦ by
    have hev : g =ᶠ[𝓝 (0 : ℂ)] (fun u ↦ u * unitStieltjesTransform η u) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) hEq_g
    simp only [hadamardProd_apply]; congr 1 with n
    rw [taylorCoeffZero_def (fun u ↦ u * unitStieltjesTransform η u), taylorCoeffZero_def g,
      hev.iteratedDeriv_eq]
  have hball := (stieltjesHadamard_eqOn_hadamardProd hf.1 hf.2.1 η).trans hhad_eq
  refine ⟨stieltjesHadamard f η, isNormalizedHolomorphicOn_stieltjesHadamard hf η, hball,
    fun H' hH'diff hH'ball ↦
      (hH'diff.analyticOnNhd isOpen_slitPlaneOne).eqOn_of_preconnected_of_eventuallyEq
        (analyticOnNhd_stieltjesHadamard hf.1 η) isConnected_slitPlaneOne.isPreconnected
        zero_mem_slitPlaneOne
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) (hH'ball.trans hball.symm))⟩

end StieltjesHadamard

/-! ### 2. Jack's Lemma and the Marx–Strohhäcker half-plane bound -/

section JacksLemma

private lemma hasDerivAt_normSq_comp {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (starRingEnd ℂ (u t) * u').re) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add]; ring

private lemma re_inv_one_sub_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    ((1 - w)⁻¹).re = 1 / 2 := by
  have hns_w : normSq w = 1 := by rw [normSq_eq_norm_sq, hw, one_pow]
  have hns : normSq (1 - w) = 2 * (1 - w.re) := by
    have h : normSq (1 - w) = 1 - 2 * w.re + normSq w := by
      simp only [normSq_apply, sub_re, one_re, sub_im, one_im, zero_sub]; ring
    linarith
  have hpos : 0 < 1 - w.re := by linarith [normSq_pos.mpr (sub_ne_zero.mpr hw1.symm)]
  rw [inv_re, sub_re, one_re, hns]; field_simp [hpos.ne']

private lemma normSq_one_sub_inv_eq {q : ℂ} (hq : q ≠ 0) :
    normSq (1 - q⁻¹) = 1 - (2 * q.re - 1) / normSq q := by
  have hpos : 0 < normSq q := normSq_pos.mpr hq
  have h1 : normSq (1 - q⁻¹) = 1 - 2 * (q⁻¹).re + normSq (q⁻¹) := by
    simp only [normSq_apply, sub_re, one_re, sub_im, one_im, zero_sub]; ring
  rw [h1, inv_re, map_inv₀]; field_simp [hpos.ne']; ring

/-- **Jack's Lemma (1971)**: if `ω : ℂ → ℂ` is holomorphic on `Metric.ball 0 R` with `ω 0 = 0`
and `‖ω ·‖` attains its maximum on `Metric.closedBall 0 r` (`0 < r < R`) at a boundary point `z₀`
(`‖z₀‖ = r`) with `ω z₀ ≠ 0`, then `z₀ * deriv ω z₀ / ω z₀` is a real number `k ≥ 1`. -/
theorem jacks_lemma {ω : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 R)) (hω0 : ω 0 = 0)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = r)
    (hmax : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r) z₀) (hωz₀ : ω z₀ ≠ 0) :
    ∃ k : ℝ, 1 ≤ k ∧ z₀ * deriv ω z₀ / ω z₀ = (k : ℂ) := by
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hz₀ ▸ hr)
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hz₀]; exact hrR
  have hω_at : DifferentiableAt ℂ ω z₀ := hω.differentiableAt (isOpen_ball.mem_nhds hz₀_mem)
  set u : ℂ := z₀ * deriv ω z₀ / ω z₀
  have hu_mul : z₀ * deriv ω z₀ = u * ω z₀ := (div_mul_cancel₀ _ hωz₀).symm
  have hu_im : u.im = 0 := by
    let γ : ℝ → ℂ := fun θ ↦ z₀ * exp ((θ : ℂ) * I)
    have hγ0 : γ 0 = z₀ := by simp [γ]
    have hexp : HasDerivAt (fun θ : ℝ ↦ exp ((θ : ℂ) * I)) I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
    have hcomp_d : HasDerivAt (fun θ : ℝ ↦ ω (γ θ)) ((z₀ * I) * deriv ω z₀) 0 :=
      (hγ0.symm ▸ hω_at.hasDerivAt : HasDerivAt ω (deriv ω z₀) (γ 0)).scomp 0 (hexp.const_mul z₀)
    have hφ_max : IsLocalMax (fun θ : ℝ ↦ normSq (ω (γ θ))) 0 :=
      Filter.Eventually.of_forall fun θ ↦ by
        simp only [hγ0, normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hmax (by
          rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, hz₀])) 2
    have hzero := hφ_max.hasDerivAt_eq_zero (hasDerivAt_normSq_comp hcomp_d)
    rw [hγ0] at hzero
    have hcz : starRingEnd ℂ (ω z₀) * ω z₀ = (normSq (ω z₀) : ℂ) := by rw [mul_comm, mul_conj]
    have halg : starRingEnd ℂ (ω z₀) * ((z₀ * I) * deriv ω z₀) =
        (normSq (ω z₀) : ℂ) * (I * u) := by
      calc starRingEnd ℂ (ω z₀) * ((z₀ * I) * deriv ω z₀)
          = starRingEnd ℂ (ω z₀) * (I * (u * ω z₀)) := by rw [← hu_mul]; ring
        _ = (normSq (ω z₀) : ℂ) * (I * u) := by linear_combination (I * u) * hcz
    rw [halg, re_ofReal_mul, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub] at hzero
    nlinarith [normSq_pos.mpr hωz₀]
  have hu_re : 1 ≤ u.re := by
    have hg_diff := (differentiableOn_dslope (isOpen_ball.mem_nhds
      (mem_ball_self (hr.trans hrR)))).mpr hω
    have hg_at := hg_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_mem)
    have hg_z₀ : dslope ω 0 z₀ = ω z₀ / z₀ := by
      rw [dslope_of_ne _ hz₀_ne, slope_def_field, hω0, sub_zero, sub_zero]
    have hg_z₀_ne : dslope ω 0 z₀ ≠ 0 := by rw [hg_z₀]; exact div_ne_zero hωz₀ hz₀_ne
    have hmaps : Set.MapsTo ω (Metric.ball 0 r) (Metric.closedBall (ω 0) ‖ω z₀‖) := fun z hz ↦ by
      rw [hω0, mem_closedBall_zero_iff]; exact hmax (Metric.ball_subset_closedBall hz)
    have hschwarz : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖dslope ω 0 z‖ ≤ ‖dslope ω 0 z₀‖ := fun z hz ↦ by
      simpa [hg_z₀, norm_div, hz₀] using
        norm_dslope_le_div_of_mapsTo_ball (hω.mono (Metric.ball_subset_ball hrR.le)) hmaps hz
    let ψ : ℝ → ℝ := fun t ↦ normSq (dslope ω 0 ((t : ℂ) * z₀))
    have hray_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z₀) z₀ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const z₀
    have hg_1 : HasDerivAt (dslope ω 0) (deriv (dslope ω 0) z₀) (((1 : ℝ) : ℂ) * z₀) := by
      simpa using hg_at.hasDerivAt
    have hψ_d : HasDerivAt ψ
        (2 * (starRingEnd ℂ (dslope ω 0 z₀) * (z₀ * deriv (dslope ω 0) z₀)).re) 1 := by
      simpa using hasDerivAt_normSq_comp (hg_1.scomp (1 : ℝ) hray_d)
    have hslope_tendsto :
        Tendsto (slope ψ 1) (𝓝[<] (1 : ℝ))
          (𝓝 (2 * (starRingEnd ℂ (dslope ω 0 z₀) * (z₀ * deriv (dslope ω 0) z₀)).re)) :=
      (hasDerivAt_iff_tendsto_slope.mp hψ_d).mono_left
        (nhdsWithin_mono 1 fun _ ht ↦ ne_of_lt ht)
    have hslope_nonneg : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 ≤ slope ψ 1 t := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      have htz_mem : (t : ℂ) * z₀ ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le, hz₀]
        exact mul_lt_of_lt_one_left hr ht.2
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (by
        simp only [ψ, ofReal_one, one_mul, normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hschwarz _ htz_mem) 2)) (sub_nonpos.mpr ht.2.le)
    have hd_nonneg := ge_of_tendsto hslope_tendsto hslope_nonneg
    have hlog : 1 + z₀ * deriv (dslope ω 0) z₀ / dslope ω 0 z₀ = u := by
      simpa [logDerivNormalized_def] using logDerivNormalized_eq_mul_deriv_div hω_at hω0 hz₀_ne hωz₀
    have hdg_mul : z₀ * deriv (dslope ω 0) z₀ = (u - 1) * dslope ω 0 z₀ := by
      rw [← div_mul_cancel₀ (z₀ * deriv (dslope ω 0) z₀) hg_z₀_ne, eq_sub_of_add_eq' hlog]
    have hcz : starRingEnd ℂ (dslope ω 0 z₀) * dslope ω 0 z₀ = (normSq (dslope ω 0 z₀) : ℂ) := by
      rw [mul_comm, mul_conj]
    have halg : starRingEnd ℂ (dslope ω 0 z₀) * (z₀ * deriv (dslope ω 0) z₀) =
        (normSq (dslope ω 0 z₀) : ℂ) * (u - 1) := by
      rw [hdg_mul]; linear_combination (u - 1) * hcz
    rw [halg, re_ofReal_mul, sub_re, one_re] at hd_nonneg
    nlinarith [normSq_pos.mpr hg_z₀_ne]
  exact ⟨u.re, hu_re, Complex.ext rfl (by simp [hu_im])⟩

/-- Active witness for `Complex.jacks_lemma` on `ω z = z ^ 2` (`k = 2 ≥ 1`). -/
theorem exists_jacks_lemma_witness :
    ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (Metric.ball 0 1) ∧ ω 0 = 0 ∧
      IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 (1 / 2)) (1 / 2 : ℂ) ∧
      (1 / 2 : ℂ) * deriv ω (1 / 2 : ℂ) / ω (1 / 2 : ℂ) = 2 := by
  refine ⟨fun z ↦ z ^ 2, differentiableOn_id.pow 2, by simp, fun z hz ↦ ?_, ?_⟩
  · rw [mem_closedBall_zero_iff] at hz
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    simp only [norm_pow, hnorm]; exact pow_le_pow_left₀ (norm_nonneg z) hz 2
  · have hd : HasDerivAt (fun z : ℂ ↦ z ^ 2) ((1 : ℂ) * (1 / 2 : ℂ) + (1 / 2 : ℂ) * 1)
        (1 / 2 : ℂ) :=
      ((hasDerivAt_id' (1 / 2 : ℂ)).fun_mul (hasDerivAt_id' (1 / 2 : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ sq _)
    rw [hd.deriv]; norm_num

/-- Sharpness of `ω 0 = 0` in `Complex.jacks_lemma`: `ω z = 1` attains its maximum on
`Metric.closedBall 0 (1 / 2)` at `1 / 2`, yet `z₀ * deriv ω z₀ / ω z₀ = 0 ∉ [1, ∞)`. -/
theorem not_exists_real_ge_one_mul_deriv_div_const_one :
    ¬ ∃ k : ℝ, 1 ≤ k ∧
      (1 / 2 : ℂ) * deriv (fun _ : ℂ ↦ (1 : ℂ)) (1 / 2 : ℂ) / (1 : ℂ) = (k : ℂ) := by
  rintro ⟨k, hk, heq⟩; simp only [deriv_const, mul_zero, zero_div] at heq
  linarith [ofReal_eq_zero.mp heq.symm]

/-- **Marx–Strohhäcker half-plane bound for $\mathcal{S}_{1/2}$**: every starlike function of order
`1 / 2` satisfies `1 / 2 < (dslope f 0 z).re` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem IsStarlikeOfOrder.one_half_lt_re_dslope {f : ℂ → ℂ} (hf : IsStarlikeOfOrder (1 / 2) f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 / 2 < (dslope f 0 z).re := by
  by_contra hle; push Not at hle
  let p : ℂ → ℂ := dslope f 0
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf.1.1
  have hp0 : p 0 = 1 := by simp [p, dslope_same, hf.1.2.2]
  have hp_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, p w ≠ 0 := hf.2.1
  let ω : ℂ → ℂ := fun w ↦ 1 - (p w)⁻¹
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (differentiableOn_const (1 : ℂ)).sub (hp_diff.inv hp_ne)
  have hω0 : ω 0 = 0 := by simp [ω, hp0]
  have hnorm_ge_iff : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 ≤ ‖ω w‖ ↔ (p w).re ≤ 1 / 2 := fun w hw ↦ by
    have hpos : 0 < normSq (p w) := normSq_pos.mpr (hp_ne w hw)
    have hsq : 1 ≤ ‖ω w‖ ↔ 1 ≤ normSq (ω w) := by
      rw [normSq_eq_norm_sq]
      exact ⟨fun h ↦ by nlinarith [norm_nonneg (ω w)], fun h ↦ by nlinarith [norm_nonneg (ω w)]⟩
    rw [hsq, normSq_one_sub_inv_eq (hp_ne w hw)]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 : (2 * (p w).re - 1) / normSq (p w) ≤ 0 := by linarith
      have h1 : 2 * (p w).re - 1 ≤ 0 :=
        (div_nonpos_iff.mp h0).elim (fun h' ↦ by linarith) (fun h' ↦ h'.1)
      linarith
    · linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : 2 * (p w).re - 1 ≤ 0) hpos.le]
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let S : Set ℂ := {w ∈ Metric.closedBall (0 : ℂ) ‖z‖ | 1 ≤ ‖ω w‖}
  have hω_cont : ContinuousOn (fun w ↦ ‖ω w‖) (Metric.closedBall 0 ‖z‖) :=
    (hω_diff.mono (Metric.closedBall_subset_ball hz_norm)).continuousOn.norm
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : ℂ) ‖z‖).of_isClosed_subset
    (hω_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) fun _ hw ↦ hw.1
  have hz_S : z ∈ S := ⟨mem_closedBall_zero_iff.mpr le_rfl, (hnorm_ge_iff z hz).mpr hle⟩
  obtain ⟨z₀, hz₀_S, hz₀_min⟩ := hS_compact.exists_isMinOn ⟨z, hz_S⟩ continuous_norm.continuousOn
  set r : ℝ := ‖z₀‖
  have hr_pos : 0 < r := by
    by_contra h0
    have hz₀0 : z₀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg z₀))
    have h1 := hz₀_S.2; rw [hz₀0, hω0, norm_zero] at h1; norm_num at h1
  have hr_lt : r < 1 := (mem_closedBall_zero_iff.mp hz₀_S.1).trans_lt hz_norm
  have hball_le : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖ω w‖ ≤ 1 := fun w hw ↦ by
    have hw_lt : ‖w‖ < r := mem_ball_zero_iff.mp hw
    by_contra hgt; push Not at hgt
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) ‖z‖ :=
      mem_closedBall_zero_iff.mpr (hw_lt.le.trans (mem_closedBall_zero_iff.mp hz₀_S.1))
    have hmin : r ≤ ‖w‖ := hz₀_min ⟨hw_cb, hgt.le⟩
    linarith
  have hclosed_le : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖ω w‖ ≤ 1 := fun w hw ↦ by
    have hcont : ContinuousOn (fun u ↦ ‖ω u‖) (Metric.closedBall 0 r) :=
      (hω_diff.mono (Metric.closedBall_subset_ball hr_lt)).continuousOn.norm
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
      ((closure_ball (0 : ℂ) hr_pos.ne').symm ▸ hw)
    exact le_of_tendsto
      ((hcont w hw).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hu_mem n))))
      (Eventually.of_forall fun n ↦ hball_le (u n) (hu_mem n))
  have hωz₀_norm : ‖ω z₀‖ = 1 :=
    le_antisymm (hclosed_le z₀ (mem_closedBall_zero_iff.mpr le_rfl)) hz₀_S.2
  have hmax : IsMaxOn (fun w ↦ ‖ω w‖) (Metric.closedBall 0 r) z₀ := fun w hw ↦
    (hclosed_le w hw).trans_eq hωz₀_norm.symm
  have hωz₀_ne : ω z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨k, hk1, hk_eq⟩ := jacks_lemma hr_pos hr_lt hω_diff hω0 rfl hmax hωz₀_ne
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hz_norm hz₀_S.1
  have h1ω_ne : 1 - ω z₀ ≠ 0 := by simpa [ω] using inv_ne_zero (hp_ne z₀ hz₀_ball)
  have hωz₀_ne_one : ω z₀ ≠ 1 := fun h ↦ h1ω_ne (by rw [h, sub_self])
  have hp_eq_inv : p =ᶠ[𝓝 z₀] fun w ↦ (1 - ω w)⁻¹ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_ball) fun w _ ↦ by simp [ω]
  have hsub : HasDerivAt (fun w ↦ 1 - ω w) (-deriv ω z₀) z₀ := by
    simpa using (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt.const_sub 1
  have hdp : deriv p z₀ = deriv ω z₀ / (1 - ω z₀) ^ 2 := by
    rw [hp_eq_inv.deriv_eq, (hsub.fun_inv h1ω_ne).deriv, neg_neg]
  have hlog_eq : logDerivNormalized f z₀ = 1 + (k : ℂ) * ((1 - ω z₀)⁻¹ - 1) := by
    have hmul : z₀ * deriv ω z₀ = (k : ℂ) * ω z₀ := (div_eq_iff hωz₀_ne).mp hk_eq
    have hfrac : ω z₀ / (1 - ω z₀) = (1 - ω z₀)⁻¹ - 1 := by field_simp [h1ω_ne]; ring
    rw [logDerivNormalized_def]
    change 1 + z₀ * deriv p z₀ / p z₀ = 1 + (k : ℂ) * ((1 - ω z₀)⁻¹ - 1)
    rw [hdp, hp_eq_inv.self_of_nhds, ← hfrac]; field_simp [h1ω_ne]; linear_combination hmul
  have hre_log : (logDerivNormalized f z₀).re = 1 - k / 2 := by
    rw [hlog_eq, add_re, one_re, re_ofReal_mul, sub_re, one_re,
      re_inv_one_sub_of_norm_eq_one hωz₀_norm hωz₀_ne_one]; ring
  linarith [hf.2.2 z₀ hz₀_ball]

/-- For `f ∈ IsStarlikeOfOrder (1 / 2)`, `z ↦ 2 * dslope f 0 z - 1` belongs to the normalized
Carathéodory class. -/
theorem IsStarlikeOfOrder.isNormalizedCaratheodory_two_mul_dslope_sub_one {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    IsNormalizedCaratheodory (fun z ↦ 2 * dslope f 0 z - 1) := by
  have hd := (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf.1.1
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨⟨((differentiableOn_const (2 : ℂ)).mul hd).sub (differentiableOn_const 1),
    fun z hz ↦ ?_⟩, by rw [dslope_same, hf.1.2.2]; norm_num⟩
  simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
  linarith [hf.one_half_lt_re_dslope hz]

end JacksLemma

/-! ### 3. Ruscheweyh duality kernel and circle-duality characterization -/

section RuscheweyhDuality

/-- The Ruscheweyh duality kernel $k_{c, \zeta}(z) = z (1 - \zeta^{-1} z) (1 - z)^{-(c + 1)}$. -/
def ruscheweyhDualKernel (c : ℝ) (ζ : ℂ) (z : ℂ) : ℂ :=
  z * (1 - ζ⁻¹ * z) * (1 - z) ^ (-((c + 1 : ℝ) : ℂ))

theorem ruscheweyhDualKernel_def (c : ℝ) (ζ : ℂ) :
    ruscheweyhDualKernel c ζ = fun z ↦ z * (1 - ζ⁻¹ * z) * (1 - z) ^ (-((c + 1 : ℝ) : ℂ)) := rfl

@[simp, grind =] theorem ruscheweyhDualKernel_apply (c : ℝ) (ζ : ℂ) (z : ℂ) :
    ruscheweyhDualKernel c ζ z = z * (1 - ζ⁻¹ * z) * (1 - z) ^ (-((c + 1 : ℝ) : ℂ)) := rfl

theorem ruscheweyhDualKernel_zero (c : ℝ) (ζ : ℂ) : ruscheweyhDualKernel c ζ 0 = 0 := by
  simp [ruscheweyhDualKernel_apply]

/-- For `ζ ≠ 0` and `z ∈ Complex.slitPlaneOne`, `ruscheweyhDualKernel c ζ` is a linear combination
of `ruscheweyhKernel c` and `ruscheweyhKernel (c + 1)`. -/
theorem ruscheweyhDualKernel_eq_inv_mul_sub (c : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) {z : ℂ}
    (hz : z ∈ slitPlaneOne) :
    ruscheweyhDualKernel c ζ z =
      ζ⁻¹ * (ruscheweyhKernel c z - (1 - ζ) * ruscheweyhKernel (c + 1) z) := by
  have h1z : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_iff_slitPlaneOne.mpr hz)
  have hpow : (1 - z) ^ (-(c : ℂ)) = (1 - z) * (1 - z) ^ (-((c + 1 : ℝ) : ℂ)) := by
    rw [show -(c : ℂ) = 1 + (-((c + 1 : ℝ) : ℂ)) by push_cast; ring, cpow_add _ _ h1z, cpow_one]
  rw [ruscheweyhDualKernel_apply, ruscheweyhKernel_apply, ruscheweyhKernel_apply, hpow]
  field_simp [hζ]; ring

/-- At `ζ = 1`, `ruscheweyhDualKernel c 1` agrees with `ruscheweyhKernel c` on `slitPlaneOne`. -/
theorem ruscheweyhDualKernel_one_eq (c : ℝ) {z : ℂ} (hz : z ∈ slitPlaneOne) :
    ruscheweyhDualKernel c 1 z = ruscheweyhKernel c z := by
  rw [ruscheweyhDualKernel_eq_inv_mul_sub c one_ne_zero hz]; simp

/-- `Complex.ruscheweyhDualKernel c ζ` belongs to `IsNormalizedHolomorphicOn slitPlaneOne`. -/
theorem isNormalizedHolomorphicOn_slitPlaneOne_ruscheweyhDualKernel (c : ℝ) (ζ : ℂ) :
    IsNormalizedHolomorphicOn slitPlaneOne (ruscheweyhDualKernel c ζ) := by
  have hd : ∀ z ∈ slitPlaneOne,
      HasDerivAt (ruscheweyhDualKernel c ζ)
        ((1 - 2 * ζ⁻¹ * z) * (1 - z) ^ (-((c + 1 : ℝ) : ℂ)) +
          z * (1 - ζ⁻¹ * z) * (((c + 1 : ℝ) : ℂ) * (1 - z) ^ (-((c + 1 : ℝ) : ℂ) - 1))) z :=
    fun z hz ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ 1 - ζ⁻¹ * w) (-ζ⁻¹) z := by
        simpa using ((hasDerivAt_id' z).const_mul ζ⁻¹).const_sub (1 : ℂ)
      have h1 := ((hasDerivAt_id' z).fun_mul hlin).congr_deriv (by ring : _ = 1 - 2 * ζ⁻¹ * z)
      have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
      exact (h1.fun_mul (hsub.cpow_const
        (one_sub_mem_slitPlane_iff_slitPlaneOne.mpr hz))).congr_deriv (by ring)
  exact ⟨fun _ hz ↦ (hd _ hz).differentiableAt.differentiableWithinAt,
    ruscheweyhDualKernel_zero c ζ, by simpa using (hd 0 zero_mem_slitPlaneOne).deriv⟩

/-- `Complex.ruscheweyhDualKernel c ζ` belongs to `IsNormalizedHolomorphicOn (Metric.ball 0 1)`. -/
theorem isNormalizedHolomorphicOn_ball_ruscheweyhDualKernel (c : ℝ) (ζ : ℂ) :
    IsNormalizedHolomorphicOn (Metric.ball 0 1) (ruscheweyhDualKernel c ζ) :=
  (isNormalizedHolomorphicOn_slitPlaneOne_ruscheweyhDualKernel c ζ).mono
    ball_zero_one_subset_slitPlaneOne

/-- Hadamard action of `Complex.ruscheweyhDualKernel c ζ` on holomorphic functions on
`Metric.ball (0 : ℂ) 1`. -/
theorem ruscheweyhDualKernel_hadamardProd_eqOn (c : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    Set.EqOn (hadamardProd (ruscheweyhDualKernel c ζ) f)
      (fun z ↦ ζ⁻¹ * (ruscheweyhOp c f z - (1 - ζ) * ruscheweyhOp (c + 1) f z))
      (Metric.ball 0 1) := by
  have hsum_k : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦
      (ζ⁻¹ * (taylorCoeffZero (ruscheweyhKernel c) n -
        (1 - ζ) * taylorCoeffZero (ruscheweyhKernel (c + 1)) n)) * z ^ n)
      (ruscheweyhDualKernel c ζ z) := fun z hz ↦ by
    rw [ruscheweyhDualKernel_eq_inv_mul_sub c hζ (ball_zero_one_subset_slitPlaneOne hz)]
    exact (((hasSum_taylorCoeffZero_mul_pow
      (isNormalizedHolomorphicOn_ball_ruscheweyhKernel c).1 hz).sub
      ((hasSum_taylorCoeffZero_mul_pow
        (isNormalizedHolomorphicOn_ball_ruscheweyhKernel (c + 1)).1 hz).mul_left
          (1 - ζ))).mul_left ζ⁻¹).congr_fun fun _ ↦ by ring
  have hcoeff := taylorCoeffZero_eq_of_hasSum_on_ball hsum_k
  intro z hz
  exact (hasSum_hadamardProd (isNormalizedHolomorphicOn_ball_ruscheweyhDualKernel c ζ).1 hf
    hz).unique (((hasSum_hadamardProd (isNormalizedHolomorphicOn_ball_ruscheweyhKernel c).1 hf
      hz).sub ((hasSum_hadamardProd (isNormalizedHolomorphicOn_ball_ruscheweyhKernel (c + 1)).1 hf
        hz).mul_left (1 - ζ)) |>.mul_left ζ⁻¹).congr_fun fun n ↦ by rw [hcoeff n]; ring)

private lemma dslope_ruscheweyhDualKernel_hadamardProd (c : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (hadamardProd (ruscheweyhDualKernel c ζ) f) 0 z =
      ζ⁻¹ * (dslope (ruscheweyhOp c f) 0 z - (1 - ζ) * dslope (ruscheweyhOp (c + 1) f) 0 z) := by
  have heq := ruscheweyhDualKernel_hadamardProd_eqOn c hζ hf
  have h0_c : ruscheweyhOp c f 0 = 0 := by
    simpa [taylorCoeffZero_zero] using taylorCoeffZero_ruscheweyhOp_zero c hf
  have h0_c1 : ruscheweyhOp (c + 1) f 0 = 0 := by
    simpa [taylorCoeffZero_zero] using taylorCoeffZero_ruscheweyhOp_zero (c + 1) hf
  have h0_k : hadamardProd (ruscheweyhDualKernel c ζ) f 0 = 0 := by
    rw [heq (mem_ball_self one_pos)]; dsimp only; rw [h0_c, h0_c1]; ring
  by_cases hz0 : z = 0
  · subst hz0
    have hev : hadamardProd (ruscheweyhDualKernel c ζ) f =ᶠ[𝓝 (0 : ℂ)]
        fun w ↦ ζ⁻¹ * (ruscheweyhOp c f w - (1 - ζ) * ruscheweyhOp (c + 1) f w) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) heq
    have hdc := ((differentiableOn_ruscheweyhOp c hf).differentiableAt
      (Metric.ball_mem_nhds 0 one_pos)).hasDerivAt
    have hdc1 := ((differentiableOn_ruscheweyhOp (c + 1) hf).differentiableAt
      (Metric.ball_mem_nhds 0 one_pos)).hasDerivAt
    rw [dslope_same, dslope_same, dslope_same, hev.deriv_eq,
      ((hdc.fun_sub (hdc1.const_mul (1 - ζ))).const_mul ζ⁻¹).deriv]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field,
      slope_def_field, slope_def_field, h0_k, h0_c, h0_c1, sub_zero, sub_zero, sub_zero, sub_zero,
      heq hz]
    dsimp only; ring

/-- **Ruscheweyh circle-duality characterization of $\mathcal{R}_\alpha$**: for every `α < 1` and
normalized holomorphic `f` on `Metric.ball (0 : ℂ) 1`, `f` is prestarlike of order `α` if and only
if the difference quotient `dslope (hadamardProd (ruscheweyhDualKernel (2 * (1 - α)) ζ) f) 0` is
nowhere vanishing on `Metric.ball (0 : ℂ) 1` for every `ζ : Circle`. -/
theorem isPrestarlikeOfOrder_iff_forall_circle_dslope_ne_zero {α : ℝ} (hα : α < 1) {f : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn (Metric.ball 0 1) f) :
    IsPrestarlikeOfOrder α f ↔
      ∀ ζ : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        dslope (hadamardProd (ruscheweyhDualKernel (2 * (1 - α)) (ζ : ℂ)) f) 0 z ≠ 0 := by
  let c : ℝ := 2 * (1 - α)
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let g : ℂ → ℂ := ruscheweyhOp c f
  let g₁ : ℂ → ℂ := ruscheweyhOp (c + 1) f
  have hg_norm : IsNormalizedHolomorphicOn (Metric.ball 0 1) g := hf.ruscheweyhOp c
  have hg₁_norm : IsNormalizedHolomorphicOn (Metric.ball 0 1) g₁ := hf.ruscheweyhOp (c + 1)
  have hQ_re_iff : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z ≠ 0 →
      (1 / 2 < (dslope g₁ 0 z / dslope g 0 z).re ↔ α < (logDerivNormalized g z).re) :=
    fun z hz hne ↦ by
      have hrec : dslope g₁ 0 z = dslope g 0 z + (c : ℂ)⁻¹ * (z * deriv (dslope g 0) z) :=
        dslope_ruscheweyhOp_add_one_eq hc_pos.ne' hf.1 hz
      have hdiv : dslope g₁ 0 z / dslope g 0 z =
          1 + (c : ℂ)⁻¹ * (logDerivNormalized g z - 1) := by
        rw [hrec, logDerivNormalized_def]; field_simp [hne, ofReal_ne_zero.mpr hc_pos.ne']; ring
      rw [hdiv, add_re, one_re, ← ofReal_inv, re_ofReal_mul, sub_re, one_re,
        show α = 1 - c / 2 by dsimp [c]; ring]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 : -1 / 2 < c⁻¹ * ((logDerivNormalized g z).re - 1) := by linarith
        have h2 := mul_lt_mul_of_pos_left h1 hc_pos
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at h2; linarith
      · have h1 : -c / 2 < (logDerivNormalized g z).re - 1 := by linarith
        have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hc_pos)
        have h3 : c⁻¹ * (-c / 2) = -1 / 2 := by field_simp [hc_pos.ne']
        linarith
  constructor
  · intro hp ζ z hz
    rw [dslope_ruscheweyhDualKernel_hadamardProd c (Circle.coe_ne_zero ζ) hf.1 hz]
    refine mul_ne_zero (inv_ne_zero (Circle.coe_ne_zero ζ)) fun hzero ↦ ?_
    have hne : dslope g 0 z ≠ 0 := hp.2.2.1 z hz
    have hgt := (hQ_re_iff z hz hne).mpr (hp.2.2.2 z hz)
    by_cases hζ1 : (ζ : ℂ) = 1
    · rw [hζ1, sub_self, zero_mul, sub_zero] at hzero; exact hne hzero
    · have h1ζ : 1 - (ζ : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
      have hzero' : dslope g 0 z - (1 - (ζ : ℂ)) * dslope g₁ 0 z = 0 := hzero
      have hdiv : dslope g₁ 0 z / dslope g 0 z = (1 - (ζ : ℂ))⁻¹ := by
        field_simp [hne, h1ζ]; linear_combination -hzero'
      rw [hdiv, re_inv_one_sub_of_norm_eq_one (Circle.norm_coe ζ) hζ1] at hgt; linarith
  · intro hall
    have hsub_ne : ∀ ζ : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        dslope g 0 z - (1 - (ζ : ℂ)) * dslope g₁ 0 z ≠ 0 := fun ζ z hz ↦
      right_ne_zero_of_mul ((dslope_ruscheweyhDualKernel_hadamardProd c (Circle.coe_ne_zero ζ) hf.1
        hz) ▸ hall ζ z hz)
    have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z ≠ 0 := fun z hz ↦ by
      simpa using hsub_ne 1 z hz
    let Q : ℂ → ℂ := fun z ↦ dslope g₁ 0 z / dslope g 0 z
    have hd_g := (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hg_norm.1
    have hd_g₁ := (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hg₁_norm.1
    have hQ_cont : ContinuousOn (fun z ↦ (Q z).re) (Metric.ball 0 1) :=
      continuous_re.comp_continuousOn (hd_g₁.div hd_g hne).continuousOn
    have hQ0 : (Q 0).re = 1 := by simp [Q, dslope_same, hg_norm.2.2, hg₁_norm.2.2]
    have hQ_ne_half : ∀ z ∈ Metric.ball (0 : ℂ) 1, (Q z).re ≠ 1 / 2 := fun z hz hhalf ↦ by
      have hQz_ne : Q z ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hhalf; norm_num at hhalf
      have hw_norm : ‖1 - (Q z)⁻¹‖ = 1 := by
        have hns : normSq (1 - (Q z)⁻¹) = 1 := by
          rw [normSq_one_sub_inv_eq hQz_ne, hhalf]; ring
        rw [normSq_eq_norm_sq] at hns; nlinarith [norm_nonneg (1 - (Q z)⁻¹)]
      let ζ : Circle := ⟨1 - (Q z)⁻¹, mem_sphere_zero_iff_norm.mpr hw_norm⟩
      have hg1_ne : dslope g₁ 0 z ≠ 0 := fun h1 ↦ hQz_ne (by simp [Q, h1])
      exact hsub_ne ζ z hz (by
        rw [show 1 - (ζ : ℂ) = (Q z)⁻¹ by simp [ζ]]; dsimp only [Q]
        field_simp [hne z hz, hg1_ne]; ring)
    refine ⟨hf, hg_norm, hne, fun z hz ↦ (hQ_re_iff z hz (hne z hz)).mp ?_⟩
    by_contra hle; push Not at hle
    obtain ⟨w, hw, hw_eq⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value hz
      (mem_ball_self one_pos) hQ_cont ⟨hle, by linarith [hQ0]⟩
    exact hQ_ne_half w hw hw_eq

/-- Circle-duality characterization of `Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem isStarlikeOfOrder_half_iff_forall_circle_dslope_ne_zero {f : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn (Metric.ball 0 1) f) :
    IsStarlikeOfOrder (1 / 2) f ↔
      ∀ ζ : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        dslope (hadamardProd (ruscheweyhDualKernel 1 (ζ : ℂ)) f) 0 z ≠ 0 := by
  rw [← isPrestarlikeOfOrder_half_iff,
    isPrestarlikeOfOrder_iff_forall_circle_dslope_ne_zero (by norm_num) hf]
  norm_num

end RuscheweyhDuality

/-! ### 4. Squaring equivalence `𝒮_{1/2} ↔ 𝒮_0` and concrete sharpness witnesses -/

section SquaringAndWitnesses
private lemma hasDerivAt_dslope_sq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ dslope f 0 w ^ 2) (2 * dslope f 0 z * deriv (dslope f 0) z) z := by
  have hd := (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
  have hdz := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  exact ((hdz.fun_mul hdz).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ sq _)).congr_deriv (by ring)

private lemma dslope_mul_dslope_sq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    dslope (fun w ↦ w * dslope f 0 w ^ 2) 0 = fun w ↦ dslope f 0 w ^ 2 := by
  ext w
  by_cases hw0 : w = 0
  · subst hw0; rw [dslope_same]
    simpa using ((hasDerivAt_id' (0 : ℂ)).fun_mul
      (hasDerivAt_dslope_sq hf (mem_ball_self one_pos))).deriv
  · rw [dslope_of_ne _ hw0, slope_def_field]; simp [mul_div_cancel_left₀ _ hw0]

/-- Normalized logarithmic derivative of `w ↦ w * dslope f 0 w ^ 2` on `Metric.ball (0 : ℂ) 1`. -/
theorem logDerivNormalized_mul_dslope_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hne : dslope f 0 z ≠ 0) :
    logDerivNormalized (fun w ↦ w * dslope f 0 w ^ 2) z = 2 * logDerivNormalized f z - 1 := by
  rw [logDerivNormalized_def, logDerivNormalized_def, dslope_mul_dslope_sq hf,
    (hasDerivAt_dslope_sq hf hz).deriv]
  field_simp [hne]; ring

/-- Order-scaling equivalence: for normalized holomorphic `f` on `Metric.ball (0 : ℂ) 1`,
`IsStarlikeOfOrder α f` holds if and only if `w ↦ w * dslope f 0 w ^ 2` (which equals `f w ^ 2 / w`
away from `0`) belongs to `IsStarlikeOfOrder (2 * α - 1)`. -/
theorem isStarlikeOfOrder_iff_mul_dslope_sq {α : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn (Metric.ball 0 1) f) :
    IsStarlikeOfOrder α f ↔
      IsStarlikeOfOrder (2 * α - 1) (fun z ↦ z * dslope f 0 z ^ 2) := by
  have hd := (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf.1
  have hnorm : IsNormalizedHolomorphicOn (Metric.ball 0 1) (fun z ↦ z * dslope f 0 z ^ 2) :=
    ⟨differentiableOn_id.mul (hd.pow 2), by simp, by
      simpa [dslope_same, hf.2.2] using ((hasDerivAt_id' (0 : ℂ)).fun_mul
        (hasDerivAt_dslope_sq hf.1 (mem_ball_self one_pos))).deriv⟩
  have hdslope := dslope_mul_dslope_sq hf.1
  constructor
  · intro hs
    refine ⟨hnorm, fun z hz ↦ by rw [hdslope]; exact pow_ne_zero 2 (hs.2.1 z hz), fun z hz ↦ ?_⟩
    rw [logDerivNormalized_mul_dslope_sq hf.1 hz (hs.2.1 z hz), sub_re, mul_re, re_ofNat, im_ofNat,
      zero_mul, sub_zero, one_re]; linarith [hs.2.2 z hz]
  · intro hs
    have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz h0 ↦ by
      have h := hs.2.1 z hz; rw [hdslope] at h; dsimp only at h; rw [h0] at h; norm_num at h
    refine ⟨hf, hne, fun z hz ↦ ?_⟩
    have h := hs.2.2 z hz
    rw [logDerivNormalized_mul_dslope_sq hf.1 hz (hne z hz), sub_re, mul_re, re_ofNat, im_ofNat,
      zero_mul, sub_zero, one_re] at h; linarith

/-- Squaring equivalence $\mathcal{S}_{1/2} \leftrightarrow \mathcal{S}_0$: for normalized
holomorphic `f` on `Metric.ball (0 : ℂ) 1`, `f` is starlike of order `1 / 2` if and only if
`z ↦ z * dslope f 0 z ^ 2` (which equals `f z ^ 2 / z` for `z ≠ 0`) is starlike of order `0`. -/
theorem isStarlikeOfOrder_half_iff_sq_div_id_isStarlikeOfOrder_zero {f : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn (Metric.ball 0 1) f) :
    IsStarlikeOfOrder (1 / 2) f ↔ IsStarlikeOfOrder 0 (fun z ↦ z * dslope f 0 z ^ 2) := by
  simpa using isStarlikeOfOrder_iff_mul_dslope_sq (α := 1 / 2) hf

/-- Sharpness witness: the Koebe function `ruscheweyhKernel 2` is starlike of order `0` but does
not belong to `IsStarlikeOfOrder (1 / 2)` (its difference quotient at `-1 / 2` has real part
`4 / 9 < 1 / 2`). -/
theorem not_isStarlikeOfOrder_half_ruscheweyhKernel_two :
    ¬ IsStarlikeOfOrder (1 / 2) (ruscheweyhKernel 2) := by
  intro hs
  have hgt := hs.one_half_lt_re_dslope (z := (-1 / 2 : ℂ)) (by rw [mem_ball_zero_iff]; norm_num)
  have hd : dslope (ruscheweyhKernel 2) 0 (-1 / 2 : ℂ) = (4 / 9 : ℂ) := by
    rw [dslope_of_ne _ (by norm_num), slope_def_field, ruscheweyhKernel_zero, sub_zero, sub_zero,
      ruscheweyhKernel_apply, mul_div_cancel_left₀ _ (by norm_num)]
    have hpow : (1 - (-1 / 2 : ℂ)) ^ (-((2 : ℝ) : ℂ)) = ((1 - (-1 / 2 : ℂ)) ^ (2 : ℕ))⁻¹ := by
      push_cast; rw [cpow_neg, cpow_ofNat]
    rw [hpow]; norm_num
  rw [hd] at hgt; norm_num at hgt

/-- Non-vacuity witness: `ruscheweyhKernel 1` (`z ↦ z (1 - z)⁻¹`) is a non-identity member of
`IsStarlikeOfOrder (1 / 2)`. -/
theorem exists_isStarlikeOfOrder_half_nonid :
    ∃ f : ℂ → ℂ, IsStarlikeOfOrder (1 / 2) f ∧ f (1 / 2 : ℂ) ≠ (1 / 2 : ℂ) := by
  refine ⟨ruscheweyhKernel 1, ?_, ?_⟩
  · have h := isStarlikeOfOrder_ruscheweyhKernel (α := 1 / 2) (by norm_num)
    rwa [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num] at h
  · rw [ruscheweyhKernel_apply, ofReal_one, cpow_neg_one]; norm_num

/-- Strict separation witness: `ruscheweyhKernel 2` belongs to `IsStarlikeOfOrder 0` but not to
`IsStarlikeOfOrder (1 / 2)`. -/
theorem exists_isStarlikeOfOrder_zero_not_half :
    ∃ f : ℂ → ℂ, IsStarlikeOfOrder 0 f ∧ ¬ IsStarlikeOfOrder (1 / 2) f := by
  refine ⟨ruscheweyhKernel 2, ?_, not_isStarlikeOfOrder_half_ruscheweyhKernel_two⟩
  have h := isStarlikeOfOrder_ruscheweyhKernel (α := 0) zero_lt_one
  rwa [show (2 : ℝ) * (1 - 0) = 2 by norm_num] at h

end SquaringAndWitnesses

end Complex

end
