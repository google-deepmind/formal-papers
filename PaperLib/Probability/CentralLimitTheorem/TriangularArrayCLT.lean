module

public import PaperLib.Probability.CentralLimitTheorem.TruncatedCharacteristics
public import PaperLib.Probability.CentralLimitTheorem.VagueConvergence

import PaperLib.Probability.CentralLimitTheorem.TruncatedExpansion
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Triangular Array Central Limit Theorem for Infinitely Divisible Laws on $\mathbb{R}^d$

Develops Kallenberg's bidirectional infinitely divisible triangular array central limit theorem on
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) (Kallenberg 2002, *Foundations of Modern Probability*,
Theorem 13.12, Theorem 13.14, and Corollary 13.16), building on
`ProbabilityTheory.TendstoVagueAwayFromZero` (`VagueConvergence`) and truncated characteristic
function expansions (`TruncatedExpansion`):

1. **Bidirectional triangular array CLT**
   (`ProbabilityTheory.tendsto_convolutionPower_infDivMeasure_iff`,
   `ProbabilityTheory.tendsto_iid_array_infDivMeasure_iff`,
   `ProbabilityTheory.tendstoInDistribution_sum_iid_array_iff`,
   `ProbabilityTheory.tendstoInDistribution_sum_iid_array_self_iff`): equivalence between row-sum
   convergence in distribution to `infDivMeasure c` (with `m n → ∞`) and convergence of row jump
   measures, truncated covariances, and truncated drifts at any continuity radius $h > 0$.
2. **Non-vacuity and sharpness witnesses**: convergence of a $(1/(n+1))$-Bernoulli array to the
   unit Poisson law on $\mathbb{R}^1$ and two-way failure of the equivalence when $m_n = 1$ is
   constant.

## Main declarations

* `ProbabilityTheory.tendsto_convolutionPower_infDivMeasure_iff`,
  `ProbabilityTheory.tendsto_iid_array_infDivMeasure_iff`,
  `ProbabilityTheory.tendstoInDistribution_sum_iid_array_iff`,
  `ProbabilityTheory.tendstoInDistribution_sum_iid_array_self_iff`.
* `ProbabilityTheory.tendsto_bernoulliPoissonArray_infDivMeasure`,
  `ProbabilityTheory.not_tendsto_iid_array_infDivMeasure_of_const_rowLength`.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set BoundedContinuousFunction Metric
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology ComplexConjugate

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma meas_norm_lt {d : ℕ} (r : ℝ) : MeasurableSet {x : Euc d | ‖x‖ < r} :=
  (isOpen_lt continuous_norm continuous_const).measurableSet

private lemma integrableOn_ball_of_continuous {d : ℕ} {μ : Measure (Euc d)} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {f : Euc d → E} (hf : Continuous f) (h : ℝ) :
    IntegrableOn f {x | ‖x‖ < h} μ :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 (max 0 h))).mono_set fun _ hx ↦
    mem_closedBall_zero_iff.mpr ((le_of_lt (Set.mem_ofPred_eq.mp hx)).trans (le_max_right _ _))

private lemma norm_sq_le_max_min {d : ℕ} {x : Euc d} {h : ℝ} (hx : ‖x‖ < h) :
    ‖x‖ ^ 2 ≤ max 1 (h ^ 2) * min 1 (‖x‖ ^ 2) := by
  by_cases hx1 : ‖x‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg x])]
    exact le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
  · rw [min_eq_left (by nlinarith [not_le.mp hx1]), mul_one]
    exact (pow_le_pow_left₀ (norm_nonneg _) hx.le 2).trans (le_max_right _ _)

private lemma integrable_cexp_inner {d : ℕ} {μ : Measure (Euc d)} [IsFiniteMeasure μ] (u : Euc d) :
    Integrable (fun x : Euc d ↦ Complex.exp (↑⟪x, u⟫ * Complex.I)) μ :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])

private lemma integral_withDensity_ofReal {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ : Measure (Euc d)) {w : Euc d → ℝ} (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) (g : Euc d → E) :
    ∫ x, g x ∂(ρ.withDensity fun x ↦ ENNReal.ofReal (w x)) = ∫ x, w x • g x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [ENNReal.toReal_ofReal (hw0 x)])

section CosDiff

variable {d : ℕ}

private def cosKer (y : ℝ) : ℝ := ∫ t in (-1 : ℝ)..1, 2 * (1 - Real.cos (t * y))

private lemma cosKer_continuous : Continuous cosKer :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y t ↦ 2 * (1 - Real.cos (t * y))) (by fun_prop) (-1) 1

private lemma cosKer_nonneg (y : ℝ) : 0 ≤ cosKer y :=
  intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ by linarith [Real.cos_le_one (t * y)]

private lemma cosKer_le_eight (y : ℝ) : cosKer y ≤ 8 := by
  have h : cosKer y ≤ ∫ _ in (-1 : ℝ)..1, (4 : ℝ) := intervalIntegral.integral_mono_on
    (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
    fun t _ ↦ by linarith [Real.neg_one_le_cos (t * y)]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith

private lemma cosKer_le_sq (y : ℝ) : cosKer y ≤ (2 / 3) * y ^ 2 := by
  have h : cosKer y ≤ ∫ t in (-1 : ℝ)..1, y ^ 2 * t ^ 2 := intervalIntegral.integral_mono_on
    (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ ↦ by
      have hc := Real.one_sub_sq_div_two_le_cos (x := t * y)
      nlinarith [show (t * y) ^ 2 = y ^ 2 * t ^ 2 by ring]
  refine h.trans_eq ?_; rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

private lemma min_le_cosKer (y : ℝ) : (2 / 9) * min 4 (y ^ 2) ≤ cosKer y := by
  by_cases hy : |y| ≤ 2
  · have hle : ∫ t in (-1 : ℝ)..1, (y ^ 2 / 3) * t ^ 2 ≤ cosKer y :=
      intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ by
          have hty2 : |t * y| ≤ 2 := by
            rw [abs_mul]; exact (mul_le_mul (abs_le.mpr ht) hy (abs_nonneg _)
              zero_le_one).trans_eq (one_mul _)
          have h3 : |t * y| ^ 3 / 6 ≤ (t * y) ^ 2 / 3 := by
            have hpow : |t * y| ^ 3 = |t * y| * (t * y) ^ 2 := by rw [← sq_abs (t * y)]; ring
            nlinarith [sq_nonneg (t * y)]
          have h1 := (abs_le.mp (abs_one_sub_cos_sub_half_sq_le (t * y))).1
          nlinarith [show (t * y) ^ 2 = y ^ 2 * t ^ 2 by ring]
    have heq : ∫ t in (-1 : ℝ)..1, (y ^ 2 / 3) * t ^ 2 = (2 / 9) * y ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
    exact (mul_le_mul_of_nonneg_left (min_le_right 4 (y ^ 2)) (by norm_num)).trans (heq ▸ hle)
  · have hy2 : 2 < |y| := not_le.mp hy; have hy0 : y ≠ 0 := abs_pos.mp (by linarith)
    let F : ℝ → ℝ := fun t ↦ 2 * t - 2 * Real.sin (t * y) / y
    have hftc : cosKer y = F 1 - F (-1) := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (((hasDerivAt_id t).const_mul 2).sub
        (((((hasDerivAt_id t).mul_const y).sin).const_mul 2).div_const y)).congr_deriv
        (by simp only [id_eq, one_mul, mul_one]; field_simp [hy0]))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hsin : |Real.sin y / y| ≤ 1 / 2 := by
      rw [abs_div]; exact (div_le_div₀ zero_le_one (Real.abs_sin_le_one y) (by norm_num)
        hy2.le).trans_eq (by norm_num)
    have hsin_le := (abs_le.mp hsin).2
    have hval : F 1 - F (-1) = 4 - 4 * (Real.sin y / y) := by
      simp only [F, one_mul, neg_mul, Real.sin_neg]; ring
    have hmin : (2 / 9) * min 4 (y ^ 2) ≤ (2 / 9) * 4 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    linarith

private def cosWeight (d : ℕ) (x : Euc d) : ℝ := ∑ i : Fin d, cosKer (x i)

private lemma cosWeight_continuous : Continuous (cosWeight d) :=
  continuous_finsetSum Finset.univ fun i _ ↦ cosKer_continuous.comp (PiLp.continuous_apply 2 _ i)

private lemma cosWeight_nonneg (x : Euc d) : 0 ≤ cosWeight d x :=
  Finset.sum_nonneg fun _ _ ↦ cosKer_nonneg _

private lemma cosWeight_le (x : Euc d) : cosWeight d x ≤ 8 * d :=
  (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ cosKer_le_eight (x i)).trans_eq (by simp [mul_comm])

private lemma cosWeight_le_norm_sq (x : Euc d) : cosWeight d x ≤ (2 / 3) * ‖x‖ ^ 2 :=
  (Finset.sum_le_sum fun i _ ↦ cosKer_le_sq (x i)).trans_eq
    (by rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq])

private lemma min_one_norm_sq_le_cosWeight (x : Euc d) :
    min 1 (‖x‖ ^ 2) ≤ (9 * max 1 (d : ℝ) / 2) * cosWeight d x := by
  by_cases hd : d = 0
  · subst hd; simp [Subsingleton.elim x 0, cosWeight_nonneg]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
  let r : ℝ := min 1 (‖x‖ ^ 2)
  have hex : ∃ i : Fin d, r / d ≤ (x i) ^ 2 := by
    by_contra hno; push Not at hno
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hno i
    have hsum_r : ∑ _ : Fin d, (r / d) = r := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd_pos.ne']
    have hsum_x : ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq]
    linarith [min_le_right 1 (‖x‖ ^ 2)]
  obtain ⟨i, hi⟩ := hex
  have hrd4 : r / d ≤ 4 :=
    (div_le_one hd_pos).mpr ((min_le_left 1 _).trans hd1) |>.trans (by norm_num)
  have hcos_i := (mul_le_mul_of_nonneg_left (le_min hrd4 hi) (by norm_num)).trans
    (min_le_cosKer (x i))
  have hcos_sum := Finset.single_le_sum (fun j _ ↦ cosKer_nonneg (x j)) (Finset.mem_univ i)
  rw [max_eq_right hd1]
  calc r = (9 * (d : ℝ) / 2) * ((2 / 9) * (r / d)) := by field_simp [hd_pos.ne']
    _ ≤ (9 * (d : ℝ) / 2) * cosWeight d x :=
      mul_le_mul_of_nonneg_left (hcos_i.trans hcos_sum) (by positivity)

private lemma cosWeight_pos_of_norm_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : Euc d, ε ≤ ‖x‖ → δ ≤ cosWeight d x :=
  ⟨min 1 (ε ^ 2) / (9 * max 1 (d : ℝ) / 2), by positivity, fun x hx ↦
    (div_le_iff₀' (by positivity)).mpr
      ((min_le_min le_rfl (pow_le_pow_left₀ hε.le hx 2)).trans (min_one_norm_sq_le_cosWeight x))⟩

private lemma isFiniteMeasure_levy_cosWeight (ν : Measure (Euc d)) (hν : IsLevyMeasure ν) :
    IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (cosWeight d x)) := by
  let C := max (8 * (d : ℝ)) (2 / 3)
  have hle : ∀ x : Euc d, cosWeight d x ≤ C * min 1 (‖x‖ ^ 2) := fun x ↦ by
    by_cases hx : ‖x‖ ≤ 1
    · rw [min_eq_right (by nlinarith [norm_nonneg x])]
      exact (cosWeight_le_norm_sq x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (sq_nonneg _))
    · rw [min_eq_left (by nlinarith [not_le.mp hx]), mul_one]
      exact (cosWeight_le x).trans (le_max_left _ _)
  refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hle x)).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hν.integrable_min_one_norm_sq.const_mul C)
    (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg _)))]
  exact ENNReal.ofReal_lt_top

private def secondDiff (f : Euc d → ℂ) (v : Euc d) : ℂ :=
  ∑ i : Fin d, ∫ t in (-1 : ℝ)..1,
    (2 * f v - f (v + t • EuclideanSpace.single i 1) - f (v - t • EuclideanSpace.single i 1))

private lemma two_sub_cexp_add_cexp_neg (θ : ℝ) :
    (2 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
      ((2 * (1 - Real.cos θ) : ℝ) : ℂ) := by
  rw [mul_comm Complex.I (θ : ℂ),
    show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by simp]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.re_ofNat, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Complex.ofReal_re]; ring
  · simp only [Complex.sub_im, Complex.im_ofNat, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      Complex.ofReal_im]; ring

private lemma inner_add_smul_single (v x : Euc d) (t : ℝ) (i : Fin d) :
    ⟪x, v + t • EuclideanSpace.single i 1⟫ = ⟪x, v⟫ + t * x i ∧
      ⟪x, v - t • EuclideanSpace.single i 1⟫ = ⟪x, v⟫ - t * x i :=
  ⟨by rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]; simp,
   by rw [inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right]; simp⟩

private lemma cexp_secondDiff_ker (v x : Euc d) (t : ℝ) (i : Fin d) :
    2 * Complex.exp (↑⟪x, v⟫ * Complex.I) -
        Complex.exp (↑⟪x, v + t • EuclideanSpace.single i 1⟫ * Complex.I) -
        Complex.exp (↑⟪x, v - t • EuclideanSpace.single i 1⟫ * Complex.I) =
      Complex.exp (↑⟪x, v⟫ * Complex.I) * ((2 * (1 - Real.cos (t * x i)) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := inner_add_smul_single v x t i
  rw [h1, h2, Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul, Complex.exp_add,
    Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, ← two_sub_cexp_add_cexp_neg,
    mul_comm (↑(t * x i) : ℂ) Complex.I]; ring

private lemma continuous_cexp_mul_cosKer (v : Euc d) (i : Fin d) :
    Continuous fun x : Euc d ↦ Complex.exp (↑⟪x, v⟫ * Complex.I) * ((cosKer (x i) : ℝ) : ℂ) :=
  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_id.inner continuous_const)).mul continuous_const)).mul
    (Complex.continuous_ofReal.comp (cosKer_continuous.comp (PiLp.continuous_apply 2 _ i)))

private lemma secondDiff_charFun (μ : Measure (Euc d)) [IsFiniteMeasure μ] (v : Euc d) :
    secondDiff (charFun μ) v =
      charFun (μ.withDensity fun x ↦ ENNReal.ofReal (cosWeight d x)) v := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hterm : ∀ i : Fin d, ∫ t in (-1 : ℝ)..1,
      (2 * charFun μ v - charFun μ (v + t • EuclideanSpace.single i 1) -
        charFun μ (v - t • EuclideanSpace.single i 1)) =
      ∫ x, Complex.exp (↑⟪x, v⟫ * Complex.I) * ((cosKer (x i) : ℝ) : ℂ) ∂μ := fun i ↦ by
    have hswap : ∫ t in Set.Ioc (-1 : ℝ) 1, ∫ x, Complex.exp (↑⟪x, v⟫ * Complex.I) *
        ((2 * (1 - Real.cos (t * x i)) : ℝ) : ℂ) ∂μ =
        ∫ x, ∫ t in Set.Ioc (-1 : ℝ) 1, Complex.exp (↑⟪x, v⟫ * Complex.I) *
          ((2 * (1 - Real.cos (t * x i)) : ℝ) : ℂ) ∂volume ∂μ :=
      MeasureTheory.integral_integral_swap (Integrable.of_bound (by fun_prop) 4
        (ae_of_all _ fun p ↦ by
          dsimp only [Function.uncurry]
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [Real.cos_le_one (p.1 * p.2 i)])]
          linarith [Real.neg_one_le_cos (p.1 * p.2 i)]))
    have hinner : ∀ t : ℝ, 2 * charFun μ v - charFun μ (v + t • EuclideanSpace.single i 1) -
        charFun μ (v - t • EuclideanSpace.single i 1) =
        ∫ x, Complex.exp (↑⟪x, v⟫ * Complex.I) * ((2 * (1 - Real.cos (t * x i)) : ℝ) : ℂ) ∂μ :=
      fun t ↦ by
        simp_rw [← cexp_secondDiff_ker v _ t i]
        have hi1 := (integrable_cexp_inner (μ := μ) v).const_mul 2
        have hp := integrable_cexp_inner (μ := μ) (v + t • EuclideanSpace.single i 1)
        have hm := integrable_cexp_inner (μ := μ) (v - t • EuclideanSpace.single i 1)
        have hsub1 := integral_sub hi1 hp
        have hsub2 := integral_sub (hi1.sub hp) hm
        simp only [Pi.sub_apply] at hsub1 hsub2
        rw [hsub2, hsub1, integral_const_mul, ← charFun_apply, ← charFun_apply, ← charFun_apply]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hinner]
    rw [hswap]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [integral_const_mul, integral_complex_ofReal,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; rfl
  simp only [secondDiff, hterm]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ Integrable.of_bound
    (continuous_cexp_mul_cosKer v i).aestronglyMeasurable 8 (ae_of_all _ fun x ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (cosKer_nonneg _)]; exact cosKer_le_eight _),
    charFun_apply, integral_withDensity_ofReal _ cosWeight_continuous cosWeight_nonneg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [Complex.real_smul, cosWeight, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma integrable_levyKhintchineKer (ν : Measure (Euc d)) (hν : IsLevyMeasure ν)
    (u : Euc d) :
    Integrable (fun x : Euc d ↦ Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 -
      Complex.I * (⟪u, x⟫ : ℂ) * (if ‖x‖ ≤ 1 then (1 : ℂ) else 0)) ν := by
  have hm : MeasurableSet {x : Euc d | ‖x‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have haes : AEStronglyMeasurable (fun x : Euc d ↦ Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 -
      Complex.I * (⟪u, x⟫ : ℂ) * (if ‖x‖ ≤ 1 then (1 : ℂ) else 0)) ν :=
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))).sub continuous_const).measurable.sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id))).measurable.mul
        (Measurable.ite hm measurable_const measurable_const)) |>.aestronglyMeasurable
  refine (hν.integrable_min_one_norm_sq.const_mul (‖u‖ ^ 2 / 2 + 2)).mono' haes
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : ‖x‖ ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, mul_one,
      min_eq_right (by nlinarith [norm_nonneg x])]
    exact (norm_cexp_I_mul_sub_one_sub_linear_le ⟪u, x⟫).trans
      (by nlinarith [inner_sq_le_norm_sq u x, sq_nonneg ‖u‖, sq_nonneg ‖x‖])
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, mul_zero, sub_zero,
      min_eq_left (by nlinarith [not_le.mp hx]), mul_one]
    have h2 : ‖Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1‖ ≤ 2 := (norm_sub_le _ _).trans
      (by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
    exact h2.trans (by nlinarith [sq_nonneg ‖u‖])
  where
    inner_sq_le_norm_sq (u x : Euc d) : ⟪u, x⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← sq_abs ⟪u, x⟫, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u x) 2

private lemma secondDiff_infDivExponent (c : InfDivCharacteristics d) (v : Euc d) :
    secondDiff (infDivExponent c) v =
      charFun (ENNReal.ofReal ((2 / 3) * ∑ i : Fin d, c.cov i i) • Measure.dirac 0 +
        c.levyMeasure.withDensity fun x ↦ ENNReal.ofReal (cosWeight d x)) v := by
  have := c.isLevyMeasure.sigmaFinite
  have : IsFiniteMeasure (ENNReal.ofReal ((2 / 3) * ∑ i : Fin d, c.cov i i) •
      Measure.dirac (0 : Euc d)) := ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have := isFiniteMeasure_levy_cosWeight c.levyMeasure c.isLevyMeasure
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let L : Euc d → Euc d → ℂ := fun w x ↦ Complex.exp (Complex.I * (⟪w, x⟫ : ℂ)) - 1 -
    Complex.I * (⟪w, x⟫ : ℂ) * (if ‖x‖ ≤ 1 then (1 : ℂ) else 0)
  have hL_int : ∀ w, Integrable (L w) c.levyMeasure :=
    fun w ↦ integrable_levyKhintchineKer c.levyMeasure c.isLevyMeasure w
  have hterm : ∀ i : Fin d, ∫ t in (-1 : ℝ)..1, (2 * infDivExponent c v -
      infDivExponent c (v + t • EuclideanSpace.single i 1) -
      infDivExponent c (v - t • EuclideanSpace.single i 1)) =
      (((2 / 3) * c.cov i i : ℝ) : ℂ) +
        ∫ x, Complex.exp (↑⟪x, v⟫ * Complex.I) * ((cosKer (x i) : ℝ) : ℂ) ∂c.levyMeasure :=
    fun i ↦ by
      let ei : Euc d := EuclideanSpace.single i 1
      have hid_t : ∀ t : ℝ, 2 * infDivExponent c v - infDivExponent c (v + t • ei) -
          infDivExponent c (v - t • ei) = ((t ^ 2 * c.cov i i : ℝ) : ℂ) +
          ∫ x, Complex.exp (↑⟪x, v⟫ * Complex.I) * ((2 * (1 - Real.cos (t * x i)) : ℝ) : ℂ)
            ∂c.levyMeasure := fun t ↦ by
        have hL_diff : ∀ x : Euc d, 2 * L v x - L (v + t • ei) x - L (v - t • ei) x =
            Complex.exp (↑⟪x, v⟫ * Complex.I) * ((2 * (1 - Real.cos (t * x i)) : ℝ) : ℂ) :=
          fun x ↦ by
            obtain ⟨h1', h2'⟩ := inner_add_smul_single v x t i
            have h1'' : ⟪v + t • ei, x⟫ = ⟪x, v⟫ + t * x i := by
              change ⟪v + t • EuclideanSpace.single i 1, x⟫ = _; rw [real_inner_comm, h1']
            have h2'' : ⟪v - t • ei, x⟫ = ⟪x, v⟫ - t * x i := by
              change ⟪v - t • EuclideanSpace.single i 1, x⟫ = _; rw [real_inner_comm, h2']
            dsimp only [L]
            have hc := cexp_secondDiff_ker v x t i
            rw [h1', h2'] at hc
            rw [h1'', h2'', real_inner_comm x v]
            simp only [Complex.ofReal_add, Complex.ofReal_sub, mul_comm Complex.I] at hc ⊢
            linear_combination hc
        have he_q : (t • ei).ofLp ⬝ᵥ c.cov.mulVec (t • ei).ofLp = t ^ 2 * c.cov i i := by
          simp only [ei, dotProduct, Matrix.mulVec, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        have hquad : -(1 / 2 : ℂ) * (2 * ((v.ofLp ⬝ᵥ c.cov.mulVec v.ofLp : ℝ) : ℂ) -
            (((v + t • ei).ofLp ⬝ᵥ c.cov.mulVec (v + t • ei).ofLp : ℝ) : ℂ) -
            (((v - t • ei).ofLp ⬝ᵥ c.cov.mulVec (v - t • ei).ofLp : ℝ) : ℂ)) =
            ((t ^ 2 * c.cov i i : ℝ) : ℂ) := by
          have hmul : (v + t • ei).ofLp ⬝ᵥ c.cov.mulVec (v + t • ei).ofLp +
              (v - t • ei).ofLp ⬝ᵥ c.cov.mulVec (v - t • ei).ofLp =
              2 * (v.ofLp ⬝ᵥ c.cov.mulVec v.ofLp) + 2 * (t ^ 2 * c.cov i i) := by
            rw [← he_q]; simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_add,
              Matrix.mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
            ring
          have hreal : -(1 / 2 : ℝ) * (2 * (v.ofLp ⬝ᵥ c.cov.mulVec v.ofLp) -
              (v + t • ei).ofLp ⬝ᵥ c.cov.mulVec (v + t • ei).ofLp -
              (v - t • ei).ofLp ⬝ᵥ c.cov.mulVec (v - t • ei).ofLp) = t ^ 2 * c.cov i i := by
            linarith
          simpa [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div] using
            congrArg Complex.ofReal hreal
        have hdrift_0 : Complex.I * (⟪v, c.drift⟫ : ℂ) * 2 -
            Complex.I * (⟪v + t • ei, c.drift⟫ : ℂ) -
            Complex.I * (⟪v - t • ei, c.drift⟫ : ℂ) = 0 := by
          rw [inner_add_left, inner_sub_left]; push_cast; ring
        have hlin_int : ∫ x, (2 * L v x - L (v + t • ei) x - L (v - t • ei) x) ∂c.levyMeasure =
            2 * ∫ x, L v x ∂c.levyMeasure - ∫ x, L (v + t • ei) x ∂c.levyMeasure -
              ∫ x, L (v - t • ei) x ∂c.levyMeasure := by
          have hL1 := (hL_int v).const_mul 2
          have hsub1 := integral_sub hL1 (hL_int (v + t • ei))
          have hsub2 := integral_sub (hL1.sub (hL_int (v + t • ei))) (hL_int (v - t • ei))
          simp only [Pi.sub_apply] at hsub1 hsub2
          rw [hsub2, hsub1, integral_const_mul]
        have hI := integral_congr_ae (ae_of_all _ hL_diff : _ =ᵐ[c.levyMeasure] _)
        rw [infDivExponent_def c v, infDivExponent_def c (v + t • ei),
          infDivExponent_def c (v - t • ei)]
        change _ = ((t ^ 2 * c.cov i i : ℝ) : ℂ) + _
        linear_combination hdrift_0 + hquad - hlin_int + hI
      rw [intervalIntegral.integral_congr fun t _ ↦ hid_t t]
      let F : ℝ × Euc d → ℂ := fun p ↦ Complex.exp (↑⟪p.2, v⟫ * Complex.I) *
        ((2 * (1 - Real.cos (p.1 * p.2 i)) : ℝ) : ℂ)
      have hF_int : Integrable F ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod c.levyMeasure) := by
        have hprod : (volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod c.levyMeasure =
            (volume.prod c.levyMeasure).restrict (Set.Ioc (-1 : ℝ) 1 ×ˢ Set.univ) := by
          conv_lhs => rw [← Measure.restrict_univ (μ := c.levyMeasure)]
          rw [Measure.prod_restrict]
        refine ((integrable_const (1 : ℝ)).mul_prod
          (c.isLevyMeasure.integrable_min_one_norm_sq.const_mul 4)).mono'
          (by fun_prop : AEStronglyMeasurable F _) ?_
        rw [hprod]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)]
          with p hp
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [Real.cos_le_one (p.1 * p.2 i)]), one_mul]
        by_cases hx : ‖p.2‖ ≤ 1
        · rw [min_eq_right (by nlinarith [norm_nonneg p.2])]
          have hcos := Real.one_sub_sq_div_two_le_cos (x := p.1 * p.2 i)
          have hxi : (p.2 i) ^ 2 ≤ ‖p.2‖ ^ 2 := by
            simpa [Real.norm_eq_abs, sq] using pow_le_pow_left₀ (norm_nonneg _)
              (PiLp.norm_apply_le p.2 i) 2
          have hp1 : p.1 ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hp.1.1.le, hp.1.2⟩)
          have ht2 : (p.1 * p.2 i) ^ 2 ≤ (p.2 i) ^ 2 := by
            rw [mul_pow]; nlinarith [sq_nonneg (p.2 i)]
          linarith [sq_nonneg ‖p.2‖]
        · rw [min_eq_left (by nlinarith [not_le.mp hx]), mul_one]
          linarith [Real.neg_one_le_cos (p.1 * p.2 i)]
      have hF_ioc : IntervalIntegrable (fun t ↦ ∫ x, F (t, x) ∂c.levyMeasure) volume (-1) 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hF_int.integral_prod_left
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) hF_ioc]
      congr 1
      · rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const, integral_pow]
        push_cast; norm_num
      · simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        rw [MeasureTheory.integral_integral_swap hF_int]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [F]; rw [integral_const_mul, integral_complex_ofReal,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; rfl
  have hcos_int : ∀ i : Fin d, Integrable (fun x : Euc d ↦
      Complex.exp (↑⟪x, v⟫ * Complex.I) * ((cosKer (x i) : ℝ) : ℂ)) c.levyMeasure := fun i ↦ by
    refine (c.isLevyMeasure.integrable_min_one_norm_sq.const_mul 8).mono'
      (continuous_cexp_mul_cosKer v i).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (cosKer_nonneg _)]
    by_cases hx : ‖x‖ ≤ 1
    · rw [min_eq_right (by nlinarith [norm_nonneg x])]
      have hxi : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq] using pow_le_pow_left₀ (norm_nonneg _)
          (PiLp.norm_apply_le x i) 2
      exact (cosKer_le_sq (x i)).trans (by nlinarith)
    · rw [min_eq_left (by nlinarith [not_le.mp hx]), mul_one]; exact cosKer_le_eight _
  simp only [secondDiff, hterm, Finset.sum_add_distrib]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hcos_int i, charFun_apply,
    integral_add_measure ((integrable_cexp_inner v).mono_measure le_rfl)
      ((integrable_cexp_inner v).mono_measure le_rfl),
    integral_smul_measure, integral_dirac,
    integral_withDensity_ofReal _ cosWeight_continuous cosWeight_nonneg]
  have htr_nn : 0 ≤ (2 / 3) * ∑ i : Fin d, c.cov i i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ c.cov_posSemidef.diag_nonneg)
  rw [ENNReal.toReal_ofReal htr_nn, Complex.real_smul, inner_zero_left, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_sum, ← Finset.mul_sum]
  refine congrArg₂ (· + ·) (by push_cast; rw [Finset.mul_sum])
    (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only; rw [Complex.real_smul, cosWeight, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma tendsto_weighted_cosWeight_of_charFun_pow
    {μs : ℕ → Measure (Euc d)} [∀ n, IsProbabilityMeasure (μs n)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (c : InfDivCharacteristics d)
    (hchar : ∀ v, Tendsto (fun n ↦ (charFun (μs n) v) ^ (m n)) atTop
      (𝓝 (Complex.exp (infDivExponent c v)))) :
    ∀ v, Tendsto (fun n ↦ charFun (((m n : ℝ≥0∞) • μs n).withDensity fun x ↦
        ENNReal.ofReal (cosWeight d x)) v) atTop
      (𝓝 (charFun (ENNReal.ofReal ((2 / 3) * ∑ i : Fin d, c.cov i i) • Measure.dirac 0 +
        c.levyMeasure.withDensity fun x ↦ ENNReal.ofReal (cosWeight d x)) v)) := by
  intro v
  have : ∀ n, IsFiniteMeasure ((m n : ℝ≥0∞) • μs n) := fun n ↦ ⟨by simp⟩
  have hs_n : ∀ n, charFun (((m n : ℝ≥0∞) • μs n).withDensity fun x ↦
      ENNReal.ofReal (cosWeight d x)) v =
      secondDiff (fun w ↦ (m n : ℂ) * (charFun (μs n) w - 1)) v := fun n ↦ by
    rw [← secondDiff_charFun]
    refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
    have hcf : ∀ w, charFun ((m n : ℝ≥0∞) • μs n) w = (m n : ℂ) * charFun (μs n) w := fun w ↦ by
      rw [charFun_apply, integral_smul_measure, ENNReal.toReal_natCast, Complex.real_smul,
        Complex.ofReal_natCast, ← charFun_apply]
    simp only [hcf]; ring
  rw [← secondDiff_infDivExponent c v]; simp_rw [hs_n, Metric.tendsto_atTop]; intro ε hε
  let D : ℝ := max 1 (d : ℝ); have hD : 0 < D := by positivity
  obtain ⟨N, hN⟩ := tendsto_uniform_mul_sub_one_of_tendsto_charFun_pow hm c hchar
    (R := ‖v‖ + 1) (ε := ε / (9 * D)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let fn : Euc d → ℂ := fun w ↦ (m n : ℂ) * (charFun (μs n) w - 1)
  have hfn_c : Continuous fn :=
    continuous_const.mul ((continuous_charFun (μ := μs n)).sub continuous_const)
  have hterm : ∀ i : Fin d,
      ‖(∫ t in (-1 : ℝ)..1, (2 * fn v - fn (v + t • EuclideanSpace.single i 1) -
          fn (v - t • EuclideanSpace.single i 1))) -
        (∫ t in (-1 : ℝ)..1, (2 * infDivExponent c v -
          infDivExponent c (v + t • EuclideanSpace.single i 1) -
          infDivExponent c (v - t • EuclideanSpace.single i 1)))‖ ≤ 8 * (ε / (9 * D)) := fun i ↦ by
    let ei : Euc d := EuclideanSpace.single i 1
    let g₁ : ℝ → ℂ := fun t ↦ 2 * fn v - fn (v + t • ei) - fn (v - t • ei)
    let g₂ : ℝ → ℂ := fun t ↦ 2 * infDivExponent c v -
      infDivExponent c (v + t • ei) - infDivExponent c (v - t • ei)
    have hci : Continuous g₁ := by dsimp only [g₁]; fun_prop
    have hψi : Continuous g₂ := Continuous.sub (Continuous.sub continuous_const
      ((continuous_infDivExponent c).comp (by fun_prop)))
      ((continuous_infDivExponent c).comp (by fun_prop))
    rw [← intervalIntegral.integral_sub (hci.intervalIntegrable _ _) (hψi.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
    have hbd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖g₁ t - g₂ t‖ ≤ 4 * (ε / (9 * D)) := fun t ht ↦ by
      have he1 : ‖ei‖ ≤ 1 := by rw [PiLp.norm_single, norm_one]
      have hmem : ∀ s : ℝ, |s| ≤ 1 → v + s • ei ∈ Metric.closedBall (0 : Euc d) (‖v‖ + 1) :=
        fun s hs ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
          linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg ei), he1]
      have h0 := hN n hn v (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      have h1 := hN n hn (v + t • ei) (hmem t (abs_le.mpr ht))
      have h2 := hN n hn (v - t • ei)
        (by simpa [sub_eq_add_neg, neg_smul] using hmem (-t) (by simpa using abs_le.mpr ht))
      rw [show g₁ t - g₂ t = 2 * (fn v - infDivExponent c v) -
          (fn (v + t • ei) - infDivExponent c (v + t • ei)) -
          (fn (v - t • ei) - infDivExponent c (v - t • ei)) by dsimp only [g₁, g₂]; ring]
      have hn1 := norm_sub_le (2 * (fn v - infDivExponent c v) -
        (fn (v + t • ei) - infDivExponent c (v + t • ei)))
        (fn (v - t • ei) - infDivExponent c (v - t • ei))
      have hn2 := norm_sub_le (2 * (fn v - infDivExponent c v))
        (fn (v + t • ei) - infDivExponent c (v + t • ei))
      rw [norm_mul, Complex.norm_ofNat] at hn2; linarith
    exact (intervalIntegral.integral_mono_on (by norm_num)
      ((hci.sub hψi).norm.intervalIntegrable _ _) intervalIntegrable_const hbd).trans_eq
      (by rw [intervalIntegral.integral_const]; norm_num; ring)
  rw [dist_eq_norm, secondDiff, secondDiff, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  calc ∑ i : Fin d, _ ≤ ∑ _ : Fin d, (8 * (ε / (9 * D))) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (d : ℝ) * (8 * (ε / (9 * D))) := by simp
    _ ≤ D * (8 * (ε / (9 * D))) := by gcongr; exact le_max_right _ _
    _ = 8 / 9 * ε := by field_simp [hD.ne']
    _ < ε := by linarith

private lemma tendsto_truncated_of_tendsto_charFun_pow
    {μs : ℕ → Measure (Euc d)} [∀ n, IsProbabilityMeasure (μs n)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (c : InfDivCharacteristics d)
    {h : ℝ} (hh : 0 < h) (hcont : c.levyMeasure {x | ‖x‖ = h} = 0)
    (hchar : ∀ v, Tendsto (fun n ↦ (charFun (μs n) v) ^ (m n)) atTop
      (𝓝 (Complex.exp (infDivExponent c v)))) :
    TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure ∧
      Tendsto (fun n ↦ (m n : ℝ) • truncatedCov (μs n) h) atTop (𝓝 (modifiedCov c h)) ∧
      Tendsto (fun n ↦ (m n : ℝ) • truncatedDrift (μs n) h) atTop (𝓝 (modifiedDrift c h)) := by
  let νs : ℕ → Measure (Euc d) := fun n ↦ (m n : ℝ≥0∞) • μs n
  have : ∀ n, IsFiniteMeasure (νs n) := fun n ↦ ⟨by simp [νs]⟩
  have : IsFiniteMeasure (c.levyMeasure.withDensity fun x ↦ ENNReal.ofReal (cosWeight d x)) :=
    isFiniteMeasure_levy_cosWeight c.levyMeasure c.isLevyMeasure
  have hchar_ρ := tendsto_weighted_cosWeight_of_charFun_pow hm c hchar
  have hvague : TendstoVagueAwayFromZero νs c.levyMeasure :=
    tendstoVagueAwayFromZero_of_tendsto_weighted_charFun c.isLevyMeasure cosWeight_continuous
      cosWeight_nonneg ⟨8 * d, cosWeight_le⟩ cosWeight_pos_of_norm_ge
      ((2 / 3) * ∑ i : Fin d, c.cov i i) hchar_ρ
  have hmass_ρ : Tendsto (fun n ↦ ((νs n).withDensity fun x ↦
      ENNReal.ofReal (cosWeight d x)).real Set.univ) atTop (𝓝 ((ENNReal.ofReal
      ((2 / 3) * ∑ i : Fin d, c.cov i i) • Measure.dirac 0 + c.levyMeasure.withDensity
      fun x ↦ ENNReal.ofReal (cosWeight d x)).real Set.univ)) := by
    simpa [Function.comp_def, charFun_zero] using (Complex.continuous_re.tendsto _).comp (hchar_ρ 0)
  obtain ⟨M_ρ, hM_ρ⟩ := hmass_ρ.bddAbove_range
  let C_hd : ℝ := max 1 (h ^ 2) * (9 * max 1 (d : ℝ) / 2)
  let M : ℝ := max 1 (max (C_hd * M_ρ) (∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂c.levyMeasure))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_n : ∀ n, ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂(νs n) ≤ M := fun n ↦ by
    have h1 : ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂(νs n) ≤
        C_hd * ∫ x in {x | ‖x‖ < h}, cosWeight d x ∂(νs n) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_ball_of_continuous (continuous_norm.pow 2) h)
        ((integrableOn_ball_of_continuous cosWeight_continuous h).const_mul C_hd)
        (meas_norm_lt h) fun x hx ↦ ?_
      have hle := (norm_sq_le_max_min (Set.mem_ofPred_eq.mp hx)).trans
        (mul_le_mul_of_nonneg_left (min_one_norm_sq_le_cosWeight x) (by positivity))
      linarith [show max 1 (h ^ 2) * ((9 * max 1 (d : ℝ) / 2) * cosWeight d x) =
        C_hd * cosWeight d x by ring]
    have h2 : ∫ x in {x | ‖x‖ < h}, cosWeight d x ∂(νs n) ≤
        ((νs n).withDensity fun x ↦ ENNReal.ofReal (cosWeight d x)).real Set.univ := by
      have hcw_int : Integrable (cosWeight d) (νs n) := Integrable.of_bound
        cosWeight_continuous.aestronglyMeasurable (8 * d) (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (cosWeight_nonneg x)]; exact cosWeight_le x)
      refine (setIntegral_le_integral hcw_int (ae_of_all _ cosWeight_nonneg)).trans_eq ?_
      rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hcw_int (ae_of_all _ cosWeight_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg cosWeight_nonneg)]
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans
      ((mul_le_mul_of_nonneg_left (hM_ρ ⟨n, rfl⟩) (by positivity)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
  have hM_ν : ∫ x in {x | ‖x‖ < h}, ‖x‖ ^ 2 ∂c.levyMeasure ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hlin : ∀ u : Euc d,
      Tendsto (fun n ↦ Complex.I * (⟪u, (m n : ℝ) • truncatedDrift (μs n) h⟫ : ℂ) -
        (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ ((m n : ℝ) • truncatedCov (μs n) h).mulVec u.ofLp : ℝ) : ℂ))
        atTop
        (𝓝 (Complex.I * (⟪u, modifiedDrift c h⟫ : ℂ) -
          (1 / 2 : ℂ) * ((u.ofLp ⬝ᵥ (modifiedCov c h).mulVec u.ofLp : ℝ) : ℂ))) :=
    tendsto_linearQuad_of_truncated_charFun_pow hm c hh hcont hchar hvague hM_pos hM_n hM_ν
  refine ⟨hvague, ?_, ?_⟩
  · have hquad_tend : ∀ u : Euc d,
        Tendsto (fun n ↦ u.ofLp ⬝ᵥ ((m n : ℝ) • truncatedCov (μs n) h).mulVec u.ofLp) atTop
          (𝓝 (u.ofLp ⬝ᵥ (modifiedCov c h).mulVec u.ofLp)) := fun u ↦ by
      simpa [mul_comm Complex.I] using
        ((Complex.continuous_re.tendsto _).comp (hlin u)).const_mul (-2)
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    let ei : Euc d := EuclideanSpace.single i 1; let ej : Euc d := EuclideanSpace.single j 1
    have hsymm_pol : ∀ (A : Matrix (Fin d) (Fin d) ℝ), A i j = A j i →
        A i j = (1 / 2 : ℝ) * ((ei + ej).ofLp ⬝ᵥ A.mulVec (ei + ej).ofLp -
          ei.ofLp ⬝ᵥ A.mulVec ei.ofLp - ej.ofLp ⬝ᵥ A.mulVec ej.ofLp) := fun A hA ↦ by
      have hbasis : ∀ r s : Fin d, (EuclideanSpace.single r (1 : ℝ)).ofLp ⬝ᵥ
          A.mulVec (EuclideanSpace.single s (1 : ℝ)).ofLp = A r s := fun r s ↦ by
        simp [dotProduct, Matrix.mulVec, PiLp.single_apply]
      have hadd : (ei + ej).ofLp ⬝ᵥ A.mulVec (ei + ej).ofLp =
          ei.ofLp ⬝ᵥ A.mulVec ei.ofLp + ei.ofLp ⬝ᵥ A.mulVec ej.ofLp +
          ej.ofLp ⬝ᵥ A.mulVec ei.ofLp + ej.ofLp ⬝ᵥ A.mulVec ej.ofLp := by
        simp only [WithLp.ofLp_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]; ring
      rw [hadd, hbasis i j, hbasis j i, hA]; ring
    have hAn : ∀ n, ((m n : ℝ) • truncatedCov (μs n) h) i j =
        ((m n : ℝ) • truncatedCov (μs n) h) j i := fun n ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, truncatedCov_apply]
      congr 1; exact setIntegral_congr_fun (meas_norm_lt h) fun x _ ↦ mul_comm _ _
    have hA0 : modifiedCov c h i j = modifiedCov c h j i := by
      simpa using (modifiedCov_posSemidef c h).isHermitian.apply j i
    change Tendsto (fun n ↦ ((m n : ℝ) • truncatedCov (μs n) h) i j) atTop (𝓝 (modifiedCov c h i j))
    simp_rw [fun n ↦ hsymm_pol _ (hAn n), hsymm_pol _ hA0]
    exact (((hquad_tend (ei + ej)).sub (hquad_tend ei)).sub (hquad_tend ej)).const_mul (1 / 2)
  · have hcoord : ∀ i : Fin d, Tendsto (fun n ↦ ((m n : ℝ) • truncatedDrift (μs n) h) i) atTop
        (𝓝 ((modifiedDrift c h) i)) := fun i ↦ by
      simpa [Function.comp_def, Complex.sub_im, Complex.mul_im,
        EuclideanSpace.inner_single_left, (by norm_num : (1 / 2 : ℂ).im = 0)] using
        (Complex.continuous_im.tendsto _).comp (hlin (EuclideanSpace.single i 1))
    simpa [Function.comp_def] using
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).tendsto (modifiedDrift c h).ofLp).comp
        (tendsto_pi_nhds.mpr hcoord)

private lemma tendsto_charFun_pow_iff_truncated
    (μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))) [∀ n, IsProbabilityMeasure (μs n)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (c : InfDivCharacteristics d) {h : ℝ} (hh : 0 < h)
    (hcont : c.levyMeasure {x | ‖x‖ = h} = 0) :
    (∀ u, Tendsto (fun n ↦ (charFun (μs n) u) ^ (m n)) atTop
        (𝓝 (Complex.exp (infDivExponent c u)))) ↔
      TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure ∧
      Tendsto (fun n ↦ (m n : ℝ) • Matrix.of fun i j ↦
          ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h)) ∧
      Tendsto (fun n ↦ (m n : ℝ) • ∫ x in {x | ‖x‖ < h}, x ∂(μs n)) atTop
        (𝓝 (modifiedDrift c h)) := by
  simp_rw [← truncatedCov_def, ← truncatedDrift_def]
  exact ⟨fun hchar ↦ tendsto_truncated_of_tendsto_charFun_pow hm c hh hcont hchar,
   fun ⟨hv, hc, hd⟩ u ↦ tendsto_charFun_pow_of_tendsto_mul_sub_one hm c u
     (tendsto_mul_charFun_sub_one_of_truncated c hh hcont hv hc hd u)⟩

end CosDiff

/-! ### Main bidirectional triangular array CLT theorems -/

section MainTheorems

variable {d : ℕ}

private lemma map_sum_eq_convolutionPower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {ξ : Fin m → Ω → Euc d} (hξ : ∀ j, AEMeasurable (ξ j) P)
    (hindep : iIndepFun ξ P) {μ : Measure (Euc d)} [IsFiniteMeasure μ]
    (hlaw : ∀ j, P.map (ξ j) = μ) :
    P.map (fun ω ↦ ∑ j : Fin m, ξ j ω) = μ.convolutionPower m := by
  have : AEMeasurable (fun ω ↦ ∑ j : Fin m, ξ j ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hξ j
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  simpa [hlaw, Measure.charFun_convolutionPower] using
    congrFun (hindep.charFun_map_fun_sum_eq_prod hξ) u

/-- **Kallenberg (2002), Theorem 13.12 / Theorem 13.14 (convolution-power form)**:
for row distributions `(μs n)` and row lengths `m n → ∞`, the $m_n$-fold convolution powers
`(μs n)^{* m_n}` converge weakly to `infDivMeasure c` if and only if at a continuity radius
$h > 0$ (`c.levyMeasure {x | ‖x‖ = h} = 0`), the row jump measures converge vaguely away from $0$
to `c.levyMeasure`, the truncated covariances converge to `modifiedCov c h`, and the truncated
drifts converge to `modifiedDrift c h`. -/
theorem tendsto_convolutionPower_infDivMeasure_iff
    (μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))) [∀ n, IsProbabilityMeasure (μs n)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (c : InfDivCharacteristics d) {h : ℝ} (hh : 0 < h)
    (hcont : c.levyMeasure {x | ‖x‖ = h} = 0) :
    Tendsto (fun n ↦ ((μs n).convolutionPower (m n)).toProbabilityMeasure)
        atTop (𝓝 (infDivMeasure c).toProbabilityMeasure) ↔
      TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure ∧
      Tendsto (fun n ↦ (m n : ℝ) • Matrix.of fun i j ↦
          ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h)) ∧
      Tendsto (fun n ↦ (m n : ℝ) • ∫ x in {x | ‖x‖ < h}, x ∂(μs n)) atTop
        (𝓝 (modifiedDrift c h)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  simp only [Measure.coe_toProbabilityMeasure, Measure.charFun_convolutionPower,
    charFun_infDivMeasure]
  exact tendsto_charFun_pow_iff_truncated μs hm c hh hcont

/-- **Kallenberg (2002), Theorem 13.12 / Corollary 13.16 (i.i.d. triangular array, law form)**:
for a triangular array of rowwise independent, identically distributed random vectors `ξ n j` on
probability spaces `(Ω n, P n)` with common marginal law `μs n` and `m n → ∞`, the laws of the
row sums converge weakly to `infDivMeasure c` if and only if the three truncated characteristic
conditions `(i)–(iii)` hold at any continuity radius $h > 0$. -/
theorem tendsto_iid_array_infDivMeasure_iff
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {ξ : ∀ n, Fin (m n) → Ω n → EuclideanSpace ℝ (Fin d)}
    (hξ_meas : ∀ n j, AEMeasurable (ξ n j) (P n)) (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    (μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))) [∀ n, IsProbabilityMeasure (μs n)]
    (hξ_law : ∀ n j, (P n).map (ξ n j) = μs n)
    (c : InfDivCharacteristics d) {h : ℝ} (hh : 0 < h)
    (hcont : c.levyMeasure {x | ‖x‖ = h} = 0) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
        (fun n ↦ ⟨(P n).map (fun ω ↦ ∑ j : Fin (m n), ξ n j ω),
          have : AEMeasurable (fun ω ↦ ∑ j : Fin (m n), ξ n j ω) (P n) :=
            Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hξ_meas n j
          inferInstance⟩)
        atTop (𝓝 (infDivMeasure c).toProbabilityMeasure) ↔
      TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure ∧
      Tendsto (fun n ↦ (m n : ℝ) • Matrix.of fun i j ↦
          ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h)) ∧
      Tendsto (fun n ↦ (m n : ℝ) • ∫ x in {x | ‖x‖ < h}, x ∂(μs n)) atTop
        (𝓝 (modifiedDrift c h)) := by
  have hsub : (fun n ↦ (⟨(P n).map (fun ω ↦ ∑ j : Fin (m n), ξ n j ω),
      have : AEMeasurable (fun ω ↦ ∑ j : Fin (m n), ξ n j ω) (P n) :=
        Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hξ_meas n j
      inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) =
      fun n ↦ ((μs n).convolutionPower (m n)).toProbabilityMeasure := funext fun n ↦
    ProbabilityMeasure.toMeasure_injective
      (map_sum_eq_convolutionPower (hξ_meas n) (hξ_indep n) (hξ_law n))
  rw [hsub]; exact tendsto_convolutionPower_infDivMeasure_iff μs hm c hh hcont

private lemma tendstoInDistribution_sum_iid_array_target_iff
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Z : Ω₀ → Euc d} (hZ : AEMeasurable Z P₀)
    {c : InfDivCharacteristics d} (hc : P₀.map Z = infDivMeasure c)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {ξ : ∀ n, Fin (m n) → Ω n → Euc d}
    (hξ_meas : ∀ n j, AEMeasurable (ξ n j) (P n)) (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    (μs : ℕ → Measure (Euc d)) [∀ n, IsProbabilityMeasure (μs n)]
    (hξ_law : ∀ n j, (P n).map (ξ n j) = μs n) {h : ℝ} (hh : 0 < h)
    (hcont : c.levyMeasure {x | ‖x‖ = h} = 0) :
    TendstoInDistribution (fun n ω ↦ ∑ j : Fin (m n), ξ n j ω) atTop Z P P₀ ↔
      TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure ∧
      Tendsto (fun n ↦ (m n : ℝ) • Matrix.of fun i j ↦
          ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h)) ∧
      Tendsto (fun n ↦ (m n : ℝ) • ∫ x in {x | ‖x‖ < h}, x ∂(μs n)) atTop
        (𝓝 (modifiedDrift c h)) := by
  rw [tendstoInDistribution_iff_tendsto_charFun
    (fun n ↦ Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hξ_meas n j) hZ, hc]
  simp_rw [charFun_infDivMeasure, fun n t ↦ by
    simpa [hξ_law] using congrFun ((hξ_indep n).charFun_map_fun_sum_eq_prod (hξ_meas n)) t]
  exact tendsto_charFun_pow_iff_truncated μs hm c hh hcont

/-- **Kallenberg (2002), Theorem 13.12 / Corollary 13.16 (`TendstoInDistribution` form)**:
for a triangular array of rowwise i.i.d. random vectors `ξ n j` with marginal laws `μs n` and
`m n → ∞`, the row sums converge in distribution to `infDivMeasure c` if and only if the three
truncated characteristic conditions `(i)–(iii)` hold at any continuity radius $h > 0$. -/
theorem tendstoInDistribution_sum_iid_array_iff
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {ξ : ∀ n, Fin (m n) → Ω n → EuclideanSpace ℝ (Fin d)}
    (hξ_meas : ∀ n j, AEMeasurable (ξ n j) (P n)) (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    (μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))) [∀ n, IsProbabilityMeasure (μs n)]
    (hξ_law : ∀ n j, (P n).map (ξ n j) = μs n)
    (c : InfDivCharacteristics d) {h : ℝ} (hh : 0 < h)
    (hcont : c.levyMeasure {x | ‖x‖ = h} = 0) :
    TendstoInDistribution (fun n ω ↦ ∑ j : Fin (m n), ξ n j ω) atTop id P (infDivMeasure c) ↔
      TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure ∧
      Tendsto (fun n ↦ (m n : ℝ) • Matrix.of fun i j ↦
          ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h)) ∧
      Tendsto (fun n ↦ (m n : ℝ) • ∫ x in {x | ‖x‖ < h}, x ∂(μs n)) atTop
        (𝓝 (modifiedDrift c h)) :=
  tendstoInDistribution_sum_iid_array_target_iff aemeasurable_id Measure.map_id hm hξ_meas
    hξ_indep μs hξ_law hh hcont

/-- **Kallenberg (2002), Corollary 13.16 (target random variable form)**:
for a triangular array of rowwise i.i.d. random vectors `ξ n j` with marginal laws `μs n` and
`m n → ∞`, and a target random vector `Z` whose law is `infDivMeasure c`, the row sums converge
in distribution to `Z` if and only if the three truncated characteristic conditions `(i)–(iii)`
hold at any continuity radius $h > 0$. -/
theorem tendstoInDistribution_sum_iid_array_self_iff
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Z : Ω₀ → EuclideanSpace ℝ (Fin d)} (hZ : AEMeasurable Z P₀)
    {c : InfDivCharacteristics d} (hc : P₀.map Z = infDivMeasure c)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {ξ : ∀ n, Fin (m n) → Ω n → EuclideanSpace ℝ (Fin d)}
    (hξ_meas : ∀ n j, AEMeasurable (ξ n j) (P n)) (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    (μs : ℕ → Measure (EuclideanSpace ℝ (Fin d))) [∀ n, IsProbabilityMeasure (μs n)]
    (hξ_law : ∀ n j, (P n).map (ξ n j) = μs n)
    {h : ℝ} (hh : 0 < h) (hcont : c.levyMeasure {x | ‖x‖ = h} = 0) :
    TendstoInDistribution (fun n ω ↦ ∑ j : Fin (m n), ξ n j ω) atTop Z P P₀ ↔
      TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure ∧
      Tendsto (fun n ↦ (m n : ℝ) • Matrix.of fun i j ↦
          ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h)) ∧
      Tendsto (fun n ↦ (m n : ℝ) • ∫ x in {x | ‖x‖ < h}, x ∂(μs n)) atTop
        (𝓝 (modifiedDrift c h)) :=
  tendstoInDistribution_sum_iid_array_target_iff hZ hc hm hξ_meas hξ_indep μs hξ_law hh hcont

end MainTheorems

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private def diracMix (p : ℝ) (e : Euc 1) : Measure (Euc 1) :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac e

private lemma isProbabilityMeasure_diracMix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : Euc 1) :
    IsProbabilityMeasure (diracMix p e) :=
  ⟨by simp [diracMix, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]⟩

private lemma charFun_diracMix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e u : Euc 1) :
    charFun (diracMix p e) u =
      ((1 - p : ℝ) : ℂ) + ((p : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪u, e⟫ : ℂ)) := by
  have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac (0 : Euc 1)) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac e) := ⟨by simp⟩
  rw [diracMix, charFun_apply, integral_add_measure (integrable_cexp_inner _)
    (integrable_cexp_inner _), integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0,
    Complex.real_smul, Complex.real_smul, inner_zero_left, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, real_inner_comm e u, mul_comm _ Complex.I]

/-- Non-vacuity witness: on $\mathbb{R}^1$, the $(1 / (n + 1))$-Bernoulli triangular array with
row lengths $m_n = n + 1$ converges in distribution to the unit Poisson law and satisfies all
three truncated characteristic conditions at radius $h = 2$. -/
theorem tendsto_bernoulliPoissonArray_infDivMeasure :
    ∃ (μs : ℕ → Measure (EuclideanSpace ℝ (Fin 1))) (_ : ∀ n, IsProbabilityMeasure (μs n))
      (m : ℕ → ℕ) (c : InfDivCharacteristics 1) (h : ℝ),
      (∀ n : ℕ, μs n =
        ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) • Measure.dirac 0 +
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) • Measure.dirac (EuclideanSpace.single 0 (1 : ℝ))) ∧
      m = (fun n ↦ n + 1) ∧ c.cov = 0 ∧ c.drift = EuclideanSpace.single 0 (1 : ℝ) ∧
      c.levyMeasure = Measure.dirac (EuclideanSpace.single 0 (1 : ℝ)) ∧ h = 2 ∧
      Tendsto m atTop atTop ∧ 0 < h ∧ c.levyMeasure {x | ‖x‖ = h} = 0 ∧
      Tendsto (fun n ↦ ((μs n).convolutionPower (m n)).toProbabilityMeasure)
        atTop (𝓝 (infDivMeasure c).toProbabilityMeasure) ∧
      TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure ∧
      Tendsto (fun n ↦ (m n : ℝ) • Matrix.of fun i j ↦
          ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h)) ∧
      Tendsto (fun n ↦ (m n : ℝ) • ∫ x in {x | ‖x‖ < h}, x ∂(μs n)) atTop
        (𝓝 (modifiedDrift c h)) := by
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀_norm
  let p : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  let μs : ℕ → Measure (Euc 1) := fun n ↦ diracMix (p n) e₀
  have hp_mem : ∀ n, 0 ≤ p n ∧ p n ≤ 1 :=
    fun n ↦ ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)⟩
  let _ : ∀ n, IsProbabilityMeasure (μs n) :=
    fun n ↦ isProbabilityMeasure_diracMix (hp_mem n).1 (hp_mem n).2 e₀
  let m : ℕ → ℕ := fun n ↦ n + 1
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 1
  let c : InfDivCharacteristics 1 :=
    ⟨0, Matrix.PosSemidef.zero, e₀, Measure.dirac e₀, isLevyMeasure_dirac he₀_ne⟩
  have hcont : c.levyMeasure {x | ‖x‖ = (2 : ℝ)} = 0 := by
    simp only [c, Measure.dirac_apply' _
      (isClosed_eq continuous_norm continuous_const).measurableSet]
    rw [Set.indicator_of_notMem (by simp [he₀_norm])]
  have hcf_n : ∀ n u, (m n : ℂ) * (charFun (μs n) u - 1) = infDivExponent c u := fun n u ↦ by
    rw [charFun_diracMix (hp_mem n).1 (hp_mem n).2, infDivExponent_def]
    simp only [c, Matrix.zero_mulVec, dotProduct_zero, Complex.ofReal_zero, mul_zero, sub_zero,
      integral_dirac, he₀_norm, p, m, Nat.cast_add, Nat.cast_one]
    have hne : ((n : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    norm_num; field_simp [hne]; ring
  have hconv : Tendsto (fun n ↦ ((μs n).convolutionPower (m n)).toProbabilityMeasure) atTop
      (𝓝 (infDivMeasure c).toProbabilityMeasure) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    simp only [Measure.coe_toProbabilityMeasure, Measure.charFun_convolutionPower,
      charFun_infDivMeasure]
    exact fun u ↦ tendsto_charFun_pow_of_tendsto_mul_sub_one hm c u
      (tendsto_const_nhds.congr fun n ↦ (hcf_n n u).symm)
  have htr := (tendsto_convolutionPower_infDivMeasure_iff μs hm c (by norm_num) hcont).mp hconv
  have hμs_eq : ∀ n : ℕ, μs n =
      ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) • Measure.dirac (EuclideanSpace.single 0 (1 : ℝ)) :=
    fun n ↦ by simp [μs, diracMix, p, e₀, one_div]
  exact ⟨μs, inferInstance, m, c, 2, hμs_eq, rfl, rfl, rfl, rfl, rfl,
    hm, by norm_num, hcont, hconv, htr.1, htr.2.1, htr.2.2⟩

/-- Sharpness witness: the row-length assumption `Tendsto m atTop atTop` is essential in both
directions when $m_n = 1$ is constant:
1. A constant Gaussian sequence converges trivially to `infDivMeasure c` while its truncated
   covariance fails to converge to `modifiedCov c 1`.
2. A constant $(1/2)\delta_0 + (1/2)\delta_{e_0}$ sequence satisfies conditions `(i)–(iii)` at
   $h = 2$ identically while failing to converge to `infDivMeasure c`. -/
theorem not_tendsto_iid_array_infDivMeasure_of_const_rowLength :
    (∃ (μs : ℕ → Measure (EuclideanSpace ℝ (Fin 1))) (_ : ∀ n, IsProbabilityMeasure (μs n))
        (c : InfDivCharacteristics 1) (h : ℝ),
        0 < h ∧ c.levyMeasure {x | ‖x‖ = h} = 0 ∧
        Tendsto (fun n ↦ ((μs n).convolutionPower 1).toProbabilityMeasure)
          atTop (𝓝 (infDivMeasure c).toProbabilityMeasure) ∧
        ¬ Tendsto (fun n ↦ ((1 : ℕ) : ℝ) • Matrix.of fun i j ↦
            ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h))) ∧
    (∃ (μs : ℕ → Measure (EuclideanSpace ℝ (Fin 1))) (_ : ∀ n, IsProbabilityMeasure (μs n))
        (c : InfDivCharacteristics 1) (h : ℝ),
        0 < h ∧ c.levyMeasure {x | ‖x‖ = h} = 0 ∧
        TendstoVagueAwayFromZero (fun n ↦ ((1 : ℕ) : ℝ≥0∞) • μs n) c.levyMeasure ∧
        Tendsto (fun n ↦ ((1 : ℕ) : ℝ) • Matrix.of fun i j ↦
            ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h)) ∧
        Tendsto (fun n ↦ ((1 : ℕ) : ℝ) • ∫ x in {x | ‖x‖ < h}, x ∂(μs n)) atTop
          (𝓝 (modifiedDrift c h)) ∧
        ¬ Tendsto (fun n ↦ ((μs n).convolutionPower 1).toProbabilityMeasure)
          atTop (𝓝 (infDivMeasure c).toProbabilityMeasure)) := by
  constructor
  · let c : InfDivCharacteristics 1 := ⟨1, Matrix.PosSemidef.one, 0, 0, isLevyMeasure_zero⟩
    refine ⟨fun _ ↦ infDivMeasure c, fun _ ↦ inferInstance, c, 1, zero_lt_one, by simp [c],
      by simp only [Measure.convolutionPower_one]; exact tendsto_const_nhds, fun hcov ↦ ?_⟩
    have hconst : (truncatedCov (infDivMeasure c) 1) 0 0 = 1 := by
      have h00 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hcov 0) 0
      have hconst_tend : Tendsto (fun _ : ℕ ↦ (truncatedCov (infDivMeasure c) 1) 0 0)
          atTop (𝓝 ((truncatedCov (infDivMeasure c) 1) 0 0)) := tendsto_const_nhds
      have heq := tendsto_nhds_unique hconst_tend (by simpa [truncatedCov_apply] using h00)
      simpa [c, modifiedCov_def] using heq
    let μ := infDivMeasure c
    have h_sq_lt : ∀ x ∈ {x : Euc 1 | ‖x‖ < 1}, x 0 * x 0 < 1 := fun x hx ↦ by
      have hnorm : ‖x‖ = |x 0| := by
        rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      have hx' : |x 0| < 1 := by rw [← hnorm]; exact hx
      have hsq : (x 0) ^ 2 < 1 := by rw [← sq_abs (x 0)]; nlinarith [abs_nonneg (x 0)]
      linarith [show x 0 * x 0 = (x 0) ^ 2 by ring]
    have hlt : (truncatedCov μ 1) 0 0 < 1 := by
      by_cases hball : μ {x : Euc 1 | ‖x‖ < 1} = 0
      · rw [truncatedCov_apply, Measure.restrict_eq_zero.mpr hball, integral_zero_measure]
        norm_num
      · have hpos : 0 < ∫ x in {x : Euc 1 | ‖x‖ < 1}, (1 - x 0 * x 0) ∂μ := by
          rw [setIntegral_pos_iff_support_of_nonneg_ae]
          · rw [show Function.support (fun x : Euc 1 ↦ 1 - x 0 * x 0) ∩ {x | ‖x‖ < 1} =
                {x | ‖x‖ < 1} from Set.inter_eq_right.mpr fun x hx ↦
                  sub_ne_zero.mpr (h_sq_lt x hx).ne']
            exact pos_iff_ne_zero.mpr hball
          · exact ae_restrict_of_forall_mem (meas_norm_lt 1) fun x hx ↦
              sub_nonneg.mpr (h_sq_lt x hx).le
          · exact integrableOn_ball_of_continuous (by fun_prop) 1
        rw [integral_sub (integrableOn_ball_of_continuous continuous_const 1)
          (integrableOn_ball_of_continuous (by fun_prop) 1), setIntegral_const, smul_eq_mul,
          mul_one] at hpos
        have hle1 : μ.real {x : Euc 1 | ‖x‖ < 1} ≤ 1 := by
          simpa [measureReal_def] using
            (measureReal_mono (Set.subset_univ _) (measure_ne_top μ Set.univ))
        rw [truncatedCov_apply]; linarith
    linarith
  · let e₀ : Euc 1 := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀_norm
    let μ₀ : Measure (Euc 1) := diracMix (1 / 2) e₀
    have hμ₀ : IsProbabilityMeasure μ₀ :=
      isProbabilityMeasure_diracMix (by norm_num) (by norm_num) e₀
    let ν₀ : Measure (Euc 1) := (1 / 2 : ℝ≥0∞) • Measure.dirac e₀
    have : IsFiniteMeasure ν₀ := ⟨by simp [ν₀]⟩
    have hν₀_levy : IsLevyMeasure ν₀ := isLevyMeasure_of_isFiniteMeasure
      (by simp [ν₀, Measure.dirac_apply' _ (measurableSet_singleton _), he₀_ne.symm])
    let c : InfDivCharacteristics 1 := ⟨0, Matrix.PosSemidef.zero, (1 / 2 : ℝ) • e₀, ν₀, hν₀_levy⟩
    have hcont : c.levyMeasure {x | ‖x‖ = (2 : ℝ)} = 0 := by
      simp only [c, ν₀, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (isClosed_eq continuous_norm continuous_const).measurableSet]
      rw [Set.indicator_of_notMem (by simp [he₀_norm])]; simp
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Euc 1)) := ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac e₀) := ⟨by simp⟩
    have hlt2 : ‖e₀‖ < (2 : ℝ) := by linarith [he₀_norm]
    have hμ₀_eq : μ₀ = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ := by
      simp only [μ₀, diracMix, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
        ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    refine ⟨fun _ ↦ μ₀, fun _ ↦ hμ₀, c, 2, by norm_num, hcont, ?_, ?_, ?_, fun hconv ↦ ?_⟩
    · rw [tendstoVagueAwayFromZero_iff]
      intro f ⟨ε, hε, hf⟩
      have heq : ∫ x, f x ∂μ₀ = (1 / 2 : ℝ) * f e₀ := by
        rw [hμ₀_eq, integral_add_measure (f.integrable _) (f.integrable _), integral_smul_measure,
          integral_smul_measure, integral_dirac, integral_dirac, hf 0 (by simpa)]
        norm_num [ENNReal.toReal_div]
      have heq_ν : ∫ x, f x ∂c.levyMeasure = (1 / 2 : ℝ) * f e₀ := by
        change ∫ x, f x ∂ν₀ = _
        rw [integral_smul_measure, integral_dirac]; norm_num [ENNReal.toReal_div]
      rw [show (fun _ : ℕ ↦ ∫ x, f x ∂(((1 : ℕ) : ℝ≥0∞) • μ₀)) =
          fun _ ↦ (1 / 2 : ℝ) * f e₀ from funext fun _ ↦ by simpa using heq, heq_ν]
      exact tendsto_const_nhds (x := (1 / 2 : ℝ) * f e₀)
    · have heq_cov : (Matrix.of fun i j ↦ ∫ x in {x : Euc 1 | ‖x‖ < (2 : ℝ)}, x i * x j ∂μ₀) =
          modifiedCov c 2 := by
        ext i j; obtain rfl : i = 0 := Subsingleton.elim i 0
        obtain rfl : j = 0 := Subsingleton.elim j 0
        have hc0 : Continuous fun x : Euc 1 ↦ x 0 * x 0 := by fun_prop
        have hres : μ₀.restrict {x : Euc 1 | ‖x‖ < (2 : ℝ)} =
            ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Euc 1)).restrict {x : Euc 1 | ‖x‖ < (2 : ℝ)} +
            ((1 / 2 : ℝ≥0∞) • Measure.dirac e₀).restrict {x : Euc 1 | ‖x‖ < (2 : ℝ)} := by
          rw [hμ₀_eq, Measure.restrict_add]
        simp only [c, modifiedCov_def, zero_add, Matrix.of_apply, ν₀]
        rw [hres, integral_add_measure
          (integrableOn_ball_of_continuous (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0) hc0 2)
          (integrableOn_ball_of_continuous (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac e₀) hc0 2)]
        simp [Measure.restrict_smul, integral_smul_measure, setIntegral_dirac, hlt2]
      simp only [Nat.cast_one, one_smul, heq_cov]; exact tendsto_const_nhds
    · have h21 : modifiedDrift c 2 = (1 / 2 : ℝ) • e₀ := by
        rw [modifiedDrift_eq_add_of_one_lt c (by norm_num)]
        have hmem : ¬ (1 < ‖e₀‖ ∧ ‖e₀‖ < 2) := by rw [he₀_norm]; norm_num
        simp [c, ν₀, Measure.restrict_smul, integral_smul_measure, setIntegral_dirac,
          ite_eq_right_iff.mpr fun h ↦ (hmem h).elim]
      have heq_drift : (∫ x in {x : Euc 1 | ‖x‖ < (2 : ℝ)}, x ∂μ₀) = modifiedDrift c 2 := by
        have hres : μ₀.restrict {x : Euc 1 | ‖x‖ < (2 : ℝ)} =
            ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Euc 1)).restrict {x : Euc 1 | ‖x‖ < (2 : ℝ)} +
            ((1 / 2 : ℝ≥0∞) • Measure.dirac e₀).restrict {x : Euc 1 | ‖x‖ < (2 : ℝ)} := by
          rw [hμ₀_eq, Measure.restrict_add]
        rw [h21, hres, integral_add_measure
          (integrableOn_ball_of_continuous (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0)
            (by fun_prop : Continuous fun x : Euc 1 ↦ x) 2)
          (integrableOn_ball_of_continuous (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac e₀)
            (by fun_prop : Continuous fun x : Euc 1 ↦ x) 2)]
        simp [Measure.restrict_smul, integral_smul_measure, setIntegral_dirac, hlt2]
      simp only [Nat.cast_one, one_smul, heq_drift]; exact tendsto_const_nhds
    · have hconv' : Tendsto (fun _ : ℕ ↦ μ₀.toProbabilityMeasure) (atTop : Filter ℕ)
          (𝓝 (infDivMeasure c).toProbabilityMeasure) := by
        simpa [Measure.convolutionPower_one] using hconv
      have hmeas : μ₀ = infDivMeasure c :=
        (Measure.toProbabilityMeasure_inj μ₀ _).mp (tendsto_nhds_unique tendsto_const_nhds hconv')
      have hlhs : charFun μ₀ (Real.pi • e₀) = 0 := by
        rw [charFun_diracMix (by norm_num) (by norm_num), real_inner_comm, inner_smul_right,
          real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one, mul_comm Complex.I,
          Complex.exp_pi_mul_I]; norm_num
      exact Complex.exp_ne_zero (infDivExponent c (Real.pi • e₀))
        (by rw [← charFun_infDivMeasure, ← hmeas, hlhs])

end Witnesses

end ProbabilityTheory
